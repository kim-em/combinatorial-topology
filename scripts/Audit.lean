import Lean

/-!
# Compiled-environment audit for `diagram` and `fct`

Run from a package directory after `lake build`, e.g.

```
cd diagram && lake env lean --run ../scripts/Audit.lean \
  --roots Diagram,Tests --modules Diagram --forbid TauCeti,FCT --ns Diagram
```

It imports every module of the given library roots (`<Root>.lean` and `<Root>/**/*.lean` under
the current directory, so orphan modules are audited too) and checks:

1. **Import closure.** No module in the transitive import closure has a prefix in `--forbid`
   (e.g. `TauCeti`, `Diagram.TauCeti`) or in the reference-clone roots `Truss` (Wei) and
   `DifferentialGeometry` (qinz1yang).
2. **Module system.** Every enumerated module under a root in `--modules` was compiled as a
   Lean `module` (docs/Conventions.md §2), except those listed in the `--pending` file. A
   listed module that is now a module, or no longer exists, is also an error, so the list only
   shrinks.
3. **Axioms.** Every declaration defined in an enumerated module, and every declaration in a
   namespace given by `--ns`, depends only on `propext`, `Classical.choice` and `Quot.sound`.
   This rejects `sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`) and new axioms.

Exit status 0 on success, 1 on a violation or import failure, 2 on bad usage.

The memoized reachability pass follows the technique of Tau Ceti's `scripts/Axioms.lean`
(after Robin Arnez, Lean Zulip #general "Checking which axioms are used in a project");
this is a fresh implementation.
-/

open Lean

namespace DiagramAudit

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Roots of the reference clones, never importable from any build (PLAN §5.1). -/
def referenceRoots : List Name := [`Truss, `DifferentialGeometry]

structure Config where
  roots : List String := []
  moduleRoots : List String := []
  forbid : List Name := []
  namespaces : List Name := []
  pending : Option System.FilePath := none

def splitList (s : String) : List String :=
  (s.splitOn ",").filterMap fun t => let t := t.trimAscii.toString; if t.isEmpty then none else some t

partial def parseArgs : List String → Config → Except String Config
  | [], c => .ok c
  | "--roots" :: v :: rest, c => parseArgs rest { c with roots := c.roots ++ splitList v }
  | "--modules" :: v :: rest, c => parseArgs rest { c with moduleRoots := c.moduleRoots ++ splitList v }
  | "--forbid" :: v :: rest, c =>
      parseArgs rest { c with forbid := c.forbid ++ (splitList v).map String.toName }
  | "--ns" :: v :: rest, c =>
      parseArgs rest { c with namespaces := c.namespaces ++ (splitList v).map String.toName }
  | "--pending" :: v :: rest, c => parseArgs rest { c with pending := some v }
  | a :: _, _ => .error s!"unknown argument {a}"

def pathToModule (p : System.FilePath) : Name :=
  (p.withExtension "").components.foldl (fun n s => Name.mkStr n s) Name.anonymous

partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut acc := #[]
  for entry in (← dir.readDir) do
    if (← entry.path.isDir) then acc := acc ++ (← leanFiles entry.path)
    else if entry.path.extension == some "lean" then acc := acc.push entry.path
  return acc

/-- `Root` (if `Root.lean` exists) and every `Root/**/*.lean`, relative to the cwd. -/
def enumerate (root : String) : IO (Array Name) := do
  let mut mods := #[]
  if ← System.FilePath.pathExists (root ++ ".lean") then mods := mods.push root.toName
  if ← System.FilePath.isDir root then
    mods := mods ++ (← leanFiles root).map pathToModule
  return mods.qsort Name.lt

def rootOf (n : Name) : Name := n.components.head?.getD .anonymous

abbrev CacheM := ReaderT Environment (StateM (NameMap Bool))

/-- Does `c` transitively reach an axiom outside `allowedAxioms`? Shared memo across calls. -/
partial def reachesBad (c : Name) : CacheM Bool := do
  if let some r := (← get).find? c then return r
  modify (·.insert c false)
  let env ← read
  let anyE (es : Array Expr) : CacheM Bool := es.anyM fun e => e.getUsedConstants.anyM reachesBad
  let r ← match env.checked.get.find? c with
    | some (.axiomInfo v) => if allowedAxioms.contains c then anyE #[v.type] else pure true
    | some (.defnInfo v) => anyE #[v.type, v.value]
    | some (.thmInfo v) => anyE #[v.type, v.value]
    | some (.opaqueInfo v) => anyE #[v.type, v.value]
    | some (.quotInfo _) => pure false
    | some (.ctorInfo v) => anyE #[v.type]
    | some (.recInfo v) => anyE #[v.type]
    | some (.inductInfo v) => do
        if ← anyE #[v.type] then pure true else v.ctors.anyM reachesBad
    | none => pure false
  modify (·.insert c r)
  return r

/-- All checks. Names from `.olean`s are mmap-backed, so every message is rendered to a
`String` here, before `withImportModules` frees the regions. -/
def audit (cfg : Config) (locals : NameSet) (pending : NameSet) (env : Environment) :
    IO UInt32 := do
  let mut bad : Array String := #[]
  let mods := env.header.moduleNames
  -- 1. import closure
  let forbidden := cfg.forbid ++ referenceRoots
  for m in mods do
    if forbidden.any (·.isPrefixOf m) then
      bad := bad.push s!"import closure contains forbidden module {m}"
  -- 2. module system
  let checked (m : Name) := cfg.moduleRoots.contains (rootOf m).toString
  for i in [:mods.size] do
    let m := mods[i]!
    if locals.contains m && checked m then
      let isMod := env.header.moduleData[i]!.isModule
      if !isMod && !pending.contains m then
        bad := bad.push s!"{m} is not a Lean `module` (add a `module` header)"
      if isMod && pending.contains m then
        bad := bad.push s!"{m} is now a module: remove it from the pending list"
  for m in pending do
    if checked m && !locals.contains m then
      bad := bad.push s!"pending list names {m}, which is not a module of {cfg.roots}"
  -- 3. axioms
  let inNs (n : Name) := cfg.namespaces.any (·.isPrefixOf n)
  let candidates : Array Name := env.constants.fold (init := #[]) fun acc n _ =>
    let local? := match env.getModuleIdxFor? n with
      | some idx => locals.contains (mods[idx.toNat]?.getD .anonymous)
      | none => false
    if local? || inNs n then acc.push n else acc
  let offenders := (candidates.filterM reachesBad |>.run env).run' {}
  if !offenders.isEmpty then
    let (msgs, _) ← (offenders.mapM fun n => do
        let axs ← collectAxioms n
        return s!"{n} uses disallowed axioms {(axs.filter (!allowedAxioms.contains ·)).toList}"
      : CoreM (Array String)).toIO { fileName := "<audit>", fileMap := default } { env }
    bad := bad ++ msgs
  if bad.isEmpty then
    IO.println s!"audit: ok — {locals.size} module(s) of {cfg.roots}, closure of {mods.size} \
      module(s) free of {forbidden}; {candidates.size} declaration(s) within {allowedAxioms}"
    return 0
  for b in bad do IO.eprintln s!"audit: {b}"
  IO.eprintln s!"audit: {bad.size} violation(s)"
  return 1

end DiagramAudit

open DiagramAudit in
def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args {} with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"audit: {e}\nusage: --roots R1,R2 [--modules R1] [--pending FILE] [--forbid X,Y] [--ns N1,N2]"
      return 2
  if cfg.roots.isEmpty then
    IO.eprintln "audit: no --roots given"
    return 2
  try
    initSearchPath (← findSysroot)
    let mut modules : Array Name := #[]
    for r in cfg.roots do modules := modules ++ (← enumerate r)
    if modules.isEmpty then throw <| IO.userError s!"no modules found for roots {cfg.roots}"
    let locals := modules.foldl (·.insert ·) ({} : NameSet)
    let pending ← match cfg.pending with
      | none => pure ({} : NameSet)
      | some f => do
        -- One module name per line; `#` starts a comment.
        let lines := (← IO.FS.readFile f).splitOn "\n" |>.map fun l =>
          ((l.splitOn "#").headD "").trimAscii.toString
        pure <| lines.foldl (init := {}) fun s l => if l.isEmpty then s else s.insert l.toName
    unsafe withImportModules (modules.map ({ module := · })) {} (audit cfg locals pending)
      (trustLevel := 1024)
  catch e =>
    IO.eprintln s!"audit: {e}"
    return 1
