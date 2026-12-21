/-
Dependency audit for the R0 benchmarks (PLAN.md §11.1 item 3, "Prevent shortcuts").

`#audit_forbidden decl [f₁, f₂, …]` computes the full transitive dependency closure of the
*proof* (value) of `decl` — through every constant, including Mathlib lemmas, `simp` lemmas,
instances and generated auxiliary declarations — and reports each forbidden constant reached,
with one dependency chain leading to it.

A constant `n` is forbidden by an entry `f` if
* `f` is a name prefix of `n` (so `f` itself, its equation lemmas and generated sub-declarations,
  and, when `f` is a namespace, everything in it), or
* `n` is `f` with one of the suffixes `_assoc`, `_inv`, `_hom`, `_symm`, `_apply`, `'`
  (the automatic `reassoc`/`simps` variants).

Constants already in the dependency closure of the *statement* of `decl` are treated as given
and not expanded: when an original instance appears in the statement (PLAN.md §11.1 item 3),
its data and law proofs are part of the statement, not of the new proof.

Output: `no forbidden dependencies` or one line per forbidden constant reached. Use under
`#guard_msgs`.
-/
module

public meta import Lean

public section

namespace DiagramTests.MathlibProofs

open Lean Elab Command Meta

/-- Constants occurring directly in a constant's type and value. -/
meta def directDeps (ci : ConstantInfo) : Array Name :=
  match ci.value? (allowOpaque := true) with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

/-- Is `n` forbidden by `f` (see the module docstring)? -/
meta def forbiddenBy (f n : Name) : Bool :=
  f.isPrefixOf n ||
    [ "_assoc", "_inv", "_hom", "_symm", "_apply", "'" ].any (fun s => n == f.appendAfter s)

/-- Transitive closure from `roots`, not entering anything in `stop`. Returns parent pointers. -/
meta def closure (env : Environment) (roots : Array (Name × Name)) (stop : NameSet) :
    Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let (n, p) := stack.back
    stack := stack.pop
    if parent.contains n || stop.contains n then continue
    parent := parent.insert n p
    if let some ci := env.find? n then
      for d in directDeps ci do
        unless parent.contains d || stop.contains d do
          stack := stack.push (d, n)
  return parent

/-- Closure of the statement (type) of a constant, as a set. -/
meta def typeClosure (env : Environment) (ci : ConstantInfo) : NameSet :=
  let roots := ci.type.getUsedConstants.map (·, ci.name)
  (closure env roots {}).fold (fun s n _ => s.insert n) {}

/-- See the module docstring. -/
elab "#audit_forbidden " d:ident " [" fs:ident,* "]" : command => do
  let env ← getEnv
  let dn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let ci ← getConstInfo dn
  let fs : Array Name := fs.getElems.map (·.getId)
  let stmt := typeClosure env ci
  let some v := ci.value? (allowOpaque := true) | throwError "{dn} has no value"
  let parent := closure env (v.getUsedConstants.map (·, dn)) stmt
  let chain (n : Name) : List Name := Id.run do
    let mut out := [n]
    let mut cur := n
    for _ in [0:64] do
      match parent.get? cur with
      | some p => if p == dn then break else out := p :: out; cur := p
      | none => break
    return out
  let hits : Array Name := parent.fold (init := #[]) fun acc n _ =>
    if fs.any (forbiddenBy · n) then acc.push n else acc
  -- Report only minimal hits: those whose chain contains no other hit.
  let hitSet : NameSet := hits.foldl (·.insert ·) {}
  let minimal : Array Name := hits.filter fun n => (chain n).dropLast.all (!hitSet.contains ·)
  let minimal := minimal.qsort (·.toString < ·.toString)
  if minimal.isEmpty then
    logInfo m!"no forbidden dependencies"
  else
    let lines := minimal.toList.map fun n =>
      m!"forbidden: {n} via {(chain n).dropLast}"
    logInfo (MessageData.joinSep lines "\n")

end DiagramTests.MathlibProofs

end
