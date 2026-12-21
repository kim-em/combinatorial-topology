import Diagram.Widget.Reader
import Diagram.Widget.Edit

/-!
# Replacing a block of an existing proof by a diagram-tactic script (U2)

The proof reader (`Diagram.Widget.Reader`) shows the diagrams around each step of an existing
proof.  This module offers, for a selected block, a **replacement**: a script of the editor's
diagram tactics that proves the same goal, found by following the original proof's own
intermediate goals.

* **Tactic blocks.**  The block is the suffix of a tactic block from step `i` to its end; it must
  close the goal it starts from.  The targets are the goals the elaborator recorded after each
  step (`TacticInfo.goalsAfter`).
* **`calc` chains.**  The whole chain; the targets are the right-hand sides of its steps.

For each target, the moves are searched breadth-first (at most `maxDepth` moves, `maxRuns`
tactic runs): `diagram_exchange` at every layer, and the named-pattern rewrite
`diagram_rw s [r] (occ n)?` for every rule `r` of the step (its `rw`/`simp` lemmas, both
directions; failing that, those of the whole block).  A move is accepted when the side's
canonical diagram is the target's.  Steps whose diagrams do not change (associators, unitors,
whiskering: `structuralOnly` in the reader) need no move and are dropped.  The script ends with
`diagram_close`.

The script is then **checked**: it is run, from scratch, on the block's starting goal in the
elaborator's own context, and must close it.  Only a checked script is returned, with the
versioned text edit that replaces the block.  The reader never applies it to the original file;
the user applies it (the harness applies it to a downstream reading copy, see
`widget/test/protocol.mjs`).
-/

namespace Diagram.Widget

open Lean Elab Meta Server

/-- One original step and the script lines that replace it (empty: a structural-only step). -/
structure ReplacedStep where
  original : String
  lines : Array String
  deriving ToJson, FromJson, Inhabited

/-- The result of `rpcReplaceBlock`. -/
structure Replacement where
  schema : String := "diagram.replace"
  version : Nat := 1
  ok : Bool
  /-- The checked script, one tactic per line. -/
  script : Array String := #[]
  steps : Array ReplacedStep := #[]
  /-- The replaced range and its replacement text. -/
  range : Lsp.Range := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
  newText : String := ""
  edit? : Option Lsp.TextDocumentEdit := none
  error? : Option String := none
  deriving ToJson, FromJson, Inhabited

/-- At most this many moves per target. -/
def maxDepth : Nat := 3

/-- At most this many tactic runs per target. -/
def maxRuns : Nat := 400

/-- The source text of a node. -/
def srcOf (text : FileMap) (stx : Syntax) : Option String := do
  let (b, e) ← stxRange? stx
  return String.Pos.Raw.extract text.source b e

/-- The rules named by a step: the terms of its `rw` rules and `simp` lemmas, as written. -/
partial def rulesOf (text : FileMap) (stx : Syntax) : Array String :=
  go stx #[]
where
  go (s : Syntax) (acc : Array String) : Array String := Id.run do
    let k := s.getKind
    let t? : Option Syntax :=
      if k == ``Lean.Parser.Tactic.rwRule then some s[1]
      else if k == ``Lean.Parser.Tactic.simpLemma then some s[2]
      else none
    if let some t := t? then
      if let some r := srcOf text t then
        return if acc.contains r then acc else acc.push r
    return s.getArgs.foldl (fun acc a => go a acc) acc

/-- The canonical signatures of the two sides of a goal, if it is a diagram equation. -/
def sidesOf (g : MVarId) : MetaM (Option (Array String × Array String × Nat × Nat)) := do
  let s ← try sceneOfGoal 0 g catch _ => return none
  if s.error?.isSome || s.sides.size != 2 || s.sides.any (·.error?.isSome) then return none
  return some (s.sides[0]!.signature, s.sides[1]!.signature, s.sides[0]!.layers.size,
    s.sides[1]!.layers.size)

/-- Run one tactic line on `g`, keeping the resulting state; returns the goals left. -/
def runLine (g : MVarId) (line : String) : TermElabM (List MVarId) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic line "<diagram-replace>"
    | throwError "parse error in `{line}`"
  g.withContext do
    let gs ← Tactic.run g (Tactic.evalTactic stx)
    Term.synthesizeSyntheticMVarsNoPostponing
    return gs

/-- The number of occurrences of rule `text` (reversed if `symm`) on side `side` of `g`. -/
def occurrences (g : MVarId) (side : String) (text : String) (symm : Bool) : TermElabM Nat :=
  withoutModifyingState <| g.withContext do
    try
      let h ← elabRuleText text symm
      let (l, r) ← Diagram.Tactic.goalSides g
      let e := if side == "rhs" then r else l
      let (_, occs) ← if ← Diagram.Tactic.MathlibCompat.isBicategoryCell e then
          Diagram.Conventional.Bicat.findOccurrences e h
        else Diagram.Conventional.findOccurrences e h
      return occs.size
    catch _ => return 0

/-- The candidate moves on one side of `g`. -/
def movesOn (g : MVarId) (side : String) (nLayers : Nat) (rules : Array String) :
    TermElabM (Array String) := do
  let mut out := #[]
  for r in rules do
    for symm in [false, true] do
      let n ← occurrences g side r symm
      let arrow := if symm then "← " else ""
      if n == 1 then out := out.push s!"diagram_rw {side} [{arrow}{r}]"
      else for k in [1:n + 1] do out := out.push s!"diagram_rw {side} [{arrow}{r}] occ {k}"
  for k in [1:nLayers] do out := out.push s!"diagram_exchange {side} at {k}"
  return out

/-- Search moves from `g` until its sides have the signatures `(tl, tr)` (`none`: unchanged).
Returns the lines and the new goal; the state is left after the last move. -/
partial def reach (g : MVarId) (tl tr : Option (Array String)) (rules : Array String)
    (closing : Bool := false) : TermElabM (Option (Array String × MVarId)) := do
  let some (l₀, r₀, _, _) ← sidesOf g | return none
  -- `closing`: the two sides must become the same diagram (then `diagram_close` applies)
  let goalOk (l r : Array String) := if closing then l == r else tl.all (· == l) && tr.all (· == r)
  if goalOk l₀ r₀ then return some (#[], g)
  let mut frontier : Array (Array String × Term.SavedState × MVarId) := #[(#[], ← saveState, g)]
  let mut seen : Std.HashSet (Array String × Array String) := ({} : Std.HashSet _).insert (l₀, r₀)
  let mut runs := 0
  for _ in [0:maxDepth] do
    let mut next := #[]
    for (lines, st, h) in frontier do
      st.restore
      let some (l, r, nl, nr) ← sidesOf h | continue
      let mut moves := #[]
      if closing || !tl.all (· == l) then moves := moves ++ (← movesOn h "lhs" nl rules)
      if closing || !tr.all (· == r) then moves := moves ++ (← movesOn h "rhs" nr rules)
      for m in moves do
        if runs ≥ maxRuns then return none
        runs := runs + 1
        st.restore
        let gs ← try runLine h m catch _ => continue
        let [h'] := gs | continue
        let some (l', r', _, _) ← sidesOf h' | continue
        if goalOk l' r' then return some (lines.push m, h')
        if seen.contains (l', r') then continue
        seen := seen.insert (l', r')
        next := next.push (lines.push m, ← saveState, h')
    frontier := next
  return none

/-- A target of the replacement: the signatures to reach after an original step. -/
structure Target where
  original : String
  rules : Array String
  lhs? : Option (Array String) := none
  rhs? : Option (Array String) := none
  /-- The original step closes the goal. -/
  closes : Bool := false

/-- Build the script for `targets` from `g`, then check it from scratch.  `fallback` are the
rules of the whole block. -/
def scriptFor (g : MVarId) (targets : Array Target) (fallback : Array String) :
    TermElabM (Except String (Array String × Array ReplacedStep)) := do
  let start ← saveState
  let mut cur := g
  let mut script := #[]
  let mut steps := #[]
  for t in targets do
    let found ← match ← reach cur t.lhs? t.rhs? t.rules t.closes with
      | some r => pure (some r)
      | none => if t.rules == fallback then pure none else
          -- the step's own rules do not reach its goal: try the rules of the whole block
          reach cur t.lhs? t.rhs? fallback t.closes
    let some (lines, h) := found
      | return .error s!"no diagram move reaches the goal after `{t.original}`"
    script := script ++ lines
    steps := steps.push { original := t.original,
                          lines := if t.closes then lines.push "diagram_close" else lines }
    cur := h
    if t.closes then break
  script := script.push "diagram_close"
  -- check: run the whole script on the starting goal
  start.restore
  let mut gs := [g]
  for line in script do
    let some h := gs.head? | return .error s!"the script closes the goal before `{line}`"
    gs ← try (· ++ gs.tail) <$> runLine h line catch ex =>
      return .error s!"the script fails at `{line}`: {← ex.toMessageData.toString}"
  unless gs.isEmpty do return .error s!"the script leaves {gs.length} goal(s)"
  start.restore
  return .ok (script, steps)

/-- Leading spaces of the line holding `p`, up to `p`. -/
def columnIndent (text : FileMap) (p : String.Pos.Raw) : String :=
  "".pushn ' ' (text.utf8PosToLspPos p).character

/-- The steps and the starting goal of a tactic-block replacement from step `i`. -/
def tacticTargets (text : FileMap) (tis : Array (ContextInfo × TacticInfo)) (steps : Array Syntax)
    (i : Nat) : IO (Except String (ContextInfo × MetavarContext × MVarId × Array Target)) := do
  let infoOf (s : Syntax) := tis.find? fun (_, ti) => ti.stx.getKind == s.getKind && sameRange ti.stx s
  let some s₀ := steps[i]? | return .error s!"no step {i}"
  let some (ci, ti₀) := infoOf s₀ | return .error "the first step was not elaborated"
  let some g := ti₀.goalsBefore.head? | return .error "no goal before the first step"
  let n₀ := ti₀.goalsBefore.length
  let all := steps.extract i steps.size
  let blockRules := all.foldl (fun acc s => (rulesOf text s).foldl
    (fun acc r => if acc.contains r then acc else acc.push r) acc) #[]
  let mut targets := #[]
  for h : k in [:all.size] do
    let s := all[k]
    let original := stepText text s
    let some (ci', ti) := infoOf s | return .error s!"`{original}` was not elaborated"
    let rules := let rs := rulesOf text s; if rs.isEmpty then blockRules else rs
    if ti.goalsAfter.length + 1 == n₀ then
      unless k + 1 == all.size do
        return .error s!"`{original}` closes the goal, but the block continues"
      targets := targets.push { original, rules, closes := true }
    else if ti.goalsAfter.length == n₀ then
      let some g' := ti.goalsAfter.head? | return .error "no goal"
      let sig ← { ci' with mctx := ti.mctxAfter }.runMetaM {} (sidesOf g')
      let some (l, r, _, _) := sig
        | return .error s!"the goal after `{original}` is not a diagram equation"
      targets := targets.push { original, rules, lhs? := some l, rhs? := some r }
    else return .error s!"`{original}` changes the number of goals"
  unless targets.back?.any (·.closes) do return .error "the block does not close its goal"
  return .ok (ci, ti₀.mctxBefore, g, targets)

/-- What a replacement starts from: the context, the starting goal (or, for a term-mode
chain, its type), the targets, the rules of the whole block, the replaced range, and whether
the replacement is a term (`by …`). -/
structure BlockPlan where
  ci : ContextInfo
  mctx : MetavarContext
  goal? : Option MVarId
  type? : Option Expr
  targets : Array Target
  blockRules : Array String
  start : String.Pos.Raw
  stop : String.Pos.Raw
  term : Bool

/-- The plan for block `fromStep..` of section `sec`. -/
def planBlock (text : FileMap) (tis : Array (ContextInfo × TacticInfo))
    (terms : Array (ContextInfo × TermInfo)) (pos : String.Pos.Raw) (sec : Syntax)
    (fromStep : Nat) : IO (Except String BlockPlan) := do
    if calcKinds.contains sec.getKind then
      let nodes := calcStepNodes sec
      let some (b, e) := stxRange? sec | return .error "the chain has no position"
      let rels ← nodes.mapM (calcStep text tis terms pos)
      let blockRules := nodes.foldl (fun acc s => (rulesOf text s).foldl
        (fun acc r => if acc.contains r then acc else acc.push r) acc) #[]
      -- the chain's relation: from the tactic `calc`'s goal, else from the chain's term
      let tacInfo := tis.find? fun (_, ti) => ti.stx.getKind == sec.getKind && sameRange ti.stx sec
      let termInfo := terms.find? fun (_, ti) => sameRange ti.stx sec
      if rels.isEmpty then return .error "an empty chain"
      let mut targets := #[]
      for (s, st) in nodes.zip rels do
        let some rel := st.relation? | return .error s!"`{st.text}` was not elaborated"
        if rel.sides.size != 2 || rel.sides.any (·.error?.isSome) then
          return .error s!"`{st.text}` is not a diagram equation"
        let rs := rulesOf text s
        targets := targets.push { original := st.text, rules := if rs.isEmpty then blockRules else rs,
                                  lhs? := some rel.sides[1]!.signature }
      -- the chain ends at its target: close
      targets := targets.push { original := "(end of chain)", rules := #[], closes := true }
      match tacInfo, termInfo with
      | some (ci, ti), _ =>
        let some g := ti.goalsBefore.head? | return .error "no goal before `calc`"
        return .ok { ci, mctx := ti.mctxBefore, goal? := some g, type? := none, targets,
                     blockRules, start := b, stop := e, term := false }
      | none, some (ci, ti) =>
        let some ty := ti.expectedType? | return .error "the chain has no expected type"
        return .ok { ci, mctx := ci.mctx, goal? := none, type? := some ty, targets, blockRules,
                     start := b, stop := e, term := true }
      | none, none => return .error "the chain was not elaborated"
    else
      let steps := seqSteps sec
      match ← tacticTargets text tis steps fromStep with
      | .error e => return .error e
      | .ok (ci, mctx, g, targets) =>
        let some (b, _) := steps[fromStep]?.bind stxRange? | return .error "no position"
        let some (_, e) := steps.back?.bind stxRange? | return .error "no position"
        let blockRules := targets.foldl (fun acc t => t.rules.foldl
          (fun acc r => if acc.contains r then acc else acc.push r) acc) #[]
        return .ok { ci, mctx, goal? := some g, type? := none, targets, blockRules,
                     start := b, stop := e, term := false }

/-- Plan the replacement of block `fromStep..` of section `secIdx` (innermost first, as in
`proofViewAt`) at `pos`. -/
def replacementAt (uri : String) (version : Nat) (text : FileMap) (cmd : Syntax)
    (tree : InfoTree) (pos : String.Pos.Raw) (secIdx fromStep : Nat) : IO Replacement := do
  let secs := (enclosingSections cmd pos).reverse.extract 0 maxSections
  let some sec := secs[secIdx]? | return { ok := false, error? := some s!"no section {secIdx}" }
  let tis := tacticInfos tree
  let terms := termInfos tree
  let p ← match ← planBlock text tis terms pos sec fromStep with
    | .ok p => pure p
    | .error err => return { ok := false, error? := some err }
  let { ci, mctx, goal? := g?, type? := ty?, targets, blockRules, start := b, stop := e,
        term := termCalc } := p
  -- for a term-mode chain, the term's local context
  let lctx := match terms.find? fun (_, ti) => sameRange ti.stx sec with
    | some (_, ti) => ti.lctx
    | none => {}
  let res ← { ci with mctx }.runMetaM lctx do
    withLocalInstancesOf lctx do
      let g ← match g?, ty? with
        | some g, _ => pure g
        | none, some ty => pure (← mkFreshExprMVar (← instantiateMVars ty)).mvarId!
        | none, none => throwError "no goal"
      (scriptFor g targets blockRules).run'
  match res with
  | .error err => return { ok := false, error? := some err }
  | .ok (script, steps) =>
    let ind := columnIndent text b
    let eol := if text.source.contains '\r' then "\r\n" else "\n"
    let newText := if termCalc then
        "by" ++ eol ++ String.intercalate eol (script.toList.map (ind ++ "  " ++ ·))
      else String.intercalate (eol ++ ind) script.toList
    let range : Lsp.Range := ⟨text.utf8PosToLspPos b, text.utf8PosToLspPos e⟩
    let edit : Lsp.TextDocumentEdit :=
      { textDocument := { uri, version? := some version }, edits := #[{ range, newText }] }
    return { ok := true, script, steps, range, newText, edit? := some edit }

end Diagram.Widget
