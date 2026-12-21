module

public meta import Diagram.Widget.Reader
public import Diagram.Widget.Reader
public meta import Diagram.Widget.Edit
public import Diagram.Widget.Edit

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
`diagram_rw s [r]` (an occurrence among several named by C2's `including t`, else `occ n`) for every rule `r` of the step (its `rw`/`simp` lemmas, both
directions; then the step's rules as the original proof instantiated them, `instantiatedRules`;
failing that, those of the whole block; and last, those together with the registry's laws on the
goal's atoms and **one insertion move** per step, `insertionMovesOn`, U4).  A move is accepted
when the side's canonical diagram is the target's.  Steps whose diagrams do not change
(associators, unitors, whiskering: `structuralOnly` in the reader) need no move and are dropped.  The script ends with
`diagram_close`.

The script is then **checked**: it is run, from scratch, on the block's starting goal in the
elaborator's own context, and must close it.  Only a checked script is returned, with the
versioned text edit that replaces the block.  The reader never applies it to the original file;
the user applies it (the harness applies it to a downstream reading copy, see
`widget/test/protocol.mjs`).
-/

public meta section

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

/-- At most this many instantiated rules per step (`instantiatedRules`). -/
def maxInstantiated : Nat := 8

/-- Does the identifier `r` (as written, possibly with `@`) name the constant `c` up to a
namespace prefix? -/
def namesConst (r : String) (c : Name) : Bool :=
  let r := if r.startsWith "@" then (r.drop 1).toString else r
  let rs := (r.splitOn ".").reverse
  let cs := c.componentsRev.map toString
  !r.isEmpty && rs.length ≤ cs.length && cs.take rs.length == rs

/-- The rules of a step **as the original proof instantiated them**: the applications, in the
proof term the step produced, of the constants its rules name, pretty-printed (at most
`maxInstantiated`).  A rule such as `← braiding_naturality_right` whose argument the original
proof matched against a structural morphism (`(λ_ (𝟙_ C)).hom`, which is not a layer) can only be
found as a named pattern in this form.  `stx` is the step's proof (a `calc` step) or the step
itself (a tactic step). -/
partial def instantiatedRules (tis : Array (ContextInfo × TacticInfo)) (stx : Syntax)
    (rules : Array String) : IO (Array String) := do
  let names := rules.filter fun r =>
    !r.isEmpty && r.all fun c => !c.isWhitespace && c != '(' && c != '←'
  if names.isEmpty then return #[]
  let inside (ti : TacticInfo) : Bool := match stxRange? stx, stxRange? ti.stx with
    | some (b, e), some (b', e') => b ≤ b' && e' ≤ e && !ti.goalsBefore.isEmpty
    | _, _ => false
  let some (ci, ti) := tis.find? fun (_, ti) => inside ti | return #[]
  let some g := ti.goalsBefore.head? | return #[]
  let ci' : ContextInfo := { ci with mctx := ti.mctxAfter }
  try
    ci'.runMetaM {} <| g.withContext do
      let pf ← instantiateMVars (mkMVar g)
      let apps := Id.run do
        let mut acc : Array Expr := #[]
        for sub in go pf #[] do
          if let some c := sub.getAppFn.constName? then
            if sub.getAppNumArgs > 0 && !sub.hasLooseBVars && !sub.hasMVar &&
                names.any (namesConst · c) && !acc.contains sub then
              acc := acc.push sub
        return acc
      let mut out := #[]
      for a in apps do
        if out.size ≥ maxInstantiated then break
        let t := ((← ppExpr a).pretty 100000).trimAscii.toString
        unless out.contains t || rules.contains t do out := out.push t
      return out
  catch _ => return #[]
where
  /-- The maximal applications among the subterms of `e`, in pre-order. -/
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .app .. =>
      let acc := acc.push e
      e.getAppArgs.foldl (fun acc a => go a acc) (go e.getAppFn acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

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
  withCheckOptions <| g.withContext do
    let gs ← Tactic.run g (Tactic.evalTactic stx)
    Term.synthesizeSyntheticMVarsNoPostponing
    return gs

/-- The insertion moves on one side of `g`: every insertion rule of the registry
(`insertionTable`) on every cut, after all other moves. -/
def insertionMovesOn (g : MVarId) (side : String) (nLayers : Nat) : TermElabM (Array String) := do
  let mut out := #[]
  for k in [0:nLayers + 1] do
    for r in ← insertionTable g side k do
      out := out.push
        s!"diagram_insert {side} [{if r.symm then "← " else ""}{r.text}] at {k} wire {r.left}"
  return out

/-- The candidate moves on one side of `g`. -/
def movesOn (g : MVarId) (side : String) (nLayers : Nat) (rules : Array String) :
    TermElabM (Array String) := do
  let mut out := #[]
  for r in rules do
    for symm in [false, true] do
      let occs ← occurrencesOf g side r symm
      let arrow := if symm then "← " else ""
      if occs.size == 1 then out := out.push s!"diagram_rw {side} [{arrow}{r}]"
      else for h : k in [:occs.size] do
        -- name the occurrence by a layer only it contains (C2's `including t`), else by number
        out := out.push <| match occs[k].2 with
          | some t => s!"diagram_rw {side} [{arrow}{r}] including {t}"
          | none => s!"diagram_rw {side} [{arrow}{r}] occ {k + 1}"
  for k in [1:nLayers] do out := out.push s!"diagram_exchange {side} at {k}"
  return out

/-- Search moves from `g` until its sides have the signatures `(tl, tr)` (`none`: unchanged).
With `insert`, a path may also use one insertion move (`insertionMovesOn`), tried after the
others.  Returns the lines and the new goal; the state is left after the last move. -/
partial def reach (g : MVarId) (tl tr : Option (Array String)) (rules : Array String)
    (closing : Bool := false) (insert : Bool := false) :
    TermElabM (Option (Array String × MVarId)) := do
  let some (l₀, r₀, _, _) ← sidesOf g | return none
  -- `closing`: the two sides must become the same diagram (then `diagram_close` applies)
  let goalOk (l r : Array String) := if closing then l == r else tl.all (· == l) && tr.all (· == r)
  if goalOk l₀ r₀ then return some (#[], g)
  -- each entry: the lines so far, the state, the goal, and whether an insertion was used
  let mut frontier : Array (Array String × Term.SavedState × MVarId × Bool) :=
    #[(#[], ← saveState, g, false)]
  let mut seen : Std.HashSet (Array String × Array String) := ({} : Std.HashSet _).insert (l₀, r₀)
  let mut runs := 0
  for _ in [0:maxDepth] do
    let mut next := #[]
    for (lines, st, h, used) in frontier do
      st.restore
      let some (l, r, nl, nr) ← sidesOf h | continue
      let mut moves := #[]
      if closing || !tl.all (· == l) then moves := moves ++ (← movesOn h "lhs" nl rules)
      if closing || !tr.all (· == r) then moves := moves ++ (← movesOn h "rhs" nr rules)
      let nOrdinary := moves.size
      if insert && !used then
        if closing || !tl.all (· == l) then moves := moves ++ (← insertionMovesOn h "lhs" nl)
        if closing || !tr.all (· == r) then moves := moves ++ (← insertionMovesOn h "rhs" nr)
      for hidx : idx in [:moves.size] do
        let m := moves[idx]
        let isIns := idx ≥ nOrdinary
        if runs ≥ maxRuns then return none
        runs := runs + 1
        st.restore
        let gs ← try runLine h m catch _ => continue
        let [h'] := gs | continue
        let some (l', r', _, _) ← sidesOf h' | continue
        if goalOk l' r' then return some (lines.push m, h')
        if seen.contains (l', r') then continue
        seen := seen.insert (l', r')
        next := next.push (lines.push m, ← saveState, h', used || isIns)
    frontier := next
  return none

/-- The registered laws (as their names resolve here) whose index keys, in some direction, all
occur in the atoms of the two sides of `g` (`lawsForAtoms`). -/
def registryRulesFor (g : MVarId) : MetaM (Array String) := g.withContext do
  let atoms ← try
      let (l, r) ← Diagram.Tactic.goalSides g
      let dl ← Diagram.Conventional.reify l
      let dr ← Diagram.Conventional.reify r
      pure ((dl.layers ++ dr.layers).toList.map (·.atom))
    catch _ => return #[]
  let laws ← registryLaws
  let mut out := #[]
  for (k, _) in ← lawsForAtoms 0 atoms none do
    let some l := laws[k]? | continue
    let nm := toString (← unresolveNameGlobal l.decl)
    unless out.contains nm do out := out.push nm
  return out

/-- A target of the replacement: the signatures to reach after an original step. -/
structure Target where
  original : String
  rules : Array String
  /-- The step's rules as the original proof instantiated them (`instantiatedRules`), tried
  only when `rules` do not reach the target. -/
  inst : Array String := #[]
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
    -- the step's own rules; then as the original proof instantiated them; then the rules of the
    -- whole block; then also the registry's laws on the goal's atoms and one insertion (U4)
    let here ← saveState
    let union (a b : Array String) := a ++ b.filter (!a.contains ·)
    let mut tiers : Array (Array String × Bool) := #[(t.rules, false)]
    unless t.inst.isEmpty do tiers := tiers.push (union t.rules t.inst, false)
    unless t.rules == fallback do tiers := tiers.push (fallback, false)
    let mut found := none
    for h : k in [:tiers.size + 1] do
      here.restore
      let (rules, ins) ← if hk : k < tiers.size then pure tiers[k] else
        pure (union (union fallback t.inst) (← registryRulesFor cur), true)
      if let some r ← reach cur t.lhs? t.rhs? rules t.closes (insert := ins) then
        found := some r
        break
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
    let inst ← instantiatedRules tis s (rulesOf text s)
    if ti.goalsAfter.length + 1 == n₀ then
      unless k + 1 == all.size do
        return .error s!"`{original}` closes the goal, but the block continues"
      targets := targets.push { original, rules, inst, closes := true }
    else if ti.goalsAfter.length == n₀ then
      let some g' := ti.goalsAfter.head? | return .error "no goal"
      let sig ← { ci' with mctx := ti.mctxAfter }.runMetaM {} (sidesOf g')
      let some (l, r, _, _) := sig
        | return .error s!"the goal after `{original}` is not a diagram equation"
      targets := targets.push { original, rules, inst, lhs? := some l, rhs? := some r }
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
        let inst ← match calcStepProof? s with
          | some pf => instantiatedRules tis pf rs
          | none => pure #[]
        targets := targets.push { original := st.text,
                                  rules := if rs.isEmpty then blockRules else rs, inst,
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
