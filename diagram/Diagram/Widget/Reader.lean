module

public meta import Diagram.Widget.Scene
public import Diagram.Widget.Scene

/-!
# Reading existing Lean proofs (PLAN §9.2 "Reading existing Lean proofs", §11.1 *Read*)

Given the elaboration information of a command (its `InfoTree`) and a cursor position, compute
the **steps around the cursor** with the diagrams of their goals:

* for the innermost tactic block (`by …`, `· …`, `(…)`, `{ … }`) containing the cursor: every
  tactic step of the block, with the scenes of its goals *before* and *after* the step, exactly
  as recorded by the elaborator (`TacticInfo.goalsBefore/After` in their own metavariable
  contexts);
* for the innermost `calc` chain containing the cursor (term or tactic): every step `_ = b` with
  the scene of its relation, whose left and right sides are the diagrams before and after the
  step.

Nothing is invented from a statement: a step without recorded elaboration information is shown
with its source text and the error "not elaborated".  A step whose canonical diagrams before and
after coincide is marked `structuralOnly` (it only moves associators, unitors or whiskers), so the
reader can group such steps.  This module is read-only: it never edits the document.
-/

public meta section

namespace Diagram.Widget

open Lean Elab Meta Server

/-- One step of a proof, with its diagrams. -/
structure ProofStep where
  /-- The source text of the step (first line, truncated). -/
  text : String
  range : Lsp.Range
  /-- `"tactic"` or `"calc"`. -/
  kind : String
  /-- Does the step contain the cursor? -/
  current : Bool
  /-- Goals before the step (tactic steps; at most `maxGoals`). -/
  before : Array GoalScene := #[]
  /-- Goals after the step (tactic steps). -/
  after : Array GoalScene := #[]
  /-- Number of goals before and after (also when not all are shown). -/
  goalsBefore : Nat := 0
  goalsAfter : Nat := 0
  /-- `calc` steps: the relation `a = b` of the step (its sides are before and after). -/
  relation? : Option GoalScene := none
  /-- The canonical diagrams before and after the step are equal. -/
  structuralOnly : Bool := false
  error? : Option String := none
  deriving ToJson, FromJson, Inhabited

/-- A tactic block or `calc` chain. -/
structure ProofSection where
  /-- `"tactics"` or `"calc"`. -/
  kind : String
  range : Lsp.Range
  steps : Array ProofStep
  deriving ToJson, FromJson, Inhabited

/-- The reader's view at a position. -/
structure ProofView where
  schema : String := "diagram.proof"
  version : Nat := 1
  /-- Innermost section first. -/
  sections : Array ProofSection := #[]
  error? : Option String := none
  /-- The server-owned token of this view (`Diagram.Widget.Snapshot`), which `rpcReplaceBlock`
  presents. -/
  snapshot : String := ""
  /-- Why the document cannot be edited, if it cannot: the reader offers no "apply". -/
  readOnly? : Option String := none
  deriving ToJson, FromJson, Inhabited

/-- At most this many goals are rendered before and after each step. -/
def maxGoals : Nat := 4

/-- At most this many enclosing sections are returned. -/
def maxSections : Nat := 3

/-- The range of a syntax node (original positions only). -/
def stxRange? (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  return (← stx.getPos? (canonicalOnly := true), ← stx.getTailPos? (canonicalOnly := true))

/-- Does `stx` contain `pos` (end inclusive)? -/
def stxContains (stx : Syntax) (pos : String.Pos.Raw) : Bool :=
  match stxRange? stx with
  | some (b, e) => b ≤ pos && pos ≤ e
  | none => false

/-- Same original range? -/
def sameRange (a b : Syntax) : Bool :=
  match stxRange? a, stxRange? b with
  | some r, some s => r == s
  | _, _ => false

/-- Kinds of tactic blocks whose steps the reader lists. -/
def seqKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Tactic.tacticSeq1Indented, ``Lean.Parser.Tactic.tacticSeqBracketed]

/-- Kinds of `calc` chains. -/
def calcKinds : List SyntaxNodeKind := [``Lean.calc, ``Lean.calcTactic]

/-- All tactic-block and `calc` nodes of `stx` that contain `pos`, outermost first. -/
partial def enclosingSections (stx : Syntax) (pos : String.Pos.Raw) : Array Syntax :=
  go stx #[]
where
  go (s : Syntax) (acc : Array Syntax) : Array Syntax := Id.run do
    let mut acc := acc
    if (seqKinds.contains s.getKind || calcKinds.contains s.getKind) && stxContains s pos then
      acc := acc.push s
    for a in s.getArgs do
      if stxContains a pos then acc := go a acc
    return acc

/-- The tactic steps of a tactic block. -/
def seqSteps (s : Syntax) : Array Syntax :=
  let body := if s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then s[1] else s[0]
  body.getSepArgs.filter (stxRange? · |>.isSome)

/-- The steps of a `calc` chain (without descending into the steps). -/
partial def calcStepNodes (s : Syntax) : Array Syntax :=
  go s #[]
where
  go (s : Syntax) (acc : Array Syntax) : Array Syntax :=
    if s.getKind == ``Lean.calcFirstStep || s.getKind == ``Lean.calcStep then acc.push s
    else s.getArgs.foldl (fun acc a => go a acc) acc

/-- The proof term of a `calc` step, if any. -/
def calcStepProof? (step : Syntax) : Option Syntax :=
  if step.getKind == ``Lean.calcStep then some step[2]
  else
    -- `calcFirstStep := term (" := " term)?`
    let opt := step[1]
    if opt.getNumArgs ≥ 2 then some opt[1] else none

/-- The LSP range of a syntax node. -/
def lspRangeOf (text : FileMap) (stx : Syntax) : Lsp.Range :=
  match stxRange? stx with
  | some (b, e) => ⟨text.utf8PosToLspPos b, text.utf8PosToLspPos e⟩
  | none => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

/-- First line of the source of a node, truncated. -/
def stepText (text : FileMap) (stx : Syntax) : String :=
  match stxRange? stx with
  | some (b, e) =>
    let s := String.Pos.Raw.extract text.source b e
    let first := (s.splitOn "\n").head!
    let first := if first.length > 160 then (first.take 159).toString ++ "…" else first
    if (s.splitOn "\n").length > 1 then first ++ " …" else first
  | none => toString stx.getKind

/-- The tactic infos of a tree, with their context, in pre-order. -/
def tacticInfos (t : InfoTree) : Array (ContextInfo × TacticInfo) :=
  (t.foldInfo (init := #[]) fun ci i acc => match i with
    | .ofTacticInfo ti => acc.push (ci, ti)
    | _ => acc)

/-- The term infos of a tree, with their context. -/
def termInfos (t : InfoTree) : Array (ContextInfo × TermInfo) :=
  (t.foldInfo (init := #[]) fun ci i acc => match i with
    | .ofTermInfo ti => acc.push (ci, ti)
    | _ => acc)

/-- Do two goal scenes have the same canonical diagrams on both sides? -/
def sameDiagrams (a b : GoalScene) : Bool :=
  a.error?.isNone && b.error?.isNone && a.sides.size == 2 && b.sides.size == 2 &&
  a.sides.all (·.error?.isNone) && b.sides.all (·.error?.isNone) &&
  (a.sides.zip b.sides).all fun (x, y) => x.signature == y.signature

/-- The scene of a proposition (a `calc` relation). -/
def sceneOfProp (ty : Expr) : MetaM GoalScene := do
  let m ← mkFreshExprMVar ty
  sceneOfGoal 0 m.mvarId!

/-- Run `k` with the instances of the local context `lctx` available to type class search (the
term infos of the elaborator record a local context, not its local instances). -/
def withLocalInstancesOf {α} (lctx : LocalContext) (k : MetaM α) : MetaM α := do
  let insts ← withLCtx lctx #[] do
    lctx.foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail then return acc
      match ← isClass? d.type with
      | some c => return acc.push { className := c, fvar := d.toExpr }
      | none => return acc
  withLCtx lctx insts k

/-- Scenes of (at most `maxGoals` of) a list of goals in a metavariable context. -/
def goalScenes (ci : ContextInfo) (mctx : MetavarContext) (gs : List MVarId) :
    IO (Array GoalScene) :=
  { ci with mctx }.runMetaM {} do
    (gs.take maxGoals).toArray.zipIdx.mapM fun (g, k) => do
      try sceneOfGoal k g catch ex =>
        return { index := k, mode := "monoidal", goal := "", fingerprint := "",
                 error? := some (← ex.toMessageData.toString) }

/-- The step of a tactic block. -/
def tacticStep (text : FileMap) (tis : Array (ContextInfo × TacticInfo)) (pos : String.Pos.Raw)
    (s : Syntax) : IO ProofStep := do
  let base : ProofStep := { text := stepText text s, range := lspRangeOf text s, kind := "tactic",
                            current := stxContains s pos }
  -- the outermost info node for exactly this syntax (macro expansions come later in pre-order)
  let some (ci, ti) := tis.find? fun (_, ti) => ti.stx.getKind == s.getKind && sameRange ti.stx s
    | return { base with error? := some "not elaborated" }
  let before ← goalScenes ci ti.mctxBefore ti.goalsBefore
  let after ← goalScenes ci ti.mctxAfter ti.goalsAfter
  let structuralOnly := match before[0]?, after[0]? with
    | some b, some a => ti.goalsBefore.length == ti.goalsAfter.length && sameDiagrams b a
    | _, _ => false
  return { base with before, after, goalsBefore := ti.goalsBefore.length,
                     goalsAfter := ti.goalsAfter.length, structuralOnly }

/-- The step of a `calc` chain. -/
def calcStep (text : FileMap) (tis : Array (ContextInfo × TacticInfo))
    (terms : Array (ContextInfo × TermInfo)) (pos : String.Pos.Raw)
    (s : Syntax) : IO ProofStep := do
  let base : ProofStep := { text := stepText text s, range := lspRangeOf text s, kind := "calc",
                            current := stxContains s pos }
  let some proof := calcStepProof? s | return { base with error? := some "no proof (start term)" }
  -- a tactic proof: the goal of its outermost tactic is the step's relation
  let inside (ti : TacticInfo) : Bool := match stxRange? proof, stxRange? ti.stx with
    | some (b, e), some (b', e') => b ≤ b' && e' ≤ e && !ti.goalsBefore.isEmpty
    | _, _ => false
  let inProof := tis.find? fun (_, ti) => inside ti
  if let some (ci, ti) := inProof then
    let scenes ← goalScenes ci ti.mctxBefore (ti.goalsBefore.take 1)
    if let some scene := scenes[0]? then
      let structuralOnly := scene.sides.size == 2 && scene.error?.isNone &&
        scene.sides.all (·.error?.isNone) && scene.sides[0]!.signature == scene.sides[1]!.signature
      return { base with relation? := some scene, structuralOnly }
  -- the relation: the expected type of the step's proof, else the elaborated step term
  let fromProof := terms.find? fun (_, ti) => sameRange ti.stx proof && ti.expectedType?.isSome
  let fromType := terms.find? fun (_, ti) => sameRange ti.stx s[0]
  let pick : Option (ContextInfo × TermInfo × Expr) :=
    match fromProof, fromType with
    | some (ci, ti), _ => ti.expectedType?.map (ci, ti, ·)
    | none, some (ci, ti) => some (ci, ti, ti.expr)
    | none, none => none
  let some (ci, ti, ty) := pick | return { base with error? := some "not elaborated" }
  let scene ← ci.runMetaM ti.lctx do
    try withLocalInstancesOf ti.lctx (sceneOfProp (← instantiateMVars ty)) catch ex =>
      return { index := 0, mode := "monoidal", goal := "", fingerprint := "",
               error? := some (← ex.toMessageData.toString) }
  let structuralOnly := scene.sides.size == 2 && scene.error?.isNone &&
    scene.sides.all (·.error?.isNone) && scene.sides[0]!.signature == scene.sides[1]!.signature
  return { base with relation? := some scene, structuralOnly }

/-- The reader's view of command `cmd` (with info tree `tree`) at `pos`. -/
def proofViewAt (text : FileMap) (cmd : Syntax) (tree : InfoTree) (pos : String.Pos.Raw) :
    IO ProofView := do
  let secs := (enclosingSections cmd pos).reverse.extract 0 maxSections
  if secs.isEmpty then
    return { error? := some "the cursor is not inside a tactic block or `calc` chain" }
  let tis := tacticInfos tree
  let terms := termInfos tree
  let mut out := #[]
  for s in secs do
    if calcKinds.contains s.getKind then
      let steps ← (calcStepNodes s).mapM (calcStep text tis terms pos)
      out := out.push { kind := "calc", range := lspRangeOf text s, steps }
    else
      let steps ← (seqSteps s).mapM (tacticStep text tis pos)
      out := out.push { kind := "tactics", range := lspRangeOf text s, steps }
  return { sections := out }

end Diagram.Widget
