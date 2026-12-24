module

public meta import Diagram.Widget.Scene
public import Diagram.Widget.Scene
public meta import Diagram.Tactic.Select
public import Diagram.Tactic.Select
public meta import Diagram.Tactic.Braided
public import Diagram.Tactic.Braided
public meta import Diagram.Tactic.Bicategory
public import Diagram.Tactic.Bicategory
public meta import Diagram.Tactic.Template.Palette
public import Diagram.Tactic.Template.Palette
public meta import Diagram.Tactic.Template.Mathlib
public import Diagram.Tactic.Template.Mathlib
public meta import Diagram.Tactic.Block
public import Diagram.Tactic.Block

/-!
# Typed one-step edits for the diagram editor

The client never sends code.  It sends an `EditAction` from a closed vocabulary; the server turns
it into exactly one tactic line (`diagram_rw …`, `diagram_exchange …`, `action_rw …`, …),
elaborates that line against the selected goal (in saved/restored state), and only then produces a
versioned LSP `TextDocumentEdit` inserting the line before the `diagram?` marker.

Rules are not sent by the client either: the action carries an *index* into the server's
**rule table** for the goal, which is

1. the rules written in the user's own marker `diagram? [rule₀, rule₁, …]` (re-read by the server
   from its own copy of the document), followed by
2. every equational law of the conventional templates registered in the environment (T0's single
   template registry, `Diagram.Tactic.Template`), named as it resolves in the goal's scope.

Which entries are *offered* for a selection is decided by the palette: for a range of layers of a
monoidal or action side, T0's `paletteRuleTexts` (laws checked by actually rewriting, over an
action by the action reifier's `rwA`); inside a scalar `φ ⊵ₗ d`, T0's `lawsAt` on `φ`; otherwise
laws whose index keys occur in the selection.  Every candidate is still elaborated here before it is shown.

## Vocabulary (`EditAction.kind`)

| kind | selection | tactic |
|---|---|---|
| `exchange` | layer `i` | `diagram_exchange s at i` / `action_exchange s at i` |
| `rewrite` | layers `i..j`, rule | `diagram_rw s [r] at i j` / `action_rw s [r] at i j` |
| `rewriteSet` | layers `{a, b, …}`, rule | `diagram_rw s [r] at {a, b, …}` |
| `pattern` | the occurrence of the rule that is the selection | `diagram_rw s [r]` (`occ n` if several) |
| `slide` | layer `i` | `diagram_slide s at i` |
| `insert` | strand at boundary `i`, wire `n`, rule | `diagram_insert s [r] at i wire n` |
| `cupcap` | strand at boundary `i`, wire `n`, its `rule`-th cup/cap pair | `diagram_insert s [r] at i wire m` |

| `collect` | layers `i..j` (action) | `action_collect s at i j` |
| `scalarRewrite` | layers `i..j` inside scalar `k`, rule | `action_scalar_rw s [r] at k i j` |
| `scalarExchange` | layer `i` inside scalar `k` | `action_scalar_exchange s at k i` |
| `close` | — | `diagram_close` / `action_close` |
| `fold` | as `rewrite` (`i = 0`: as `pattern`), `symm` set | the same `diagram_rw`; block step `side fold r` |
| `insertUnit` | as `insert` | the same `diagram_insert`; block step `side insert_unit … #k` |
| `whisker`, `reassociate` | — | none: block steps only ("Block commands in a monoidal block") |

**Insertion rules (U4).**  At a cut or strand, the marker rules are tried as insertions first, then
the registry's insertion rules of that cut (`Diagram.Tactic.Template.insertionsAt`: laws read with
their empty side as source, and inverse pairs of invertible generator families, each guarded by
the instances of its template).  Their texts extend the rule table *for that cut only*: an
`insert` whose `rule` is past the table indexes `insertionTexts (insertionTable g side i)`, which
the server recomputes from the goal, so the client still sends only an index.

**Cup/cap pairs (U4).**  On a strand of a monoidal goal, the insertions that are laws of a cup/cap
template (a template with a `cup` and a `cap` glyph: `RigidPairing`, whose snakes read backwards
insert a cup and a cap) are the palette's *cup/cap* entry, as actions of kind `cupcap`: `rule` is
the index among the strand's cup/cap pairs (`cupCapRules`), and the server plans the matching
`insert`.  The strand's dual partner is found by `insertionsAt` (a local `ExactPairing`, or `Xᘁ`
and `ᘁX` from `[RigidCategory C]`).  A strand with no cup/cap pair is refused with
`rule/unlicensed` (`cupCapUnlicensed`) before anything is edited.

**Alternative output: the conventional block.**  The default output is the tactic line above.
`EditAction.toBlockStep` renders the same action as a step of a conventional `diagram` block
(`Diagram.Tactic.Block`, `docs/Syntax.md`): `side exchange at i..i+1`, `side apply ←? r at i..j`,
`side apply ←? r` (pattern, first occurrence only) and `close`; `blockScript` assembles a whole
block `diagram conventional using T …`.  Kinds outside its grammar (`rewriteSet`, `slide`
through a crossing, `pattern` with `occ`/`including`, the action fragment) are refused, so a
script that needs them keeps the tactic-line form; `insert` and the other block commands need
the goal and are rendered by `monoidalBlockSteps`.

**The marker inside a block.**  Written as a step of a `diagram conventional` block, the marker
(`diagramBlockMarker`, an extension step of `Diagram.Tactic.Block`) shows the same panel on the
block's current goal, and the panel's Insert button then writes `toBlockStep`'s line (each
candidate carries it as `Candidate.block?`).  An `exchange` or `apply` step is checked as its
tactic line, which is what the block lowers it to; the block commands of PLAN §8.4 (`insert`,
`insert_unit`, `fold`, `whisker`, `reassociate`) are run as steps of the block itself
(`blockCandidates`, "Block commands in a monoidal block" below).  `close` has no block step there: the block already ends with it,
so the user deletes the marker line to finish.  In an action block the block step is instead
found among several renderings of the move, each run as a step of the block itself
(`actionBlockStep?`, "Block steps over an action" below).

Everything in this file is independent of the RPC layer so it can be tested headlessly.
-/

public meta section

namespace Diagram.Widget

open Lean Meta Elab Tactic

/-- Version of the edit protocol (`EditAction`, `Selection`, requests and responses). -/
def protocolVersion : Nat := 3

/-- A one-step edit, from a closed vocabulary (see the module docstring). -/
structure EditAction where
  kind : String
  side : String
  i : Nat
  j : Nat
  rule : Nat
  symm : Bool
  /-- `rewriteSet`: the selected layers. -/
  layers? : Option (Array Nat) := none
  /-- `scalarRewrite`/`scalarExchange`: the scalar layer. -/
  scalar? : Option Nat := none
  /-- `insert`: the number of wires left of the inserted material. -/
  wire? : Option Nat := none
  /-- `pattern`: the occurrence. -/
  occ? : Option Nat := none
  /-- `pattern`: C2's `including t`, naming the occurrence by one of its displayed layers. -/
  including? : Option String := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- What the user selected on one side of one goal.

* `layers` non-empty, no `scalar`: those layers (1-based) of the side's canonical view;
* `scalar = k`: layers `layers` of the diagram inside scalar layer `k` (action goals);
* `boundary = k`, `wire = n`: the strand at position `n` of boundary `k` (below layer `k`). -/
structure Selection where
  side : String
  layers : Array Nat := #[]
  scalar? : Option Nat := none
  boundary? : Option Nat := none
  wire? : Option Nat := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- `{a, b, c}` -/
private def setText (ls : Array Nat) : String := "{" ++ ", ".intercalate (ls.toList.map toString) ++ "}"

/-- The editing mode of a goal: `"action"`, `"bicategory"` or `"monoidal"`. -/
def goalMode (g : MVarId) : MetaM String := g.withContext do
  if (← actingCategory? g).isSome then return "action"
  try
    let (l, _) ← Diagram.Tactic.goalSides g
    if ← Diagram.Tactic.MathlibCompat.isBicategoryCell l then return "bicategory"
  catch _ => pure ()
  return "monoidal"

/-- Render an action as one tactic line, given the rule table and the mode. -/
def EditAction.toTactic (a : EditAction) (mode : String) (rules : Array String) :
    Except String String := do
  unless a.side == "lhs" || a.side == "rhs" do throw s!"unknown side '{a.side}'"
  let pre := if mode == "action" then "action" else "diagram"
  let rule : Except String String := do
    let some r := rules[a.rule]? | throw s!"no rule number {a.rule} in the palette"
    return (if a.symm then "← " else "") ++ r
  let monoidalOnly (what : String) : Except String Unit := do
    unless mode == "monoidal" || mode == "bicategory" do
      throw s!"`{what}` is only available for monoidal and bicategory goals"
  let range : Except String Unit := do
    unless 1 ≤ a.i ∧ a.i ≤ a.j do throw s!"bad layer range {a.i}..{a.j}"
  -- `insert_unit` lowers to the insertion of the unit law it picks
  match (if a.kind == "insertUnit" then "insert" else a.kind) with
  | "exchange" =>
    unless 1 ≤ a.i do throw "layer indices start at 1"
    return s!"{pre}_exchange {a.side} at {a.i}"
  | "rewrite" =>
    range
    return s!"{pre}_rw {a.side} [{← rule}] at {a.i} {a.j}"
  | "rewriteSet" =>
    monoidalOnly "diagram_rw … at {…}"
    let some ls := a.layers? | throw "no layers"
    unless 2 ≤ ls.size ∧ ls.all (1 ≤ ·) ∧ (List.range (ls.size - 1)).all (fun k => ls[k]! < ls[k+1]!) do
      throw "a layer set must be strictly increasing, with at least two layers"
    return s!"diagram_rw {a.side} [{← rule}] at {setText ls}"
  | "pattern" =>
    monoidalOnly "diagram_rw (by pattern)"
    let occ := match a.including?, a.occ? with
      | some t, _ => s!" including {t}"
      | none, some n => s!" occ {n}"
      | none, none => ""
    return s!"diagram_rw {a.side} [{← rule}]{occ}"
  | "slide" =>
    unless mode == "monoidal" do throw "`diagram_slide` is only available for monoidal goals"
    unless 1 ≤ a.i do throw "layer indices start at 1"
    return s!"diagram_slide {a.side} at {a.i}"
  | "insert" =>
    monoidalOnly "diagram_insert"
    let w := match a.wire? with | some n => s!" wire {n}" | none => ""
    return s!"diagram_insert {a.side} [{← rule}] at {a.i}{w}"
  | "collect" =>
    unless mode == "action" do throw "`collect` is only available for goals over an action"
    range
    return s!"action_collect {a.side} at {a.i} {a.j}"
  | "scalarRewrite" =>
    unless mode == "action" do throw "scalar edits are only available for goals over an action"
    let some k := a.scalar? | throw "no scalar layer"
    range
    return s!"action_scalar_rw {a.side} [{← rule}] at {k} {a.i} {a.j}"
  | "scalarExchange" =>
    unless mode == "action" do throw "scalar edits are only available for goals over an action"
    let some k := a.scalar? | throw "no scalar layer"
    unless 1 ≤ a.i do throw "layer indices start at 1"
    return s!"action_scalar_exchange {a.side} at {k} {a.i}"
  | "close" => return s!"{pre}_close"
  | "cupcap" => throw "a cup/cap pair is resolved against its goal (`planAction`)"
  -- the block commands of PLAN §8.4 that lower to a tactic line: `fold r` is the rewrite by
  -- `← r` (a selected range, or the pattern's unique occurrence when `i = 0`)
  | "fold" =>
    monoidalOnly "fold"
    if a.i == 0 then return s!"diagram_rw {a.side} [{← rule}]"
    range
    return s!"diagram_rw {a.side} [{← rule}] at {a.i} {a.j}"
  | "whisker" | "reassociate" =>
    throw s!"`{a.kind}` is a step of a conventional block only (the marker inside a block)"
  | k => throw s!"diagram [decode/version]: unknown action kind '{k}': not in the vocabulary of \
      protocol {protocolVersion}"

/-- A rule text as a rule of the block grammar: an identifier as is, anything else in
parentheses. -/
def blockRuleText (r : String) : String :=
  let identLike := !r.isEmpty && r.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '\'' ||
    (c.val ≥ 0x80 && c != '←' && c != '⟶')
  if identLike then r else "(" ++ r ++ ")"

/-- Render an action as one step of a conventional `diagram` block (the alternative output to
`toTactic`; see the module docstring). -/
def EditAction.toBlockStep (a : EditAction) (mode : String) (rules : Array String) :
    Except String String := do
  unless a.side == "lhs" || a.side == "rhs" do throw s!"unknown side '{a.side}'"
  unless mode == "monoidal" || mode == "bicategory" do
    throw s!"the conventional block covers monoidal and bicategory goals, not '{mode}' goals"
  let rule : Except String String := do
    let some r := rules[a.rule]? | throw s!"no rule number {a.rule} in the palette"
    return (if a.symm then "← " else "") ++ blockRuleText r
  let sel (i j : Nat) : String := if i == j then s!"{i}" else s!"{i}..{j}"
  match a.kind with
  | "exchange" =>
    unless 1 ≤ a.i do throw "layer indices start at 1"
    return s!"{a.side} exchange at {a.i}..{a.i + 1}"
  | "rewrite" =>
    unless 1 ≤ a.i ∧ a.i ≤ a.j do throw s!"bad layer range {a.i}..{a.j}"
    return s!"{a.side} apply {← rule} at {sel a.i a.j}"
  | "pattern" =>
    if a.including?.isSome || a.occ?.isSome then
      throw "a chosen occurrence has no step in the block grammar; use the tactic line"
    return s!"{a.side} apply {← rule}"
  | "close" => return "close"
  | "fold" =>
    let some r := rules[a.rule]? | throw s!"no rule number {a.rule} in the palette"
    let r := (if a.symm then "" else "← ") ++ blockRuleText r
    return if a.i == 0 then s!"{a.side} fold {r}" else s!"{a.side} fold {r} at {sel a.i a.j}"
  | "whisker" => return "whisker"
  | "reassociate" => return s!"{a.side} reassociate"
  | k => throw s!"`{k}` has no step in the conventional block grammar; use the tactic line"

/-- A conventional block `diagram conventional using T` with the given steps, the steps indented
by two more spaces than `indent` (the indentation of the block's first line, which is not
included). -/
def blockScript (template : String) (steps : Array String) (indent : String := "") : String :=
  "\n".intercalate (s!"diagram conventional using {template}" ::
    steps.toList.map (indent ++ "  " ++ ·))

/-! ## Checking a tactic line against a goal -/

/-- Result of elaborating one tactic line on a goal. -/
structure CheckResult where
  tactic : String
  ok : Bool
  error? : Option String := none
  /-- Scenes of the goals left after the step (empty when the step closes the goal). -/
  after : Array GoalScene := #[]
  deriving ToJson, FromJson, Inhabited, Repr

/-- Options for checking a step outside the elaboration of its declaration (an RPC request):
C2's coherence steps as auxiliary lemmas (`diagram.auxCoherence`) are turned off, since the
request's environment only accepts declarations under the enclosing declaration's prefix.  The
proof is the same; the inserted step itself is elaborated normally in the document.

Everything a request elaborates runs under these options (`suggestAll`, `Panel.withGoal`), not
only the checked lines: T0's palette (`lawsAt`) proves its trial rewrites too.  Before, a
registered law that the palette tried outside them was dropped whenever its coherence step was a
new auxiliary lemma (`cannot add declaration _proof_1 … restricted to the prefix …`), and kept
when the document already held an identical lemma (`mkAuxTheorem` reuses it), so whether it was
offered depended on the document's other steps. -/
def withCheckOptions {α} (k : TermElabM α) : TermElabM α :=
  withOptions (·.setBool `diagram.auxCoherence false) k

/-- Parse and run `text` as a tactic on `g` without changing the state.  Must be run in the
goal's `ContextInfo`. -/
def checkTactic (g : MVarId) (text : String) : TermElabM CheckResult := do
  let stx ← match Parser.runParserCategory (← getEnv) `tactic text "<diagram-widget>" with
    | .ok stx => pure stx
    | .error e => return { tactic := text, ok := false, error? := some s!"parse error: {e}" }
  withoutModifyingState <| withCheckOptions do
    try
      let gs ← g.withContext do
        let gs ← Tactic.run g (Tactic.evalTactic stx)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure gs
      let after ← (gs.toArray.zipIdx).mapM fun (g', k) => sceneOfGoal k g'
      return { tactic := text, ok := true, after }
    catch ex =>
      return { tactic := text, ok := false, error? := some (← ex.toMessageData.toString) }

/-! ## The rule table: marker rules, then the template registry -/

section Registry
open Diagram.Tactic.Template Diagram.Theory.Template

/-- The registered conventional equational laws, in registry order, without duplicates. -/
def registryLaws : MetaM (Array Law) := do
  let mut out : Array Law := #[]
  let mut seen : NameSet := {}
  for t in allTemplates (← getEnv) do
    if t.mode != .conventional then continue
    for l in t.laws do
      if l.kind != .equation then continue
      let key := if l.source.isAnonymous then l.decl else l.source
      if seen.contains key then continue
      seen := seen.insert key
      out := out.push l
  return out

/-- The rule table of a goal: the marker's rules, then the registered laws (as their names
resolve in the goal's scope).  Must be run in the goal's context. -/
def ruleTable (markerRules : Array String) : MetaM (Array String) := do
  let laws ← registryLaws
  let names ← laws.mapM fun l => do return toString (← unresolveNameGlobal l.decl)
  return markerRules ++ names

/-- Rule-table entries `(index, symm)` of the registered laws whose index keys all occur in the
atoms of the selected layers (and, if `n` is given, whose side has `n` layers). -/
def lawsForAtoms (nMarker : Nat) (atoms : List Expr) (n : Option Nat) :
    MetaM (Array (Nat × Bool)) := do
  let consts : NameSet := atoms.foldl (init := {}) fun s a =>
    a.getUsedConstants.foldl (init := s) (·.insert ·)
  let laws ← registryLaws
  let mut out := #[]
  for h : k in [:laws.size] do
    let l := laws[k]
    let dirs : List Bool := match l.direction with
      | .forward => [false] | .backward => [true] | .both => [false, true]
    for back in dirs do
      let (keys, layers) := if back then (l.rhsKeys, l.rhsLayers) else (l.lhsKeys, l.lhsLayers)
      if keys.isEmpty then continue
      if let (some m, some n) := (layers, n) then if m != n then continue
      unless keys.all consts.contains do continue
      out := out.push (nMarker + k, back)
  return out

/-- Rule-table entries offered by T0's palette for layers `i..j` of a monoidal side (checked by
the palette by rewriting). -/
def paletteEntries (g : MVarId) (rhs : Bool) (i j : Nat) (table : Array String) :
    MetaM (Array (Nat × Bool)) := do
  let texts ← try paletteRuleTexts g rhs i j catch _ => pure #[]
  return texts.filterMap fun (t, symm) => (table.idxOf? t).map (·, symm)

/-- The `C`-morphism `φ` of the scalar layer `k` (1-based) `φ ⊵ₗ d` of `side` of an action goal. -/
def scalarAt? (g : MVarId) (side : String) (k : Nat) : MetaM (Option Expr) := g.withContext do
  try
    let some C := Diagram.Tactic.Action.findActingCat? (← instantiateMVars (← g.getType))
      | return none
    let (l, r) ← Diagram.Tactic.goalSides g
    let R ← Diagram.Tactic.Action.reifyA C (if side == "rhs" then r else l)
    match R.layers[k - 1]?.map (·.core) with
    | some (Diagram.Tactic.Action.Core.scalar φ _) => return some φ
    | _ => return none
  catch _ => return none

/-- Rule-table entries of the registered laws that rewrite layers `i..j` of the diagram inside the
scalar layer `k` (T0's `lawsAt` on the `C`-morphism `φ`, checked by rewriting). -/
def scalarPaletteEntries (g : MVarId) (side : String) (k i j : Nat) (table : Array String) :
    MetaM (Array (Nat × Bool)) := g.withContext do
  let some φ ← scalarAt? g side k | return #[]
  let laws ← try lawsAt φ i j side catch _ => pure #[]
  laws.filterMapM fun en => do
    let t := toString (← unresolveNameGlobal en.decl)
    return (table.idxOf? t).map (·, en.direction == "←")

/-- The insertion rules (`Diagram.Tactic.Template.insertionsAt`) on the cut below layer `b` of
`side`, or none if the side is not a monoidal diagram. -/
def insertionTable (g : MVarId) (side : String) (b : Nat) : MetaM (Array InsertionRule) :=
  g.withContext do
    try
      let (l, r) ← Diagram.Tactic.goalSides g
      insertionsAt (if side == "rhs" then r else l) b
    catch _ => return #[]

/-- The distinct rule texts of some insertion rules, in order: the extension of the rule table
for an `insert` at that cut. -/
def insertionTexts (ins : Array InsertionRule) : Array String :=
  ins.foldl (init := #[]) fun acc r => if acc.contains r.text then acc else acc.push r.text

/-- Does template `n` draw a cup and a cap (a generator with glyph `cup` and one with `cap`)?
For monoidal goals this is the rigid template (`RigidPairing`). -/
def isCupCapTemplate (env : Environment) (n : Name) : Bool :=
  match findTemplate? env n with
  | none => false
  | some t =>
    t.generators.any (·.glyph.shape == some "cup") && t.generators.any (·.glyph.shape == some "cap")

/-- The cup/cap pairs on the strand at position `n` of the cut below layer `b`: the insertion rules
of that cut (`insertionTable`) that are laws of a cup/cap template (the snakes read with their
straight side as source) and whose window holds the strand. -/
def cupCapRules (g : MVarId) (side : String) (b n : Nat) : MetaM (Array InsertionRule) := do
  let env ← getEnv
  return (← insertionTable g side b).filter fun r =>
    r.kind == "law" && isCupCapTemplate env r.template && r.left ≤ n && n < r.left + r.width

/-- The `rule/unlicensed` refusal of a cup/cap pair on the strand at position `n` of the cut below
layer `b` (`docs/Syntax.md` §4: `{move} requires {structure}, which {template} does not
provide`). -/
def cupCapUnlicensed (g : MVarId) (side : String) (b n : Nat) : MetaM String := g.withContext do
  let label : MetaM String := do
    let (l, r) ← Diagram.Tactic.goalSides g
    let D ← Diagram.Conventional.reify (if side == "rhs" then r else l)
    match (← D.boundaryWires b)[n]? with
    | some w => return s!"`{← ppOneLine w}`"
    | none => return s!"strand {n}"
  let lbl ← try label catch _ => pure s!"strand {n}"
  let env ← getEnv
  -- the monoidal ones (a bicategory's adjunction draws cups and caps too)
  let ts := (allTemplates env).filter fun t => t.mode == .conventional &&
    isCupCapTemplate env t.name &&
    t.telescope.getUsedConstants.contains ``CategoryTheory.MonoidalCategory
  let names := ", ".intercalate (ts.toList.map fun t => s!"`{t.name.lastComponentAsString}`")
  let which :=
    if ts.isEmpty then "no registered template provides" else s!"{names} does not provide here"
  return s!"diagram [rule/unlicensed]: a cup/cap pair on {lbl} requires a dual of {lbl}, \
    which {which}"

end Registry

/-- An insertion as the server checks it: a cup/cap pair (`cupcap`) resolved to the `insert` of
its rule, and the rule table extended by the insertion rules of the cut when the rule index is
past it (`insertionTable`). -/
def resolveInsert (g : MVarId) (mode : String) (rules : Array String) (a : EditAction) :
    MetaM (Except String (EditAction × Array String)) := do
  -- a cup/cap pair is the `rule`-th cup/cap insertion on the strand (`cupCapRules`), or refused
  -- as `rule/unlicensed` if the strand has none
  let mut a := a
  if a.kind == "cupcap" then
    unless mode == "monoidal" do
      return .error "a cup/cap pair is only offered on monoidal goals (the rigid template)"
    let some n := a.wire? | return .error "a cup/cap pair needs a strand"
    let cc ← cupCapRules g a.side a.i n
    if cc.isEmpty then return .error (← cupCapUnlicensed g a.side a.i n)
    let some r := cc[a.rule]? | return .error s!"no cup/cap pair number {a.rule} on this strand"
    let some k := (insertionTexts (← insertionTable g a.side a.i)).idxOf? r.text
      | return .error "the cup/cap pair is not an insertion rule of its cut"
    a := { a with kind := "insert", rule := rules.size + k, symm := r.symm, wire? := some r.left }
  -- an `insert` past the table refers to the insertion rules of its cut (`insertionTable`)
  let rules ← if (a.kind == "insert" || a.kind == "insertUnit") && a.rule ≥ rules.size &&
      (mode == "monoidal" || mode == "bicategory") then
      pure (rules ++ insertionTexts (← insertionTable g a.side a.i))
    else pure rules
  return .ok (a, rules)

/-- The tactic line for `a` on goal `g`, checked.  Fails (as `Except.error`) if the action is
not in the vocabulary, the rule index is wrong, or the step does not elaborate. -/
def planAction (g : MVarId) (rules : Array String) (a : EditAction) :
    TermElabM (Except String CheckResult) := do
  let mode ← goalMode g
  let (a, rules) ← match ← resolveInsert g mode rules a with
    | .ok r => pure r
    | .error e => return .error e
  match a.toTactic mode rules with
  | .error e => return .error e
  | .ok text =>
    -- `including t` may only name a layer the side actually displays
    if let some t := a.including? then
      let s ← sceneOfGoal 0 g
      let terms := (s.sides.find? (·.name == a.side)).map (·.layers.map (·.term)) |>.getD #[]
      unless terms.contains t do return .error s!"`{t}` is not a layer of the {a.side}"
    let r ← checkTactic g text
    if a.kind == "close" && r.ok && !r.after.isEmpty then
      return .error s!"`{text}` leaves {r.after.size} goal(s)"
    return if r.ok then .ok r else .error (r.error?.getD "the step failed")

/-- Elaborate rule-table entry `text` (reversed if `symm`) as in `elabRule`, with its leading
binders as metavariables. -/
def elabRuleText (text : String) (symm : Bool) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term text "<diagram-rule>" with
    | .ok s => pure s
    | .error e => throwError "parse error: {e}"
  let h ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVars (postpone := .yes)
  let ty ← instantiateMVars (← inferType h)
  let (xs, _, _) ← forallMetaTelescopeReducing ty
  let h := mkAppN h xs
  if symm then mkEqSymm h else return h

/-- The occurrences of the left-hand side of rule `text` (reversed if `symm`) on `side` of `g`:
for each, its layers (1-based) and, on monoidal sides, a layer naming it for C2's
`including t` (the displayed layer of the occurrence that no other occurrence contains). -/
def occurrencesOf (g : MVarId) (side : String) (text : String) (symm : Bool) :
    TermElabM (Array (List Nat × Option String)) :=
  withoutModifyingState <| g.withContext do
    try
      let h ← elabRuleText text symm
      let (l, r) ← Diagram.Tactic.goalSides g
      let e := if side == "rhs" then r else l
      if ← Diagram.Conventional.isTwoCell e then
        let (_, occs) ← Diagram.Conventional.findOccurrences e h
        return occs.map (·.sel.map (· + 1), none)
      let (D, occs) ← Diagram.Conventional.findOccurrences e h
      if occs.size ≤ 1 then return occs.map (·.sel.map (· + 1), none)
      let terms ← occs.mapM fun o => o.sel.mapM fun k => do ppOneLine (← D.layers[k]!.toExpr)
      return (occs.zip terms).zipIdx.map fun ((o, ts), n) =>
        let others := (terms.eraseIdx! n).toList.flatten
        (o.sel.map (· + 1), ts.find? (!others.contains ·))
    catch _ => return #[]

/-- If the selected layers `sel` (1-based, increasing) of `side` are an occurrence of the left-hand
side of the rule, how to name it: `(occ, including)`, both `none` when it is the only
occurrence; otherwise its number and, if one exists, a layer that only it contains. -/
def patternOcc? (g : MVarId) (side : String) (text : String) (symm : Bool) (sel : Array Nat) :
    TermElabM (Option (Option Nat × Option String)) := do
  let occs ← occurrencesOf g side text symm
  match occs.findIdx? (·.1 == sel.toList) with
  | none => return none
  | some n => return some (if occs.size == 1 then (none, none) else (some (n + 1), occs[n]!.2))

/-- The atoms of the selected canonical layers of a side. -/
def selectedAtoms (g : MVarId) (side : String) (sel : Array Nat) : MetaM (List Expr) :=
  g.withContext do
    try
      let (l, r) ← Diagram.Tactic.goalSides g
      let e := if side == "rhs" then r else l
      let D ← Diagram.Conventional.reify e
      return sel.toList.filterMap fun k => D.layers[k - 1]?.map (·.atom)
    catch _ => return []

/-- Why a candidate was rejected: an error code of `docs/Syntax.md` §4 and a short message. -/
structure Rejection where
  code : String
  message : String
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- The candidates of a selection: the checked ones with their results, and the rejected near
misses (see "Rejected candidates" below) with their failed results and the reasons. -/
structure Suggestions where
  checked : Array (EditAction × CheckResult) := #[]
  rejected : Array (EditAction × CheckResult × Rejection) := #[]
  deriving Inhabited

/-- Checked candidates already computed in this server process, keyed by the document version
and goal (`suggestFor`'s cache key: the document's URI and version, the marker, and the
pretty-printed goal with its context), and by the selection or the tactic line.  A line is
checked once per goal: for example `diagram_close` is not rechecked for every selection. -/
structure SuggestCache where
  results : Std.HashMap (String × String) Suggestions := {}
  checks : Std.HashMap (String × String) (Except String CheckResult) := {}
  deriving Inhabited

initialize suggestCache : IO.Ref SuggestCache ← IO.mkRef {}

/-- Run `f` on every element in parallel, each on its own copy of the current state (the
states are discarded; only the results come back, in order).  An element whose run threw gives
the exception's message.  Used for the independent checks of a selection's candidates.

Each element is forked by its own `Core.wrapAsync`, so each gets its own child name generator:
one `wrapAsync` closure run for several elements would give them all the *same* generator, so
that every task mints the same fresh `MVarId`s, `FVarId`s and universe names, which then mean
different things in different tasks. -/
def parMapE {α β : Type} (xs : Array α) (f : α → TermElabM β) :
    TermElabM (Array (Except String β)) := do
  let msgOf (ex : Exception) : BaseIO String := do
    let r : Except IO.Error String ← (ex.toMessageData.toString : IO String).toBaseIO
    match r with
    | Except.ok s => return s
    | Except.error _ => return "the check threw an exception"
  if xs.size ≤ 1 then
    return ← xs.mapM fun x => withoutModifyingState do
      try return .ok (← f x)
      catch ex => return .error (← msgOf ex)
  let termCtx ← readThe Term.Context
  let termSt ← getThe Term.State
  let metaCtx ← readThe Meta.Context
  let metaSt ← getThe Meta.State
  let tasks ← xs.mapM fun x => do
    let run ← Core.wrapAsync (cancelTk? := none) fun (_ : Unit) =>
      ((f x).run' termCtx termSt).run' metaCtx metaSt
    (EIO.asTask (run ()) : BaseIO _)
  tasks.mapM fun t => do
    match ← IO.wait t with
    | .ok b => return .ok b
    | .error ex => return .error (← msgOf ex)

/-- `parMapE`, with `none` for an element whose run threw. -/
def parMap {α β : Type} (xs : Array α) (f : α → TermElabM β) : TermElabM (Array (Option β)) :=
  return (← parMapE xs f).map (·.toOption)

/-- Is `sel` a contiguous range `i..j`? -/
def contiguous? (sel : Array Nat) : Option (Nat × Nat) := do
  let i ← sel[0]?
  let j ← sel.back?
  guard (sel.size == j + 1 - i && (List.range sel.size).all fun k => sel[k]! == i + k)
  return (i, j)

/-! ## Rejected candidates

A candidate rule that does not check is not dropped silently: if it is a *near miss* it is
returned among the rejected candidates, with the error code (`docs/Syntax.md` §4) of the first
thing that fails and a short message.  A rule is a near miss for a selection when

* it is a marker rule that does not elaborate in the goal's context (for example it needs an
  instance the context lacks: `rule/unlicensed`), or
* its source has as many layers as the selection (as many action layers, over an action), and,
  for a registered law, its atoms match the selected ones (the failure is a port, a side
  condition or the check itself).

Its diagnosis (`diagnoseRule`) compares the selection with the rule's source layer by layer: the
first layer whose atom does not unify is `select/no-match`; on an action side, a layer whose core
unifies but under another strand (`c ⊴ₗ -`) is `select/no-match` naming the strand; atoms that
all unify at other relative wires are `type/port` (the first port that moved); a Prop hypothesis
of the rule left open is `rule/side-condition`.  Otherwise the code is read off the check's own
error (`classifyError`).  A rejected candidate is never edited into the source:
`rpcPrepareEdit` rechecks every action and refuses one that does not check. -/

/-- `s` with each run of whitespace (newlines included) replaced by one space, and cut after
`max` characters. -/
def oneLine (s : String) (max : Nat := 400) : String :=
  let words := (s.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty)
  let t := " ".intercalate words
  if t.length ≤ max then t else (t.take max).toString ++ " …"

/-- The code and message of a coded error `… [code]: message` (`diagram [select/no-match]: …`). -/
def codedMessage? (msg : String) : Option (String × String) := do
  let parts := msg.splitOn "["
  let rest ← parts[1]?
  let pre := parts[0]!
  guard (pre.endsWith "diagram " || pre.endsWith "action ")
  let code := (rest.splitOn "]")[0]!
  guard (!code.isEmpty && code.all fun c => c.isAlphanum || c == '/' || c == '-')
  let body := (String.Pos.Raw.extract rest ⟨code.utf8ByteSize + 1⟩ rest.rawEndPos)
  return (code, (body.dropWhile (fun c => c == ':' || c == ' ')).toString)

/-- The error code of a failed check, read off its message: the code of a coded message, else the
`docs/Syntax.md` code its text describes (the C0 layer tactics do not write codes yet). -/
def classifyError (kind : String) (msg : String) : Rejection :=
  match codedMessage? msg with
  | some (code, m) => { code, message := oneLine m }
  | none =>
    let has (s : String) := (msg.splitOn s).length > 1
    let code :=
      if has "failed to synthesize" then "rule/unlicensed"
      else if has "side condition" then "rule/side-condition"
      else if has "up to coherence" || kind == "close" then "coherence/failed"
      else if has "out of bounds" || has "out of range" then "select/out-of-range"
      else if has "is not an equation" then "goal/not-equation"
      else if has "metavariables" then "goal/mvars"
      else "select/no-match"
    let m := (msg.dropPrefix "diagram: ").toString
    let m := ((m.toSlice.dropPrefix "action: ").toString)
    { code, message := oneLine m }

/-- A pattern, its unassigned metavariables printed as `?_`. -/
def ppPattern (e : Expr) : MetaM String := do
  withOptions (·.setBool `pp.mvars false) <| ppOneLine (← instantiateMVars e)

/-- Lift `x` out of `MetaM` without changing the state, and with `none` if it throws. -/
private def tryNone {α} (x : MetaM (Option α)) : MetaM (Option α) :=
  withoutModifyingState do try x catch _ => return none

/-- The first selected layer whose atom does not unify with the rule's, or, all atoms unifying,
the first that sits at another relative wire (`type/port`).  `e` is the side (or the scalar's
morphism), `sel` the selected layers (0-based, increasing), `l` the rule's source, with its
metavariables.  `none` if the source does not have as many layers as the selection. -/
def monoidalMismatch (e l : Expr) (sel : List Nat) (rule what : String) :
    MetaM (Option (Option Rejection)) := tryNone do
  let D ← Diagram.Conventional.reify e
  let P ← Diagram.Conventional.reifyPattern l
  if P.size != sel.length || P.isEmpty then return none
  let selText := match contiguous? sel.toArray with
    | some (i, j) => if i == j then s!"layer {i + 1}" else s!"layers {i + 1}..{j + 1}"
    | none => "layers {" ++ ", ".intercalate (sel.map (toString <| · + 1)) ++ "}"
  for (k, p) in sel.zip P.toList do
    let some ℓ := D.layers[k]? | return none
    unless ← isDefEq ℓ.atom p.atom do
      let actual ← ppOneLine (← ℓ.toExpr)
      let want ← ppPattern p.atom
      return some (some { code := "select/no-match", message :=
        s!"{selText} do not match the {what} of {rule}: layer {k + 1} is `{actual}`, where the \
          {what} has `{want}`" })
  -- the atoms unify in order: compare their relative wires once the selection is brought
  -- together by exchanges
  let lInst ← instantiateMVars l
  if lInst.hasExprMVar then return some none
  let R ← Diagram.Conventional.reify lInst
  let some plan := Diagram.Conventional.planExpose D.layers sel
    | return some (some { code := "select/no-match", message :=
        s!"the {selText} cannot be brought together by exchanges of independent layers" })
  let block := (plan.layers.toList.drop plan.start).take R.layers.size
  let some b₀ := block.head? | return some none
  let some r₀ := R.layers.toList.head? | return some none
  let dl : Int := b₀.left.length - r₀.left.length
  for (b, r) in block.zip R.layers.toList do
    let found : Int := b.left.length - dl
    if found != r.left.length then
      let atom ← ppPattern r.atom
      return some (some { code := "type/port", message :=
        s!"{rule} expects port 1 of `{atom}` at wire {r.left.length + 1}, found wire {found + 1}" })
  return some none

/-- The factors of a composite `f₁ ≫ f₂ ≫ …` (any association). -/
partial def compFactors (e : Expr) : List Expr :=
  if e.isAppOfArity ``CategoryTheory.CategoryStruct.comp 7 then compFactors (e.getArg! 5) ++ compFactors (e.getArg! 6)
  else [e]

/-- `c ⊴ₗ t ↦ (c, t)`. -/
def actionUnder? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOf ``CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight && e.getAppNumArgs ≥ 4 then
    let args := e.getAppArgs
    some (args[args.size - 4]!, args[args.size - 1]!)
  else none

open Diagram.Tactic.Action in
/-- On an action side: the first selected layer (of `i..j`) that does not unify with the factor of
the rule's source `l` at its place; a layer `c ⊴ₗ t` whose inner `t` unifies but under another
strand `c` names the strand.  `none` if `l` is not a morphism of the acted-on category or has
not as many factors as the selection has layers. -/
def actionMismatch (C e l : Expr) (i j : Nat) (rule what : String) :
    MetaM (Option (Option Rejection)) := tryNone do
  let R ← reifyA C e
  let (_, block, _) ← splitA R.layers i j
  -- a law of the acting category (such as `IsMonHom.mul_hom`) is no near miss on action layers
  let (X, _) ← Diagram.Conventional.homEnds e
  let (lX, _) ← Diagram.Conventional.homEnds l
  unless ← isDefEq (← inferType lX) (← inferType X) do return none
  let pat := compFactors (← instantiateMVars l)
  if pat.length != block.length then return none
  let selText := if i == j then s!"layer {i}" else s!"layers {i}..{j}"
  for ((b, p), k) in (block.zip pat).zipIdx do
    let n := i + k
    let bE ← b.toExpr
    if ← isDefEq bE p then continue
    let actual ← ppOneLine bE
    if let (some (c, t), some (c', t')) := (actionUnder? bE, actionUnder? (← instantiateMVars p)) then
      if ← isDefEq t t' then
        unless ← isDefEq c c' do
          let want ← ppPattern c'
          return some (some { code := "select/no-match", message :=
            s!"{selText} do not match the {what} of {rule}: layer {n}, `{actual}`, acts with \
              `{← ppOneLine c}` on the strand, where the {what} needs `{want}`" })
    let want ← ppPattern p
    return some (some { code := "select/no-match", message :=
      s!"{selText} do not match the {what} of {rule}: layer {n} is `{actual}`, where the \
        {what} has `{want}`" })
  return some none

/-- The local instance that the context provides for the category of a missing instance `cls`
(the last local instance mentioning one of `cls`'s arguments), for a `rule/unlicensed` message. -/
def providedInstance? (cls : Expr) : MetaM (Option String) := do
  let args := cls.getAppArgs.filter (!·.hasMVar)
  let mut found := none
  for li in ← getLocalInstances do
    let ty ← instantiateMVars (← inferType li.fvar)
    if args.any fun a => ty.getAppArgs.contains a then found := some ty
  match found with
  | some ty => return some s!"`{← ppOneLine ty}`"
  | none => return none

/-- Diagnose why rule-table entry `a.rule` (reversed if `a.symm`) does not rewrite the selection
`sel` (1-based) of goal `g` (see the section docstring); `raw` is the check's error.  `none` if
the rule is no near miss for the selection.  `marker`: the rule is one of the marker's (only
those are reported when they do not elaborate). -/
def diagnoseRule (g : MVarId) (mode : String) (rules : Array String) (a : EditAction)
    (sel : Array Nat) (marker : Bool) (raw : String) : TermElabM (Option Rejection) :=
  withoutModifyingState <| g.withContext do
  let some text := rules[a.rule]? | return none
  let rule := s!"`{if a.symm then "← " else ""}{text}`"
  let what := if a.symm then "target" else "source"
  let unlicensed (cls : Expr) : TermElabM Rejection := do
    let which := (← providedInstance? cls).getD "the goal's context"
    return { code := "rule/unlicensed", message :=
      s!"{rule} requires `{← ppOneLine cls}`, which {which} does not provide" }
  -- elaborate the rule, keeping its instance problems
  let stx ← match Parser.runParserCategory (← getEnv) `term text "<diagram-rule>" with
    | .ok s => pure s
    | .error _ => return none
  let h? ← try
      let h ← Term.withoutErrToSorry <| Term.elabTerm stx none
      Term.synthesizeSyntheticMVars (postpone := .yes)
      pure (some h)
    catch ex =>
      let msg ← ex.toMessageData.toString
      let r ← match (msg.splitOn "type class")[1]? with
        | some rest =>
          -- `failed to synthesize instance of type class K x`: name the class as the goal does
          let txt := ((rest.trimAscii.toString.splitOn "\n\n")[0]!.splitOn "Hint")[0]!.trimAscii.toString
          let cls? ← try
              let .ok stx := Parser.runParserCategory (← getEnv) `term txt | pure none
              let e ← Term.withoutErrToSorry <| Term.elabTerm stx none
              pure (some (← instantiateMVars e))
            catch _ => pure none
          match cls? with
          | some cls => pure (← unlicensed cls)
          | none => pure (classifyError a.kind msg)
        | none => pure (classifyError a.kind msg)
      return if marker then some r else none
  let some h := h? | return none
  -- a class instance that the context cannot provide: in the term, or a binder of the rule
  let ty ← instantiateMVars (← inferType h)
  let (xs, bis, body) ← forallMetaTelescopeReducing ty
  let mut insts : Array Expr := #[]
  for (mv, si) in (← getThe Term.State).syntheticMVars.toList do
    if let .typeClass .. := si.kind then insts := insts.push (← mv.getType)
  for (x, bi) in xs.zip bis do
    if bi.isInstImplicit then insts := insts.push (← inferType x)
  for cls in insts do
    let cls ← instantiateMVars cls
    if cls.hasExprMVar then continue
    if (← (try synthInstance? cls catch _ => pure none)).isNone then
      let r ← unlicensed cls
      return if marker then some r else none
  let some (_, lhs, rhs) := (← whnfR (← instantiateMVars body)).eq?
    | return if marker then some { code := "goal/not-equation", message := s!"{rule} is not an equation" }
      else none
  let l := if a.symm then rhs else lhs
  -- an insertion: a near miss when the rule's source has no layers (it is an insertion that does
  -- not fit there); the code is read off the check's error
  if a.kind == "insert" then
    let l ← instantiateMVars l
    let n ← if l.isAppOfArity ``CategoryTheory.CategoryStruct.id 3 then pure 0 else
      try pure (← Diagram.Conventional.reifyPattern l).size catch _ => pure 1
    unless n == 0 do return none
    -- a rule whose inserted side is not determined by the cut
    if (raw.splitOn "uninstantiated metavariables").length > 1 then
      return some { code := "select/ambiguous", message :=
        s!"{rule} does not determine what to insert here: the wires do not fix its metavariables; \
          supply its arguments explicitly" }
    return some (classifyError a.kind raw)
  let (lS, rS) ← Diagram.Tactic.goalSides g
  let side := if a.side == "rhs" then rS else lS
  let found ← match a.kind, mode with
    | "rewrite", "action" =>
      let some C := Diagram.Tactic.Action.findActingCat? (← instantiateMVars (← g.getType))
        | pure none
      actionMismatch C side l a.i a.j rule what
    | "rewrite", _ | "rewriteSet", _ =>
      monoidalMismatch side l (sel.toList.map (· - 1)) rule what
    | "scalarRewrite", _ =>
      let some k := a.scalar? | pure none
      let some φ ← scalarAt? g a.side k | pure none
      monoidalMismatch φ l ((List.range' a.i (a.j + 1 - a.i)).map (· - 1)) rule what
    | _, _ => pure none
  match found with
  | none => return none
  | some (some r) => return some r
  | some none =>
    -- the layers match: a hypothesis of the rule that stays open is a side condition
    for (x, bi) in xs.zip bis do
      if bi.isExplicit && !(← x.mvarId!.isAssigned) then
        let t ← instantiateMVars (← inferType x)
        if ← isProp t then
          return some { code := "rule/side-condition", message :=
            s!"side condition of {rule} not discharged: {← ppOneLine t}" }
    return some (classifyError a.kind raw)

/-- Candidate actions for a selection.  Each candidate is checked; only successful ones are
returned with their after-scene.  `rules` is the rule table (`ruleTable`) and `nMarker` the
number of marker rules at its front: marker rules are tried in both directions for every
selection, registered laws only when the palette (or, outside its scope, the index keys of the
selection) proposes them.  The rule candidates that do not check and are near misses come back
as `Suggestions.rejected`, with the reason (see "Rejected candidates"). -/
def suggestAll (g : MVarId) (rules : Array String) (nMarker : Nat) (sel : Selection)
    (cacheKey? : Option String := none) : TermElabM Suggestions := withCheckOptions do
  -- the cache key names the document version and the goal (see `suggestCache`)
  let key? ← cacheKey?.mapM fun k => return s!"{k}\n{← g.withContext do ppGoal g}"
  if let some key := key? then
    if let some r := (← suggestCache.get).results[(key, (toJson sel).compress)]? then
      return r
  let mode ← goalMode g
  let side := sel.side
  -- a cut or strand: the rule table is extended by the insertion rules of that cut
  let rules₀ := rules.size
  let insertions ← match sel.scalar?, sel.boundary? with
    | none, some b =>
      if mode == "monoidal" || mode == "bicategory" then insertionTable g side b else pure #[]
    | _, _ => pure #[]
  let insTexts := insertionTexts insertions
  let rules := rules ++ insTexts
  let base : EditAction := { kind := "", side, i := 0, j := 0, rule := 0, symm := false }
  let markerRs : Array (Nat × Bool) :=
    (List.range nMarker).toArray.flatMap fun k => #[(k, false), (k, true)]
  let mut cands : Array EditAction := #[]
  let ls := sel.layers.qsort (· < ·)
  match sel.scalar?, sel.boundary? with
  | some k, _ =>
    if let some (i, j) := contiguous? ls then
      if i == j then cands := cands.push { base with kind := "scalarExchange", scalar? := k, i, j }
      -- the marker's rules, then the registered laws that rewrite layers `i..j` of the scalar
      let lawRs ← scalarPaletteEntries g side k i j rules
      for (r, symm) in markerRs ++ lawRs.filter (!markerRs.contains ·) do
        cands := cands.push { base with kind := "scalarRewrite", scalar? := k, i, j, rule := r, symm }
  | none, some b =>
    if mode == "monoidal" || mode == "bicategory" then
      for (r, symm) in markerRs do
        cands := cands.push { base with kind := "insert", i := b, j := b, wire? := sel.wire?,
                                        rule := r, symm }
      -- then the registry's insertion rules whose window holds the selected strand (U4)
      for ins in insertions do
        if let some n := sel.wire? then
          unless ins.left ≤ n && n < ins.left + ins.width do continue
        let some k := insTexts.idxOf? ins.text | continue
        cands := cands.push { base with kind := "insert", i := b, j := b, wire? := some ins.left,
                                        rule := rules₀ + k, symm := ins.symm }
  | none, none =>
    let atoms ← selectedAtoms g side ls
    let lawRs ← match mode, contiguous? ls with
      | "monoidal", some (i, j) | "action", some (i, j) =>
        paletteEntries g (side == "rhs") i j rules
      | _, _ => lawsForAtoms nMarker atoms (some ls.size)
    let rs := markerRs ++ lawRs.filter (!markerRs.contains ·)
    -- named patterns first: the rule's unique (or `occ n`-th) occurrence is the selection
    if (mode == "monoidal" || mode == "bicategory") && !ls.isEmpty then
      let patRs := markerRs ++ (← lawsForAtoms nMarker atoms (some ls.size)).filter
        (!markerRs.contains ·)
      let occs ← parMap patRs fun (r, symm) => do
        let some text := rules[r]? | return none
        patternOcc? g side text symm ls
      for ((r, symm), occ?) in patRs.zip occs do
        if let some (some (occ, incl)) := occ? then
          -- C2's `including t` names the occurrence by a layer; `occ n` is the fallback
          if let some t := incl then
            cands := cands.push { base with kind := "pattern", rule := r, symm, including? := t }
          cands := cands.push { base with kind := "pattern", rule := r, symm, occ? := occ }
    match contiguous? ls with
    | some (i, j) =>
      if i == j then
        cands := cands.push { base with kind := "exchange", i, j }
        if mode == "monoidal" then cands := cands.push { base with kind := "slide", i, j }
      for (r, symm) in rs do
        cands := cands.push { base with kind := "rewrite", i, j, rule := r, symm }
      if mode == "action" && i < j then
        cands := cands.push { base with kind := "collect", i, j }
    | none =>
      if (mode == "monoidal" || mode == "bicategory") && ls.size ≥ 2 then
        for (r, symm) in rs do
          cands := cands.push { base with kind := "rewriteSet", layers? := ls, rule := r, symm }
  cands := cands.push { base with kind := "close" }
  -- one check per distinct tactic line, all in parallel (each on its own copy of the state)
  let mut uniq : Array EditAction := #[]
  let mut seen : Std.HashSet String := {}
  for a in cands do
    let .ok text := a.toTactic mode rules | continue
    unless seen.contains text do
      seen := seen.insert text
      uniq := uniq.push a
  let cached := fun (a : EditAction) => do
    let some key := key? | return none
    let .ok text := a.toTactic mode rules | return none
    return (← suggestCache.get).checks[(key, text)]?
  let known ← uniq.mapM cached
  let todo := (uniq.zip known).filterMap fun (a, k) => if k.isNone then some a else none
  let fresh ← parMapE todo (planAction g rules)
  let mut checks : Std.HashMap String (Except String CheckResult) := {}
  -- a check that threw is a failed check, but it is not cached
  let mut thrown : Std.HashMap String String := {}
  for (a, r?) in todo.zip fresh do
    if let .ok text := a.toTactic mode rules then
      match r? with
      | .ok r => checks := checks.insert text r
      | .error e => thrown := thrown.insert text e
  let resultOf := fun (a : EditAction) (k : Option (Except String CheckResult)) =>
    k <|> (match a.toTactic mode rules with
      | .ok text => checks[text]? <|> (thrown[text]?.map .error)
      | .error _ => none)
  let all := (uniq.zip known).map fun (a, k) => (a, resultOf a k)
  let res := all.filterMap fun (a, r?) =>
    match r? with
    | some (.ok r) => some (a, r)
    | _ => none
  -- the cup/cap pairs on the selected strand are offered as the palette's `cupcap` entry
  let res ← match mode, sel.scalar?, sel.boundary?, sel.wire? with
    | "monoidal", none, some b, some n =>
      let cc ← cupCapRules g side b n
      pure <| res.map fun (a, r) =>
        if a.kind != "insert" || a.rule < rules₀ then (a, r) else
        match rules[a.rule]? with
        | none => (a, r)
        | some t =>
          let same := fun (c : Diagram.Tactic.Template.InsertionRule) =>
            c.text == t && c.symm == a.symm && some c.left == a.wire?
          match cc.findIdx? same with
          | some k => ({ a with kind := "cupcap", rule := k, wire? := some n }, r)
          | none => (a, r)
    | _, _, _, _ => pure res
  -- an occurrence named by `including t` needs no `occ n` line as well
  let named := res.filterMap fun (a, _) =>
    if a.kind == "pattern" && a.including?.isSome then some (a.rule, a.symm) else none
  let res := res.filter fun (a, _) =>
    !(a.kind == "pattern" && a.occ?.isSome && a.including?.isNone && named.contains (a.rule, a.symm))
  -- the rule candidates that failed: the near misses, with their diagnosis
  let okRules := res.map fun (a, _) => (a.rule, a.symm)
  let mut failed : Array (EditAction × String × String) := #[]
  let mut tried : Array (Nat × Bool) := #[]
  for (a, r?) in all do
    unless a.kind == "rewrite" || a.kind == "rewriteSet" || a.kind == "scalarRewrite" ||
      (a.kind == "insert" && a.rule < nMarker) do continue
    let some (.error e) := r? | continue
    let .ok text := a.toTactic mode rules | continue
    if okRules.contains (a.rule, a.symm) || tried.contains (a.rule, a.symm) then continue
    tried := tried.push (a.rule, a.symm)
    failed := failed.push (a, text, e)
  let diags ← parMapE failed fun (a, _, e) =>
    diagnoseRule g mode rules a ls (a.rule < nMarker) e
  let mut rejected : Array (EditAction × CheckResult × Rejection) := #[]
  for ((a, text, e), d) in failed.zip diags do
    let .ok (some why) := d | continue
    -- a registered law whose atoms do not even match is not a near miss (it is one of many);
    -- the marker's rules are the user's, so every one of them is explained
    if a.rule ≥ nMarker && why.code == "select/no-match" then continue
    -- a rule that does not elaborate is reported once, not for each direction
    if why.code == "rule/unlicensed" &&
        rejected.any fun (b, _, w) => b.rule == a.rule && w.code == why.code then continue
    rejected := rejected.push (a, { tactic := text, ok := false, error? := some e }, why)
  let out : Suggestions := { checked := res, rejected }
  if let some key := key? then
    suggestCache.modify fun c =>
      let c := if c.results.size + c.checks.size > 4000 then {} else c
      { results := c.results.insert (key, (toJson sel).compress) out,
        checks := checks.fold (init := c.checks) fun m t r => m.insert (key, t) r }
  return out

/-- The checked candidates for a selection (`suggestAll` without the rejected ones). -/
def suggestFor (g : MVarId) (rules : Array String) (nMarker : Nat) (sel : Selection)
    (cacheKey? : Option String := none) : TermElabM (Array (EditAction × CheckResult)) :=
  return (← suggestAll g rules nMarker sel cacheKey?).checked

/-- Candidate actions for a selection of layers `i..j` on `side` (the U0 entry point). -/
def suggestActions (g : MVarId) (rules : Array String) (side : String) (i j : Nat) :
    TermElabM (Array (EditAction × CheckResult)) :=
  suggestFor g rules rules.size { side, layers := (List.range' i (j + 1 - i)).toArray }

/-! ## Block steps over an action

In an action block (`Diagram.Tactic.Block`, "Action mode") a move has several renderings as a
block step, from the most readable (no layer numbers) to the most explicit.  Each rendering is
run as a step of the block itself (`Block.evalStep`, with the block's template, through the action
reifier) and is kept only if it leaves exactly the goals the move's tactic line leaves; the first
such rendering is the move's block step.

| kind | renderings, in order |
|---|---|
| `exchange` (layers `i`, `i+1`, one a scalar `φ ⊵ₗ d`) | `side exchange f… past (t)`, `side exchange f… past k`, `side exchange at i..i+1` |
| `rewrite` (`i..j`) | `side apply r`, `side apply r at i..j` |
| `collect` (`i..j`) | `side collect scalars`, `side collect scalars at i..j` |
| `scalarRewrite` (scalar `k`) | `side apply r under action`, `side apply r under action at k` |
| `scalarExchange` (scalar `k`) | `side exchange under action`, `side exchange under action at k` |

In `exchange f… past s`, `f…` are the local morphisms the scalar `φ` mentions and `s` is the other
layer `k`, named by its displayed term `t` or its number.  The block's header is read from the
server's own copy of the document (`blockHeader?`), never from the client.
-/

/-- The text of the header `diagram conventional using T a…` of the conventional block whose step
is the marker at `marker`: the nearest line above the marker that contains the header and is
indented less than the marker and every line in between. -/
def blockHeader? (text : FileMap) (marker : Lsp.Range) : Option String := Id.run do
  let lines := (text.source.splitOn "\n").toArray
  let col := marker.start.character
  let key := "diagram conventional using"
  let indentOf (l : String) : Nat := (l.toList.takeWhile (· == ' ')).length
  let mut minIndent := col
  let mut k := marker.start.line
  while k > 0 do
    k := k - 1
    let l := (lines[k]?.getD "").trimAsciiEnd.toString
    if l.all (·.isWhitespace) then continue
    let pre := (l.splitOn key)[0]!
    if pre.length < l.length && indentOf l < minIndent then
      return some (String.Pos.Raw.extract l ⟨pre.utf8ByteSize⟩ l.rawEndPos)
    minIndent := min minIndent (indentOf l)
    if minIndent == 0 then return none
  return none

/-- Parse a block header (`blockHeader?`): the template identifier and its arguments. -/
def parseBlockHeader (env : Environment) (hdr : String) :
    Except String (Ident × Array Term) := do
  let stx ← Parser.runParserCategory env `tactic (hdr ++ "\n  close") "<diagram-block-header>"
  unless stx.isOfKind ``Diagram.Tactic.Block.diagramConventional do
    throw "not a conventional block header"
  return (⟨stx[3]⟩, stx[4].getArgs.map (⟨·⟩))

/-- Run `text` as one step of the conventional block with header `hdr` on `g`, without changing
the state; the scenes of the goals it leaves. -/
def runBlockStep (g : MVarId) (hdr : Ident × Array Term) (text : String) :
    TermElabM (Except String (Array GoalScene)) := do
  let stx ← match Parser.runParserCategory (← getEnv) `diagramConvStep text "<diagram-widget>" with
    | .ok stx => pure stx
    | .error e => return .error s!"parse error: {e}"
  withoutModifyingState <| withCheckOptions do
    try
      let gs ← g.withContext do
        let gs ← Tactic.run g do
          let cx ← Diagram.Tactic.Block.blockCtx hdr.1 hdr.2
          let C? ← Diagram.Tactic.Block.actingCat?
          discard <| Diagram.Tactic.Block.evalStep cx C? none ⟨stx⟩ false
        Term.synthesizeSyntheticMVarsNoPostponing
        pure gs
      return .ok (← gs.toArray.zipIdx.mapM fun (g', k) => sceneOfGoal k g')
    catch ex => return .error (← ex.toMessageData.toString)

/-- `runBlockStep`, with the goals it leaves as displayed in their scenes (`GoalScene.goal`). -/
def checkBlockStep (g : MVarId) (hdr : Ident × Array Term) (text : String) :
    TermElabM (Except String (Array String)) := do
  return (← runBlockStep g hdr text).map (·.map (·.goal))

/-- The free variables of `e`, in order of first occurrence. -/
partial def fvarsIn (e : Expr) (acc : Array FVarId := #[]) : Array FVarId :=
  match e with
  | .fvar id => if acc.contains id then acc else acc.push id
  | .app f x => fvarsIn x (fvarsIn f acc)
  | .lam _ t b _ | .forallE _ t b _ => fvarsIn b (fvarsIn t acc)
  | .letE _ t v b _ => fvarsIn b (fvarsIn v (fvarsIn t acc))
  | .mdata _ b | .proj _ _ b => fvarsIn b acc
  | _ => acc

/-- The names of the local morphisms that `φ` mentions, as they can be written in a step (an
accessible atomic name that resolves to the same hypothesis). -/
def morphismNames (φ : Expr) : MetaM (Array String) := do
  let lctx ← getLCtx
  (fvarsIn (← instantiateMVars φ)).filterMapM fun x => do
    let some d := lctx.find? x | return none
    let n := d.userName
    unless n.isAtomic && !n.hasMacroScopes && !d.isImplementationDetail do return none
    unless (lctx.findFromUserName? n).map (·.fvarId) == some x do return none
    unless (← whnfR (← instantiateMVars d.type)).isAppOf ``Quiver.Hom do return none
    return some n.toString

/-- The renderings of an action-mode move as a block step, most readable first (see the section
docstring).  Must be run in the goal's context. -/
def actionBlockSteps (g : MVarId) (a : EditAction) (rules : Array String) :
    MetaM (Array String) := g.withContext do
  let some r₀ := rules[a.rule]? | return #[]
  let r := (if a.symm then "← " else "") ++ blockRuleText r₀
  let sel (i j : Nat) : String := if i == j then s!"{i}" else s!"{i}..{j}"
  let s := a.side
  match a.kind with
  | "exchange" =>
    let past ← try
        let some C := Diagram.Tactic.Action.findActingCat? (← instantiateMVars (← g.getType))
          | pure #[]
        let (l, rr) ← Diagram.Tactic.goalSides g
        let ls := (← Diagram.Tactic.Action.reifyA C (if s == "rhs" then rr else l)).layers.toArray
        let mut out := #[]
        for (q, k) in [(a.i, a.i + 1), (a.i + 1, a.i)] do
          let some (Diagram.Tactic.Action.Core.scalar φ _) := ls[q - 1]?.map (·.core) | continue
          let some ℓ := ls[k - 1]? | continue
          if let Diagram.Tactic.Action.Core.scalar .. := ℓ.core then continue
          let names ← morphismNames φ
          if names.isEmpty then continue
          let fs := " ".intercalate names.toList
          out := out.push s!"{s} exchange {fs} past ({← ppOneLine (← ℓ.toExpr)})"
          out := out.push s!"{s} exchange {fs} past {k}"
        pure out
      catch _ => pure #[]
    return past.push s!"{s} exchange at {a.i}..{a.i + 1}"
  | "rewrite" => return #[s!"{s} apply {r}", s!"{s} apply {r} at {sel a.i a.j}"]
  | "collect" => return #[s!"{s} collect scalars", s!"{s} collect scalars at {sel a.i a.j}"]
  | "scalarRewrite" =>
    let some k := a.scalar? | return #[]
    return #[s!"{s} apply {r} under action", s!"{s} apply {r} under action at {k}"]
  | "scalarExchange" =>
    let some k := a.scalar? | return #[]
    return #[s!"{s} exchange under action", s!"{s} exchange under action at {k}"]
  | _ => return #[]

/-- The block step of an action-mode move whose tactic line left the goals of `res`: the first
rendering (`actionBlockSteps`) that, run as a step of the block with header `hdr`, leaves the same
goals.  `none` if there is none (the move then needs a tactic line outside the block). -/
def actionBlockStep? (g : MVarId) (hdr : Ident × Array Term) (rules : Array String)
    (a : EditAction) (res : CheckResult) : TermElabM (Option String) := do
  let want := res.after.map (·.goal)
  for t in ← actionBlockSteps g a rules do
    if let .ok got ← checkBlockStep g hdr t then
      if got == want then return some t
  return none

/-! ## Block commands in a monoidal block

At a marker inside a monoidal (or bicategory) block, the panel also offers the block commands of
PLAN §8.4 (`docs/Syntax.md`, "block commands of §8.4"), each run as a step of the block itself
(`runBlockStep`, with the block's header) like the action-mode steps above:

| kind | selection | renderings, in order | kept when |
|---|---|---|---|
| `insert` (and `cupcap`) | a strand at cut `b` | `side insert ←? r below (t)` for the layer `t` above the cut, then `side insert ←? r above (t)` for the layer below it | it leaves the goal of `diagram_insert` |
| `insertUnit` | as `insert`, for an insertion rule of the registry | `side insert_unit below (t)`, `… above (t)`, each also with `#k` | as `insert` |
| `fold` | as a rewrite by `← r` (range or pattern) | `side fold r`, then `side fold r at i..j` | it leaves the goal of `diagram_rw side [← r] …` |
| `whisker` | any | `whisker` | it checks and changes the goal |
| `reassociate` | any, on its side | `side reassociate` (over an action `side reassociate action`) | it checks and changes the goal |

A layer `t` is named by its atom, or by its displayed factor (with whiskering) when the atom is not
unique on the side; the step itself refuses an ambiguous name (`select/ambiguous`), so the next
rendering is tried.  `whisker` and `reassociate` have no tactic line: they are checked only as
block steps, and only offered inside a block.  `focus`, `slice` and `convolution inverses` open
nested steps, so they are not offered (they are written by hand around a marker).
-/

/-- The ways to name layer `k` (0-based) of `side` in a step: `(atom)`, then `(displayed factor)`
if it differs. -/
def layerNames (g : MVarId) (side : String) (k : Nat) : MetaM (Array String) := g.withContext do
  try
    let (l, r) ← Diagram.Tactic.goalSides g
    let D ← Diagram.Conventional.reify (if side == "rhs" then r else l)
    let some ℓ := D.layers[k]? | return #[]
    let a ← ppOneLine ℓ.atom
    let t ← ppOneLine (← ℓ.toExpr)
    return if a == t then #[s!"({a})"] else #[s!"({a})", s!"({t})"]
  catch _ => return #[]

/-- The renderings of a move as a step of a monoidal block, most readable first (see the section
docstring).  `a` is resolved (`resolveInsert`) and `rules` is its rule table.  Must be run in the
goal's context. -/
def monoidalBlockSteps (g : MVarId) (a : EditAction) (rules : Array String) :
    MetaM (Array String) := do
  let s := a.side
  let sel (i j : Nat) : String := if i == j then s!"{i}" else s!"{i}..{j}"
  match a.kind with
  | "insert" | "insertUnit" =>
    -- the layer above the cut (inserted below it), then the layer below the cut
    let above ← if a.i ≥ 1 then layerNames g s (a.i - 1) else pure #[]
    let below ← layerNames g s a.i
    let places := above.map ("below " ++ ·) ++ below.map ("above " ++ ·)
    -- `insert_unit`: the `#k` variants are tried by `blockStepFor?` when the step is ambiguous
    if a.kind == "insertUnit" then return places.map (s!"{s} insert_unit " ++ ·)
    let some r₀ := rules[a.rule]? | return #[]
    let r := (if a.symm then "← " else "") ++ blockRuleText r₀
    return places.map (s!"{s} insert {r} " ++ ·)
  | "fold" =>
    let some r₀ := rules[a.rule]? | return #[]
    let r := (if a.symm then "" else "← ") ++ blockRuleText r₀
    return #[s!"{s} fold {r}"] ++ (if a.i == 0 then #[] else #[s!"{s} fold {r} at {sel a.i a.j}"])
  | "whisker" => return #["whisker"]
  | "reassociate" => return #[s!"{s} reassociate"]
  | _ => return #[]

/-- The kinds whose block step is found by running its renderings as steps of a monoidal block
(`monoidalBlockSteps`); the others lower to their tactic line (`EditAction.toBlockStep`). -/
def checkedBlockKinds : List String := ["insert", "cupcap", "insertUnit", "fold", "whisker", "reassociate"]

/-- The block step of a move whose tactic line left the goals of `res`, at a marker inside a block
with header `hdr`: over an action `actionBlockStep?`; in a monoidal block, for the kinds of
`checkedBlockKinds`, the first rendering (`monoidalBlockSteps`) that leaves the same goals, else
`toBlockStep`.  `none` if there is none (the move then needs a tactic line outside the block). -/
def blockStepFor? (g : MVarId) (hdr : Ident × Array Term) (rules : Array String)
    (a : EditAction) (res : CheckResult) : TermElabM (Option String) := do
  let mode ← goalMode g
  if a.kind == "close" then return none
  if mode == "action" then return ← actionBlockStep? g hdr rules a res
  unless checkedBlockKinds.contains a.kind do return (a.toBlockStep mode rules).toOption
  let .ok (a, rules) ← resolveInsert g mode rules a | return none
  let want := res.after.map (·.goal)
  for t in ← g.withContext (monoidalBlockSteps g a rules) do
    match ← checkBlockStep g hdr t with
    | .ok got => if got == want then return some t
    | .error e =>
      -- an ambiguous `insert_unit` lists its `m` candidates: try `#1` … `#m`
      if a.kind == "insertUnit" then
        let m := if (e.splitOn "[select/ambiguous]").length > 1 then
            (((e.splitOn " unit laws fit")[0]!.splitOn "[select/ambiguous]: ").getLast!.toNat?).getD 0
          else 0
        for k in [1:min m 16 + 1] do
          if let .ok got ← checkBlockStep g hdr s!"{t} #{k}" then
            if got == want then return some s!"{t} #{k}"
  return none

/-- A move that is a block step only (`whisker`, `reassociate`), checked by running it as a step
of the block: its result (with the step as `tactic`), or why it does not apply.  A step that
leaves the goal as it was is refused (it is no move). -/
def planBlockOnly (g : MVarId) (hdr : Ident × Array Term) (a : EditAction) :
    TermElabM (Except String CheckResult) := do
  let some text := (← g.withContext (monoidalBlockSteps g a #[]))[0]? | return .error s!"no step `{a.kind}`"
  -- over an action, as in the §8.4 sketch of R4
  let text := if a.kind == "reassociate" && (← goalMode g) == "action" then text ++ " action" else text
  match ← runBlockStep g hdr text with
  | .error e => return .error e
  | .ok after =>
    let before ← sceneOfGoal 0 g
    if after.map (·.goal) == #[before.goal] then
      return .error s!"`{text}` leaves the goal unchanged"
    return .ok { tactic := text, ok := true, after }

/-- A move at a marker inside a block, checked as the step it inserts: its block step and its
result.  Over an action, and in a monoidal block for the kinds of `checkedBlockKinds`, the block
step is run as a step of the block (`blockStepFor?`, `planBlockOnly`); otherwise it lowers to the
checked tactic line (`toBlockStep`). -/
def planBlockAction (g : MVarId) (hdr? : Option (Ident × Array Term)) (rules : Array String)
    (a : EditAction) : TermElabM (Except String (String × CheckResult)) := do
  let mode ← goalMode g
  if a.kind == "close" then
    return .error "the block already ends with `close`; delete the marker line to finish"
  let needsHdr := mode == "action" || checkedBlockKinds.contains a.kind
  let some hdr := hdr? | if needsHdr then
      return .error "the marker is not a step of a conventional block" else
      match a.toBlockStep mode rules with
      | .error e => return .error e
      | .ok t => return match ← planAction g rules a with
        | .ok r => .ok (t, r)
        | .error e => .error e
  if a.kind == "reassociate" || (mode != "action" && a.kind == "whisker") then
    return match ← planBlockOnly g hdr a with
      | .ok r => .ok (r.tactic, r)
      | .error e => .error e
  if mode != "action" && !checkedBlockKinds.contains a.kind then
    if let .error e := a.toBlockStep mode rules then return .error e
  match ← planAction g rules a with
  | .error e => return .error e
  | .ok res =>
    match ← blockStepFor? g hdr rules a res with
    | some t => return .ok (t, res)
    | none => return .error s!"`{res.tactic}` has no step in the conventional block grammar \
        here; use the tactic line outside the block"

/-- The candidates at a marker inside a block with header `hdr`, from the checked candidates `cs`
of the selection `sel` (`suggestAll`): each with its block step (`blockStepFor?`), followed, in a
monoidal block, by the block commands derived from them (a rewrite by `← r` as `fold r`, an
insertion of a registered law as `insert_unit`) and by the goal-level `whisker` and
`side reassociate` when they change the goal.  `cacheKey?` caches the goal-level checks per goal,
as `suggestAll` does. -/
def blockCandidates (g : MVarId) (hdr : Ident × Array Term) (rules : Array String)
    (sel : Selection) (cs : Array (EditAction × CheckResult)) (cacheKey? : Option String := none) :
    TermElabM (Array (EditAction × CheckResult × Option String)) := withCheckOptions do
  let mode ← goalMode g
  let steps ← parMap cs fun (a, r) => blockStepFor? g hdr rules a r
  let mut out := (cs.zip steps).map fun ((a, r), b) => (a, r, b.join)
  -- derived block commands, each checked against its tactic line's goals
  let mut derived : Array (EditAction × CheckResult) := #[]
  for (a, r) in cs do
    if mode == "action" then continue
    if (a.kind == "rewrite" || a.kind == "pattern") && a.symm && a.occ?.isNone &&
        a.including?.isNone then
      derived := derived.push ({ a with kind := "fold" }, r)
    if a.kind == "insert" && a.rule ≥ rules.size then
      derived := derived.push ({ a with kind := "insertUnit" }, r)
  let dsteps ← parMap derived fun (a, r) => blockStepFor? g hdr rules a r
  let mut seen : Array String := out.filterMap (·.2.2)
  for ((a, r), b) in derived.zip dsteps do
    let some (some t) := b | continue
    if seen.contains t then continue
    seen := seen.push t
    out := out.push (a, r, some t)
  -- goal-level steps, cached per goal
  let key? ← cacheKey?.mapM fun k => return s!"{k}\n{← g.withContext do ppGoal g}"
  let base : EditAction := { kind := "", side := sel.side, i := 0, j := 0, rule := 0, symm := false }
  -- `whisker` is monoidal only; `reassociate` also redisplays an action side
  let goalLevel := (if mode == "action" then #[] else #[{ base with kind := "whisker", side := "lhs" }]) ++
    #[{ base with kind := "reassociate" }]
  let results ← parMap goalLevel fun a => do
    let text := s!"block:{(a.toBlockStep mode rules).toOption.getD a.kind}"
    if let some key := key? then
      if let some r := (← suggestCache.get).checks[(key, text)]? then return r
    let r ← planBlockOnly g hdr a
    if let some key := key? then
      suggestCache.modify fun c => { c with checks := c.checks.insert (key, text) r }
    return r
  for (a, r?) in goalLevel.zip results do
    let some (.ok r) := r? | continue
    out := out.push (a, r, some r.tactic)
  return out

/-! ## The marker `diagram? [rules]` -/

/-- `diagram? [r₀, r₁, …]` marks where the editor inserts steps and lists the rule palette.
It does nothing by itself; the goal stays open. -/
syntax (name := diagramEditorMarker) "diagram?" (" [" term,* "]")? : tactic

-- The marker leaves the goal unchanged on purpose.
allow_unused_tactic Diagram.Widget.diagramEditorMarker

/-- The marker as a step of a conventional block (`Diagram.Tactic.Block`, extension steps): the
editor then inserts block steps (`EditAction.toBlockStep`) instead of tactic lines. -/
syntax (name := diagramBlockMarker) "diagram?" (" [" term,* "]")? : diagramConvStep

/-- Rule texts of a marker, as written in the source. -/
def markerRules (src : String) (stx : Syntax) : Array String :=
  match stx with
  | `(tactic| diagram? [$rs,*]) => rs.getElems.map fun r =>
      match r.raw.getPos?, r.raw.getTailPos? with
      | some b, some e => String.Pos.Raw.extract src b e
      | _, _ => r.raw.reprint.getD (toString r)
  | _ => #[]

/-- Parse a marker from its source text; returns its rule palette. -/
def parseMarker (env : Environment) (text : String) : Except String (Array String) := do
  let stx ← Parser.runParserCategory env `tactic text "<diagram-marker>"
  unless stx.isOfKind ``diagramEditorMarker do throw "not a `diagram?` marker"
  return markerRules text stx

/-! ## Text edits (LSP, UTF-16) -/

/-- Advance an LSP position over `s` (UTF-16 columns). -/
def advancePos (p : Lsp.Position) (s : String) : Lsp.Position :=
  s.foldl (init := p) fun p c =>
    if c == '\n' then { line := p.line + 1, character := 0 }
    else if c == '\r' then p
    else { p with character := p.character + (if c.val ≤ 0xFFFF then 1 else 2) }

/-- Convert an LSP position to a UTF-8 offset, failing if it is not a valid position of `text`. -/
def checkedUtf8Pos (text : FileMap) (p : Lsp.Position) : Except String String.Pos.Raw := do
  let nLines := text.positions.size - 1
  unless p.line < nLines ∨ (p.line == nLines ∧ p.character == 0) do
    throw s!"position {p.line}:{p.character} is outside the document"
  let u := text.lspPosToUtf8Pos p
  unless text.utf8PosToLspPos u == p do
    throw s!"position {p.line}:{p.character} is not a character boundary of the document"
  return u

/-- The source text in an LSP range. -/
def rangeText (text : FileMap) (r : Lsp.Range) : Except String String := do
  let b ← checkedUtf8Pos text r.start
  let e ← checkedUtf8Pos text r.end
  unless b ≤ e do throw "empty or reversed range"
  return String.Pos.Raw.extract text.source b e

/-- Whitespace before `p` on its line, or an error if the line has other text there. -/
def indentBefore (text : FileMap) (p : Lsp.Position) : Except String String := do
  let pre ← rangeText text { start := { line := p.line, character := 0 }, «end» := p }
  unless pre.all (· == ' ') do
    throw "put `diagram?` on its own line (only spaces may precede it)"
  return pre

/-- A planned edit: the LSP edit, the selection to make afterwards, and how to undo it. -/
structure PlannedEdit where
  protocol : Nat := protocolVersion
  tactic : String
  edit : Lsp.TextDocumentEdit
  /-- Where the marker is after the edit (the cursor is moved there so the panel follows). -/
  newSelection : Lsp.Range
  /-- The range the inserted text occupies after the edit, for `undo`. -/
  insertedRange : Lsp.Range
  insertedText : String
  deriving ToJson, FromJson

/-- Plan the insertion of `tac` as a new line before the marker at `marker` (or, if `replace`,
the replacement of the marker by `tac`).  `text` is the server's copy of the document at
version `version`; the edit is versioned so the editor refuses it on any other version. -/
def planTextEdit (uri : String) (version : Nat) (text : FileMap) (marker : Lsp.Range)
    (tac : String) (replace : Bool := false) : Except String PlannedEdit := do
  let indent ← indentBefore text marker.start
  let markerText ← rangeText text marker
  unless markerText.startsWith "diagram?" do throw "the marker range no longer holds `diagram?`"
  if tac.any (· == '\n') then throw "a step must be a single line"
  let doc : Lsp.VersionedTextDocumentIdentifier := { uri, version? := some version }
  if replace then
    let edit := { textDocument := doc, edits := #[{ range := marker, newText := tac }] }
    let stop := advancePos marker.start tac
    return { tactic := tac, edit, newSelection := ⟨stop, stop⟩,
             insertedRange := ⟨marker.start, stop⟩, insertedText := tac }
  -- keep the document's line ending (the editor does not normalise inserted text everywhere)
  let eol := if text.source.contains '\r' then "\r\n" else "\n"
  let newText := tac ++ eol ++ indent
  let at_ := marker.start
  let edit := { textDocument := doc, edits := #[{ range := ⟨at_, at_⟩, newText }] }
  let stop := advancePos at_ newText
  return { tactic := tac, edit, newSelection := ⟨stop, stop⟩,
           insertedRange := ⟨at_, stop⟩, insertedText := newText }

/-- Plan the undo of an insertion: delete `inserted` at `range`, provided the document still
holds exactly that text there. -/
def planUndo (uri : String) (version : Nat) (text : FileMap) (range : Lsp.Range)
    (inserted : String) : Except String Lsp.TextDocumentEdit := do
  let cur ← rangeText text range
  unless cur == inserted do
    throw "the document changed since the edit; use the editor's own undo"
  return { textDocument := { uri, version? := some version },
           edits := #[{ range, newText := "" }] }

/-- Apply the edits of a `TextDocumentEdit` to a string (for tests and the headless replay
harness).  Edits are applied from last to first, so ranges refer to the original text. -/
def applyTextEdit (src : String) (e : Lsp.TextDocumentEdit) : Except String String := do
  let mut s := src
  let sorted := e.edits.qsort fun a b =>
    a.range.start.line > b.range.start.line ||
    (a.range.start.line == b.range.start.line && a.range.start.character > b.range.start.character)
  for te in sorted do
    let fm := FileMap.ofString s
    let b ← checkedUtf8Pos fm te.range.start
    let stop ← checkedUtf8Pos fm te.range.end
    s := String.Pos.Raw.extract s 0 b ++ te.newText ++ String.Pos.Raw.extract s stop s.rawEndPos
  return s

end Diagram.Widget
