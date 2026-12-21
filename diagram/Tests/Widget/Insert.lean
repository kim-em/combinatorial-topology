import Diagram.Widget
import Diagram.Tactic.Template.Breadth

/-!
# Diagram editor: insertion moves from the template registry (U4), headless

The insertion rules of `Diagram.Tactic.Template.insertionsAt` (laws read with their empty side as
source, and the inverse pairs of invertible generator families), as the editor offers them at a
selected cut or strand (`suggestFor`) and plans them (`planAction`).

* (a) R1 (`braiding_leftUnitor_aux₂`): the inverse pair `β_X𝟙 ≫ β_X𝟙⁻¹` that the original `calc`
  chain inserts with a bare `simp` is proposed at the strand, previewed (its after-scene), and
  replayed; the rest of the proof is then planned from the palette and the marker rules, and closes.
* (b) No inverse for a merely lax `μ`: with `[F.LaxMonoidal]` the strand `F.obj (X ⊗ Y)` gets no
  `μ`/`δ` pair; with `[F.Monoidal]` the cancellations `μ_δ`, `δ_μ` are proposed.
* (c) The rigid-only profile offers no rotation: a pivotal-style template (`TestPivotal`, an
  invertible family `X ≅ Xᘁᘁ` guarded by its class) is offered only when the class is present.
* Units (`insert_unit`): `η ▷ M ≫ μ` on a strand `M` only for a monoid object, licensed by
  `MonoidObject.one_mul` read right to left.
* Cup/cap pairs (the palette's `cupcap` entry): in a `[RigidCategory C]` the strand `X` pairs
  with its duals `ᘁX` and `Xᘁ` (`dualPartners`); with a local `[ExactPairing X Y]`, with `Y`.  A
  snake is inserted and then straightened by planned actions.  A strand with no dual is refused with
  `rule/unlicensed`, and the goal is left as it was.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj
open Lean Elab Command Tactic Diagram.Widget Diagram.Tactic.Template

set_option linter.unusedTactic false

universe v u

namespace Diagram.Tests.Widget.Insert

/-- Fail with a message unless `b`. -/
def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- The checked candidates for a selection, with the full rule table (marker + registry). -/
def candidates (rules : Array String) (sel : Selection) :
    TacticM (Array (EditAction × CheckResult)) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  suggestFor g t rules.size sel

/-- The `diagram_insert` lines among the candidates for the strand at position `n` of cut `b`. -/
def insertLines (rules : Array String) (b n : Nat) (side := "lhs") : TacticM (Array String) :=
  return (← candidates rules { side, boundary? := some b, wire? := some n }).filterMap
    fun (a, r) => if a.kind == "insert" then some r.tactic else none

/-- Run a planned action on the main goal; its line must be `expect`. -/
def step (rules : Array String) (a : EditAction) (expect : String) : TacticM Unit := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  match ← planAction g t a with
  | .error e => throwError "planAction failed: {e}"
  | .ok r =>
    unless r.tactic == expect do throwError "expected `{expect}`, planned `{r.tactic}`"
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic r.tactic | throwError "parse"
    evalTactic stx

/-- Run the candidate whose line is `line` (it must be among the candidates for `sel`). -/
def pick (rules : Array String) (sel : Selection) (line : String) : TacticM Unit := do
  let cs ← candidates rules sel
  let some (a, _) := cs.find? (·.2.tactic == line)
    | throwError "`{line}` is not a candidate; got {cs.map (·.2.tactic)}"
  step rules a line

/-! ## (a) R1: the inverse pair, proposed, previewed and replayed -/

section R1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

open BraidedCategory in
/-- R1 from the goal after the first (structural) `calc` step, entirely by planned actions. -/
example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  run_tac do
    let marker := #["braiding_naturality_right X (λ_ (𝟙_ C)).hom", "Iso.hom_inv_id"]
    -- the strand below the crossing: the pair is proposed (both orders, on either side of 𝟙)
    let ins := "diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0"
    let cs ← candidates marker { side := "lhs", boundary? := some 1, wire? := some 0 }
    let lines := cs.filterMap fun (a, r) => if a.kind == "insert" then some r.tactic else none
    check (lines.contains ins) s!"the R1 pair is proposed: {lines}"
    check (lines.contains "diagram_insert lhs [← Iso.inv_hom_id (β_ X (𝟙_ C))] at 1 wire 0")
      "the reversed pair too"
    -- ranked after the rewrites and before `close`: the last candidate is the close attempt or
    -- an insertion, never a rewrite
    check (cs.all fun (a, _) => a.kind == "insert" || a.kind == "close") "a cut offers insertions"
    -- the preview: the after-scene has the crossing, the new crossing and its inverse
    let some (_, r) := cs.find? (·.2.tactic == ins) | throwError "no candidate"
    let lhs := r.after[0]!.sides[0]!
    check (lhs.layers.map (·.term) == #["(β_ X (𝟙_ C)).hom", "(β_ X (𝟙_ C)).hom",
      "(β_ X (𝟙_ C)).inv"]) s!"preview: {lhs.layers.map (·.term)}"
    -- replay: accept it, then finish from the palette (hexagon) and the marker rules
    pick marker { side := "lhs", boundary? := some 1, wire? := some 0 } ins
    let t ← (← getMainGoal).withContext (ruleTable marker)
    let some hex := t.findIdx? (·.endsWith "BraidedMonoidal.hexagon_forward")
      | throwError "no hexagon in the registry: {t}"
    step marker { kind := "pattern", side := "lhs", i := 0, j := 0, rule := hex, symm := true }
      s!"diagram_rw lhs [← {t[hex]!}]"
    step marker { kind := "pattern", side := "lhs", i := 0, j := 0, rule := 0, symm := true }
      "diagram_rw lhs [← braiding_naturality_right X (λ_ (𝟙_ C)).hom]"
    step marker { kind := "rewrite", side := "lhs", i := 1, j := 2, rule := 1, symm := false }
      "diagram_rw lhs [Iso.hom_inv_id] at 1 2"
    step marker { kind := "close", side := "lhs", i := 0, j := 0, rule := 0, symm := false }
      "diagram_close"

/-- The insertion found by the editor is an ordinary step: the same line, replayed as text. -/
example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0
  diagram_rw lhs [← Diagram.Templates.BraidedMonoidal.hexagon_forward]
  diagram_rw lhs [← BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom]
  diagram_rw lhs [Iso.hom_inv_id]
  diagram_close

/-- A rule-table index past the table names an insertion rule of the action's cut; an index past
that is refused, as is an insertion that does not fit. -/
example (X : C) : (β_ X X).hom = (β_ X X).hom := by
  run_tac do
    let g ← getMainGoal
    let t ← g.withContext (ruleTable #[])
    let ins ← insertionTable g "lhs" 0
    let texts := insertionTexts ins
    check (texts.contains "Iso.hom_inv_id (β_ X X)") s!"the 2-wire pair: {texts}"
    let some k := texts.idxOf? "Iso.hom_inv_id (β_ X X)" | throwError "no pair"
    let a : EditAction := { kind := "insert", side := "lhs", i := 0, j := 0, rule := t.size + k,
                            symm := true, wire? := some 0 }
    check ((← planAction g t a) matches .ok _) "planned from the extended table"
    check ((← planAction g t { a with rule := t.size + texts.size }) matches .error _)
      "an index past the insertion rules is refused"
    -- `β_ X X` does not fit with one wire to its left (the cut has two wires)
    check ((← planAction g t { a with wire? := some 1 }) matches .error _) "a misplaced pair"
  rfl

end R1

/-! ## (b) No inverse for a merely lax `μ` -/

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Does an insertion line use `μ`'s inverse `δ` (or a cancellation of the two)? -/
def usesInverse (l : String) : Bool :=
  (l.splitOn "μ_δ").length > 1 || (l.splitOn "δ_μ").length > 1 || (l.splitOn "Iso.").length > 1

example (F : C ⥤ D) [F.LaxMonoidal] (X Y : C) :
    Functor.LaxMonoidal.μ F X Y = Functor.LaxMonoidal.μ F X Y := by
  run_tac do
    let above ← insertLines #[] 1 0
    let below ← insertLines #[] 0 0
    let all := above ++ below
    check (!all.any usesInverse) s!"no inverse for a lax μ: {all}"
    -- the unit laws of a lax functor are insertions it does license
    check (above.any (fun l => (l.splitOn "LaxMonoidalFunctor.left_unitality").length > 1))
      s!"lax left unitality: {above}"
    check (!all.any (fun l => (l.splitOn "Oplax").length > 1)) "no oplax structure either"
  rfl

example (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    Functor.LaxMonoidal.μ F X Y = Functor.LaxMonoidal.μ F X Y := by
  run_tac do
    -- below `μ`, on `F.obj (X ⊗ Y)`: `δ ≫ μ` from `δ_μ` read right to left
    let below ← insertLines #[] 1 0
    check (below.contains
      "diagram_insert lhs [← @Templates.StrongMonoidalFunctor.δ_μ C _ _ D _ _ F _ X Y] at 1 wire 0")
      s!"δ_μ: {below}"
    -- above `μ`, on `F.obj X ⊗ F.obj Y`: `μ ≫ δ` from `μ_δ`, a two-wire window
    let above ← insertLines #[] 0 1
    check (above.contains
      "diagram_insert lhs [← @Templates.StrongMonoidalFunctor.μ_δ C _ _ D _ _ F _ X Y] at 0 wire 0")
      s!"μ_δ: {above}"
  rfl

end Functor

/-! ## (c) The rigid-only profile offers no rotation -/

/-- A stand-in for a pivotal structure (Tau Ceti's `PivotalCategory` lives in `fct`): a chosen
isomorphism `X ≅ Xᘁᘁ`. -/
class TestPivot (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] where
  /-- The chosen comparison with the double dual. -/
  pivot : ∀ X : C, X ≅ HasRightDual.rightDual (HasRightDual.rightDual X)

/-- Its template: the comparison is an invertible family, so its inverse pair is an insertion
rule, guarded by `[TestPivot C]`. -/
diagram_template TestPivotal (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [TestPivot C] where
  generator pivot := fun X : C => TestPivot.pivot X

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Does an insertion line use the pivotal comparison? -/
def usesPivot (l : String) : Bool := (l.splitOn "TestPivot").length > 1

example (X : C) (f : X ⟶ HasRightDual.rightDual (HasRightDual.rightDual X)) : f = f := by
  run_tac do
    let all := (← insertLines #[] 0 0) ++ (← insertLines #[] 1 0)
    check (!all.any usesPivot) s!"rigid only: no rotation through the double dual: {all}"
  rfl

example [TestPivot C] (X : C) (f : X ⟶ HasRightDual.rightDual (HasRightDual.rightDual X)) :
    f = f := by
  run_tac do
    let top ← insertLines #[] 0 0
    let bot ← insertLines #[] 1 0
    check (top.contains "diagram_insert lhs [← Iso.hom_inv_id (TestPivot.pivot X)] at 0 wire 0")
      s!"pivotal: φ ≫ φ⁻¹ on X: {top}"
    check (bot.contains "diagram_insert lhs [← Iso.inv_hom_id (TestPivot.pivot X)] at 1 wire 0")
      s!"pivotal: φ⁻¹ ≫ φ on Xᘁᘁ: {bot}"
  rfl

end Rigid

/-! ## Units: `insert_unit` only where a law licenses it -/

section Units

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

example (M N : C) [MonObj M] (f : M ⟶ N) : f = f := by
  run_tac do
    let top ← insertLines #[] 0 0
    check (top.contains
      "diagram_insert lhs [← @Templates.MonoidObject.one_mul C _ _ M _] at 0 wire 0")
      s!"η ▷ M ≫ μ on M: {top}"
    check (top.contains
      "diagram_insert lhs [← @Templates.MonoidObject.mul_one C _ _ M _] at 0 wire 0")
      s!"M ◁ η ≫ μ on M: {top}"
    -- `N` is not a monoid object: nothing to insert there
    check ((← insertLines #[] 1 0).isEmpty) "no unit on N"
  rfl

/-- The unit insertion replays as text and is undone by the law read forwards. -/
example (M : C) [MonObj M] : (𝟙 M : M ⟶ M) = 𝟙 M := by
  diagram_insert lhs [← @Templates.MonoidObject.one_mul C _ _ M _] at 0 wire 0
  diagram_rw lhs [Diagram.Templates.MonoidObject.one_mul] at 1 2
  diagram_close

end Units

/-! ## Cup/cap pairs: the dual partner of a strand -/

section CupCap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The planned lines of the cup/cap entry on the strand at position `n` of cut `b`, for the
first `k` pairs (an error for a pair that is refused). -/
def cupCapLines (b n : Nat) (k : Nat := 4) : TacticM (Array (Except String String)) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable #[])
  (List.range k).toArray.mapM fun r => do
    let a : EditAction := { kind := "cupcap", side := "lhs", i := b, j := b, rule := r,
                            symm := false, wire? := some n }
    return (← planAction g t a).map (·.tactic)

/-- The candidates of kind `cupcap` on the strand at position `n` of cut `b`. -/
def cupCapCandidates (b n : Nat) : TacticM (Array String) :=
  return (← candidates #[] { side := "lhs", boundary? := some b, wire? := some n }).filterMap
    fun (a, r) => if a.kind == "cupcap" then some r.tactic else none

example [RigidCategory C] (X : C) (f : X ⟶ X) : f = f := by
  run_tac do
    -- `X` pairs with both of its duals: `ᘁX ⊣ X` (`snake_right`) and `X ⊣ Xᘁ` (`snake_left`)
    let ls ← cupCapCandidates 0 0
    check (ls.contains
      "diagram_insert lhs [← @Templates.RigidPairing.snake_right C _ _ (ᘁX) X _] at 0 wire 0")
      s!"ᘁX ⊣ X: {ls}"
    check (ls.contains
      "diagram_insert lhs [← @Templates.RigidPairing.snake_left C _ _ X (Xᘁ) _] at 0 wire 0")
      s!"X ⊣ Xᘁ: {ls}"
    -- the entry's pairs are planned from their index, in the same order
    let planned ← cupCapLines 0 0
    check (planned.toList.filterMap (·.toOption) == ls.toList) s!"planned: {planned.toList}"
  rfl

/-- Inserted on `X` in a rigid category, then straightened: two ordinary steps. -/
example [RigidCategory C] (X : C) : (𝟙 X : X ⟶ X) = 𝟙 X := by
  diagram_insert lhs [← @Diagram.Templates.RigidPairing.snake_right C _ _ (ᘁX) X _] at 0 wire 0
  diagram_rw lhs [Diagram.Templates.RigidPairing.snake_right] at 1 2
  diagram_close

/-- The snake of `widget/test/fixtures/Rigid.lean` (a local pairing): the cup/cap entry on the
top of `X` inserts a second snake, the palette straightens both, and the goal closes. -/
example (X Y : C) [ExactPairing X Y] :
    (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by
  run_tac do
    let ins := "diagram_insert lhs [← @Templates.RigidPairing.snake_left C _ _ X Y _] at 0 wire 0"
    check ((← cupCapCandidates 0 0).contains ins) "the snake on X is offered"
    -- `Y` pairs with `X` on the other side: `snake_right` on the strand between cup and cap
    check ((← cupCapCandidates 1 1).any (·.startsWith
      "diagram_insert lhs [← @Templates.RigidPairing.snake_right C _ _ X Y _]")) "the snake on Y"
    step #[] { kind := "cupcap", side := "lhs", i := 0, j := 0, rule := 0, symm := false,
               wire? := some 0 } ins
    let t ← (← getMainGoal).withContext (ruleTable #[])
    let some k := t.findIdx? (·.endsWith "RigidPairing.snake_left")
      | throwError "no snake_left in the registry"
    for _ in [0:2] do
      step #[] { kind := "rewrite", side := "lhs", i := 1, j := 2, rule := k, symm := false }
        s!"diagram_rw lhs [{t[k]!}] at 1 2"
    step #[] { kind := "close", side := "lhs", i := 0, j := 0, rule := 0, symm := false }
      "diagram_close"

/-- `rule/unlicensed`: in a braided category nothing provides a dual of `X`.  The refusal comes
from `planAction`, before any edit is planned, and the goal is unchanged. -/
example [BraidedCategory C] (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  run_tac do
    let g ← getMainGoal
    let before ← g.getType
    check (← cupCapCandidates 1 0).isEmpty "no cup/cap pair without a dual"
    match (← cupCapLines 1 0 1)[0]! with
    | .ok l => throwError "a cup/cap pair without a dual was planned: {l}"
    | .error e =>
      check (e == "diagram [rule/unlicensed]: a cup/cap pair on `X` requires a dual of `X`, \
        which `RigidPairing` does not provide here") s!"message: {e}"
    check ((← getMainGoal) == g && (← instantiateMVars (← g.getType)) == before) "goal intact"
  diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0
  diagram_rw lhs [← Diagram.Templates.BraidedMonoidal.hexagon_forward]
  diagram_rw lhs [← BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom]
  diagram_rw lhs [Iso.hom_inv_id]
  diagram_close

end CupCap

end Diagram.Tests.Widget.Insert
