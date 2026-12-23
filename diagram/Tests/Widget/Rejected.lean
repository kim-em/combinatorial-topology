import Diagram.Widget
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Diagram editor: rejected moves are explained (PLAN §11.1 item 4)

Headless tests of `Diagram.Widget.suggestAll` ("Rejected candidates" in
`Diagram/Widget/Edit.lean`): a rule that does not check on the selection comes back among the
rejected candidates with the `docs/Syntax.md` code of the first thing that fails, and never among
the checked ones.  The same moves through a real Lean server and the real InfoView are the part
`rejected` of `widget/test/protocol.mjs` and the section "Rejected moves" of
`widget/test/browser.mjs` (fixture `widget/test/fixtures/Rejected.lean`).
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonObj ComonObj HopfObj
open Lean Elab Tactic Diagram.Widget

set_option linter.unusedTactic false

namespace Diagram.Tests.Widget.Rejected

/-- Fail with a message unless `b`. -/
def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- The rejected candidates for `sel` with marker rules `rules`, as `(tactic, code, message)`, after
checking that none of them is also a checked candidate. -/
def rejectedFor (rules : Array String) (sel : Selection) :
    TacticM (Array (String × String × String)) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  let s ← suggestAll g t rules.size sel
  let rj := s.rejected.map fun (_, r, w) => (r.tactic, w.code, w.message)
  for (tac, _, _) in rj do
    check (!s.checked.any (·.2.tactic == tac)) s!"{tac} is both checked and rejected"
  return rj

section R6
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- R6, the second antipode contraction of `mul_antipode₂`: `antipode_left` has the antipode on
the other port (`type/port`); its registered copy too. -/
example (A : C) [HopfObj A] :
    Δ[A] ▷ A ⊗≫ A ◁ A ◁ ε[A] ⊗≫ A ◁ 𝒮[A] ≫ μ[A] = (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] := by
  run_tac do
    let rj ← rejectedFor #["HopfObj.antipode_left A", "HopfObj.antipode_right A"]
      { side := "lhs", layers := #[1, 3, 4] }
    check (rj == #[
      ("diagram_rw lhs [HopfObj.antipode_left A] at {1, 3, 4}", "type/port",
        "`HopfObj.antipode_left A` expects port 1 of `𝒮` at wire 1, found wire 2"),
      ("diagram_rw lhs [Templates.HopfMonoid.antipode_left] at {1, 3, 4}", "type/port",
        "`Templates.HopfMonoid.antipode_left` expects port 1 of `𝒮` at wire 1, found wire 2")])
      s!"{rj}"
  diagram_rw lhs [HopfObj.antipode_right A]
  diagram_close
end R6

section R1
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- R1's braided setting: erasing a double braid needs a symmetry (`rule/unlicensed`, once for
both directions); a law whose layers do not match says where (`select/no-match`). -/
example (X : C) : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 _ := by
  run_tac do
    let rj ← rejectedFor #["SymmetricCategory.symmetry X (𝟙_ C)", "Iso.hom_inv_id (β_ X (𝟙_ C))"]
      { side := "lhs", layers := #[1, 2] }
    check (rj == #[
      ("diagram_rw lhs [SymmetricCategory.symmetry X (𝟙_ C)] at 1 2", "rule/unlicensed",
        "`SymmetricCategory.symmetry X (𝟙_ C)` requires `SymmetricCategory C`, which \
          `BraidedCategory C` does not provide"),
      ("diagram_rw lhs [Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 2", "select/no-match",
        "layers 1..2 do not match the source of `Iso.hom_inv_id (β_ X (𝟙_ C))`: layer 2 is \
          `(β_ (𝟙_ C) X).hom`, where the source has `(β_ X (𝟙_ C)).inv`")]) s!"{rj}"
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
end R1

section R4
variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalLeftAction C D] {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- R4 `mul_smul`: the module law on the inner action, whose strand is `A`, not `B`; a law of the
acting category is no near miss on action layers. -/
example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ f ⊵ₗ M ≫ γ[B,M] = (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ f ⊵ₗ M ≫ γ[B,M] := by
  run_tac do
    let rj ← rejectedFor #["ModObj.assoc_flip M", "IsMonHom.mul_hom f"]
      { side := "rhs", layers := #[3, 4] }
    check (rj == #[("action_rw rhs [ModObj.assoc_flip M] at 3 4", "select/no-match",
      "layers 3..4 do not match the source of `ModObj.assoc_flip M`: layer 3, `A ⊴ₗ γ`, acts \
        with `A` on the strand, where the source needs `B`")]) s!"{rj}"
  action_exchange rhs at 3
  action_rw rhs [ModObj.assoc_flip M] at 4 5
  action_collect lhs at 1 2
  action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2
  action_scalar_exchange lhs at 1 1
  action_close
end R4

/-- The codes of coded and uncoded check errors (`classifyError`). -/
example : True := by
  run_tac do
    check ((classifyError "rewrite" "diagram [select/no-match]: no occurrence").code == "select/no-match") "coded"
    check ((classifyError "rewrite" "diagram: no occurrence of Δ").code == "select/no-match") "uncoded"
    check ((classifyError "close" "diagram: the two sides differ").code == "coherence/failed") "close"
  trivial

end Diagram.Tests.Widget.Rejected
