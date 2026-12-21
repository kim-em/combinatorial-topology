import Diagram.Internal.Contract
import Diagram.Tactic.Internal
import Diagram.Typing.KeepDim3

/-! # K2: a contraction opposite a keep is a typed homotopy

Two beads on parallel wires, `(α b) ; (a β)`, contract to one height (K4's Example 1). The
3-diagram `half` has that contraction as its forward leg and the identity as its backward leg:
half an interchanger. It is checked and locally typed, its presentation is lawful with normal
cones, and its slices have no weak units (`UF3`). Its forward leg has a cone and its backward
leg has none.

So a cone of a typed 3-diagram need not have a partner at the same index in the other leg.
`partner3` gives the positional statement instead: the other leg has a cone at the same
target height, or none, and then the column carries no 3-cell (`keep_dim3`). -/

open Diagram.Core Diagram.Internal Diagram.Internal.Contract Diagram.Typing

namespace K2HalfInterchangerTest

open Lean Elab Term Meta in
/-- `contract% P (t) i len`: the literal contraction rewrite proposed for cospans
`i … i+len-1` of the 2-diagram `t`. -/
elab "contract% " p:ident " (" t:term ") " i:num len:num : term => do
  let Pe ← elabTerm p (some (mkConst ``CheckedPres))
  let P ← Diagram.Tactic.Internal.evalCheckedPres (← instantiateMVars Pe)
  let te ← elabTerm t (some (toTypeExpr (Diag 2)))
  let d ← Diagram.Tactic.Internal.evalDiag 2 (← instantiateMVars te)
  match contractBase P.sig d i.getNat len.getNat with
  | .ok w => pure (toExpr (show Rew 2 from w))
  | .error e => throwError "contraction failed: {repr e}"

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b

def beads : Diag 2 := diagram% Beads ((α b) ; (a β))

def w : Rew 2 := contract% Beads (beads) 0 2

/-- The contraction against the identity. -/
def half : Diag 3 := Diag.mk beads [⟨w, Rew.id 2⟩]

set_option maxRecDepth 100000

theorem lawful : LabelLawful Beads.sig := labelLawful?_sound (by decide +kernel)

theorem normal : ConesNormal Beads := conesNormal?_sound (by decide +kernel)

theorem half_check : half.check Beads.sig = .ok () := by decide +kernel

theorem half_typed : LocalTyped Beads 3 half := by decide +kernel

/-- The slices of `half`: the two beads, then twice the contracted height. -/
def sl : List (Diag 2) := match half.slices Beads.sig with
  | .ok sl => sl
  | .error _ => []

theorem half_slices : half.slices Beads.sig = .ok sl := by decide +kernel

/-- No slice has a weak unit, nor a 1-slice of a slice. -/
def uf3B (sl : List (Diag 2)) : Bool :=
  sl.all fun s =>
    ((show DiagN (Diag 1) (Rew 1) from s).cospans.all fun x => decide (x ≠ ⟨[], []⟩)) &&
    match slicesAux (ops Beads.sig 1) (show DiagN (Diag 1) (Rew 1) from s).source
        (show DiagN (Diag 1) (Rew 1) from s).cospans with
    | .ok sl1 => sl1.all fun r =>
        (show DiagN Cell0 Rew0 from r).cospans.all fun x => decide (x ≠ ⟨.id, .id⟩)
    | .error _ => true

theorem uf3B_sl : uf3B sl = true := by decide +kernel

theorem half_uf3 : UF3 Beads half := by
  intro sl' hsl' s hs
  obtain rfl := Except.ok.inj ((half_slices.symm.trans hsl' :) :)
  have h := List.all_eq_true.mp uf3B_sl s hs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun sl1 hsl1 r hr x hx => ?_⟩
  have h2 := h.2
  split at h2
  · rename_i sl2 he
    obtain rfl := Except.ok.inj (he.symm.trans hsl1)
    simp only [List.all_eq_true, decide_eq_true_eq] at h2
    exact h2 r hr x hx
  · rename_i e he
    cases he.symm.trans hsl1

/-- **The forward leg has a cone, the backward leg none.** -/
theorem half_no_partner :
    ∃ c : Cospan (Rew 2), (show List (Cospan (Rew 2)) from half.cospans)[0]? = some c ∧
      ((show List (Cone (Rew 1)) from c.fwd)[0]?).isSome ∧
      (show List (Cone (Rew 1)) from c.bwd) = [] :=
  ⟨⟨w, Rew.id 2⟩, rfl, by decide +kernel, rfl⟩

/-- info: 'Diagram.Typing.partner3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partner3

/-- info: 'Diagram.Typing.keep_dim3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keep_dim3

/-- info: 'Diagram.Typing.partner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partner_pos

/-- info: 'K2HalfInterchangerTest.half_uf3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms half_uf3

end K2HalfInterchangerTest
