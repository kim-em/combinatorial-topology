module

public import FCT.Truss.BundleOps
public import FCT.Truss.TrsConc

/-!
# Duality of bundle maps and of concordance categories

Dorn–Douglas, *Framed combinatorial topology*, Defs 2.80, 2.82, 2.83 and Obs 2.84
(`docs/ReferenceResults.md` row `BU7`).

* **`Bundle.Hom.dual`**: a map of 1-truss bundles over `B` dualises to a map of the dual bundles
  over `Bᵒᵈ`, with the same underlying function (`dual_toFun`), functorially (`dual_id`,
  `dual_comp`) and involutively on functions (`dual_dual_toFun`).  It exchanges singular and
  regular fibre maps (`Hom.dual_fib_isSingular_iff`, `dual_fib_isRegular_iff`), so it exchanges
  coarsenings with fibrewise regular-to-singular surjections (degeneracies).
* `TBord.dualEquivalence : TBord ≌ TBordᵒᵖ`, packaging `TBord.dualFunctor` and
  `TBord.dualDualIso`.
* **`TrsConc₁.dualEquivalence : TrsConc₁ B ≌ (TrsConc₁ Bᵒᵈ)ᵒᵖ`** (DD Def 2.83 and Obs 2.84,
  `TrsConc_1(B) ≃ TrsConc_1(Bᵒᵖ)ᵒᵖ`; Obs 2.84 prints `TrsConc_1(B)ᵒᵖ` on the right, but the dual
  of a concordance lives over the reversed base): built through the classification `TrsConc₁ B ≌ (B ⥤ TBord)`
  (BU3), duality of `TBord`, and `Bᵒᵖ ≌ Bᵒᵈ`, not by dualising concordances directly.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace Bundle

variable {B : Type u} [PartialOrder B] {E E' E'' : Type u} [PartialOrder E] [PartialOrder E']
  [PartialOrder E''] {p : Bundle B E} {p' : Bundle B E'} {p'' : Bundle B E''}

namespace Hom

/-- **The dual of a bundle map** (DD Def 2.82): the same function, between the dual
bundles. -/
def dual (c : Hom p p') : Hom p.dual p'.dual where
  toFun := c.toFun.dual
  proj_toFun e := congrArg OrderDual.toDual (c.proj_toFun (OrderDual.ofDual e))
  frame_mono x _ _ h := c.frame_mono (OrderDual.ofDual x) h

@[simp] lemma dual_toFun (c : Hom p p') (e : Eᵒᵈ) :
    c.dual.toFun e = OrderDual.toDual (c.toFun (OrderDual.ofDual e)) := rfl

theorem dual_id : (Hom.id p).dual = Hom.id p.dual := rfl

theorem dual_comp (c : Hom p p') (d : Hom p' p'') : (c.comp d).dual = c.dual.comp d.dual := rfl

/-- Dualising twice gives back the underlying function. -/
theorem dual_dual_toFun (c : Hom p p') (e : Eᵒᵈᵒᵈ) :
    c.dual.dual.toFun e =
      OrderDual.toDual (OrderDual.toDual (c.toFun (OrderDual.ofDual (OrderDual.ofDual e)))) :=
  rfl

private lemma one_sub_eq_zero_iff (i : Fin 2) : 1 - i = 0 ↔ i = 1 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

private lemma one_sub_eq_one_iff (i : Fin 2) : 1 - i = 1 ↔ i = 0 := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;> decide

/-- **Duality exchanges singular and regular fibre maps.** -/
theorem dual_fib_isSingular_iff (c : Hom p p') (x : Bᵒᵈ) :
    (c.dual.fib x).IsSingular ↔ (c.fib (OrderDual.ofDual x)).IsRegular := by
  constructor
  · intro h a ha
    have := h ⟨OrderDual.toDual a.1, a.2⟩ ((one_sub_eq_zero_iff _).2 ha)
    exact (one_sub_eq_zero_iff _).1 this
  · intro h a ha
    exact (one_sub_eq_zero_iff _).2 (h ⟨OrderDual.ofDual a.1, a.2⟩ ((one_sub_eq_zero_iff _).1 ha))

/-- **Duality exchanges regular and singular fibre maps.** -/
theorem dual_fib_isRegular_iff (c : Hom p p') (x : Bᵒᵈ) :
    (c.dual.fib x).IsRegular ↔ (c.fib (OrderDual.ofDual x)).IsSingular := by
  constructor
  · intro h a ha
    have := h ⟨OrderDual.toDual a.1, a.2⟩ ((one_sub_eq_one_iff _).2 ha)
    exact (one_sub_eq_one_iff _).1 this
  · intro h a ha
    exact (one_sub_eq_one_iff _).2 (h ⟨OrderDual.ofDual a.1, a.2⟩ ((one_sub_eq_one_iff _).1 ha))

end Hom

end Bundle

namespace TBord

/-- **Duality of `TBord` as an equivalence** `TBord ≌ TBordᵒᵖ`. -/
noncomputable def dualEquivalence : TBord.{u} ≌ TBord.{u}ᵒᵖ :=
  CategoryTheory.Equivalence.mk dualFunctor dualFunctor.leftOp dualDualIso.symm
    (NatIso.op dualDualIso.{u}).symm

end TBord

namespace TrsConc₁

/-- **Duality of concordance categories** (DD Def 2.83, Obs 2.84):
`TrsConc_1(B) ≌ TrsConc_1(Bᵒᵖ)ᵒᵖ`, through the classification `TrsConc₁ B ≌ (B ⥤ TBord)`. -/
noncomputable def dualEquivalence (B : Type u) [PartialOrder B] :
    TrsConc₁ B ≌ (TrsConc₁ Bᵒᵈ)ᵒᵖ :=
  (equivalence B).trans <|
    (Equivalence.congrRight TBord.dualEquivalence).trans <|
      (Functor.leftOpRightOpEquiv B TBord.{u}).symm.trans <|
        (Equivalence.congrLeft (orderDualEquivalence B).symm).op.trans
          (equivalence Bᵒᵈ).symm.op

end TrsConc₁

end FCT.Truss
