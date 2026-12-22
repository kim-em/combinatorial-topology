module

public import FCT.Truss.DenseTowerComparisonCanon

/-!
# Normal targets are normal forms (B4; `wt/briefs/N-fct-tower.md`)

A normalisation procedure that certifies only that its output is normal (uncollapsible) is
compared with CN6 through the universal property: an outgoing labelled coarsening is terminal iff
its target is normal (`LSTower.isTop_iff_isNormal_tgt`, `FCT.Truss.StratifiedNormalForm`, for
labels in any category).  So a coarsening of `A` onto a normal tower, for the labels of `A`, is
FCT's normal form up to unique compatible isomorphism (`LSTower.existsUnique_iso_of_isTop`), and
its dense tower is diagram's normal form.  Legacy Procedure I (CN7) certifies normality of its
output for its Boolean output labels; for the Boolean shadow of category labels that certificate
is normality for the original labels (`FCT.Truss.DenseTowerComparisonProcI`).

* **`LSTower.Out.isNormal_tgt_iff_dense`**: for a fibrewise-open tower over a finite poset, the
  target of `R` is normal iff `R` corresponds to diagram's normaliser `TC.N`.
* `LSTower.Out.denseZ_tgt_of_isNormal`: the dense tower of a normal target is diagram's `NF` of
  the dense tower.  `LSTower.IsNormal.NF_denseZ`: the dense tower of a normal tower is a fixed
  point of `NF`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize

namespace LSTower

open scoped IterDec

variable {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]
  {n : ℕ} {B : PartOrd.{0}} [Finite B] {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)

/-- **A coarsening has normal target iff it corresponds to diagram's normaliser.** -/
theorem Out.isNormal_tgt_iff_dense (R : Out A) :
    R.tgt.IsNormal ↔ Out.orderIsoDense hA (toAntisymmetrization (· ≤ ·) R) =
      TC.N n (A.denseZ hA) (A.denseZ_ok hA) :=
  (isTop_iff_isNormal_tgt R).symm.trans (Out.isTop_iff_dense hA R)

/-- The dense tower of a normal target is diagram's normal form of the dense tower. -/
theorem Out.denseZ_tgt_of_isNormal {R : Out A} (hR : R.tgt.IsNormal) :
    R.tgt.denseZ (Out.isFibOpen_tgt hA R) = NF n (A.denseZ hA) (A.denseZ_ok hA) :=
  Out.denseZ_tgt_of_isTop hA ((isTop_iff_isNormal_tgt R).2 hR)

/-- **The dense tower of a normal tower is a fixed point of diagram's normal form.** -/
theorem IsNormal.NF_denseZ (hN : A.IsNormal) :
    NF n (A.denseZ hA) (A.denseZ_ok hA) = A.denseZ hA :=
  (Out.denseZ_tgt_of_isTop hA (R := Out.refl A) hN).symm

end LSTower

end FCT.Truss
