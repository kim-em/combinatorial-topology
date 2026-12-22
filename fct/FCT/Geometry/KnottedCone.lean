module

public import FCT.Geometry.FlatLink

/-!
# The knotted cone (Wei's Remark 3.27)

A pair that is locally flat at a vertex has a standard link pair there
(`standardSpherePair_link_of_locallyFlatAt`, FCT/Geometry/FlatLink.lean).  So the cone on a
nonstandard sphere pair, such as a knotted `S² ⊂ S⁴`, is not locally flat at its apex:
**`not_locallyFlatAt_of_link`**.  As in Wei's `knotted_cone`, the knottedness of the link is a
hypothesis; no knotted pair is constructed.  Wei's further clauses (the two cones are PL disks) are
not stated here.
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

variable {P : Type*} [PartialOrder P] [DecidableEq P] [Fintype P] {z : P}

local notation "vz" => AbstractSimplicialComplex.vertex (orderComplex P) z

/-- **The knotted cone is not flat at its apex** (Wei Rmk 3.27, W `knotted_cone`, obstruction
clause).  If `X` agrees with the span of `M ∋ z` near the vertex `z`, the marked set `A` is the cone
on `B` there, and the link pair of `z` with marked set `B` is not a standard `(r, s)` sphere pair,
then `(X, A)` is not locally flat in dimensions `(r, s)` at `z`. -/
theorem not_locallyFlatAt_of_link {M : Set P} (hzM : z ∈ M)
    {X A B : Set (OrdReal P)} (hX : X ∩ openStar z = spanned M ∩ openStar z)
    (hA : ∀ y (hy : y ∈ spanned (Iio z ∪ Ioi z)), y ∈ spanned M → ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      0 < t → t < 1 → (conePt hy t ht ∈ A ↔ y ∈ B))
    {r s : ℕ} (hknot : ¬ StandardSpherePair (spanned (M ∩ (Iio z ∪ Ioi z))) B r s) :
    ¬ LocallyFlatAt X A vz r s :=
  fun h => hknot (standardSpherePair_link_of_locallyFlatAt hzM hX hA h)

end FCT.Geometry
