module

public import FCT.Truss.StratifiedNormalForm

/-!
# Endpoint-preserving coarsenings: the mixed and closed case of DD 5.69 at one level

`docs/ReferenceResults.md` row CN8, PLAN §5.3 B5.  DD's coarsenings of 1-trusses are regular
surjections between trusses of the *same endpoint type* (Term. `term:1-truss-surj` (2),
`pq.tex` L4085).  Native coarsenings (`OneTrussStr.Hom.IsCoarsening`) drop that condition.  For
open trusses the condition holds automatically (`OneTrussStr.Hom.IsCoarsening.isOpen`).  For
mixed and closed trusses it does not: the closed point `s` coarsens natively to `r`
(`Tests.point_not_isNormal`).  This file proves the mixed and closed case for one labelled
1-truss, over the point, separately from CN6.

## Main declarations

* `OneTrussStr.IsEnd`, `SingEnds`: frame endpoints, and the singular ones.
* `Hom.IsEndPres`: `F` keeps singular endpoints singular.  Regular maps send regular elements to
  regular ones, and surjective maps send endpoints to endpoints (`Hom.isEnd_map`,
  `Hom.exists_isEnd_of_surjective`), so a coarsening is endpoint-preserving iff it is DD's
  coarsening.  The condition says the singular endpoints are retained (`Hom.isEndPres_iff`).
* `endNF X L`, `endNFMap X L`: the coarsening retaining exactly the nontrivially labelled
  singular elements and the singular endpoints, with the descended labelling `endNFLabel`.
* `endNFMap_isLabelledCoarsening`, `endNFMap_isEndPres`, and
  **`existsUnique_factor_endNF`**: every endpoint-preserving labelled coarsening `G` out of
  `(X, L)` factors uniquely through `endNFMap` by a coarsening, and the factor is labelled and
  endpoint-preserving.  So `endNFMap` is the terminal object of DD's label preserving truss
  coarsenings out of a labelled 1-truss, open, mixed or closed.

## Not proved: towers of height `> 1`

The native tower theory (CN6) has no endpoint condition.  The obvious reduction marks every top
element with the set of levels at which it projects to a singular endpoint, and makes the mark
part of the label.  A native coarsening of the marked tower then cannot merge a singular
endpoint with its regular neighbour, because the elements above the two carry different marks.
It can still send a *point fibre* `{s}` to `{r}`, since nothing lies beside `s` to conflict
with: `Tests.point_not_isNormal` is the base case, and marks do not change it.  The mixed and
closed cases for general towers therefore need either a separate argument at point fibres, or a
version of CN6 (`LSTower.exists_isTop'`) relative to endpoint-preserving coarsenings.  Neither is
done.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v w u₁ v₁

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w} [PartialOrder U]
  {C : Type u₁} [Category.{v₁} C]

/-- `a` is a frame endpoint. -/
def IsEnd (X : OneTrussStr T) (a : T) : Prop := (∀ b, X.FLE a b) ∨ ∀ b, X.FLE b a

/-- The singular frame endpoints. -/
def SingEnds (X : OneTrussStr T) : Set T := {a | X.IsEnd a ∧ X.dim a = 0}

variable {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-- `F` is **endpoint-preserving**: it keeps singular endpoints singular. -/
def Hom.IsEndPres (F : Hom X Y) : Prop := ∀ a ∈ X.SingEnds, Y.dim (F.toFun a) = 0

/-- A map is endpoint-preserving iff it retains the singular endpoints. -/
theorem Hom.isEndPres_iff (F : Hom X Y) : F.IsEndPres ↔ X.SingEnds ⊆ F.ret :=
  ⟨fun h a ha => ⟨ha.2, h a ha⟩, fun h _ ha => (h ha).2⟩

/-- Surjective maps send endpoints to endpoints. -/
theorem Hom.isEnd_map (F : Hom X Y) (hF : Function.Surjective F.toFun) {a : T} (ha : X.IsEnd a) :
    Y.IsEnd (F.toFun a) := by
  rcases ha with ha | ha
  · exact .inl fun y => by obtain ⟨b, rfl⟩ := hF y; exact F.frame_mono (ha b)
  · exact .inr fun y => by obtain ⟨b, rfl⟩ := hF y; exact F.frame_mono (ha b)

/-- Every endpoint of the target of a surjective map is the image of an endpoint. -/
theorem Hom.exists_isEnd_of_surjective (F : Hom X Y) (hF : Function.Surjective F.toFun) {z : S}
    (hz : Y.IsEnd z) : ∃ a, X.IsEnd a ∧ F.toFun a = z := by
  rcases hz with hz | hz
  · obtain ⟨m, hm⟩ := X.exists_fMin
    have hmin : ∀ y, Y.FLE (F.toFun m) y := fun y => by
      obtain ⟨b, rfl⟩ := hF y; exact F.frame_mono (hm b)
    exact ⟨m, .inl hm, Y.fLE_antisymm (hmin z) (hz _)⟩
  · obtain ⟨m, hm⟩ := X.exists_fMax
    have hmax : ∀ y, Y.FLE y (F.toFun m) := fun y => by
      obtain ⟨b, rfl⟩ := hF y; exact F.frame_mono (hm b)
    exact ⟨m, .inr hm, Y.fLE_antisymm (hz _) (hmax z)⟩

variable (X) (L : T ⥤ C)

/-- The retained set of the endpoint-preserving normal form. -/
def endRet : Set T := X.NonTriv L ∪ X.SingEnds

lemma endRet_sing : ∀ s ∈ X.endRet L, X.dim s = 0 := by
  rintro s (h | h)
  · exact h.1
  · exact h.2

/-- The 1-truss of the endpoint-preserving normal form. -/
noncomputable abbrev endNF : OneTrussStr (X.RetQuot (X.endRet L)) := X.retQuotStr (X.endRet L)

/-- The **endpoint-preserving normal form coarsening**: retain the nontrivially labelled singular
elements and the singular endpoints. -/
noncomputable def endNFMap : Hom X (X.endNF L) := X.retQuotMap (X.endRet L)

variable {X L}

lemma ret_endNFMap : (X.endNFMap L).ret = X.endRet L :=
  ret_retQuotMap_of_subset X (X.endRet L) (X.endRet_sing L)

lemma endNFMap_isCoarsening : (X.endNFMap L).IsCoarsening := isCoarsening_retQuotMap _ _

lemma nonTriv_subset_endNFMap : X.NonTriv L ⊆ (X.endNFMap L).ret := by
  rw [ret_endNFMap]; exact Set.subset_union_left

variable (X L) in
/-- The descended labelling of the normal form. -/
noncomputable def endNFLabel : X.RetQuot (X.endRet L) ⥤ C :=
  Hom.descend endNFMap_isCoarsening nonTriv_subset_endNFMap

theorem endNFMap_isLabelledCoarsening :
    (X.endNFMap L).IsLabelledCoarsening L (X.endNFLabel L) :=
  ⟨endNFMap_isCoarsening, Hom.isLabelled_descend _ _⟩

theorem endNFMap_isEndPres : (X.endNFMap L).IsEndPres := by
  rw [Hom.isEndPres_iff, ret_endNFMap]; exact Set.subset_union_right

/-- **Terminality of the endpoint-preserving normal form** (DD 5.69 at one level, all endpoint
types).  Every endpoint-preserving labelled coarsening `G : (X, L) → (W, LW)` factors uniquely
as `G` followed by a coarsening `H` onto the normal form, and `H` is labelled and
endpoint-preserving. -/
theorem existsUnique_factor_endNF {W : OneTrussStr U} {LW : U ⥤ C} {G : Hom X W}
    (hG : G.IsLabelledCoarsening L LW) (hGe : G.IsEndPres) :
    ∃! H : Hom W (X.endNF L), H.IsCoarsening ∧ ∀ a, H.toFun (G.toFun a) = (X.endNFMap L).toFun a := by
  have hret : (X.endNFMap L).ret ⊆ G.ret := by
    rw [ret_endNFMap]
    exact Set.union_subset (Hom.nonTriv_subset_ret hG.1.1 hG.2) ((G.isEndPres_iff).1 hGe)
  exact Hom.existsUnique_factor hG.1 endNFMap_isCoarsening hret

/-- The factor of `existsUnique_factor_endNF` is labelled and endpoint-preserving. -/
theorem factor_endNF_isLabelled_isEndPres {W : OneTrussStr U} {LW : U ⥤ C} {G : Hom X W}
    (hG : G.IsLabelledCoarsening L LW) {H : Hom W (X.endNF L)} (e : ∀ a, H.toFun (G.toFun a) = (X.endNFMap L).toFun a) :
    H.IsLabelled LW (X.endNFLabel L) ∧ H.IsEndPres := by
  refine ⟨Hom.isLabelled_of_comp hG endNFMap_isLabelledCoarsening.2 e, fun z hz => ?_⟩
  obtain ⟨a, ha, rfl⟩ := G.exists_isEnd_of_surjective hG.1.2 hz.1
  have hsa : X.dim a = 0 := by
    rcases fin2_eq_zero_or_one (X.dim a) with h | h
    · exact h
    · have := hG.1.1 a h; rw [hz.2] at this; exact absurd this (by decide)
  rw [e]
  exact endNFMap_isEndPres a ⟨ha, hsa⟩

end OneTrussStr

end FCT.Truss

namespace FCT.Truss.Tests

open OneTrussStr Coord

/-- **The closed interval `s r s` with one stratum.**  The endpoint-preserving normal form keeps
both singular endpoints, so `s r s` is normalized in DD's sense.  The native normal form retains
no singular element (`Hom.nonTriv_subset_ret` is the only constraint), so it is the open
point `r`. -/
example : (endNFMap (X := str 3 0) (cst _)).ret = {⟨0⟩, ⟨2⟩} ∧
    (str 3 0).NonTriv (cst _) = ∅ := by
  have hN : (str 3 0).NonTriv (cst _) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun s hs => hs.2 fun _ _ => ⟨rfl, Subsingleton.elim _ _⟩
  refine ⟨?_, hN⟩
  rw [ret_endNFMap, endRet, hN, Set.empty_union]
  ext a
  change ((∀ b, (str 3 0).FLE a b) ∨ ∀ b, (str 3 0).FLE b a) ∧ (str 3 0).dim a = 0 ↔ a = ⟨0⟩ ∨ a = ⟨2⟩
  revert a
  decide

end FCT.Truss.Tests
