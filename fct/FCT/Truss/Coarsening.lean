module

public import FCT.Truss.Composition
public import Mathlib.Data.Fintype.Lattice

/-!
# Coarsenings of 1-trusses and their retained sets

A *coarsening* of 1-trusses is a regular, surjective 1-truss map (Dorn–Douglas,
arXiv:2112.14700, Terminology 2.214 `term:1-truss-surj`; Wei, Prop. 2.17,
`Normalisation/OneTruss.lean` `isCoarsening_iff_surjective_regular`).  A coarsening keeps some
singular elements (the *retained set*) and merges each remaining singular element with its regular
neighbours.  This file proves that the retained set classifies coarsenings out of a fixed 1-truss
(`docs/ReferenceResults.md` rows CN2, CN3).  Everything holds for **all** 1-trusses, open or
closed; surjectivity is used only where stated.

## Main declarations

* `OneTrussStr.Hom.IsCoarsening`: regular and surjective (DD Term. 2.214, Wei Prop. 2.17).
* `OneTrussStr.Hom.ret`: the retained set, the singular `a` with `F a` singular.
* `Hom.dim_map_eq_zero_iff`, `Hom.dim_map_eq_of_ret_eq`: for a regular map the dimension of
  `F a` is determined by `ret F`.
* `Hom.map_eq_iff`: **the fibres of a regular map.**  For `a ≺ b` (frame order),
  `F a = F b` iff no retained singular lies in the frame interval `[a, b]`.
* `Hom.exists_factor_iff`, `Hom.existsUnique_factor`: **CN3(a)**, a coarsening `G` factors through
  a coarsening `F` by a coarsening iff `ret G ⊆ ret F`, and then uniquely (Wei Prop. 2.20,
  order part).
* `Hom.isoOfRetEq`, `Hom.existsUnique_iso_iff`: **CN3(b)**, coarsenings with equal retained sets
  have isomorphic targets, by a unique isomorphism under the source.
* `OneTrussStr.retQuotStr`, `OneTrussStr.retQuotMap`, `OneTrussStr.ret_retQuotMap`,
  `OneTrussStr.exists_coarsening_coord`: **CN3(c)**, every set of singular elements is the
  retained set of a coarsening, with target a coordinate 1-truss.
* `OneTrussStr.OutCoarsening`, `OneTrussStr.OutCoarsening.retOrderIso`: **CN3 packaged.**
  Coarsenings out of `X` (targets in the universe of `X`), preordered by factorisation, have
  antisymmetrization order-isomorphic to `(Set (sing X))ᵒᵈ` via the retained set.

Together (a)–(c) are Wei's Prop. 2.20 (`Normalisation/Retained.lean` `retOrderIso`) for a single
1-truss, without its openness hypothesis; `retOrderIso` is the `OrderIso` form, with `Set` of
singular elements in place of Wei's `Finset (Fin numSing)`.

## Design

* The target of CN3(c) is built as a 1-truss on a set of *representatives*: every retained
  singular, and every non-retained element whose frame predecessor (if any) is retained.  Its
  face order comes from `OneTrussStr.ofFrame`, and the map sends `a` to the frame-largest
  representative `≼ a`.  This avoids quotient types; `exists_coarsening_coord` transports the
  result to `Coord` along `OneTrussStr.classify`.
* `Hom.comp`, `Hom.ext` and `Iso.toHom` are small general helpers that `Interval.lean` and
  `IntervalClassification.lean` do not provide.
-/

@[expose] public section

namespace FCT.Truss

universe u v w

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w}
  [PartialOrder U]

/-! ### Frame induction -/

/-- **Induction down a frame interval.**  To prove `P a` for all `a ≼ b`, prove `P b` and pass
from the frame successor `c` of `a` to `a`. -/
theorem fLE_induction (X : OneTrussStr T) {b : T} {P : T → Prop} (hb : P b)
    (step : ∀ a c, X.FCov a c → X.FLE c b → P c → P a) : ∀ a, X.FLE a b → P a := by
  intro a
  refine WellFoundedGT.induction (α := X.Fr) (motive := fun a : X.Fr => X.FLE a b → P a) a ?_
  intro a ih hab
  by_cases e : a = b
  · subst e; exact hb
  · obtain ⟨c, hc, hcb⟩ := X.exists_fCov_of_fLT (X.fLT_of_fLE_of_ne hab e)
    exact step a c hc hcb (ih c (X.fLT_of_fCov hc) hcb)

lemma fLE_refl (X : OneTrussStr T) (a : T) : X.FLE a a := le_refl (α := X.Fr) a

lemma fLE_of_fLT (X : OneTrussStr T) {a b : T} (h : X.FLT a b) : X.FLE a b :=
  le_of_lt (α := X.Fr) h

lemma fLE_trans (X : OneTrussStr T) {a b c : T} (h : X.FLE a b) (h' : X.FLE b c) : X.FLE a c :=
  le_trans (α := X.Fr) h h'

lemma fLE_antisymm (X : OneTrussStr T) {a b : T} (h : X.FLE a b) (h' : X.FLE b a) : a = b :=
  le_antisymm (α := X.Fr) h h'

lemma not_fLE_of_fLT (X : OneTrussStr T) {a b : T} (h : X.FLT a b) : ¬ X.FLE b a :=
  (not_le (α := X.Fr)).2 h

/-! ### Maps: extensionality, composition, isomorphisms -/

variable {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-- 1-truss maps are determined by their underlying functions. -/
theorem Hom.ext {F G : Hom X Y} (h : ∀ a, F.toFun a = G.toFun a) : F = G := by
  rcases F with ⟨f, _, _⟩
  rcases G with ⟨g, _, _⟩
  obtain rfl : f = g := funext h
  rfl

/-- Composition of 1-truss maps, in diagrammatic order. -/
def Hom.comp (F : Hom X Y) (G : Hom Y Z) : Hom X Z where
  toFun := fun a => G.toFun (F.toFun a)
  face_mono := G.face_mono.comp F.face_mono
  frame_mono := fun _ _ h => G.frame_mono (F.frame_mono h)

/-- The 1-truss map underlying an isomorphism. -/
def Iso.toHom (e : X.Iso Y) : Hom X Y where
  toFun := e.toOrderIso
  face_mono := e.toOrderIso.monotone
  frame_mono := fun a b h => (e.frame_iff a b).2 h

lemma Iso.toHom_isRegular (e : X.Iso Y) : e.toHom.IsRegular := fun a ha => (e.dim_eq a).trans ha

/-! ### Coarsenings and retained sets -/

/-- A **coarsening** of 1-trusses: a regular surjective map (DD Term. 2.214; Wei Prop. 2.17). -/
def Hom.IsCoarsening (F : Hom X Y) : Prop := F.IsRegular ∧ Function.Surjective F.toFun

/-- The **retained set** of a map: the singular elements whose image is singular. -/
def Hom.ret (F : Hom X Y) : Set T := {a | X.dim a = 0 ∧ Y.dim (F.toFun a) = 0}

namespace Hom

variable {F : Hom X Y} {G : Hom X Z}

lemma mem_ret_iff {a : T} : a ∈ F.ret ↔ X.dim a = 0 ∧ Y.dim (F.toFun a) = 0 := Iff.rfl

lemma dim_eq_zero_of_mem_ret {a : T} (h : a ∈ F.ret) : X.dim a = 0 := h.1

/-- The identity is a coarsening. -/
lemma isCoarsening_id (X : OneTrussStr T) : (Hom.id X).IsCoarsening :=
  ⟨fun _ h => h, Function.surjective_id⟩

/-- The identity retains every singular element. -/
lemma ret_id (X : OneTrussStr T) : (Hom.id X).ret = {a | X.dim a = 0} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- Composites of coarsenings are coarsenings. -/
lemma IsCoarsening.comp {H : Hom Y Z} (hF : F.IsCoarsening) (hH : H.IsCoarsening) :
    (F.comp H).IsCoarsening :=
  ⟨fun a ha => hH.1 _ (hF.1 a ha), hH.2.comp hF.2⟩

/-- Composing with an isomorphism does not change the retained set. -/
lemma ret_comp_iso (e : Y.Iso Z) : (F.comp e.toHom).ret = F.ret :=
  Set.ext fun a => and_congr_right fun _ => by
    change Z.dim (e.toOrderIso (F.toFun a)) = 0 ↔ _
    rw [e.dim_eq]

lemma IsCoarsening.comp_iso (hF : F.IsCoarsening) (e : Y.Iso Z) : (F.comp e.toHom).IsCoarsening :=
  hF.comp ⟨e.toHom_isRegular, e.toOrderIso.surjective⟩

/-- For a regular map, `F a` is singular exactly when `a` is retained. -/
theorem dim_map_eq_zero_iff (hF : F.IsRegular) {a : T} : Y.dim (F.toFun a) = 0 ↔ a ∈ F.ret := by
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra ha
  have := hF a (dim_eq_one_of_ne_zero ha)
  rw [h] at this
  exact absurd this (by decide)

/-- For a regular map, `F a` is regular exactly when `a` is not retained. -/
theorem dim_map_eq_one_iff (hF : F.IsRegular) {a : T} : Y.dim (F.toFun a) = 1 ↔ a ∉ F.ret := by
  rw [← dim_map_eq_zero_iff hF]
  constructor
  · intro h h0
    rw [h] at h0
    exact absurd h0 (by decide)
  · exact dim_eq_one_of_ne_zero

/-- **The retained set determines dimensions**: two regular maps with the same retained set send
each element to elements of the same dimension. -/
theorem dim_map_eq_of_ret_eq (hF : F.IsRegular) (hG : G.IsRegular) (h : F.ret = G.ret) (a : T) :
    Y.dim (F.toFun a) = Z.dim (G.toFun a) := by
  by_cases ha : a ∈ F.ret
  · rw [(dim_map_eq_zero_iff hF).2 ha, (dim_map_eq_zero_iff hG).2 (h ▸ ha)]
  · rw [(dim_map_eq_one_iff hF).2 ha, (dim_map_eq_one_iff hG).2 (h ▸ ha)]

/-! ### Fibres of regular maps -/

/-- A map is constant on a frame interval whose endpoints have the same image. -/
lemma map_eq_of_fLE_of_fLE {a b c : T} (hab : F.toFun a = F.toFun b) (hac : X.FLE a c)
    (hcb : X.FLE c b) : F.toFun c = F.toFun a := by
  have h := F.frame_mono hcb
  rw [← hab] at h
  exact Y.fLE_antisymm h (F.frame_mono hac)

/-- A map reflects the strict frame order. -/
lemma fLT_of_map_fLT {a b : T} (h : Y.FLT (F.toFun a) (F.toFun b)) : X.FLT a b := by
  rcases lt_or_ge (α := X.Fr) a b with h' | h'
  · exact h'
  · exact absurd (F.frame_mono h') (Y.not_fLE_of_fLT h)

/-- If no retained singular lies in the frame interval `[a, b]`, then `F a = F b`. -/
theorem map_eq_of_forall_notMem_ret (hF : F.IsRegular) {a b : T} (hab : X.FLE a b)
    (h : ∀ s ∈ F.ret, X.FLE a s → X.FLE s b → False) : F.toFun a = F.toFun b := by
  refine X.fLE_induction (b := b)
    (P := fun a => (∀ s ∈ F.ret, X.FLE a s → X.FLE s b → False) → F.toFun a = F.toFun b)
    (fun _ => rfl) ?_ a hab h
  intro a c hac hcb ih h
  have hac' : X.FLE a c := X.fLE_of_fLT (X.fLT_of_fCov hac)
  rw [← ih fun s hs hcs hsb => h s hs (X.fLE_trans hac' hcs) hsb]
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · have hca : c < a := lt_of_fAdj_of_dim_eq_zero (Or.inr hac) ha
    have : a ∉ F.ret := fun hs => h a hs (X.fLE_refl a) (X.fLE_trans hac' hcb)
    exact (Y.eq_of_le_of_dim_eq_one (F.face_mono hca.le) ((dim_map_eq_one_iff hF).2 this)).symm
  · have hac2 : a < c := lt_of_fAdj_of_dim_eq_one (Or.inl hac) ha
    have : c ∉ F.ret := fun hs => h c hs hac' hcb
    exact Y.eq_of_le_of_dim_eq_one (F.face_mono hac2.le) ((dim_map_eq_one_iff hF).2 this)

/-- If `F a = F b` with `a ≠ b`, no element of the frame interval `[a, b]` is retained. -/
theorem notMem_ret_of_map_eq (hF : F.IsRegular) {a b s : T} (hab : F.toFun a = F.toFun b)
    (hne : a ≠ b) (has : X.FLE a s) (hsb : X.FLE s b) : s ∉ F.ret := by
  intro hs
  obtain ⟨c, hcs, hac, hcb⟩ : ∃ c, X.FAdj c s ∧ X.FLE a c ∧ X.FLE c b := by
    by_cases e : a = s
    · subst e
      obtain ⟨c, hc, hcb⟩ := X.exists_fCov_of_fLT (X.fLT_of_fLE_of_ne hsb hne)
      exact ⟨c, Or.inr hc, X.fLE_of_fLT (X.fLT_of_fCov hc), hcb⟩
    · obtain ⟨c, hc, hac⟩ := X.exists_fCov_of_fLT' (X.fLT_of_fLE_of_ne has e)
      exact ⟨c, Or.inl hc, hac, X.fLE_trans (X.fLE_of_fLT (X.fLT_of_fCov hc)) hsb⟩
  have hlt : c < s := lt_of_fAdj_of_dim_eq_zero hcs hs.1
  have h1 : Y.dim (F.toFun c) = 1 := hF c (X.dim_of_lt hlt).1
  rw [map_eq_of_fLE_of_fLE hab hac hcb, ← map_eq_of_fLE_of_fLE hab has hsb, hs.2] at h1
  exact absurd h1 (by decide)

/-- **Fibres of a regular map** (CN2).  For `a ≼ b` with `a ≠ b`, `F a = F b` iff no retained
singular lies in the frame interval `[a, b]`. -/
theorem map_eq_iff (hF : F.IsRegular) {a b : T} (hab : X.FLE a b) (hne : a ≠ b) :
    F.toFun a = F.toFun b ↔ ∀ s ∈ F.ret, ¬ (X.FLE a s ∧ X.FLE s b) :=
  ⟨fun h _ hs h' => notMem_ret_of_map_eq hF h hne h'.1 h'.2 hs,
    fun h => map_eq_of_forall_notMem_ret hF hab fun s hs h1 h2 => h s hs ⟨h1, h2⟩⟩

/-- A retained element is alone in its fibre. -/
theorem eq_of_mem_ret_of_map_eq (hF : F.IsRegular) {a b : T} (ha : a ∈ F.ret)
    (e : F.toFun a = F.toFun b) : a = b := by
  by_contra hne
  rcases le_total (α := X.Fr) a b with h | h
  · exact notMem_ret_of_map_eq hF e hne (X.fLE_refl a) h ha
  · exact notMem_ret_of_map_eq hF e.symm (Ne.symm hne) h (X.fLE_refl a) ha

/-- If `G` retains no more than `F`, then `G` is constant on the fibres of `F`. -/
theorem map_eq_of_ret_subset (hF : F.IsRegular) (hG : G.IsRegular) (h : G.ret ⊆ F.ret) {a b : T}
    (e : F.toFun a = F.toFun b) : G.toFun a = G.toFun b := by
  by_cases hne : a = b
  · rw [hne]
  rcases le_total (α := X.Fr) a b with hab | hab
  · exact map_eq_of_forall_notMem_ret hG hab fun s hs h1 h2 =>
      notMem_ret_of_map_eq hF e hne h1 h2 (h hs)
  · exact (map_eq_of_forall_notMem_ret hG hab fun s hs h1 h2 =>
      notMem_ret_of_map_eq hF e.symm (Ne.symm hne) h1 h2 (h hs)).symm

/-- **Lifting face relations along a coarsening.**  Every strict face relation of the target is
the image of one of the source. -/
theorem exists_lift_lt (hF : F.IsCoarsening) {y y' : S} (h : y < y') :
    ∃ a b, a < b ∧ F.toFun a = y ∧ F.toFun b = y' := by
  obtain ⟨-, hy'⟩ := Y.dim_of_lt h
  have hy := (Y.dim_of_lt h).1
  obtain ⟨b, rfl⟩ := hF.2 y'
  obtain ⟨a₀, rfl⟩ := hF.2 y
  have hb : X.dim b = 0 := by
    by_contra hb
    have := hF.1 b (dim_eq_one_of_ne_zero hb)
    rw [hy'] at this
    exact absurd this (by decide)
  rcases (Y.lt_iff.1 h).1 with hc | hc
  · obtain ⟨c, hcb, ha₀c⟩ := X.exists_fCov_of_fLT' (fLT_of_map_fLT (Y.fLT_of_fCov hc))
    have hlt : c < b := lt_of_fAdj_of_dim_eq_zero (Or.inl hcb) hb
    refine ⟨c, b, hlt, ?_, rfl⟩
    have hc1 : Y.dim (F.toFun c) = 1 := hF.1 c (X.dim_of_lt hlt).1
    by_contra hne
    exact hc.2 (Y.fLT_of_fLE_of_ne (F.frame_mono ha₀c) (Ne.symm hne))
      (Y.fLT_of_fLE_of_ne (F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hcb)))
        (ne_of_dim_ne (by rw [hc1, hy']; decide)))
  · obtain ⟨c, hbc, hca₀⟩ := X.exists_fCov_of_fLT (fLT_of_map_fLT (Y.fLT_of_fCov hc))
    have hlt : c < b := lt_of_fAdj_of_dim_eq_zero (Or.inr hbc) hb
    refine ⟨c, b, hlt, ?_, rfl⟩
    have hc1 : Y.dim (F.toFun c) = 1 := hF.1 c (X.dim_of_lt hlt).1
    by_contra hne
    exact hc.2 (Y.fLT_of_fLE_of_ne (F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hbc)))
        (ne_of_dim_ne (by rw [hc1, hy']; decide)).symm)
      (Y.fLT_of_fLE_of_ne (F.frame_mono hca₀) hne)

/-- Every face relation of the target of a coarsening is the image of one of the source. -/
theorem exists_lift_le (hF : F.IsCoarsening) {y y' : S} (h : y ≤ y') :
    ∃ a b, a ≤ b ∧ F.toFun a = y ∧ F.toFun b = y' := by
  rcases eq_or_lt_of_le h with rfl | h
  · obtain ⟨a, rfl⟩ := hF.2 y
    exact ⟨a, a, le_rfl, rfl, rfl⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := exists_lift_lt hF h
    exact ⟨a, b, hab.le, ha, hb⟩

/-- A strict face relation of the target has exactly one lift. -/
theorem lift_unique (hF : F.IsRegular) {a b a' b' : T} (hab : a < b) (hab' : a' < b')
    (ha : F.toFun a = F.toFun a') (hb : F.toFun b = F.toFun b')
    (hne : F.toFun a ≠ F.toFun b) : a = a' ∧ b = b' := by
  have hb0 : X.dim b = 0 := (X.dim_of_lt hab).2
  have hbr : b ∈ F.ret := by
    refine ⟨hb0, ?_⟩
    have := F.face_mono hab.le
    rcases (Y.le_iff).1 this with h | ⟨_, h⟩
    · exact absurd h hne
    · exact (Y.dim_of_lt (lt_of_le_of_ne this hne)).2
  obtain rfl := eq_of_mem_ret_of_map_eq hF hbr hb
  refine ⟨?_, rfl⟩
  by_contra hne'
  have h1 := (X.lt_iff.1 hab).1
  have h2 := (X.lt_iff.1 hab').1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne' (CovBy.unique_left (α := X.Fr) h1 h2)
  · exact notMem_ret_of_map_eq hF ha hne' (X.fLE_of_fLT (X.fLT_of_fCov h1))
      (X.fLE_of_fLT (X.fLT_of_fCov h2)) hbr
  · exact notMem_ret_of_map_eq hF ha.symm (Ne.symm hne') (X.fLE_of_fLT (X.fLT_of_fCov h2))
      (X.fLE_of_fLT (X.fLT_of_fCov h1)) hbr
  · exact hne' (CovBy.unique_right (α := X.Fr) h1 h2)

/-! ### CN3(a): factorisation -/

/-- If `h ∘ F = G` with `h` regular, then `G` retains no more than `F`. -/
theorem ret_subset_of_comp {H : Hom Y Z} (hH : H.IsRegular)
    (e : ∀ a, H.toFun (F.toFun a) = G.toFun a) : G.ret ⊆ F.ret := by
  intro a ha
  refine ⟨ha.1, ?_⟩
  by_contra hne
  have := hH _ (dim_eq_one_of_ne_zero hne)
  rw [e, ha.2] at this
  exact absurd this (by decide)

section Factor

variable (hF : F.IsCoarsening) (hG : G.IsRegular) (hret : G.ret ⊆ F.ret)
include hF hG hret

lemma map_surjInv (a : T) : G.toFun (Function.surjInv hF.2 (F.toFun a)) = G.toFun a :=
  map_eq_of_ret_subset hF.1 hG hret (Function.surjInv_eq hF.2 _)

/-- The factorisation `Y → Z` of `G` through a coarsening `F` with `ret G ⊆ ret F`. -/
noncomputable def factor : Hom Y Z where
  toFun y := G.toFun (Function.surjInv hF.2 y)
  face_mono := by
    intro y y' h
    rcases eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    obtain ⟨a, b, hab, rfl, rfl⟩ := exists_lift_lt hF h
    beta_reduce
    rw [map_surjInv hF hG hret, map_surjInv hF hG hret]
    exact G.face_mono hab.le
  frame_mono := by
    intro y y' h
    obtain ⟨a, rfl⟩ := hF.2 y
    obtain ⟨b, rfl⟩ := hF.2 y'
    rw [map_surjInv hF hG hret, map_surjInv hF hG hret]
    by_cases e : F.toFun a = F.toFun b
    · rw [map_eq_of_ret_subset hF.1 hG hret e]
      exact Z.fLE_refl _
    · exact G.frame_mono (X.fLE_of_fLT (fLT_of_map_fLT (Y.fLT_of_fLE_of_ne h e)))

lemma factor_apply (a : T) : (factor hF hG hret).toFun (F.toFun a) = G.toFun a :=
  map_surjInv hF hG hret a

lemma factor_isRegular : (factor hF hG hret).IsRegular := by
  intro y hy
  obtain ⟨a, rfl⟩ := hF.2 y
  rw [factor_apply]
  exact (dim_map_eq_one_iff hG).2 fun ha => (dim_map_eq_one_iff hF.1).1 hy (hret ha)

end Factor

lemma factor_isCoarsening (hF : F.IsCoarsening) (hG : G.IsCoarsening) (hret : G.ret ⊆ F.ret) :
    (factor hF hG.1 hret).IsCoarsening := by
  refine ⟨factor_isRegular hF hG.1 hret, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := hG.2 z
  exact ⟨F.toFun a, factor_apply hF hG.1 hret a⟩

/-- Factorisations through a surjective map are unique. -/
theorem factor_unique (hF : Function.Surjective F.toFun) {H H' : Hom Y Z}
    (e : ∀ a, H.toFun (F.toFun a) = G.toFun a) (e' : ∀ a, H'.toFun (F.toFun a) = G.toFun a) :
    H = H' :=
  Hom.ext fun y => by
    obtain ⟨a, rfl⟩ := hF y
    rw [e, e']

/-- **CN3(a), factorisation** (Wei Prop. 2.20, order part).  A coarsening `G` factors as `h ∘ F`
with `h` a coarsening iff `ret G ⊆ ret F`. -/
theorem exists_factor_iff (hF : F.IsCoarsening) (hG : G.IsCoarsening) :
    (∃ H : Hom Y Z, H.IsCoarsening ∧ ∀ a, H.toFun (F.toFun a) = G.toFun a) ↔ G.ret ⊆ F.ret :=
  ⟨fun ⟨_, hH, e⟩ => ret_subset_of_comp hH.1 e,
    fun h => ⟨factor hF hG.1 h, factor_isCoarsening hF hG h, factor_apply hF hG.1 h⟩⟩

/-- **CN3(a), uniqueness.**  The factorisation is unique. -/
theorem existsUnique_factor (hF : F.IsCoarsening) (hG : G.IsCoarsening) (h : G.ret ⊆ F.ret) :
    ∃! H : Hom Y Z, H.IsCoarsening ∧ ∀ a, H.toFun (F.toFun a) = G.toFun a :=
  ⟨factor hF hG.1 h, ⟨factor_isCoarsening hF hG h, factor_apply hF hG.1 h⟩,
    fun _ hH => factor_unique hF.2 hH.2 (factor_apply hF hG.1 h)⟩

/-! ### CN3(b): equal retained sets give isomorphic targets -/

/-- **CN3(b).**  Two coarsenings with the same retained set have isomorphic targets. -/
noncomputable def isoOfRetEq (hF : F.IsCoarsening) (hG : G.IsCoarsening) (h : F.ret = G.ret) :
    Y.Iso Z where
  toOrderIso :=
    { toFun := (factor hF hG.1 h.ge).toFun
      invFun := (factor hG hF.1 h.le).toFun
      left_inv := fun y => by
        obtain ⟨a, rfl⟩ := hF.2 y
        rw [factor_apply, factor_apply]
      right_inv := fun z => by
        obtain ⟨a, rfl⟩ := hG.2 z
        rw [factor_apply, factor_apply]
      map_rel_iff' := fun {y y'} => by
        change (factor hF hG.1 h.ge).toFun y ≤ (factor hF hG.1 h.ge).toFun y' ↔ y ≤ y'
        refine ⟨fun hle => ?_, fun hle => (factor hF hG.1 h.ge).face_mono hle⟩
        obtain ⟨a, rfl⟩ := hF.2 y
        obtain ⟨b, rfl⟩ := hF.2 y'
        have := (factor hG hF.1 h.le).face_mono hle
        rwa [factor_apply, factor_apply, factor_apply, factor_apply] at this }
  frame_iff := fun y y' => by
    change Z.FLE ((factor hF hG.1 h.ge).toFun y) ((factor hF hG.1 h.ge).toFun y') ↔ _
    refine ⟨fun hle => ?_, fun hle => (factor hF hG.1 h.ge).frame_mono hle⟩
    obtain ⟨a, rfl⟩ := hF.2 y
    obtain ⟨b, rfl⟩ := hF.2 y'
    have := (factor hG hF.1 h.le).frame_mono hle
    rwa [factor_apply, factor_apply, factor_apply, factor_apply] at this
  dim_eq := fun y => by
    obtain ⟨a, rfl⟩ := hF.2 y
    change Z.dim ((factor hF hG.1 h.ge).toFun (F.toFun a)) = _
    rw [factor_apply]
    exact (dim_map_eq_of_ret_eq hF.1 hG.1 h a).symm

lemma isoOfRetEq_apply (hF : F.IsCoarsening) (hG : G.IsCoarsening) (h : F.ret = G.ret) (a : T) :
    (isoOfRetEq hF hG h).toOrderIso (F.toFun a) = G.toFun a :=
  factor_apply hF hG.1 h.ge a

/-- **CN3(b), classification.**  The targets of two coarsenings are isomorphic under the source
iff the retained sets agree, and then the isomorphism is unique. -/
theorem existsUnique_iso_iff (hF : F.IsCoarsening) (hG : G.IsCoarsening) :
    (∃! e : Y.Iso Z, ∀ a, e.toOrderIso (F.toFun a) = G.toFun a) ↔ F.ret = G.ret := by
  constructor
  · rintro ⟨e, he, -⟩
    refine le_antisymm ?_ (ret_subset_of_comp e.toHom_isRegular he)
    refine ret_subset_of_comp e.symm.toHom_isRegular (H := e.symm.toHom) fun a => ?_
    change e.toOrderIso.symm (G.toFun a) = F.toFun a
    rw [← he a, OrderIso.symm_apply_apply]
  · intro h
    exact ⟨isoOfRetEq hF hG h, isoOfRetEq_apply hF hG h, fun _ _ => Subsingleton.elim _ _⟩

end Hom

/-! ### CN3(c): every set of singular elements is a retained set -/

section RetQuot

variable (X : OneTrussStr T) (R : Set T)

/-- The elements to be kept: the singular elements of `R`. -/
def IsKept (a : T) : Prop := a ∈ R ∧ X.dim a = 0

/-- *Representatives* of the classes of the coarsening deleting the singular elements outside
`R`: the kept elements, and the others whose frame predecessor (if any) is kept. -/
def IsRep (a : T) : Prop := X.IsKept R a ∨ ∀ c, X.FCov c a → X.IsKept R c

/-- The frame-ordered set of representatives. -/
abbrev Reps : Type u := {a : X.Fr // X.IsRep R a}

instance : Finite (X.Reps R) := Subtype.finite

open Classical in
/-- The dimension of a representative: `0` if kept, `1` otherwise. -/
noncomputable def retDim (p : X.Reps R) : Fin 2 := if X.IsKept R p.1 then 0 else 1

variable {X R}

lemma retDim_eq_zero_iff {p : X.Reps R} : X.retDim R p = 0 ↔ X.IsKept R p.1 := by
  unfold retDim
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

lemma retDim_eq_one_iff {p : X.Reps R} : X.retDim R p = 1 ↔ ¬ X.IsKept R p.1 := by
  unfold retDim
  split_ifs with h
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h h'⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

lemma reps_covBy_iff {p q : X.Reps R} :
    p ⋖ q ↔ X.FLT p.1 q.1 ∧ ∀ c, X.IsRep R c → X.FLT p.1 c → ¬ X.FLT c q.1 :=
  ⟨fun h => ⟨h.1, fun c hc h1 h2 => h.2 (c := ⟨c, hc⟩) h1 h2⟩,
    fun h => ⟨h.1, fun c h1 h2 => h.2 c.1 c.2 h1 h2⟩⟩

/-- A kept element is not frame-adjacent to another singular element, so its neighbours are not
kept. -/
lemma not_isKept_of_fAdj {a c : T} (ha : X.IsKept R a) (h : X.FAdj a c) : ¬ X.IsKept R c :=
  fun hc => X.dim_ne_of_fAdj h (by rw [ha.2, hc.2])

/-- The successor of a kept element is a representative. -/
lemma isRep_of_fCov {a c : T} (ha : X.IsKept R a) (h : X.FCov a c) : X.IsRep R c :=
  Or.inr fun c' hc' => by rw [CovBy.unique_left (α := X.Fr) hc' h]; exact ha

/-- **Dimensions of representatives alternate.** -/
theorem retDim_ne_of_covBy ⦃p q : X.Reps R⦄ (h : p ⋖ q) : X.retDim R p ≠ X.retDim R q := by
  obtain ⟨hpq, key⟩ := reps_covBy_iff.1 h
  intro e
  by_cases hp : X.IsKept R p.1 <;> by_cases hq : X.IsKept R q.1
  · obtain ⟨c, hc, hcq⟩ := X.exists_fCov_of_fLT hpq
    have hcne : c ≠ q.1 := by
      rintro rfl
      exact not_isKept_of_fAdj hp (Or.inl hc) hq
    exact key c (isRep_of_fCov hp hc) (X.fLT_of_fCov hc) (X.fLT_of_fLE_of_ne hcq hcne)
  · rw [(retDim_eq_zero_iff).2 hp, (retDim_eq_one_iff).2 hq] at e
    exact absurd e (by decide)
  · rw [(retDim_eq_one_iff).2 hp, (retDim_eq_zero_iff).2 hq] at e
    exact absurd e (by decide)
  · obtain ⟨c, hcq, hpc⟩ := X.exists_fCov_of_fLT' hpq
    have hc : X.IsKept R c := q.2.resolve_left hq c hcq
    have hpc' : p.1 ≠ c := by
      rintro e
      exact hp (e ▸ hc)
    exact key c (Or.inl hc) (X.fLT_of_fLE_of_ne hpc hpc') (X.fLT_of_fCov hcq)

variable (X R)

/-- The frame-first element is a representative. -/
instance : Nonempty (X.Reps R) := by
  have : Nonempty X.Fr := X.nonempty
  obtain ⟨m, hm⟩ := Finite.exists_min (fun a : X.Fr => a)
  exact ⟨⟨m, Or.inr fun c hc => absurd (hm c) (not_le.2 hc.1)⟩⟩

/-- The carrier of the coarsening of `X` retaining exactly the singular elements of `R`. -/
def RetQuot : Type u := OfFrame (X.Reps R) (X.retDim R)

noncomputable instance : PartialOrder (X.RetQuot R) := OfFrame.partialOrder (X.retDim_ne_of_covBy)

/-- The 1-truss structure on `RetQuot X R`. -/
noncomputable def retQuotStr : OneTrussStr (X.RetQuot R) := OneTrussStr.ofFrame X.retDim_ne_of_covBy

variable {X R}

lemma retQuot_le_iff {p q : X.RetQuot R} :
    p ≤ q ↔ p = q ∨ (OfFrame.Adj (T := X.Reps R) p q ∧ X.retDim R p = 1) := Iff.rfl

/-- There is a frame-largest representative `≼ a`. -/
lemma exists_leader (a : T) :
    ∃ m : X.Fr, X.IsRep R m ∧ X.FLE m a ∧ ∀ c, X.IsRep R c → X.FLE c a → X.FLE c m := by
  have : Nonempty X.Fr := X.nonempty
  obtain ⟨m₀, hm₀⟩ := Finite.exists_min (fun a : X.Fr => a)
  have : Nonempty {c : X.Fr // X.IsRep R c ∧ X.FLE c a} :=
    ⟨⟨m₀, Or.inr fun c hc => absurd (hm₀ c) (not_le.2 hc.1), hm₀ a⟩⟩
  obtain ⟨⟨m, hm, hma⟩, hmax⟩ :=
    Finite.exists_max (fun c : {c : X.Fr // X.IsRep R c ∧ X.FLE c a} => c.1)
  exact ⟨m, hm, hma, fun c hc hca => hmax ⟨c, hc, hca⟩⟩

variable (X R)

/-- The *leader* of `a`: the frame-largest representative `≼ a`. -/
noncomputable def leader (a : T) : X.Reps R :=
  ⟨(exists_leader (X := X) (R := R) a).choose, (exists_leader a).choose_spec.1⟩

variable {X R}

lemma leader_fLE (a : T) : X.FLE (X.leader R a).1 a := (exists_leader a).choose_spec.2.1

lemma fLE_leader {a c : T} (hc : X.IsRep R c) (h : X.FLE c a) : X.FLE c (X.leader R a).1 :=
  (exists_leader a).choose_spec.2.2 c hc h

lemma leader_eq_of_isRep {a : T} (h : X.IsRep R a) : (X.leader R a).1 = a :=
  X.fLE_antisymm (leader_fLE a) (fLE_leader h (X.fLE_refl a))

lemma leader_mono {a b : T} (h : X.FLE a b) : X.FLE (X.leader R a).1 (X.leader R b).1 :=
  fLE_leader (X.leader R a).2 (X.fLE_trans (leader_fLE a) h)

lemma leader_eq_of_fCov {a b : T} (h : X.FCov a b) (hb : ¬ X.IsRep R b) :
    X.leader R b = X.leader R a := by
  apply Subtype.ext
  refine X.fLE_antisymm ?_ (leader_mono (X.fLE_of_fLT (X.fLT_of_fCov h)))
  have hne : (X.leader R b).1 ≠ b := fun e => hb (e ▸ (X.leader R b).2)
  exact fLE_leader (X.leader R b).2
    (CovBy.le_of_lt (α := X.Fr) h (X.fLT_of_fLE_of_ne (leader_fLE b) hne))

lemma isKept_leader_iff {a : T} : X.IsKept R (X.leader R a).1 ↔ X.IsKept R a := by
  refine ⟨fun hm => ?_, fun ha => by rw [leader_eq_of_isRep (Or.inl ha)]; exact ha⟩
  by_contra ha
  have hne : (X.leader R a).1 ≠ a := fun e => ha (e ▸ hm)
  obtain ⟨c, hc, hca⟩ := X.exists_fCov_of_fLT (X.fLT_of_fLE_of_ne (leader_fLE a) hne)
  exact X.not_fLE_of_fLT (X.fLT_of_fCov hc) (fLE_leader (isRep_of_fCov hm hc) hca)

variable (X R)

/-- **CN3(c), the map.**  The coarsening `X → RetQuot X R` sending `a` to its leader. -/
noncomputable def retQuotMap : Hom X (X.retQuotStr R) where
  toFun a := X.leader R a
  face_mono := by
    intro a b hab
    refine retQuot_le_iff.2 ?_
    rcases X.le_iff.1 hab with rfl | ⟨hadj, ha⟩
    · exact Or.inl rfl
    have hak : ¬ X.IsKept R a := fun h => by rw [h.2] at ha; exact absurd ha (by decide)
    by_cases hbk : X.IsKept R b
    · refine Or.inr ⟨?_, retDim_eq_one_iff.2 (isKept_leader_iff.not.2 hak)⟩
      rcases hadj with h | h
      · refine Or.inl (reps_covBy_iff.2 ⟨?_, fun c hc h1 h2 => ?_⟩)
        · rw [leader_eq_of_isRep (Or.inl hbk)]
          exact lt_of_le_of_lt (α := X.Fr) (leader_fLE a) (X.fLT_of_fCov h)
        · rw [leader_eq_of_isRep (Or.inl hbk)] at h2
          exact X.not_fLE_of_fLT h1 (fLE_leader hc (CovBy.le_of_lt (α := X.Fr) h h2))
      · refine Or.inr (reps_covBy_iff.2 ⟨?_, fun c _ h1 h2 => ?_⟩)
        · rw [leader_eq_of_isRep (Or.inl hbk), leader_eq_of_isRep (isRep_of_fCov hbk h)]
          exact X.fLT_of_fCov h
        · rw [leader_eq_of_isRep (Or.inl hbk)] at h1
          rw [leader_eq_of_isRep (isRep_of_fCov hbk h)] at h2
          exact h.2 h1 h2
    · refine Or.inl ?_
      rcases hadj with h | h
      · exact (leader_eq_of_fCov h fun hr => hr.elim hbk fun hr => hak (hr a h)).symm
      · exact leader_eq_of_fCov h fun hr => hr.elim hak fun hr => hbk (hr b h)
  frame_mono := fun _ _ h => leader_mono (R := R) h

lemma retQuotMap_apply (a : T) : (X.retQuotMap R).toFun a = X.leader R a := rfl

/-- `retQuotMap X R` is a coarsening. -/
theorem isCoarsening_retQuotMap : (X.retQuotMap R).IsCoarsening := by
  refine ⟨fun a ha => ?_, fun p => ?_⟩
  · change X.retDim R (X.leader R a) = 1
    exact retDim_eq_one_iff.2 (isKept_leader_iff.not.2 fun h => by
      rw [h.2] at ha; exact absurd ha (by decide))
  · change X.Reps R at p
    exact ⟨p.1, Subtype.ext (leader_eq_of_isRep p.2)⟩

/-- The retained set of `retQuotMap X R` is the set of singular elements of `R`. -/
theorem ret_retQuotMap : (X.retQuotMap R).ret = {a | a ∈ R ∧ X.dim a = 0} := by
  ext a
  change X.dim a = 0 ∧ X.retDim R (X.leader R a) = 0 ↔ X.IsKept R a
  rw [retDim_eq_zero_iff, isKept_leader_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩

theorem ret_retQuotMap_of_subset (hR : ∀ s ∈ R, X.dim s = 0) : (X.retQuotMap R).ret = R := by
  rw [ret_retQuotMap]
  exact Set.ext fun a => ⟨fun h => h.1, fun h => ⟨h, hR a h⟩⟩

/-- **CN3(c), existence.**  Every set `R` of singular elements of a 1-truss is the retained set of
a coarsening onto a coordinate 1-truss. -/
theorem exists_coarsening_coord (hR : ∀ s ∈ R, X.dim s = 0) :
    ∃ (m : ℕ) (_ : NeZero m) (d : Fin 2) (F : Hom X (Coord.str m d)),
      F.IsCoarsening ∧ F.ret = R :=
  ⟨_, inferInstance, _, (X.retQuotMap R).comp (X.retQuotStr R).classify.toHom,
    (isCoarsening_retQuotMap X R).comp_iso _,
    by rw [Hom.ret_comp_iso, ret_retQuotMap_of_subset X R hR]⟩

end RetQuot

/-! ### CN3 as an order isomorphism (Wei Prop. 2.20) -/

section OutCoarsening

variable (X : OneTrussStr T)

/-- A **coarsening out of `X`**, with target a 1-truss in the universe of `X`. -/
structure OutCoarsening where
  /-- The carrier of the target. -/
  carrier : Type u
  [po : PartialOrder carrier]
  /-- The target 1-truss. -/
  str : OneTrussStr carrier
  /-- The coarsening map. -/
  map : Hom X str
  isCoarsening : map.IsCoarsening

attribute [instance] OutCoarsening.po

namespace OutCoarsening

variable {X}

/-- **The factorisation preorder**: `F ≤ G` iff `G` factors through `F` by a coarsening. -/
instance : Preorder (X.OutCoarsening) where
  le F G := ∃ H : Hom F.str G.str, H.IsCoarsening ∧ ∀ a, H.toFun (F.map.toFun a) = G.map.toFun a
  le_refl F := (Hom.exists_factor_iff F.isCoarsening F.isCoarsening).2 subset_rfl
  le_trans F G K hFG hGK := (Hom.exists_factor_iff F.isCoarsening K.isCoarsening).2 <|
    ((Hom.exists_factor_iff G.isCoarsening K.isCoarsening).1 hGK).trans
      ((Hom.exists_factor_iff F.isCoarsening G.isCoarsening).1 hFG)

/-- `F ≤ G` iff `ret G ⊆ ret F` (CN3(a)). -/
lemma le_iff_ret_subset {F G : X.OutCoarsening} : F ≤ G ↔ G.map.ret ⊆ F.map.ret :=
  Hom.exists_factor_iff F.isCoarsening G.isCoarsening

/-- The retained set as a set of singular elements. -/
def retSing (F : X.OutCoarsening) : Set {s : T // X.dim s = 0} := Subtype.val ⁻¹' F.map.ret

lemma retSing_subset_iff {F G : X.OutCoarsening} :
    G.retSing ⊆ F.retSing ↔ G.map.ret ⊆ F.map.ret :=
  ⟨fun h a ha => h (a := ⟨a, Hom.dim_eq_zero_of_mem_ret ha⟩) ha,
    fun h => Set.preimage_mono h⟩

/-- The retained set as a monotone map to `(Set (sing X))ᵒᵈ`. -/
def retHom : X.OutCoarsening →o (Set {s : T // X.dim s = 0})ᵒᵈ where
  toFun F := OrderDual.toDual F.retSing
  monotone' _ _ h := retSing_subset_iff.2 (le_iff_ret_subset.1 h)

variable (X) in
/-- The coarsening of CN3(c) retaining a given set of singular elements. -/
noncomputable def ofRetSing (R : Set {s : T // X.dim s = 0}) : X.OutCoarsening where
  carrier := X.RetQuot (Subtype.val '' R)
  str := X.retQuotStr _
  map := X.retQuotMap _
  isCoarsening := isCoarsening_retQuotMap X _

lemma retSing_ofRetSing (R : Set {s : T // X.dim s = 0}) : (ofRetSing X R).retSing = R := by
  change Subtype.val ⁻¹' (X.retQuotMap _).ret = R
  rw [ret_retQuotMap_of_subset X _ (by rintro _ ⟨s, -, rfl⟩; exact s.2)]
  exact Set.preimage_image_eq R Subtype.val_injective

/-- The retained set on the antisymmetrization of the factorisation preorder. -/
def retAntisymm : Antisymmetrization X.OutCoarsening (· ≤ ·) → (Set {s : T // X.dim s = 0})ᵒᵈ :=
  Quotient.lift retHom fun _ _ h => le_antisymm (retHom.monotone h.1) (retHom.monotone h.2)

lemma retAntisymm_mk (F : X.OutCoarsening) :
    retAntisymm (toAntisymmetrization _ F) = OrderDual.toDual F.retSing := rfl

variable (X) in
/-- **CN3 as an order isomorphism** (Wei Prop. 2.20, `retOrderIso`, for a single 1-truss and
without openness): coarsenings out of `X`, ordered by factorisation and identified when they
factor through each other, are order-isomorphic via the retained set to `(Set (sing X))ᵒᵈ`.
Two coarsenings are identified iff their targets are isomorphic under `X`
(`Hom.existsUnique_iso_iff`). -/
noncomputable def retOrderIso :
    Antisymmetrization X.OutCoarsening (· ≤ ·) ≃o (Set {s : T // X.dim s = 0})ᵒᵈ :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff retAntisymm fun a b => by
      induction a using Antisymmetrization.ind with | _ F =>
      induction b using Antisymmetrization.ind with | _ G =>
      rw [retAntisymm_mk, retAntisymm_mk, toAntisymmetrization_le_toAntisymmetrization_iff,
        le_iff_ret_subset]
      exact retSing_subset_iff)
    fun R => ⟨toAntisymmetrization _ (ofRetSing X (OrderDual.ofDual R)),
      congrArg OrderDual.toDual (retSing_ofRetSing _)⟩

@[simp] lemma retOrderIso_mk (F : X.OutCoarsening) :
    retOrderIso X (toAntisymmetrization _ F) = OrderDual.toDual F.retSing := rfl

end OutCoarsening

end OutCoarsening

end OneTrussStr

/-! ### Checks -/

section Checks

open Coord OneTrussStr

/-- `collapseOpen : 𝕋(3, 1) → 𝕋(1, 1)` is a coarsening that retains nothing. -/
example : collapseOpen.IsCoarsening ∧ collapseOpen.ret = ∅ := by
  refine ⟨⟨fun _ _ => rfl, fun y => ⟨⟨0⟩, Coord.ext (Subsingleton.elim _ _)⟩⟩, ?_⟩
  exact Set.eq_empty_iff_forall_notMem.2 fun _ h => absurd h.2 (by change ¬ (str 1 1).dim ⟨0⟩ = 0; decide)

/-- The identity of `𝕋(3, 1)` is a coarsening retaining its singular element `s₀`. -/
example : (Hom.id (str 3 1)).ret = {⟨1⟩} := by
  rw [Hom.ret_id]
  ext a
  change _ ↔ a = _
  revert a
  decide

/-- The coarsening `𝕋(5, 1) → 𝕋(3, 1)` deleting the second singular element `s₁`. -/
def deleteSecond : Hom (str 5 1) (str 3 1) where
  toFun a := ⟨⟨min a.idx.val 2, by omega⟩⟩
  face_mono := by
    intro a b
    revert a b
    decide
  frame_mono := by
    intro a b h
    change min a.idx.val 2 ≤ min b.idx.val 2
    exact min_le_min_right 2 h

lemma deleteSecond_isCoarsening : deleteSecond.IsCoarsening := by
  refine ⟨by intro a; revert a; decide, fun y => ⟨⟨⟨y.idx.val, by omega⟩⟩, ?_⟩⟩
  ext
  change min y.idx.val 2 = y.idx.val
  omega

/-- It retains exactly `s₀`. -/
lemma deleteSecond_ret : deleteSecond.ret = {⟨1⟩} := by
  ext a
  change _ ∧ _ ↔ _
  rw [Set.mem_singleton_iff]
  revert a
  decide

/-- By CN3(a), the coarsening of `𝕋(5, 1)` to a point (retaining nothing) factors through
`deleteSecond`, uniquely. -/
example (G : Hom (str 5 1) (str 1 1)) (hG : G.IsCoarsening) :
    ∃! H : Hom (str 3 1) (str 1 1), H.IsCoarsening ∧
      ∀ a, H.toFun (deleteSecond.toFun a) = G.toFun a := by
  refine Hom.existsUnique_factor deleteSecond_isCoarsening hG fun a ha => ?_
  exact absurd ha.2 (by generalize G.toFun a = y; revert y; decide)

end Checks

end FCT.Truss
