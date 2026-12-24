module

public import FCT.Geometry.CollarModel
public import TauCeti.Topology.PL.Compact
public import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

/-!
# Pasting PL maps along polyhedra

A map that is piecewise affine on two sets, each a finite union of convex polyhedra, is piecewise
affine on their union (`IsPiecewiseAffineOn.union`): the cells of each decomposition, cut down by
the polyhedra making up its domain, stay inside that domain. The local version for Tau Ceti's
`IsPLOn` in `ι → ℝ` follows by cutting with a polyhedral neighbourhood (`IsPLOn.union`).
Agreement on the overlap is then all that is needed to paste two PL maps
(`isPLOn_piecewise`), and two bi-PL homeomorphisms of polyhedral sets that agree on the overlap
and whose images meet only in the image of the overlap paste to a bi-PL homeomorphism of the
unions (`PLHomeo.glue`). PL images of compact polyhedral sets are polyhedral
(`IsPolyhedralSet.image_of_isPLOn`): a bounded piece of the domain is a convex hull of finitely
many points (Tau Ceti's Minkowski–Weyl theorem), and so is its affine image.

The sets are **polyhedral** (`IsPolyhedralSet`): finite unions of convex polyhedra. Convex hulls of
finite sets, in particular simplices and cubes, are examples, and so are the underlying spaces of
finite simplicial complexes.

This is step 3 of the native Alexander theorem (PLAN §5.2 W3): the gluing of two fillings along a
marked disk pastes two charts. Compare C. P. Rourke and B. J. Sanderson, *Introduction to
Piecewise-Linear Topology*, Springer (1972), Chapter 1 (polyhedra and PL maps; a union of two
polyhedra is a polyhedron, and PL maps agreeing on the overlap paste).

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Geometry.CollarModel` for
`PLHomeo`).
-/

@[expose] public section

open Set Topology Filter

namespace FCT.Geometry

/-! ### Polyhedral sets -/

section Polyhedral

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A **polyhedral set**: a finite union of convex polyhedra. -/
def IsPolyhedralSet (V : Set E) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set E), (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧ V = ⋃ i, P i

theorem isPolyhedralSet_iUnion {ι : Type*} [Finite ι] {P : ι → Set E}
    (hP : ∀ i, TauCeti.IsConvexPolyhedron (P i)) : IsPolyhedralSet (⋃ i, P i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, fun k => P (e.symm k), fun k => hP _, (e.symm.surjective.iUnion_comp P).symm⟩

theorem _root_.TauCeti.IsConvexPolyhedron.isPolyhedralSet {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    IsPolyhedralSet P := by
  have := isPolyhedralSet_iUnion (ι := Unit) (P := fun _ => P) fun _ => hP
  rwa [iUnion_const] at this

theorem isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set E) :=
  ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem IsPolyhedralSet.union {V W : Set E} (hV : IsPolyhedralSet V) (hW : IsPolyhedralSet W) :
    IsPolyhedralSet (V ∪ W) := by
  obtain ⟨n, P, hP, rfl⟩ := hV
  obtain ⟨m, Q, hQ, rfl⟩ := hW
  have := isPolyhedralSet_iUnion (P := Sum.elim P Q) (Sum.forall.2 ⟨hP, hQ⟩)
  rwa [iUnion_sum] at this

theorem IsPolyhedralSet.inter {V : Set E} (hV : IsPolyhedralSet V) {C : Set E}
    (hC : TauCeti.IsConvexPolyhedron C) : IsPolyhedralSet (V ∩ C) := by
  obtain ⟨n, P, hP, rfl⟩ := hV
  rw [iUnion_inter]
  exact isPolyhedralSet_iUnion fun i => (hP i).inter hC

theorem IsPolyhedralSet.isClosed {V : Set E} (hV : IsPolyhedralSet V) : IsClosed V := by
  obtain ⟨n, P, hP, rfl⟩ := hV
  exact isClosed_iUnion_of_finite fun i => (hP i).isClosed

/-- **Pasting piecewise affine maps.** A map piecewise affine on two polyhedral sets is piecewise
affine on their union. -/
theorem IsPiecewiseAffineOn.union {f : E → F} {V W : Set E} (hV : IsPolyhedralSet V)
    (hW : IsPolyhedralSet W) (hfV : TauCeti.IsPiecewiseAffineOn f V)
    (hfW : TauCeti.IsPiecewiseAffineOn f W) : TauCeti.IsPiecewiseAffineOn f (V ∪ W) := by
  obtain ⟨n, P, hP, rfl⟩ := hV
  obtain ⟨m, Q, hQ, rfl⟩ := hW
  obtain ⟨a, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hfV
  obtain ⟨b, D, B, hD, hcov', heq'⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hfW
  refine TauCeti.isPiecewiseAffineOn_of_finite
    (C := Sum.elim (fun p : Fin a × Fin n => C p.1 ∩ P p.2) fun q : Fin b × Fin m => D q.1 ∩ Q q.2)
    (A := Sum.elim (fun p => A p.1) fun q => B q.1)
    (Sum.forall.2 ⟨fun p => (hC p.1).inter (hP p.2), fun q => (hD q.1).inter (hQ q.2)⟩)
    (fun x hx => ?_) (Sum.forall.2 ⟨fun p x hx => ?_, fun q x hx => ?_⟩)
  · rw [iUnion_sum]
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
      exact Or.inl (mem_iUnion.2 ⟨(k, i), hk, hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov' hx)
      exact Or.inr (mem_iUnion.2 ⟨(k, i), hk, hi⟩)
  · exact heq p.1 ⟨mem_iUnion.2 ⟨p.2, hx.2.2⟩, hx.2.1⟩
  · exact heq' q.1 ⟨mem_iUnion.2 ⟨q.2, hx.2.2⟩, hx.2.1⟩

/-- **PL images of compact polyhedral sets are polyhedral.** On a compact set a PL map has a
finite affine decomposition; each piece of the domain is a bounded convex polyhedron, hence the
convex hull of a finite set, and its affine image is the convex hull of the finite image. -/
theorem IsPolyhedralSet.image_of_isPLOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Set (ι → ℝ)} (hV : IsPolyhedralSet V) (hc : IsCompact V) {f : (ι → ℝ) → (κ → ℝ)}
    (hf : TauCeti.IsPLOn f V) : IsPolyhedralSet (f '' V) := by
  obtain ⟨a, C, A, hC, hcov, heq⟩ :=
    TauCeti.isPiecewiseAffineOn_iff.1 (hf.isPiecewiseAffineOn_of_isCompact hc)
  obtain ⟨m, P, hP, rfl⟩ := hV
  have himg : f '' ⋃ i, P i = ⋃ p : Fin m × Fin a, A p.2 '' (P p.1 ∩ C p.2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
      exact mem_iUnion.2 ⟨(i, j), x, ⟨hi, hj⟩, (heq j ⟨hx, hj⟩).symm⟩
    · intro hy
      obtain ⟨⟨i, j⟩, x, ⟨hi, hj⟩, rfl⟩ := mem_iUnion.1 hy
      exact ⟨x, mem_iUnion.2 ⟨i, hi⟩, heq j ⟨mem_iUnion.2 ⟨i, hi⟩, hj⟩⟩
  rw [himg]
  refine isPolyhedralSet_iUnion fun p => ?_
  have hb : Bornology.IsBounded (P p.1 ∩ C p.2) :=
    hc.isBounded.subset (inter_subset_left.trans (subset_iUnion P p.1))
  obtain ⟨F, hF⟩ :=
    TauCeti.isConvexPolyhedron_and_isBounded_iff_convexHull.1 ⟨(hP p.1).inter (hC p.2), hb⟩
  have h := (A p.2).toAffineMap.image_convexHull (𝕜 := ℝ) (F : Set (ι → ℝ))
  rw [hF]
  rw [show (A p.2 : (ι → ℝ) → (κ → ℝ)) = (A p.2).toAffineMap from rfl, h]
  exact (F.finite_toSet.image (A p.2).toAffineMap).isConvexPolyhedron_convexHull

end Polyhedral

section Pi

variable {ι : Type*} {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- **Pasting PL maps.** A map PL on two polyhedral sets in `ι → ℝ` is PL on their union. -/
theorem IsPLOn.union {f : (ι → ℝ) → F} {V W : Set (ι → ℝ)} (hV : IsPolyhedralSet V)
    (hW : IsPolyhedralSet W) (hfV : TauCeti.IsPLOn f V) (hfW : TauCeti.IsPLOn f W) :
    TauCeti.IsPLOn f (V ∪ W) := by
  -- near a point, both pieces of the domain are cut down to a polyhedral neighbourhood
  have key {X : Set (ι → ℝ)} (hXc : IsClosed X) (hX : TauCeti.IsPLOn f X) (x : ι → ℝ) :
      ∃ U ∈ 𝓝 x, ∀ C, C ⊆ U → TauCeti.IsPiecewiseAffineOn f (X ∩ C) := by
    by_cases hx : x ∈ X
    · obtain ⟨V', hV', hpa⟩ := TauCeti.isPLOn_iff.1 hX x hx
      obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV'
      exact ⟨U, hU, fun C hCU => hpa.mono fun y hy => hUV ⟨hCU hy.2, hy.1⟩⟩
    · refine ⟨Xᶜ, hXc.isOpen_compl.mem_nhds hx, fun C hC => ?_⟩
      have : X ∩ C = ∅ := eq_empty_of_forall_notMem fun y hy => hC hy.2 hy.1
      rw [this]
      exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ (ι → ℝ) (0 : F)) ∅).congr fun _ h => h.elim
  refine TauCeti.isPLOn_iff.2 fun x _ => ?_
  obtain ⟨U₁, hU₁, h₁⟩ := key hV.isClosed hfV x
  obtain ⟨U₂, hU₂, h₂⟩ := key hW.isClosed hfW x
  obtain ⟨C, hC, hCp, hCU⟩ := TauCeti.exists_isConvexPolyhedron_mem_nhds_pi (inter_mem hU₁ hU₂)
  refine ⟨(V ∪ W) ∩ C, inter_mem_nhdsWithin _ hC, ?_⟩
  rw [union_inter_distrib_right]
  exact IsPiecewiseAffineOn.union (hV.inter hCp) (hW.inter hCp)
    (h₁ C (hCU.trans inter_subset_left)) (h₂ C (hCU.trans inter_subset_right))

/-- **Pasting two PL maps that agree on the overlap.** -/
theorem isPLOn_piecewise {f₁ f₂ : (ι → ℝ) → F} {V W : Set (ι → ℝ)} [DecidablePred (· ∈ V)]
    (hV : IsPolyhedralSet V) (hW : IsPolyhedralSet W) (h₁ : TauCeti.IsPLOn f₁ V)
    (h₂ : TauCeti.IsPLOn f₂ W) (h : EqOn f₁ f₂ (V ∩ W)) :
    TauCeti.IsPLOn (V.piecewise f₁ f₂) (V ∪ W) :=
  IsPLOn.union hV hW (h₁.congr fun x hx => piecewise_eq_of_mem _ _ _ hx)
    (h₂.congr fun x hx => by
      by_cases hxV : x ∈ V
      · rw [piecewise_eq_of_mem _ _ _ hxV]; exact h ⟨hxV, hx⟩
      · exact piecewise_eq_of_notMem _ _ _ hxV)

end Pi

/-! ### Bi-PL homeomorphisms from ambient formulas -/

section OfIsPLOn

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A bi-PL homeomorphism from mutually inverse ambient maps, PL on the two sets and mapping
each into the other. -/
noncomputable def PLHomeo.ofIsPLOn {X : Set E} {Y : Set F} (f : E → F) (g : F → E)
    (hf : TauCeti.IsPLOn f X) (hg : TauCeti.IsPLOn g Y) (hfm : MapsTo f X Y) (hgm : MapsTo g Y X)
    (hgf : ∀ x ∈ X, g (f x) = x) (hfg : ∀ y ∈ Y, f (g y) = y) : PLHomeo X Y where
  homeo :=
    { toFun := fun x => ⟨f x, hfm x.2⟩
      invFun := fun y => ⟨g y, hgm y.2⟩
      left_inv := fun x => Subtype.ext (hgf x x.2)
      right_inv := fun y => Subtype.ext (hfg y y.2)
      continuous_toFun := hf.continuousOn.domRestrict.subtype_mk _
      continuous_invFun := hg.continuousOn.domRestrict.subtype_mk _ }
  isPLEquiv := ⟨⟨f, hf, fun _ => rfl⟩, ⟨g, hg, fun _ => rfl⟩⟩

@[simp]
theorem PLHomeo.ofIsPLOn_apply {X : Set E} {Y : Set F} (f : E → F) (g : F → E) {hf hg hfm hgm hgf
    hfg} (x : X) : ((PLHomeo.ofIsPLOn (X := X) (Y := Y) f g hf hg hfm hgm hgf hfg).homeo x : F) =
      f x := rfl

@[simp]
theorem PLHomeo.ofIsPLOn_symm_apply {X : Set E} {Y : Set F} (f : E → F) (g : F → E) {hf hg hfm
    hgm hgf hfg} (y : Y) :
    ((PLHomeo.ofIsPLOn (X := X) (Y := Y) f g hf hg hfm hgm hgf hfg).homeo.symm y : E) = g y := rfl

end OfIsPLOn

/-! ### Gluing bi-PL homeomorphisms -/

section Glue

variable {ι κ : Type*} {B₁ B₂ : Set (ι → ℝ)} {Y₁ Y₂ : Set (κ → ℝ)}

open Classical in
/-- The ambient extension of a map on a subset, zero off it. -/
noncomputable def extendSubtype {X : Set (ι → ℝ)} {Y : Set (κ → ℝ)} (φ : X → Y) (x : ι → ℝ) :
    κ → ℝ :=
  if h : x ∈ X then φ ⟨x, h⟩ else 0

theorem extendSubtype_of_mem {X : Set (ι → ℝ)} {Y : Set (κ → ℝ)} (φ : X → Y) {x : ι → ℝ}
    (h : x ∈ X) : extendSubtype φ x = φ ⟨x, h⟩ := by simp [extendSubtype, h]

theorem extendSubtype_mem {X : Set (ι → ℝ)} {Y : Set (κ → ℝ)} (φ : X → Y) {x : ι → ℝ}
    (h : x ∈ X) : extendSubtype φ x ∈ Y := by
  rw [extendSubtype_of_mem φ h]; exact (φ _).2

theorem IsPLMap.isPLOn_extendSubtype {X : Set (ι → ℝ)} {Y : Set (κ → ℝ)} {φ : X → Y}
    (h : IsPLMap φ) : TauCeti.IsPLOn (extendSubtype φ) X := by
  obtain ⟨f, hf, hfφ⟩ := h
  exact hf.congr fun x hx => by rw [extendSubtype_of_mem φ hx, hfφ ⟨x, hx⟩]

open Classical in
/-- The map pasted from `φ₁` on `X₁` and `φ₂` on `X₂`. -/
noncomputable def pasteMap {X₁ X₂ : Set (ι → ℝ)} {Z₁ Z₂ : Set (κ → ℝ)} (φ₁ : X₁ → Z₁)
    (φ₂ : X₂ → Z₂) : (ι → ℝ) → κ → ℝ :=
  X₁.piecewise (extendSubtype φ₁) (extendSubtype φ₂)

theorem pasteMap_of_mem_left {X₁ X₂ : Set (ι → ℝ)} {Z₁ Z₂ : Set (κ → ℝ)} (φ₁ : X₁ → Z₁)
    (φ₂ : X₂ → Z₂) {x : ι → ℝ} (h : x ∈ X₁) : pasteMap φ₁ φ₂ x = φ₁ ⟨x, h⟩ := by
  classical
  rw [pasteMap, piecewise_eq_of_mem _ _ _ h, extendSubtype_of_mem φ₁ h]

theorem pasteMap_of_notMem_left {X₁ X₂ : Set (ι → ℝ)} {Z₁ Z₂ : Set (κ → ℝ)} (φ₁ : X₁ → Z₁)
    (φ₂ : X₂ → Z₂) {x : ι → ℝ} (h : x ∉ X₁) (h₂ : x ∈ X₂) : pasteMap φ₁ φ₂ x = φ₂ ⟨x, h₂⟩ := by
  classical
  rw [pasteMap, piecewise_eq_of_notMem _ _ _ h, extendSubtype_of_mem φ₂ h₂]

theorem pasteMap_of_mem_right {X₁ X₂ : Set (ι → ℝ)} {Z₁ Z₂ : Set (κ → ℝ)} {φ₁ : X₁ → Z₁}
    {φ₂ : X₂ → Z₂} (hag : ∀ x (h₁ : x ∈ X₁) (h₂ : x ∈ X₂), (φ₁ ⟨x, h₁⟩ : κ → ℝ) = φ₂ ⟨x, h₂⟩)
    {x : ι → ℝ} (h₂ : x ∈ X₂) : pasteMap φ₁ φ₂ x = φ₂ ⟨x, h₂⟩ := by
  by_cases h : x ∈ X₁
  · rw [pasteMap_of_mem_left φ₁ φ₂ h, hag x h h₂]
  · exact pasteMap_of_notMem_left φ₁ φ₂ h h₂

theorem pasteMap_mem {X₁ X₂ : Set (ι → ℝ)} {Z₁ Z₂ : Set (κ → ℝ)} (φ₁ : X₁ → Z₁)
    (φ₂ : X₂ → Z₂) {x : ι → ℝ} (h : x ∈ X₁ ∪ X₂) : pasteMap φ₁ φ₂ x ∈ Z₁ ∪ Z₂ := by
  by_cases h₁ : x ∈ X₁
  · rw [pasteMap_of_mem_left φ₁ φ₂ h₁]; exact Or.inl (φ₁ _).2
  · rw [pasteMap_of_notMem_left φ₁ φ₂ h₁ (h.resolve_left h₁)]; exact Or.inr (φ₂ _).2

theorem isPLOn_pasteMap {X₁ X₂ : Set (ι → ℝ)} {Z₁ Z₂ : Set (κ → ℝ)} {φ₁ : X₁ → Z₁}
    {φ₂ : X₂ → Z₂} (hX₁ : IsPolyhedralSet X₁) (hX₂ : IsPolyhedralSet X₂) (h₁ : IsPLMap φ₁)
    (h₂ : IsPLMap φ₂)
    (hag : ∀ x (h₁ : x ∈ X₁) (h₂ : x ∈ X₂), (φ₁ ⟨x, h₁⟩ : κ → ℝ) = φ₂ ⟨x, h₂⟩) :
    TauCeti.IsPLOn (pasteMap φ₁ φ₂) (X₁ ∪ X₂) := by
  classical
  exact isPLOn_piecewise hX₁ hX₂ h₁.isPLOn_extendSubtype h₂.isPLOn_extendSubtype
    fun x hx => by rw [extendSubtype_of_mem φ₁ hx.1, extendSubtype_of_mem φ₂ hx.2, hag]

/-- **Gluing two bi-PL homeomorphisms.** Bi-PL homeomorphisms `φ₁ : B₁ ≃ Y₁` and
`φ₂ : B₂ ≃ Y₂` of polyhedral sets that agree on `B₁ ∩ B₂`, and such that `φ₁` carries
`B₁ ∩ B₂` onto `Y₁ ∩ Y₂` (every point of `Y₁ ∩ Y₂` comes from `B₂`), paste to a bi-PL
homeomorphism `B₁ ∪ B₂ ≃ Y₁ ∪ Y₂`. -/
noncomputable def PLHomeo.glue (φ₁ : PLHomeo B₁ Y₁) (φ₂ : PLHomeo B₂ Y₂)
    (hB₁ : IsPolyhedralSet B₁) (hB₂ : IsPolyhedralSet B₂) (hY₁ : IsPolyhedralSet Y₁)
    (hY₂ : IsPolyhedralSet Y₂)
    (hag : ∀ x (h₁ : x ∈ B₁) (h₂ : x ∈ B₂), (φ₁.homeo ⟨x, h₁⟩ : κ → ℝ) = φ₂.homeo ⟨x, h₂⟩)
    (hYB : ∀ y (h₁ : y ∈ Y₁), y ∈ Y₂ → (φ₁.homeo.symm ⟨y, h₁⟩ : ι → ℝ) ∈ B₂) :
    PLHomeo (B₁ ∪ B₂ : Set (ι → ℝ)) (Y₁ ∪ Y₂ : Set (κ → ℝ)) := by
  -- the inverses agree on `Y₁ ∩ Y₂`
  have hag' : ∀ y (h₁ : y ∈ Y₁) (h₂ : y ∈ Y₂),
      (φ₁.homeo.symm ⟨y, h₁⟩ : ι → ℝ) = φ₂.homeo.symm ⟨y, h₂⟩ := fun y h₁ h₂ => by
    have hx := hYB y h₁ h₂
    have : φ₂.homeo ⟨_, hx⟩ = ⟨y, h₂⟩ := Subtype.ext <| by
      rw [← hag _ (φ₁.homeo.symm ⟨y, h₁⟩).2 hx]
      exact congrArg Subtype.val (φ₁.homeo.apply_symm_apply ⟨y, h₁⟩)
    rw [← this, Homeomorph.symm_apply_apply]
  have hF := isPLOn_pasteMap hB₁ hB₂ φ₁.isPLEquiv.pl φ₂.isPLEquiv.pl hag
  have hG := isPLOn_pasteMap hY₁ hY₂ φ₁.isPLEquiv.pl_symm φ₂.isPLEquiv.pl_symm hag'
  -- inverse identities, case by case
  have hGF : ∀ x ∈ B₁ ∪ B₂, pasteMap φ₁.homeo.symm φ₂.homeo.symm
      (pasteMap φ₁.homeo φ₂.homeo x) = x := by
    intro x hx
    by_cases h₁ : x ∈ B₁
    · rw [pasteMap_of_mem_left _ _ h₁, pasteMap_of_mem_left _ _ (φ₁.homeo ⟨x, h₁⟩).2]
      simp
    · have h₂ := hx.resolve_left h₁
      rw [pasteMap_of_notMem_left _ _ h₁ h₂, pasteMap_of_mem_right hag' (φ₂.homeo ⟨x, h₂⟩).2]
      simp
  have hFG : ∀ y ∈ Y₁ ∪ Y₂, pasteMap φ₁.homeo φ₂.homeo
      (pasteMap φ₁.homeo.symm φ₂.homeo.symm y) = y := by
    intro y hy
    by_cases h₁ : y ∈ Y₁
    · rw [pasteMap_of_mem_left _ _ h₁, pasteMap_of_mem_left _ _ (φ₁.homeo.symm ⟨y, h₁⟩).2]
      simp
    · have h₂ := hy.resolve_left h₁
      rw [pasteMap_of_notMem_left _ _ h₁ h₂, pasteMap_of_mem_right hag (φ₂.homeo.symm ⟨y, h₂⟩).2]
      simp
  exact
    { homeo :=
        { toFun := fun x => ⟨pasteMap φ₁.homeo φ₂.homeo x, pasteMap_mem _ _ x.2⟩
          invFun := fun y => ⟨pasteMap φ₁.homeo.symm φ₂.homeo.symm y, pasteMap_mem _ _ y.2⟩
          left_inv := fun x => Subtype.ext (hGF x x.2)
          right_inv := fun y => Subtype.ext (hFG y y.2)
          continuous_toFun :=
            (hF.continuousOn.domRestrict).subtype_mk _
          continuous_invFun :=
            (hG.continuousOn.domRestrict).subtype_mk _ }
      isPLEquiv := ⟨⟨_, hF, fun _ => rfl⟩, ⟨_, hG, fun _ => rfl⟩⟩ }

theorem PLHomeo.glue_apply_left (φ₁ : PLHomeo B₁ Y₁) (φ₂ : PLHomeo B₂ Y₂) {hB₁ hB₂ hY₁ hY₂ hag hYB}
    {x : ι → ℝ} (hx : x ∈ B₁) :
    ((φ₁.glue φ₂ hB₁ hB₂ hY₁ hY₂ hag hYB).homeo ⟨x, Or.inl hx⟩ : κ → ℝ) = φ₁.homeo ⟨x, hx⟩ :=
  pasteMap_of_mem_left _ _ hx

theorem PLHomeo.glue_apply_right (φ₁ : PLHomeo B₁ Y₁) (φ₂ : PLHomeo B₂ Y₂) {hB₁ hB₂ hY₁ hY₂ hag hYB}
    {x : ι → ℝ} (hx : x ∈ B₂) :
    ((φ₁.glue φ₂ hB₁ hB₂ hY₁ hY₂ hag hYB).homeo ⟨x, Or.inr hx⟩ : κ → ℝ) = φ₂.homeo ⟨x, hx⟩ :=
  pasteMap_of_mem_right hag hx

end Glue

end FCT.Geometry
