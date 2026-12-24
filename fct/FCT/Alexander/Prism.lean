module

public import FCT.Alexander.Pasting
public import TauCeti.Topology.PL.Product
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Prisms and the prism extension of a face homeomorphism

Split `ℝⁿ⁺¹ = ℝ × ℝⁿ` into the first coordinate and the rest (`prismCLE`). The **prism** over
`X ⊆ ℝⁿ` with height `I ⊆ ℝ` is `prism I X = {x | x 0 ∈ I ∧ Fin.tail x ∈ X}`; its frontier is
the union of the lateral wall over `frontier X` and the ends over `frontier I`
(`mem_frontier_prism`). A bi-PL homeomorphism `h : X ≃ Y` extends levelwise to the **prism map**
`(t, y) ↦ (t, h y)`, a bi-PL homeomorphism `prism I X ≃ prism I Y` (`PLHomeo.prism`) which is `h`
on every level `x 0 = t`; when `h` carries `frontier X` exactly onto `frontier Y` and the sets are
closed, it carries the frontier of the prism exactly onto the frontier of the prism
(`PLHomeo.prism_mem_frontier_iff`).

This is step 4 of the native Alexander theorem (PLAN §5.2 W3), the boundary extension of a PL
homeomorphism of a marked face: two charts of balls glued along a marked disk, each carrying the
disk onto the face `x 0 = 0` of a cube, are made to agree on the disk by composing one of them
with the prism map of the discrepancy, without any Schoenflies input. Compare C. P. Rourke and
B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972), Chapter 1
(products of PL maps).

Two charts `χ₁ : B₁ ≃ prism I₁ X` and `χ₂ : B₂ ≃ prism I₂ X` that both carry a set `D` exactly
onto the level `prism {t} X` differ on `D` by a bi-PL self-homeomorphism `h` of `X`, the **level
discrepancy** (`PLHomeo.levelDiscrepancy`); composing `χ₂` with the prism extension of `h⁻¹`
makes it agree with `χ₁` on `D` (`PLHomeo.adjust_apply_of_mem`). If both charts also carry one set
`E` exactly onto `prism {t} (frontier X)` (the boundary of the marked disk), the discrepancy keeps
`frontier X` (`PLHomeo.levelDiscrepancy_mem_iff`) and the adjusted chart carries the frontier of
the prism where `χ₂` does (`PLHomeo.adjust_mem_frontier_iff`).

Only Mathlib and `TauCeti` are imported (with the sibling `FCT.Alexander.Pasting`).
-/

@[expose] public section

open Set Topology

namespace FCT.Geometry

variable {n : ℕ}

/-! ### Splitting off the first coordinate -/

/-- `ℝ × ℝⁿ ≃ ℝⁿ⁺¹`, `(t, y) ↦ Fin.cons t y`. -/
noncomputable def prismCLE (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ).toContinuousLinearEquiv

@[simp]
theorem prismCLE_apply (p : ℝ × (Fin n → ℝ)) : prismCLE n p = Fin.cons p.1 p.2 := rfl

@[simp]
theorem prismCLE_symm_apply (x : Fin (n + 1) → ℝ) : (prismCLE n).symm x = (x 0, Fin.tail x) := by
  apply (prismCLE n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, prismCLE_apply, Fin.cons_self_tail]

/-! ### Prisms -/

/-- The **prism** `I × X ⊆ ℝⁿ⁺¹` over `X ⊆ ℝⁿ` with height `I ⊆ ℝ` (first coordinate). -/
def prism (I : Set ℝ) (X : Set (Fin n → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {x | x 0 ∈ I ∧ Fin.tail x ∈ X}

theorem mem_prism {I : Set ℝ} {X : Set (Fin n → ℝ)} {x : Fin (n + 1) → ℝ} :
    x ∈ prism I X ↔ x 0 ∈ I ∧ Fin.tail x ∈ X := Iff.rfl

theorem mem_image_prismCLE {S : Set (ℝ × (Fin n → ℝ))} {x : Fin (n + 1) → ℝ} :
    x ∈ prismCLE n '' S ↔ (x 0, Fin.tail x) ∈ S := by
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨_, h, by simp⟩

theorem prism_eq_image (I : Set ℝ) (X : Set (Fin n → ℝ)) :
    prism I X = prismCLE n '' (I ×ˢ X) := by
  ext x
  rw [mem_image_prismCLE]
  rfl

theorem mem_frontier_prism {I : Set ℝ} {X : Set (Fin n → ℝ)} {x : Fin (n + 1) → ℝ} :
    x ∈ frontier (prism I X) ↔
      (x 0 ∈ closure I ∧ Fin.tail x ∈ frontier X) ∨ (x 0 ∈ frontier I ∧ Fin.tail x ∈ closure X) := by
  rw [prism_eq_image]
  change x ∈ frontier ((prismCLE n).toHomeomorph '' _) ↔ _
  rw [← (prismCLE n).toHomeomorph.image_frontier, frontier_prod_eq]
  change x ∈ prismCLE n '' _ ↔ _
  rw [mem_image_prismCLE]
  simp

/-- The frontier of a closed prism: the lateral wall over `frontier X` and the two ends. -/
theorem mem_frontier_prism_of_isClosed {I : Set ℝ} {X : Set (Fin n → ℝ)} (hI : IsClosed I)
    (hX : IsClosed X) {x : Fin (n + 1) → ℝ} :
    x ∈ frontier (prism I X) ↔
      x ∈ prism I X ∧ (Fin.tail x ∈ frontier X ∨ x 0 ∈ frontier I) := by
  rw [mem_frontier_prism, hI.closure_eq, hX.closure_eq, mem_prism]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, hX.frontier_subset h2⟩, Or.inl h2⟩
    · exact ⟨⟨hI.frontier_subset h1, h2⟩, Or.inr h1⟩
  · rintro ⟨⟨h1, h2⟩, h | h⟩
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h2⟩

theorem isConvexPolyhedron_Icc (a b : ℝ) : TauCeti.IsConvexPolyhedron (Icc a b) := by
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun i : Bool =>
    if i then (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ ℝ b
    else ContinuousAffineMap.const ℝ ℝ a - (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap)
    using 1
  ext x
  simp [Bool.forall_bool]

/-- A prism over a convex polyhedron with a convex polyhedral height is a convex polyhedron. -/
theorem _root_.TauCeti.IsConvexPolyhedron.prism {I : Set ℝ} {X : Set (Fin n → ℝ)}
    (hI : TauCeti.IsConvexPolyhedron I) (hX : TauCeti.IsConvexPolyhedron X) :
    TauCeti.IsConvexPolyhedron (prism I X) := by
  convert (hI.preimage (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
    0).toContinuousAffineMap).inter
      (hX.preimage ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
        ((prismCLE n).symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ))).toContinuousAffineMap)
    using 1
  ext x
  simp [FCT.Geometry.mem_prism]

/-! ### The prism map -/

/-- The **prism map** of `f : ℝⁿ → ℝⁿ`: `x ↦ (x 0, f (Fin.tail x))`. -/
def prismMap (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (x 0) (f (Fin.tail x))

@[simp]
theorem prismMap_zero (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + 1) → ℝ) :
    prismMap f x 0 = x 0 := rfl

@[simp]
theorem tail_prismMap (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + 1) → ℝ) :
    Fin.tail (prismMap f x) = f (Fin.tail x) := rfl

theorem prismMap_eq (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    prismMap f = prismCLE n ∘ Prod.map id f ∘ (prismCLE n).symm := by
  funext x
  simp [prismMap]

/-- The prism map of a PL map is PL on the prism. -/
theorem isPLOn_prismMap {f : (Fin n → ℝ) → (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    (hf : TauCeti.IsPLOn f X) (I : Set ℝ) : TauCeti.IsPLOn (prismMap f) (prism I X) := by
  rw [prismMap_eq]
  refine (TauCeti.isPLOn_continuousAffineMap
    (prismCLE n : ℝ × (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).toContinuousAffineMap univ).comp
      (((TauCeti.isPLOn_id I).prodMap hf).comp
        (TauCeti.isPLOn_continuousAffineMap
          ((prismCLE n).symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ)).toContinuousAffineMap _) ?_)
      (fun _ _ => mem_univ _)
  intro x hx
  simpa [mem_prism] using hx

theorem prismMap_mem_prism {f : (Fin n → ℝ) → (Fin n → ℝ)} {I : Set ℝ} {X Y : Set (Fin n → ℝ)}
    (hf : MapsTo f X Y) {x : Fin (n + 1) → ℝ} (hx : x ∈ prism I X) : prismMap f x ∈ prism I Y :=
  ⟨hx.1, hf hx.2⟩

theorem prismMap_prismMap {f g : (Fin n → ℝ) → (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    (hgf : ∀ y ∈ X, g (f y) = y) {I : Set ℝ} {x : Fin (n + 1) → ℝ} (hx : x ∈ prism I X) :
    prismMap g (prismMap f x) = x := by
  rw [prismMap, prismMap_zero, tail_prismMap, hgf _ hx.2, Fin.cons_self_tail]

/-! ### The prism extension of a bi-PL homeomorphism -/

variable {X Y : Set (Fin n → ℝ)}

/-- **The prism extension.** A bi-PL homeomorphism `h : X ≃ Y` of subsets of `ℝⁿ` extends
levelwise, `(t, y) ↦ (t, h y)`, to a bi-PL homeomorphism of prisms of any height `I`. -/
noncomputable def PLHomeo.prism (h : PLHomeo X Y) (I : Set ℝ) :
    PLHomeo (FCT.Geometry.prism I X) (FCT.Geometry.prism I Y) where
  homeo :=
    { toFun := fun x => ⟨prismMap (extendSubtype h.homeo) x,
        prismMap_mem_prism (fun _ h => extendSubtype_mem _ h) x.2⟩
      invFun := fun y => ⟨prismMap (extendSubtype h.homeo.symm) y,
        prismMap_mem_prism (fun _ h => extendSubtype_mem _ h) y.2⟩
      left_inv := fun x => Subtype.ext <| prismMap_prismMap (fun y hy => by
        rw [extendSubtype_of_mem _ hy, extendSubtype_of_mem _ (h.homeo ⟨y, hy⟩).2]; simp) x.2
      right_inv := fun y => Subtype.ext <| prismMap_prismMap (fun y hy => by
        rw [extendSubtype_of_mem _ hy, extendSubtype_of_mem _ (h.homeo.symm ⟨y, hy⟩).2]; simp) y.2
      continuous_toFun :=
        ((isPLOn_prismMap h.isPLEquiv.pl.isPLOn_extendSubtype I).continuousOn.domRestrict).subtype_mk _
      continuous_invFun :=
        ((isPLOn_prismMap h.isPLEquiv.pl_symm.isPLOn_extendSubtype I).continuousOn.domRestrict).subtype_mk
          _ }
  isPLEquiv := ⟨⟨_, isPLOn_prismMap h.isPLEquiv.pl.isPLOn_extendSubtype I, fun _ => rfl⟩,
    ⟨_, isPLOn_prismMap h.isPLEquiv.pl_symm.isPLOn_extendSubtype I, fun _ => rfl⟩⟩

theorem PLHomeo.prism_apply (h : PLHomeo X Y) (I : Set ℝ) (x : FCT.Geometry.prism I X) :
    ((h.prism I).homeo x : Fin (n + 1) → ℝ) = Fin.cons (x.1 0) (h.homeo ⟨Fin.tail x.1, x.2.2⟩) := by
  change prismMap _ _ = _
  rw [prismMap, extendSubtype_of_mem _ x.2.2]

theorem PLHomeo.prism_apply_zero (h : PLHomeo X Y) (I : Set ℝ) (x : FCT.Geometry.prism I X) :
    ((h.prism I).homeo x : Fin (n + 1) → ℝ) 0 = x.1 0 := rfl

theorem PLHomeo.tail_prism_apply (h : PLHomeo X Y) (I : Set ℝ) (x : FCT.Geometry.prism I X) :
    Fin.tail ((h.prism I).homeo x : Fin (n + 1) → ℝ) = h.homeo ⟨Fin.tail x.1, x.2.2⟩ := by
  rw [PLHomeo.prism_apply, Fin.tail_cons]

/-- The prism extension carries a level-and-wall set `prism J Z` onto `prism J Z'` when `h`
carries `Z` onto `Z'`. -/
theorem PLHomeo.prism_mem_prism_iff (h : PLHomeo X Y) (I : Set ℝ) {Z Z' : Set (Fin n → ℝ)}
    (hZ : ∀ y : X, (h.homeo y : Fin n → ℝ) ∈ Z' ↔ (y : Fin n → ℝ) ∈ Z) (J : Set ℝ)
    (x : FCT.Geometry.prism I X) :
    ((h.prism I).homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism J Z' ↔
      (x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism J Z := by
  rw [mem_prism, mem_prism, PLHomeo.prism_apply_zero, PLHomeo.tail_prism_apply, hZ]

/-- **The prism extension preserves the frontier.** If `h` carries `frontier X` exactly onto
`frontier Y` (with `X`, `Y`, `I` closed), its prism extension carries the frontier of
`prism I X` exactly onto the frontier of `prism I Y`. -/
theorem PLHomeo.prism_mem_frontier_iff (h : PLHomeo X Y) {I : Set ℝ} (hI : IsClosed I)
    (hX : IsClosed X) (hY : IsClosed Y)
    (hfr : ∀ y : X, (h.homeo y : Fin n → ℝ) ∈ frontier Y ↔ (y : Fin n → ℝ) ∈ frontier X)
    (x : FCT.Geometry.prism I X) :
    ((h.prism I).homeo x : Fin (n + 1) → ℝ) ∈ frontier (FCT.Geometry.prism I Y) ↔
      (x : Fin (n + 1) → ℝ) ∈ frontier (FCT.Geometry.prism I X) := by
  rw [mem_frontier_prism_of_isClosed hI hY, mem_frontier_prism_of_isClosed hI hX,
    PLHomeo.prism_apply_zero, PLHomeo.tail_prism_apply, hfr]
  exact and_congr_left fun _ => iff_of_true ((h.prism I).homeo x).2 x.2

/-! ### Making two charts agree on a marked level -/

section Agree

/-- The level embedding `y ↦ (t, y)`. -/
def levelMap (t : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons t y

theorem isPLOn_levelMap (t : ℝ) (s : Set (Fin n → ℝ)) : TauCeti.IsPLOn (levelMap t) s := by
  have h : TauCeti.IsPLOn (fun y : Fin n → ℝ => (t, y)) s :=
    (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (Fin n → ℝ) t) s).prodMk
      (TauCeti.isPLOn_id s)
  exact ((TauCeti.isPLOn_continuousAffineMap
    (prismCLE n : ℝ × (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).toContinuousAffineMap univ).comp h
      fun _ _ => mem_univ _).congr fun y _ => rfl

theorem isPLOn_tail (s : Set (Fin (n + 1) → ℝ)) :
    TauCeti.IsPLOn (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) s :=
  (TauCeti.isPLOn_continuousAffineMap ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
    ((prismCLE n).symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ))).toContinuousAffineMap s).congr
      fun x _ => by simp

theorem levelMap_mem_prism {t : ℝ} {I : Set ℝ} (ht : t ∈ I) {X : Set (Fin n → ℝ)}
    {y : Fin n → ℝ} (hy : y ∈ X) : levelMap t y ∈ FCT.Geometry.prism I X := by
  simpa [levelMap, mem_prism] using ⟨ht, hy⟩

variable {ι : Type*} {B₁ B₂ D : Set (ι → ℝ)} {I₁ I₂ : Set ℝ} {t : ℝ}

/-- A chart carrying `D` exactly onto the level `t` sends the level back into `D`. -/
theorem PLHomeo.symm_levelMap_mem {B : Set (ι → ℝ)} {I : Set ℝ} (χ : PLHomeo B (FCT.Geometry.prism I X))
    (hD : ∀ x : B, (χ.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D) (ht : t ∈ I)
    {y : Fin n → ℝ} (hy : y ∈ X) :
    (χ.homeo.symm ⟨levelMap t y, levelMap_mem_prism ht hy⟩ : ι → ℝ) ∈ D := by
  rw [← hD, Homeomorph.apply_symm_apply]
  exact levelMap_mem_prism rfl hy

theorem PLHomeo.apply_eq_levelMap {B : Set (ι → ℝ)} {I : Set ℝ} (χ : PLHomeo B (FCT.Geometry.prism I X))
    (hD : ∀ x : B, (χ.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D) (x : B)
    (hx : (x : ι → ℝ) ∈ D) :
    (χ.homeo x : Fin (n + 1) → ℝ) = levelMap t (Fin.tail (χ.homeo x : Fin (n + 1) → ℝ)) := by
  have h := ((hD x).2 hx).1
  rw [mem_singleton_iff] at h
  rw [levelMap, ← h, Fin.cons_self_tail]

/-- The ambient formula of the level discrepancy `y ↦ tail (χ₂ (χ₁⁻¹ (t, y)))`. -/
noncomputable def levelDiscrepancyFun (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X)) (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X))
    (t : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  Fin.tail (extendSubtype χ₂.homeo (extendSubtype χ₁.homeo.symm (levelMap t y)))

theorem levelDiscrepancyFun_eq (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X)) (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X))
    (hD₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (x : ι → ℝ) (h₁ : x ∈ B₁) (h₂ : x ∈ B₂) (hx : x ∈ D) :
    levelDiscrepancyFun χ₁ χ₂ t (Fin.tail (χ₁.homeo ⟨x, h₁⟩ : Fin (n + 1) → ℝ)) =
      Fin.tail (χ₂.homeo ⟨x, h₂⟩ : Fin (n + 1) → ℝ) := by
  have := χ₁.apply_eq_levelMap hD₁ ⟨x, h₁⟩ hx
  rw [levelDiscrepancyFun, ← this, extendSubtype_of_mem _ (χ₁.homeo ⟨x, h₁⟩).2]
  simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
  rw [extendSubtype_of_mem _ h₂]

theorem isPLOn_levelDiscrepancyFun (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X)) (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X))
    (hD₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hDB : D ⊆ B₂) (ht₁ : t ∈ I₁) :
    TauCeti.IsPLOn (levelDiscrepancyFun χ₁ χ₂ t) X := by
  refine (isPLOn_tail univ).comp (χ₂.isPLEquiv.pl.isPLOn_extendSubtype.comp
    (χ₁.isPLEquiv.pl_symm.isPLOn_extendSubtype.comp (isPLOn_levelMap t X)
      fun y hy => levelMap_mem_prism ht₁ hy) fun y hy => ?_) fun _ _ => mem_univ _
  change extendSubtype _ (levelMap t y) ∈ B₂
  rw [extendSubtype_of_mem _ (levelMap_mem_prism ht₁ hy)]
  exact hDB (χ₁.symm_levelMap_mem hD₁ ht₁ hy)

theorem levelDiscrepancyFun_mem (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X)) (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X))
    (hD₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hDB : D ⊆ B₂) (ht₁ : t ∈ I₁) {y : Fin n → ℝ} (hy : y ∈ X) :
    levelDiscrepancyFun χ₁ χ₂ t y ∈ X := by
  rw [levelDiscrepancyFun, extendSubtype_of_mem _ (levelMap_mem_prism ht₁ hy),
    extendSubtype_of_mem _ (hDB (χ₁.symm_levelMap_mem hD₁ ht₁ hy))]
  exact (χ₂.homeo _).2.2

theorem levelDiscrepancyFun_levelDiscrepancyFun (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X))
    (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X))
    (hD₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hD₂ : ∀ x : B₂, (χ₂.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hDB₂ : D ⊆ B₂) (ht₁ : t ∈ I₁) {y : Fin n → ℝ} (hy : y ∈ X) :
    levelDiscrepancyFun χ₂ χ₁ t (levelDiscrepancyFun χ₁ χ₂ t y) = y := by
  set x := χ₁.homeo.symm ⟨levelMap t y, levelMap_mem_prism ht₁ hy⟩
  have hxD : (x : ι → ℝ) ∈ D := χ₁.symm_levelMap_mem hD₁ ht₁ hy
  have h1 : Fin.tail (χ₁.homeo ⟨x, x.2⟩ : Fin (n + 1) → ℝ) = y := by
    simp [x, levelMap]
  have := levelDiscrepancyFun_eq χ₁ χ₂ hD₁ x x.2 (hDB₂ hxD) hxD
  rw [h1] at this
  rw [this]
  have := levelDiscrepancyFun_eq χ₂ χ₁ hD₂ x (hDB₂ hxD) x.2 hxD
  rw [this, h1]

/-- The **level discrepancy** of two charts carrying `D` exactly onto the level `t`:
the bi-PL self-homeomorphism `y ↦ tail (χ₂ (χ₁⁻¹ (t, y)))` of `X`. -/
noncomputable def PLHomeo.levelDiscrepancy (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X))
    (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X))
    (hD₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hD₂ : ∀ x : B₂, (χ₂.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hDB₁ : D ⊆ B₁) (hDB₂ : D ⊆ B₂) (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) : PLHomeo X X :=
  PLHomeo.ofIsPLOn (levelDiscrepancyFun χ₁ χ₂ t) (levelDiscrepancyFun χ₂ χ₁ t)
    (isPLOn_levelDiscrepancyFun χ₁ χ₂ hD₁ hDB₂ ht₁)
    (isPLOn_levelDiscrepancyFun χ₂ χ₁ hD₂ hDB₁ ht₂)
    (fun _ hy => levelDiscrepancyFun_mem χ₁ χ₂ hD₁ hDB₂ ht₁ hy)
    (fun _ hy => levelDiscrepancyFun_mem χ₂ χ₁ hD₂ hDB₁ ht₂ hy)
    (fun _ hy => levelDiscrepancyFun_levelDiscrepancyFun χ₁ χ₂ hD₁ hD₂ hDB₂ ht₁ hy)
    (fun _ hy => levelDiscrepancyFun_levelDiscrepancyFun χ₂ χ₁ hD₂ hD₁ hDB₁ ht₂ hy)

/-- The level discrepancy carries the level coordinates of `χ₁` to those of `χ₂` on `D`. -/
theorem PLHomeo.levelDiscrepancy_apply (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X))
    (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X)) {hD₁ hD₂} {hDB₁ : D ⊆ B₁} {hDB₂ : D ⊆ B₂} {ht₁ : t ∈ I₁}
    {ht₂ : t ∈ I₂} (x : ι → ℝ) (h₁ : x ∈ B₁) (h₂ : x ∈ B₂) (hx : x ∈ D) :
    ((χ₁.levelDiscrepancy χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂).homeo
        ⟨Fin.tail (χ₁.homeo ⟨x, h₁⟩ : Fin (n + 1) → ℝ), (χ₁.homeo ⟨x, h₁⟩).2.2⟩ : Fin n → ℝ) =
      Fin.tail (χ₂.homeo ⟨x, h₂⟩ : Fin (n + 1) → ℝ) :=
  levelDiscrepancyFun_eq χ₁ χ₂ hD₁ x h₁ h₂ hx

/-- **Prism adjustment.** Composing `χ₂` with the prism extension of the inverse level discrepancy
gives a chart of `B₂` onto the same prism that agrees with `χ₁` on `D`. -/
noncomputable def PLHomeo.adjust (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X)) (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X))
    (hD₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hD₂ : ∀ x : B₂, (χ₂.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} X ↔ (x : ι → ℝ) ∈ D)
    (hDB₁ : D ⊆ B₁) (hDB₂ : D ⊆ B₂) (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) : PLHomeo B₂ (FCT.Geometry.prism I₂ X) :=
  χ₂.trans ((χ₁.levelDiscrepancy χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂).symm.prism I₂)

theorem PLHomeo.adjust_apply_of_mem (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X))
    (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X)) {hD₁ hD₂} {hDB₁ : D ⊆ B₁} {hDB₂ : D ⊆ B₂} {ht₁ : t ∈ I₁}
    {ht₂ : t ∈ I₂} (x : ι → ℝ) (h₁ : x ∈ B₁) (h₂ : x ∈ B₂) (hx : x ∈ D) :
    ((χ₁.adjust χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂).homeo ⟨x, h₂⟩ : Fin (n + 1) → ℝ) =
      χ₁.homeo ⟨x, h₁⟩ := by
  set h := χ₁.levelDiscrepancy χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂
  change ((h.symm.prism I₂).homeo (χ₂.homeo ⟨x, h₂⟩) : Fin (n + 1) → ℝ) = _
  rw [PLHomeo.prism_apply]
  have e := χ₁.levelDiscrepancy_apply χ₂ (hD₁ := hD₁) (hD₂ := hD₂) (hDB₁ := hDB₁) (hDB₂ := hDB₂)
    (ht₁ := ht₁) (ht₂ := ht₂) x h₁ h₂ hx
  have e' : (h.symm.homeo ⟨Fin.tail (χ₂.homeo ⟨x, h₂⟩ : Fin (n + 1) → ℝ),
      (χ₂.homeo ⟨x, h₂⟩).2.2⟩ : Fin n → ℝ) = Fin.tail (χ₁.homeo ⟨x, h₁⟩ : Fin (n + 1) → ℝ) := by
    change (h.homeo.symm _ : Fin n → ℝ) = _
    rw [show (⟨Fin.tail (χ₂.homeo ⟨x, h₂⟩ : Fin (n + 1) → ℝ), (χ₂.homeo ⟨x, h₂⟩).2.2⟩ : X) =
      h.homeo ⟨Fin.tail (χ₁.homeo ⟨x, h₁⟩ : Fin (n + 1) → ℝ), (χ₁.homeo ⟨x, h₁⟩).2.2⟩ from
        Subtype.ext e.symm, Homeomorph.symm_apply_apply]
  rw [e']
  conv_rhs => rw [χ₁.apply_eq_levelMap hD₁ ⟨x, h₁⟩ hx]
  rw [levelMap]
  congr 1
  exact mem_singleton_iff.1 ((hD₂ ⟨x, h₂⟩).2 hx).1

/-- The level discrepancy keeps every subset `Z` of `X` whose level `prism {t} Z` both charts carry
exactly onto the same set `E`. -/
theorem PLHomeo.levelDiscrepancy_mem_iff (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X))
    (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X)) {hD₁ hD₂} {hDB₁ : D ⊆ B₁} {hDB₂ : D ⊆ B₂}
    {ht₁ : t ∈ I₁} {ht₂ : t ∈ I₂} {Z : Set (Fin n → ℝ)} {E : Set (ι → ℝ)}
    (hE₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} Z ↔ (x : ι → ℝ) ∈ E)
    (hE₂ : ∀ x : B₂, (χ₂.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} Z ↔ (x : ι → ℝ) ∈ E)
    (y : X) :
    ((χ₁.levelDiscrepancy χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂).homeo y : Fin n → ℝ) ∈ Z ↔
      (y : Fin n → ℝ) ∈ Z := by
  set x := χ₁.homeo.symm ⟨levelMap t y, levelMap_mem_prism ht₁ y.2⟩ with hx
  have hxD : (x : ι → ℝ) ∈ D := χ₁.symm_levelMap_mem hD₁ ht₁ y.2
  have hχ₁ : (χ₁.homeo ⟨x, x.2⟩ : Fin (n + 1) → ℝ) = levelMap t y := by
    rw [Subtype.coe_eta, hx, Homeomorph.apply_symm_apply]
  have hy : y = ⟨Fin.tail (χ₁.homeo ⟨x, x.2⟩ : Fin (n + 1) → ℝ), (χ₁.homeo ⟨x, x.2⟩).2.2⟩ :=
    Subtype.ext (by
      change (y : Fin n → ℝ) = Fin.tail (χ₁.homeo ⟨x, x.2⟩ : Fin (n + 1) → ℝ)
      rw [hχ₁, levelMap, Fin.tail_cons])
  have l₁ : (χ₁.homeo ⟨x, x.2⟩ : Fin (n + 1) → ℝ) 0 = t := by rw [hχ₁, levelMap, Fin.cons_zero]
  have l₂ : (χ₂.homeo ⟨x, hDB₂ hxD⟩ : Fin (n + 1) → ℝ) 0 = t :=
    mem_singleton_iff.1 ((hD₂ ⟨x, hDB₂ hxD⟩).2 hxD).1
  have e := (hE₂ ⟨x, hDB₂ hxD⟩).trans (hE₁ ⟨x, x.2⟩).symm
  rw [mem_prism, mem_prism, mem_singleton_iff, mem_singleton_iff, l₁, l₂] at e
  conv_rhs => rw [hy]
  rw [hy, χ₁.levelDiscrepancy_apply χ₂ x x.2 (hDB₂ hxD) hxD]
  simpa using e

/-- **The adjusted chart preserves the frontier.** If both charts carry a set `E` exactly onto the
level `prism {t} (frontier X)` (the boundary of the marked disk), the adjusted chart carries the
frontier of the prism exactly where `χ₂` does. -/
theorem PLHomeo.adjust_mem_frontier_iff (χ₁ : PLHomeo B₁ (FCT.Geometry.prism I₁ X))
    (χ₂ : PLHomeo B₂ (FCT.Geometry.prism I₂ X)) {hD₁ hD₂} {hDB₁ : D ⊆ B₁} {hDB₂ : D ⊆ B₂}
    {ht₁ : t ∈ I₁} {ht₂ : t ∈ I₂} (hI₂ : IsClosed I₂) (hX : IsClosed X) {E : Set (ι → ℝ)}
    (hE₁ : ∀ x : B₁, (χ₁.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} (frontier X) ↔
      (x : ι → ℝ) ∈ E)
    (hE₂ : ∀ x : B₂, (χ₂.homeo x : Fin (n + 1) → ℝ) ∈ FCT.Geometry.prism {t} (frontier X) ↔
      (x : ι → ℝ) ∈ E)
    (x : B₂) :
    ((χ₁.adjust χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂).homeo x : Fin (n + 1) → ℝ) ∈
        frontier (FCT.Geometry.prism I₂ X) ↔
      (χ₂.homeo x : Fin (n + 1) → ℝ) ∈ frontier (FCT.Geometry.prism I₂ X) := by
  set h := χ₁.levelDiscrepancy χ₂ hD₁ hD₂ hDB₁ hDB₂ ht₁ ht₂
  refine PLHomeo.prism_mem_frontier_iff h.symm hI₂ hX hX (fun y => ?_) (χ₂.homeo x)
  have := χ₁.levelDiscrepancy_mem_iff χ₂ (hD₁ := hD₁) (hD₂ := hD₂) (hDB₁ := hDB₁) (hDB₂ := hDB₂)
    (ht₁ := ht₁) (ht₂ := ht₂) hE₁ hE₂ (h.homeo.symm y)
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

end Agree

end FCT.Geometry
