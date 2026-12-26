module

public import FCT.Alexander.ConeCapRelax

/-!
# The scope of `ConeCapPetalFreeAt`

`ConeCapPetalFreeAt` (`FCT.Alexander.ConeCapRelax`) asks that every petal-free thin piece with at
least one cone cap and no flat cap at the level of `p` bounds a PL ball. A cone cap there is any
PL disk of the sphere, on one side of the level of `p`, meeting that level in at most `p`, inside
the window. Nothing ties it to the flat disk it was pushed from.

This file records what that Prop says on its own. **`coneDiskFillingAt_of_coneCapPetalFreeAt`**: it
implies `ConeDiskFillingAt`, the statement that every PL sphere in the closed upper half-slab of
width `δ` at `p`, meeting the level of `p` in at most `p`, covered by `|K₀|` and one PL disk of
itself, bounds a PL ball. The disk is arbitrary. Such a piece is a cone-thin input with no flat
caps, the one cone cap, and empty level data (`isConeThinInput_of_disk`). Conversely, both Props
follow from `BallFilling 3` (`coneCapPetalFreeAt_of_ballFilling`,
`coneDiskFillingAt_of_ballFilling`). **`exists_coneDiskFillingAt_of_saddleConeReduction`**: the
cone reduction `AlexanderSaddleConeReduction` gives `ConeDiskFillingAt` at every vertex with
neighbours on both sides, for some radius.

`ConeDiskFillingAt` is not a local statement about `K₀` near `p`. A linear squash in the height
direction carries a PL sphere with a supporting planar face into a thin slab, with that face on a
face of `K₀` above the level of `p`; the rest of the sphere is then one PL disk off `|K₀|`. So a
proof of `ConeCapPetalFreeAt` for the cone caps as they are stated would prove Alexander's
theorem for all PL spheres, up to affine maps and the cut at an extreme vertex.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **Spheres made of `|K₀|` and one PL disk, above the level of `p`.** Every PL sphere `S` in the
closed upper half-slab `ℓ p ≤ ℓ < ℓ p + δ`, meeting the level of `p` in at most `p`, with
`S ⊆ |K₀| ∪ C` for a PL disk `C ⊆ S`, bounds a PL ball. The disk `C` is arbitrary. -/
def ConeDiskFillingAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ S C : Set (Fin 3 → ℝ), Nonempty (PLHomeo S (diskBoundary 3)) →
    S ⊆ {x | ℓ p ≤ ℓ x ∧ ℓ x < ℓ p + δ} → S ∩ {x | ℓ x = ℓ p} ⊆ {p} →
    C ⊆ S → Nonempty (PLHomeo C (closedDisk 2)) → S ⊆ K₀.space ∪ C →
    ∃ B, IsPLBallFilling 3 S B

/-- The empty relaxed cap family. -/
theorem isPetalCapFamily_empty {H : Finset ℝ} {S : Set (Fin 3 → ℝ)} :
    IsPetalCapFamily ℓ H p S ∅ :=
  ⟨finite_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, pairwise_empty _⟩

/-- **The one-disk sphere as a cone-thin input**: no flat caps, the one cone cap `C`, the slab and
the window `(ℓ p - δ, ℓ p + δ)`. -/
theorem isConeThinInput_of_disk (hu : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo (ℓ p - δ) (ℓ p + δ) → v = p)
    {S C : Set (Fin 3 → ℝ)} (hS : Nonempty (PLHomeo S (diskBoundary 3)))
    (hSl : S ⊆ {x | ℓ p ≤ ℓ x ∧ ℓ x < ℓ p + δ}) (hSp : S ∩ {x | ℓ x = ℓ p} ⊆ {p})
    (hCS : C ⊆ S) (hC : Nonempty (PLHomeo C (closedDisk 2))) (hcov : S ⊆ K₀.space ∪ C) :
    IsConeThinInput K₀ ℓ p δ ∅ (ℓ p - δ) (ℓ p + δ) (ℓ p - δ) (ℓ p + δ) S ∅ {C} := by
  obtain ⟨x₀, hx₀⟩ := (Classical.choice hS).nonempty_of_diskBoundary_three
  have hδ : 0 < δ := by linarith [(hSl hx₀).1, (hSl hx₀).2]
  have hwin : ∀ x ∈ S, ℓ p - δ < ℓ x ∧ ℓ x < ℓ p + δ := fun x hx =>
    ⟨by linarith [(hSl hx).1], (hSl hx).2⟩
  refine ⟨fun h hh => absurd hh (Finset.notMem_empty h), le_rfl, le_rfl, by linarith,
    by linarith, hu, by linarith, by linarith, fun h hh => absurd hh (Finset.notMem_empty h), hS,
    hwin, isPetalCapFamily_empty, ?_, ?_, ?_⟩
  · refine ⟨finite_singleton C, fun C' hC' => (mem_singleton_iff.1 hC') ▸ hCS,
      fun C' hC' => (mem_singleton_iff.1 hC') ▸ hC, fun C' hC' => ?_, fun C' hC' => ?_,
      pairwise_singleton _ _, fun _ _ _ h => h.elim⟩
    · rw [mem_singleton_iff.1 hC']
      exact fun x hx => hSp ⟨hCS hx.1, hx.2⟩
    · rw [mem_singleton_iff.1 hC']
      exact ⟨1, Or.inl rfl, fun x hx => by
        have := (hSl (hCS hx)).1
        simp only [mem_ofPred_eq, one_mul]
        linarith⟩
  · intro C' hC'
    rw [mem_singleton_iff.1 hC']
    exact fun x hx => hwin x (hCS hx)
  · intro x hx
    rcases hcov hx with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨C, mem_singleton C, h⟩

/-- Empty level data when the slice at the level of `p` is at most `p`. -/
theorem isVertexLevelData_empty {S : Set (Fin 3 → ℝ)} (hSp : S ∩ {x | ℓ x = ℓ p} ⊆ {p}) :
    IsVertexLevelData S ∅ ℓ p ∅ ∅ := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    by simp, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => by simp at h,
    fun _ h => by simp at h, ?_⟩
  simp only [empty_union, Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
  ext x
  simp only [mem_insert_iff, mem_empty_iff_false, or_false, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro rfl
    exact Or.inl rfl
  · rintro (rfl | hx)
    · rfl
    · exact hSp hx

/-- **`ConeCapPetalFreeAt` contains `ConeDiskFillingAt`**: a sphere made of `|K₀|` and one PL
disk, above the level of `p`, is a petal-free cone-thin input with one cone cap and no flat
caps. -/
theorem coneDiskFillingAt_of_coneCapPetalFreeAt (h : ConeCapPetalFreeAt K₀ ℓ p δ)
    (hu : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo (ℓ p - δ) (ℓ p + δ) → v = p) :
    ConeDiskFillingAt K₀ ℓ p δ := by
  intro S C hS hSl hSp hCS hC hcov
  exact h ∅ _ _ _ _ S ∅ {C} ∅ (isConeThinInput_of_disk hu hS hSl hSp hCS hC hcov)
    (singleton_nonempty C) (fun _ h => h.elim) (isVertexLevelData_empty hSp)

theorem ConeDiskFillingAt.mono {δ' : ℝ} (h : ConeDiskFillingAt K₀ ℓ p δ) (hδ : δ' ≤ δ) :
    ConeDiskFillingAt K₀ ℓ p δ' := fun S C hS hSl =>
  h S C hS fun x hx => ⟨(hSl hx).1, by linarith [(hSl hx).2]⟩

/-- **The cone reduction gives one-disk fillings at every vertex with neighbours on both sides.**
`AlexanderSaddleConeReduction` provides `ConeCapPetalFreeAt` there for some radius; below half
the gaps from `ℓ p` to the other vertex heights, `p` is the only vertex in the slab, and
`coneDiskFillingAt_of_coneCapPetalFreeAt` applies. So the open Prop `ConeCapPetalFreeAt` of the
cone reduction is the filling of arbitrary PL disks capped by `|K₀|`. -/
theorem exists_coneDiskFillingAt_of_saddleConeReduction (h : AlexanderSaddleConeReduction)
    (hKf : K₀.faces.Finite) (hK : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) (hp : p ∈ K₀.vertices)
    (hlo : ∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p)
    (hhi : ∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) :
    ∃ δ > 0, ConeDiskFillingAt K₀ ℓ p δ := by
  classical
  obtain ⟨-, ⟨δ₀, hδ₀, hc⟩, -⟩ := h K₀ hKf hK ℓ hℓ hinj p hp hlo hhi
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le
    ((finite_vertices_of_finite hKf).toFinset.filter fun v => v ≠ p)
    (fun v => |ℓ v - ℓ p|) fun v hv => by
      have hv' := Finset.mem_filter.1 hv
      have hvK : v ∈ K₀.vertices := (Set.Finite.mem_toFinset _).1 hv'.1
      exact abs_pos.2 (sub_ne_zero.2 fun h => hv'.2 (hinj hvK hp h))
  refine ⟨min δ₀ η, lt_min hδ₀ hη, ?_⟩
  refine (coneDiskFillingAt_of_coneCapPetalFreeAt (hc.mono (min_le_left _ _)) ?_)
  intro v hvK hvI
  by_contra hvp
  have h1 := hηle v (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hvK, hvp⟩)
  have h2 := min_le_right δ₀ η
  have h3 : |ℓ v - ℓ p| < min δ₀ η := by
    rw [abs_lt]
    constructor <;> linarith [hvI.1, hvI.2]
  linarith

/-- `ConeCapPetalFreeAt` follows from Alexander's theorem. -/
theorem coneCapPetalFreeAt_of_ballFilling (hB : BallFilling 3) : ConeCapPetalFreeAt K₀ ℓ p δ :=
  fun _ _ _ _ _ _ _ _ _ hI _ _ _ => hB hI.sphere

/-- `ConeDiskFillingAt` follows from Alexander's theorem. -/
theorem coneDiskFillingAt_of_ballFilling (hB : BallFilling 3) : ConeDiskFillingAt K₀ ℓ p δ :=
  fun _ _ hS _ _ _ _ _ => hB hS

end FCT.Geometry
