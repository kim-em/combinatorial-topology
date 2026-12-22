module

public import FCT.Geometry.EuclideanPair

/-!
# Collar models of a cut marked boundary

Wei's thesis, Conj 6.4 and Def 6.1 (TT `CollarModel.Model`, `PLHomeomorphism`; statements only).
A *relative framing* of a singularity prescribes the framing on the two ends of its completed
boundary and on the lateral wall between them.  The target data is a **collar model**: a source
region `N` with boundary `∂N = A ∪ B` cut along `D = A ∩ B`, a bi-PL chart of `N` onto a target
region whose boundary is cut into a first face `A₀`, a wall `W ≅ D × [0, 1]` and a last face `B₁`,
glued along the two ends of the wall.

* `PLHomeo X Y`: a bi-PL homeomorphism of subsets of real vector spaces (W `PLHomeomorphism`).
* `CollarModel N ∂N A B D Nc ∂Nc A₀ W B₁` (W `Model`).
* `IsPLRealEquiv φ`: a homeomorphism between subsets of two order-complex realisations that is PL
  both ways in barycentric coordinates.  The end identifications of a relative framing are of
  this kind.
* The standard handle `handle p q = [-1, 1]ᵖ × [-1, 1]^q` with its attaching face
  `∂[-1, 1]ᵖ × [-1, 1]^q` and its outgoing face `[-1, 1]ᵖ × ∂[-1, 1]^q`
  (W `PLHandleFaces`), and `attachingFace_inter_outgoingFace`.

The disks are sup-norm cubes, as in W.
-/

@[expose] public section

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

/-! ### Bi-PL homeomorphisms of subsets -/

section PLHomeo

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- A **bi-PL homeomorphism** `X ≃ Y` of subsets of real vector spaces (W `PLHomeomorphism`). -/
structure PLHomeo (X : Set E) (Y : Set F) where
  /-- The underlying homeomorphism. -/
  homeo : X ≃ₜ Y
  /-- It is PL both ways. -/
  isPLEquiv : IsPLEquiv homeo

/-- The identity. -/
def PLHomeo.refl (X : Set E) : PLHomeo X X := ⟨Homeomorph.refl X, IsPLEquiv.refl X⟩

/-- The inverse. -/
def PLHomeo.symm {X : Set E} {Y : Set F} (h : PLHomeo X Y) : PLHomeo Y X :=
  ⟨h.homeo.symm, h.isPLEquiv.symm⟩

/-- The composite. -/
def PLHomeo.trans {X : Set E} {Y : Set F} {Z : Set G} (h : PLHomeo X Y) (k : PLHomeo Y Z) :
    PLHomeo X Z :=
  ⟨h.homeo.trans k.homeo, h.isPLEquiv.trans k.isPLEquiv⟩

end PLHomeo

/-! ### Collar models -/

/-- A **collar model** for a cut boundary (W `CollarModel.Model`).  The source is a region `N` with
boundary `∂N = A ∪ B` and seam `D = A ∩ B`.  A bi-PL chart carries `N` onto the target region `Nc`
and `∂N` onto `∂Nc`.  The compact boundary `∂Nc` is cut into a first face `A₀ ≅ A`, a wall
`W ≅ D × [0, 1]` and a last face `B₁ ≅ B`, with `A₀`, `B₁` disjoint.  The wall meets `A₀` in its
`0`-end and `B₁` in its `1`-end, and each seam point of `D` is sent to the corresponding end of the
wall by the charts of the two faces. -/
structure CollarModel {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (N bN A B D : Set E) (Nc bNc A₀ W B₁ : Set F) where
  source_boundary : bN ⊆ N
  source_cover : A ∪ B = bN
  source_seam : D = A ∩ B
  /-- The ambient chart of the region. -/
  ambientChart : PLHomeo N Nc
  boundary_mem : ∀ x : N, (x : E) ∈ bN ↔ (ambientChart.homeo x : F) ∈ bNc
  compact_boundary : IsCompact bNc
  target_boundary : bNc ⊆ Nc
  closed_first : IsClosed A₀
  closed_wall : IsClosed W
  closed_last : IsClosed B₁
  /-- The chart of the first face. -/
  firstChart : PLHomeo A A₀
  /-- The chart of the wall. -/
  wallChart : PLHomeo (D ×ˢ Icc (0 : ℝ) 1) W
  /-- The chart of the last face. -/
  lastChart : PLHomeo B B₁
  target_cover : A₀ ∪ W ∪ B₁ = bNc
  disjoint_faces : Disjoint A₀ B₁
  first_inter : A₀ ∩ W = (fun q : D ×ˢ Icc (0 : ℝ) 1 => (wallChart.homeo q : F)) ''
    {q | (q : E × ℝ).2 = 0}
  last_inter : B₁ ∩ W = (fun q : D ×ˢ Icc (0 : ℝ) 1 => (wallChart.homeo q : F)) ''
    {q | (q : E × ℝ).2 = 1}
  match_first : ∀ d : D,
    (firstChart.homeo ⟨d, (source_seam.subset d.2).1⟩ : F) =
      wallChart.homeo ⟨((d : E), 0), d.2, left_mem_Icc.2 zero_le_one⟩
  match_last : ∀ d : D,
    (lastChart.homeo ⟨d, (source_seam.subset d.2).2⟩ : F) =
      wallChart.homeo ⟨((d : E), 1), d.2, right_mem_Icc.2 zero_le_one⟩

/-! ### The standard handle -/

/-- The **standard handle** of index `p`: `[-1, 1]ᵖ × [-1, 1]^q` (W `handle`). -/
def handle (p q : ℕ) : Set ((Fin p → ℝ) × (Fin q → ℝ)) := closedDisk p ×ˢ closedDisk q

/-- The **attaching face** `∂[-1, 1]ᵖ × [-1, 1]^q` (W `attachingFace`). -/
def attachingFace (p q : ℕ) : Set ((Fin p → ℝ) × (Fin q → ℝ)) := diskBoundary p ×ˢ closedDisk q

/-- The **outgoing face** `[-1, 1]ᵖ × ∂[-1, 1]^q` (W `outgoingFace`). -/
def outgoingFace (p q : ℕ) : Set ((Fin p → ℝ) × (Fin q → ℝ)) := closedDisk p ×ˢ diskBoundary q

/-- The attaching and outgoing faces meet in the corner `∂[-1, 1]ᵖ × ∂[-1, 1]^q` (W
`face_intersection`). -/
theorem attachingFace_inter_outgoingFace (p q : ℕ) :
    attachingFace p q ∩ outgoingFace p q = diskBoundary p ×ˢ diskBoundary q := by
  ext x
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h =>
    ⟨⟨h.1, Metric.sphere_subset_closedBall h.2⟩, ⟨Metric.sphere_subset_closedBall h.1, h.2⟩⟩⟩

/-! ### Bi-PL homeomorphisms of subsets of realisations -/

variable {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- A map from a subset of `|Δ P|` to `|Δ Q|` is **PL**: in barycentric coordinates it agrees
with an ambient map that is PL on the coordinate image of its domain. -/
def IsPLRealMap {S : Set (OrdReal P)} (φ : S → OrdReal Q) : Prop :=
  ∃ f : (P → ℝ) → (Q → ℝ), TauCeti.IsPLOn f (coords '' S) ∧
    ∀ x : S, f (coords (x : OrdReal P)) = coords (φ x)

/-- A homeomorphism of subsets of two realisations that is **PL both ways**. -/
structure IsPLRealEquiv {S : Set (OrdReal P)} {S' : Set (OrdReal Q)} (φ : S ≃ₜ S') : Prop where
  pl : IsPLRealMap fun x => (φ x : OrdReal Q)
  pl_symm : IsPLRealMap fun y => (φ.symm y : OrdReal P)

lemma IsPLRealEquiv.symm {S : Set (OrdReal P)} {S' : Set (OrdReal Q)} {φ : S ≃ₜ S'}
    (h : IsPLRealEquiv φ) : IsPLRealEquiv φ.symm :=
  ⟨h.2, h.1⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A PL chart followed by the inverse of a PL chart onto the same set is PL. -/
theorem IsPLChart.isPLRealMap_trans_symm {S : Set (OrdReal P)} {S' : Set (OrdReal Q)}
    {Z : Set V} {φ : S ≃ₜ Z} {ψ : S' ≃ₜ Z} (hφ : IsPLChart S Z φ) (hψ : IsPLChart S' Z ψ) :
    IsPLRealMap fun x => ((φ.trans ψ.symm) x : OrdReal Q) := by
  obtain ⟨f, hf, hfφ⟩ := hφ.pl
  obtain ⟨g, hg, hgψ⟩ := hψ.pl_symm
  refine ⟨g ∘ f, hg.comp hf ?_, fun x => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hfφ ⟨x, hx⟩]; exact (φ ⟨x, hx⟩).2
  · simp only [Function.comp_apply, hfφ x, Homeomorph.trans_apply]
    exact hgψ (φ x)

/-- **A PL chart followed by the inverse of a PL chart onto the same set is bi-PL.** -/
theorem IsPLChart.trans_symm {S : Set (OrdReal P)} {S' : Set (OrdReal Q)} {Z : Set V}
    {φ : S ≃ₜ Z} {ψ : S' ≃ₜ Z} (hφ : IsPLChart S Z φ) (hψ : IsPLChart S' Z ψ) :
    IsPLRealEquiv (φ.trans ψ.symm) :=
  ⟨hφ.isPLRealMap_trans_symm hψ, hψ.isPLRealMap_trans_symm hφ⟩

end FCT.Geometry
