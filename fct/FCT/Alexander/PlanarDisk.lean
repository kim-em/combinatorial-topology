module

public import FCT.Alexander.CircleArc
public import FCT.Alexander.Gluing

/-!
# PL disks in hyperplanes

The planar PL Schoenflies theorem moved into a hyperplane of `ℝⁿ⁺¹` (PLAN §5.2 W3, input to
steps 6–8, where the marked disk is a planar slice of a PL sphere in `ℝ³`).

* `PLHomeo.levelPrism t X`: the level `{t} × X` is bi-PL homeomorphic to `X` by dropping the first
  coordinate.
* `eq_prism_singleton_image_tail`: a subset of the level `{x₀ = t}` is the level over its
  projection.
* **Disks in levels** (`PLHomeo.exists_isPLDisk_level`): assuming `BallFilling n` (proved for
  `n = 2`, `ballFilling_two`), a PL sphere `γ ⊆ {x₀ = t}` of `ℝⁿ⁺¹` bounds a disk `D ⊆ {x₀ = t}`:
  a bi-PL chart of `D` onto `closedDisk n` carries exactly `γ` onto `diskBoundary n`.
* **Disks in hyperplanes** (`PLHomeo.exists_isPLDisk_image_level`): the same for `γ` in the image
  of a level under an affine automorphism of `ℝⁿ⁺¹`, that is, in any affine hyperplane.
* **Planar disks with a marked arc** (`PLHomeo.exists_isPLDisk_level_arc`, `n = 2`): the chart
  of the disk can also carry a given arc `α ⊆ γ` exactly onto the right side of the square
  (`PLHomeo.exists_isPLBallFilling_of_arc` in the level).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

variable {n : ℕ}

/-- **A level is a copy of its base.** Dropping the first coordinate is a bi-PL homeomorphism
`{t} × X ≅ X`. -/
noncomputable def PLHomeo.levelPrism (t : ℝ) (X : Set (Fin n → ℝ)) :
    PLHomeo (FCT.Geometry.prism {t} X) X :=
  PLHomeo.ofIsPLOn Fin.tail (levelMap t) (isPLOn_tail _) (isPLOn_levelMap t _)
    (fun _ hx => hx.2) (fun _ hy => levelMap_mem_prism rfl hy)
    (fun x hx => by rw [levelMap, ← mem_singleton_iff.1 hx.1, Fin.cons_self_tail])
    (fun y _ => Fin.tail_cons _ _)

theorem PLHomeo.levelPrism_apply (t : ℝ) (X : Set (Fin n → ℝ)) (x : FCT.Geometry.prism {t} X) :
    ((PLHomeo.levelPrism t X).homeo x : Fin n → ℝ) = Fin.tail (x : Fin (n + 1) → ℝ) := rfl

/-- A subset of the level `{x₀ = t}` is the level over its projection. -/
theorem eq_prism_singleton_image_tail {t : ℝ} {γ : Set (Fin (n + 1) → ℝ)}
    (hγ : ∀ x ∈ γ, x 0 = t) : γ = prism {t} (Fin.tail '' γ) := by
  ext x
  constructor
  · exact fun hx => ⟨hγ x hx, x, hx, rfl⟩
  · rintro ⟨hx0, x', hx', e⟩
    have : x = x' := by
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', e, mem_singleton_iff.1 hx0,
        hγ x' hx']
    exact this ▸ hx'

/-- Two points of a level with the same projection are equal. -/
theorem eq_of_tail_eq {t : ℝ} {x y : Fin (n + 1) → ℝ} (hx : x 0 = t) (hy : y 0 = t)
    (h : Fin.tail x = Fin.tail y) : x = y := by
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h, hx, hy]

/-- **PL disks in a level.** Assume `BallFilling n`. A subset `γ` of the level `{x₀ = t}` of
`ℝⁿ⁺¹` bi-PL homeomorphic to the cube boundary of `ℝⁿ` bounds a disk `D` in the level: `D` is the
level over a ball filling `B` of the projection `P` of `γ` (`γ = {t} × P`, `D = {t} × B`), and a
bi-PL chart of `D` onto `closedDisk n` carries exactly `γ` onto `diskBoundary n`. -/
theorem PLHomeo.exists_isPLDisk_level (hn : BallFilling n) {t : ℝ} {γ : Set (Fin (n + 1) → ℝ)}
    (hγ : ∀ x ∈ γ, x 0 = t) (φ : PLHomeo γ (diskBoundary n)) :
    ∃ P B, IsPLBallFilling n P B ∧ γ = FCT.Geometry.prism {t} P ∧ ∃ Ψ : PLHomeo (FCT.Geometry.prism {t} B) (closedDisk n),
      ∀ x : FCT.Geometry.prism {t} B, (Ψ.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔
        (x : Fin (n + 1) → ℝ) ∈ γ := by
  have hγP := eq_prism_singleton_image_tail hγ
  set P := Fin.tail '' γ
  obtain ⟨B, hB⟩ := hn ⟨((PLHomeo.levelPrism t P).symm.trans (PLHomeo.ofEq hγP.symm)).trans φ⟩
  obtain ⟨hBfr, Φ, hΦ⟩ := hB
  refine ⟨P, B, ⟨hBfr, Φ, hΦ⟩, hγP, (PLHomeo.levelPrism t B).trans Φ, fun x => ?_⟩
  change (Φ.homeo ⟨Fin.tail (x : Fin (n + 1) → ℝ), x.2.2⟩ : Fin n → ℝ) ∈ diskBoundary n ↔ _
  rw [hΦ, hγP]
  exact ⟨fun h => ⟨x.2.1, h⟩, fun h => h.2⟩

/-- **PL disks in hyperplanes.** Assume `BallFilling n`, and let `e` be an affine automorphism of
`ℝⁿ⁺¹`. A subset `γ` of the hyperplane `e '' {x₀ = t}` bi-PL homeomorphic to the cube boundary of
`ℝⁿ` bounds a disk `D` in the hyperplane: a bi-PL chart of `D` onto `closedDisk n` carries exactly
`γ` onto `diskBoundary n`. -/
theorem PLHomeo.exists_isPLDisk_image_level (hn : BallFilling n)
    (e : (Fin (n + 1) → ℝ) ≃ᴬ[ℝ] (Fin (n + 1) → ℝ)) {t : ℝ} {γ : Set (Fin (n + 1) → ℝ)}
    (hγ : ∀ x ∈ γ, e.symm x 0 = t) (φ : PLHomeo γ (diskBoundary n)) :
    ∃ D, γ ⊆ D ∧ (∀ x ∈ D, e.symm x 0 = t) ∧ ∃ Ψ : PLHomeo D (closedDisk n),
      ∀ x : D, (Ψ.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔ (x : Fin (n + 1) → ℝ) ∈ γ := by
  have hγ' : ∀ y ∈ e.symm '' γ, y 0 = t := by
    rintro _ ⟨x, hx, rfl⟩
    exact hγ x hx
  obtain ⟨P, B, hPB, hγP, Ψ, hΨ⟩ := ((PLHomeo.ofContinuousAffineEquiv e.symm γ).symm.trans
    φ).exists_isPLDisk_level hn hγ'
  have hmem : ∀ y, y ∈ e.symm '' γ ↔ e y ∈ γ := fun y => by
    rw [← e.symm_apply_apply y]
    exact (e.symm.injective.mem_set_image).trans (by rw [e.apply_symm_apply])
  refine ⟨e '' FCT.Geometry.prism {t} B, fun x hx => ?_, ?_,
    (PLHomeo.ofContinuousAffineEquiv e _).symm.trans Ψ, ?_⟩
  · have : e.symm x ∈ FCT.Geometry.prism {t} B := by
      have h := mem_image_of_mem e.symm hx
      rw [hγP] at h
      exact ⟨h.1, hPB.subset h.2⟩
    exact ⟨_, this, e.apply_symm_apply x⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [e.symm_apply_apply]
    exact hy.1
  · rintro ⟨_, y, hy, rfl⟩
    have h : (PLHomeo.ofContinuousAffineEquiv e (FCT.Geometry.prism {t} B)).homeo.symm
        ⟨e y, y, hy, rfl⟩ = ⟨y, hy⟩ :=
      (PLHomeo.ofContinuousAffineEquiv e _).homeo.symm_apply_apply ⟨y, hy⟩
    change (Ψ.homeo ((PLHomeo.ofContinuousAffineEquiv e _).homeo.symm ⟨e y, y, hy, rfl⟩) :
      Fin n → ℝ) ∈ diskBoundary n ↔ e y ∈ γ
    rw [h, hΨ, ← hmem]

/-- **Planar PL disks in a level, with a marked arc.** Let `γ ⊆ {x₀ = t}` in `ℝ³` be bi-PL
homeomorphic to the square boundary, and `α ⊆ γ` an arc (compact, preconnected, with two points,
not all of `γ`). Then `γ` bounds a disk `{t} × B` in the level, with a bi-PL chart onto the closed
square carrying exactly `γ` onto the square boundary and exactly `α` onto the right side
`squareLoop '' [0, 2]`. -/
theorem PLHomeo.exists_isPLDisk_level_arc {t : ℝ} {γ α : Set (Fin 3 → ℝ)}
    (hγ : ∀ x ∈ γ, x 0 = t) (φ : PLHomeo γ (diskBoundary 2)) (hαγ : α ⊆ γ) (hc : IsCompact α)
    (hp : IsPreconnected α) (hnt : α.Nontrivial) (hne : α ≠ γ) :
    ∃ B, γ ⊆ FCT.Geometry.prism {t} B ∧ ∃ Ψ : PLHomeo (FCT.Geometry.prism {t} B) (closedDisk 2),
      (∀ x, (Ψ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (x : Fin 3 → ℝ) ∈ γ) ∧
      ∀ x, (Ψ.homeo x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 2 ↔ (x : Fin 3 → ℝ) ∈ α := by
  have hγP := eq_prism_singleton_image_tail hγ
  set P := Fin.tail '' γ
  have hinj : InjOn (Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) γ := fun x hx y hy h =>
    eq_of_tail_eq (hγ x hx) (hγ y hy) h
  have htail : Continuous (Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) :=
    continuousOn_univ.1 (isPLOn_tail univ).continuousOn
  have hmem : ∀ x : Fin 3 → ℝ, x 0 = t →
      ((Fin.tail x : Fin 2 → ℝ) ∈ (Fin.tail '' α : Set (Fin 2 → ℝ)) ↔ x ∈ α) := fun x hx => by
    constructor
    · rintro ⟨a, ha, e⟩
      rw [eq_of_tail_eq hx (hγ a (hαγ ha)) e.symm]
      exact ha
    · exact fun h => ⟨x, h, rfl⟩
  have hne' : Fin.tail '' α ≠ P := fun h => hne (Subset.antisymm hαγ fun x hx => by
    have : (Fin.tail x : Fin 2 → ℝ) ∈ (Fin.tail '' α : Set (Fin 2 → ℝ)) := h ▸ mem_image_of_mem _ hx
    exact (hmem x (hγ x hx)).1 this)
  obtain ⟨B, hB, Φ, hΦ, hΦα⟩ :=
    (((PLHomeo.levelPrism t P).symm.trans (PLHomeo.ofEq hγP.symm)).trans
      φ).exists_isPLBallFilling_of_arc (image_mono hαγ) (hc.image htail)
      (hp.image _ htail.continuousOn) (hnt.image (hinj.mono hαγ)) hne'
  have hPB : P ⊆ B := IsPLBallFilling.subset ⟨hB, Φ, hΦ⟩
  refine ⟨B, fun x hx => ⟨hγ x hx, hPB ⟨x, hx, rfl⟩⟩, (PLHomeo.levelPrism t B).trans Φ,
    fun x => ?_, fun x => ?_⟩
  · change (Φ.homeo ⟨Fin.tail (x : Fin 3 → ℝ), x.2.2⟩ : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ _
    rw [hΦ, hγP]
    exact ⟨fun h => ⟨x.2.1, h⟩, fun h => h.2⟩
  · change (Φ.homeo ⟨Fin.tail (x : Fin 3 → ℝ), x.2.2⟩ : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 2 ↔ _
    rw [hΦα]
    exact hmem x (mem_singleton_iff.1 x.2.1)

end FCT.Geometry
