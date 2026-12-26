module

public import FCT.Alexander.StandardDisk

/-!
# Cancelling a ball attached along a boundary disk, given a collar

The recombination step of the height induction of the native Alexander theorem (PLAN §5.2 W3,
step 10) has two cases (Hatcher, *Notes on Basic 3-Manifold Topology*, proof of Theorem 1.1). In
the first, the two compressed spheres bound balls on opposite sides of the compressing disk, and
the ball of the original sphere is their union (`IsPLBallFilling.union`). In the second, one ball
`W` lies in the other, `M ∪ W`, and meets the closure `M` of the difference in a disk `Δ` of both
boundaries; then `M` must be shown to be a ball. This is Hatcher's Lemma 1.3: attaching a ball
along a disk in the boundary does not change a 3-manifold.

Hatcher's proof absorbs `W` into a collar of `Δ` in `M`. This file proves that reduction:

* **`exists_plHomeo_of_collar`**: let `M ∪ W` be bi-PL homeomorphic to the cube, `W` a filling of
  `S₂ ⊇ Δ`, and `Q ⊆ M` a **collar ball** of `Δ`: a filling of `SQ ⊇ Δ ∪ F` with `Q ∩ W = Δ`, whose
  frontier in `M` is a PL disk `F` meeting `Δ` only in the rim of `Δ`. Precisely, `M = R ∪ Q` with
  `R ∩ Q = F`, `R` polyhedral and `R ∩ W ⊆ F`. Then `M` is bi-PL homeomorphic to the cube, and it
  fills its frontier (`isPLBallFilling_frontier_of_collar`).

The proof glues `Q ∪ W` (a ball, `IsPLBallFilling.union`) onto `Q` fixing `F`: both have filling
charts carrying `F` onto the top face (`IsPLBallFilling.exists_chart_top`), made to agree on `F`
by the prism adjustment (`PLHomeo.adjust`); the identity of `R` is pasted on (`PLHomeo.glue`).
The existence of the collar ball is not proved here.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-- The cube `closedDisk 3` as the prism `[-1, 1] × closedDisk 2`. -/
noncomputable def cubePrism :
    PLHomeo (closedDisk 3) (FCT.Geometry.prism (Icc (-1 : ℝ) 1) (closedDisk 2)) :=
  PLHomeo.ofEq (closedDisk_succ_eq_prism (n := 2))

theorem isPolyhedralSet_closedDisk_three : IsPolyhedralSet (closedDisk 3) := by
  rw [closedDisk_succ_eq_prism (n := 2)]
  exact isPolyhedralSet_prism_Icc_closedDisk (-1) 1

/-- A filling of a set in `ℝ³` is a compact polyhedral set. -/
theorem IsPLBallFilling.isPolyhedralSet {S B : Set (Fin 3 → ℝ)} (h : IsPLBallFilling 3 S B) :
    IsPolyhedralSet B := by
  obtain ⟨-, f, -⟩ := h
  exact (f.symm.isPolyhedralSet isPolyhedralSet_closedDisk_three (isCompact_closedDisk 3)).1

/-- **Cancellation from a collar ball (PL form of Hatcher's Lemma 1.3).** Let `M ∪ W` be
bi-PL homeomorphic to the cube, `W` a filling of `S₂`, and `Δ ⊆ S₂` a PL disk with chart `dΔ`.
Let `Q` be a filling of `SQ` with `Δ ⊆ SQ` and `Q ∩ W = Δ`, and `F ⊆ SQ` a PL disk meeting `Δ` only
in the rim of `dΔ`, with `M = R ∪ Q`, `R ∩ Q = F`, `R ∩ W ⊆ F` and `R` polyhedral (`Q` is a collar
of `Δ` in `M`, and `F` its frontier in `M`). Then `M` is bi-PL homeomorphic to the cube. -/
theorem exists_plHomeo_of_collar {M W Q R Δ F S₂ SQ : Set (Fin 3 → ℝ)}
    (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3))) (hW : IsPLBallFilling 3 S₂ W)
    (hQ : IsPLBallFilling 3 SQ Q) (dΔ : PLHomeo Δ (closedDisk 2)) (dF : PLHomeo F (closedDisk 2))
    (hΔW : Δ ⊆ S₂) (hΔQ : Δ ⊆ SQ) (hFQ : F ⊆ SQ) (hΔF : Δ ∩ F ⊆ chartRim dΔ)
    (hQW : Q ∩ W = Δ) (hRQ : R ∪ Q = M) (hRQF : R ∩ Q = F) (hRW : R ∩ W ⊆ F)
    (hR : IsPolyhedralSet R) :
    Nonempty (PLHomeo M (closedDisk 3)) := by
  -- `Q ∪ W` is a ball, with `F` in its boundary
  have hN := hQ.union hW dΔ hΔQ hΔW hQW
  have hFN : F ⊆ (SQ ∪ S₂) \ (Δ \ chartRim dΔ) := fun x hx =>
    ⟨Or.inl (hFQ hx), fun ⟨hxΔ, hxr⟩ => hxr (hΔF ⟨hxΔ, hx⟩)⟩
  obtain ⟨ΦN, -, hTN, -⟩ := hN.exists_chart_top dF hFN
  obtain ⟨ΦQ, -, hTQ, -⟩ := hQ.exists_chart_top dF hFQ
  have hFQ' : F ⊆ Q := hFQ.trans hQ.subset
  have hFN' : F ⊆ Q ∪ W := hFQ'.trans subset_union_left
  have ht : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the two charts, made to agree on `F`
  set χQ := ΦQ.trans cubePrism with hχQ
  set χN := ΦN.trans cubePrism with hχN
  have hTQ' : ∀ x : Q, (χQ.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) ↔
      (x : Fin 3 → ℝ) ∈ F := hTQ
  have hTN' : ∀ x : (Q ∪ W : Set (Fin 3 → ℝ)),
      (χN.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) ↔ (x : Fin 3 → ℝ) ∈ F :=
    hTN
  set χ := χQ.adjust χN hTQ' hTN' hFQ' hFN' ht ht with hχ
  set Ψ : PLHomeo (Q ∪ W : Set (Fin 3 → ℝ)) Q := χ.trans χQ.symm with hΨdef
  have hΨ : ∀ x (hx : x ∈ Q ∪ W), x ∈ F → (Ψ.homeo ⟨x, hx⟩ : Fin 3 → ℝ) = x := by
    intro x hx hxF
    have e : χ.homeo ⟨x, hx⟩ = χQ.homeo ⟨x, hFQ' hxF⟩ :=
      Subtype.ext (PLHomeo.adjust_apply_of_mem χQ χN x (hFQ' hxF) hx hxF)
    change ((χQ.homeo.symm) (χ.homeo ⟨x, hx⟩) : Fin 3 → ℝ) = x
    rw [e, Homeomorph.symm_apply_apply]
  -- paste the identity of `R`
  have hQp := hQ.isPolyhedralSet
  have hWp := hW.isPolyhedralSet
  have hag : ∀ x (h₁ : x ∈ R) (h₂ : x ∈ Q ∪ W),
      ((PLHomeo.refl R).homeo ⟨x, h₁⟩ : Fin 3 → ℝ) = Ψ.homeo ⟨x, h₂⟩ := by
    intro x h₁ h₂
    have hxF : x ∈ F := by
      rcases h₂ with hq | hw
      · exact hRQF ▸ ⟨h₁, hq⟩
      · exact hRW ⟨h₁, hw⟩
    rw [hΨ x h₂ hxF]
    rfl
  have G := (PLHomeo.refl R).glue Ψ hR (hQp.union hWp) hR hQp hag
    (fun y h₁ hy => Or.inl (show ((PLHomeo.refl R).homeo.symm ⟨y, h₁⟩ : Fin 3 → ℝ) ∈ Q from hy))
  have e₁ : M = R ∪ Q := hRQ.symm
  have e₂ : R ∪ (Q ∪ W) = M ∪ W := by rw [← union_assoc, hRQ]
  exact ⟨((PLHomeo.ofEq e₁).trans G.symm).trans ((PLHomeo.ofEq e₂).trans hB.some)⟩

/-- **Cancellation from a collar ball, as a filling.** In the situation of
`exists_plHomeo_of_collar`, `M` fills its frontier. -/
theorem isPLBallFilling_frontier_of_collar {M W Q R Δ F S₂ SQ : Set (Fin 3 → ℝ)}
    (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3))) (hW : IsPLBallFilling 3 S₂ W)
    (hQ : IsPLBallFilling 3 SQ Q) (dΔ : PLHomeo Δ (closedDisk 2)) (dF : PLHomeo F (closedDisk 2))
    (hΔW : Δ ⊆ S₂) (hΔQ : Δ ⊆ SQ) (hFQ : F ⊆ SQ) (hΔF : Δ ∩ F ⊆ chartRim dΔ)
    (hQW : Q ∩ W = Δ) (hRQ : R ∪ Q = M) (hRQF : R ∩ Q = F) (hRW : R ∩ W ⊆ F)
    (hR : IsPolyhedralSet R) :
    IsPLBallFilling 3 (frontier M) M :=
  (exists_plHomeo_of_collar hB hW hQ dΔ dF hΔW hΔQ hFQ hΔF hQW hRQ hRQF hRW
    hR).some.isPLBallFilling_frontier

end FCT.Geometry
