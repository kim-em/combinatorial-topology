module

public import FCT.Tangle.PointTower
public import FCT.Tangle.PointTangle
public import FCT.Tangle.FramingExistence
public import FCT.Tangle.CurveMorse

/-!
# Framing existence in dimension zero (Wei's thesis Conj 5.36, `m = 0`)

W's `FramingExistence.zero_dimensional`: every compact `0`-dimensional marking of the cube with
proper flat charts has a normalised framing.

* **The point tower frames `k` points** (`LSTower.normalizedFraming_pointTower`): the tower
  `Zig.pointTower n k` of `k` points in dimension `n + 1` is fibrewise open, normal and a `0`-CMD
  (FCT/Tangle/PointTower.lean), hence a `0`-tangle (`LSTower.isTangle_zero_of_isCMDmn`); it is
  boundary globular because its dimension is at most one
  (`LSTower.globular_of_dim_le_one_of_subsingleton`); and the chart of the ambient cube of
  Prop 3.34 (`STower.exists_closedDisk`) carries its realised marked set onto `k` points of the
  open cube (`LSTower.IsCMDmn.extMarkedImage_marked`).
* **The `m = 0` case of the conjecture** (`LSTower.framingExistence_zero`, W `zero_dimensional`):
  such a marking is a finite subset of the open cube
  (`EProperFlatCharts.finite_subset_openDisk_of_zero`), PL pair equivalent to the realised
  marked set of the point tower with as many points (`FCT.Geometry.plPairEquiv_of_ncard_eq`), and
  framings transport along PL pair equivalences (`LSTower.hasNormalizedFraming_iff_of_plPairEquiv`).

W places the points of its point tower at the prescribed positions; natively the tower is fixed
and the points are moved instead.

Row GE19 of `docs/ReferenceResults.md`.
-/

@[expose] public section

namespace FCT.Truss.LSTower

open Set FCT.Geometry STower STower.Completion

/-- **The point tower frames `k` points of the open cube** (compare W `point_tangle_framing`). -/
theorem normalizedFraming_pointTower (n k : ℕ) :
    ∃ M : Set (Fin (n + 1) → ℝ), M.Finite ∧ M ⊆ openDisk (n + 1) ∧ M.ncard = k ∧
      (Zig.pointTower n k).NormalizedFraming 0 M := by
  set A := Zig.pointTower n k
  have hA : A.tower.IsFibOpen := Zig.isFibOpen_pointTower n k
  have hc : A.IsCMDmn 0 := Zig.isCMDmn_pointTower n k
  obtain ⟨hEf, hEo, hEn⟩ := hc.extMarkedImage_marked
  obtain ⟨φ, hφ, hφo⟩ := exists_closedDisk A.tower hA
  set E := A.tower.completion.extMarkedImage (marked A.label)
  let f : ↥(univ : Set A.tower.completion.space) → Fin (n + 1) → ℝ := fun x => φ x
  have hf : Function.Injective f := fun x y h => φ.injective (Subtype.ext h)
  have hpre : (Subtype.val ⁻¹' E : Set ↥(univ : Set A.tower.completion.space)).ncard = E.ncard :=
    ncard_preimage_of_injective_subset_range Subtype.val_injective (by simp)
  refine ⟨f '' (Subtype.val ⁻¹' E), (hEf.preimage Subtype.val_injective.injOn).image f, ?_,
    ?_, ⟨hA, isTangle_zero_of_isCMDmn hA hc, Zig.isNormal_pointTower n k,
      boundaryGlobular_of_globular hA (globular_of_dim_le_one_of_subsingleton hc zero_le_one),
      ⟨φ, hφ, fun x => ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩⟩⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hφo x).1 (hEo hx)
  · rw [ncard_image_of_injective _ hf, hpre, hEn]
    exact Zig.ncard_marked_pointTower n k
  · rintro ⟨y, hy, hyx⟩
    rwa [← hf hyx]

/-- **Wei's thesis Conjecture 5.36 in dimension zero** (W `FramingExistence.zero_dimensional`):
every compact `0`-dimensional marking of the closed cube with proper flat charts has a normalised
framing. -/
theorem framingExistence_zero {n : ℕ} (hn : 0 < n) {M bM : Set (Fin n → ℝ)} (hM : IsCompact M)
    (h : EProperFlatCharts (closedDisk n) M (diskBoundary n) bM n 0) :
    HasNormalizedFraming n 0 M := by
  obtain ⟨-, hMf, hMd⟩ := h.finite_subset_openDisk_of_zero hM
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨M', hM'f, hM'd, hcard, hF⟩ := normalizedFraming_pointTower m M.ncard
  exact (hasNormalizedFraming_iff_of_plPairEquiv
    (plPairEquiv_of_ncard_eq hn hM'f hMf hM'd hMd hcard)).1 ⟨_, hF⟩

/-- **The `m = 0` case of framing existence** (W `zero_dimensional`), in the form of
`FramingExistence`. -/
theorem framingExistence_of_eq_zero : ∀ (n m : ℕ) (M bM : Set (Fin n → ℝ)), m = 0 → m < n →
    IsCompact M → EProperFlatCharts (closedDisk n) M (diskBoundary n) bM n m →
      HasNormalizedFraming n m M := by
  rintro n m M bM rfl hn hM h
  exact framingExistence_zero hn hM h

end FCT.Truss.LSTower
