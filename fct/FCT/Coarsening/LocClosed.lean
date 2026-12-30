module

public import FCT.Coarsening.HauptCounter
public import FCT.Coarsening.PLCyl

/-!
# Locally closed supports

Infrastructure for the flat framed Hauptvermutung for locally closed supports
(`NMesh.FlatFramedHauptvermutungLocClosed`).

* **`isLocallyClosed_of_locallyCompactSpace`**: a locally compact subspace of a Hausdorff space is
  locally closed (the converse of Mathlib's `IsLocallyClosed.locallyCompactSpace`).
* **`exists_isCompact_inter_closedBall_of_isLocallyClosed`**: near each of its points, a locally
  closed subset of `ℝᵏ` meets small closed balls in compact sets, equal to the traces of its
  closure.
* **`NMesh.FramedHomeo.isLocallyClosed_iff`**: a framed homeomorphism `Z → W` carries locally
  closed stages to locally closed stages.
* **`NMesh.isLocallyClosed_of_succ`**: for the support of a bundle mesh, if the stage `k + 1` is
  locally closed, so is the stage `k`.  Over a point `x` of `Z k` take a point `(x, a)` of
  `Z (k + 1)` with `a` the midpoint of the fibre (or its only point); since the bounds of the
  fibres are continuous, the fibres over points `y` near `x` have points near `a`, so `Z k` is
  near `x` the projection of a compact neighbourhood of `(x, a)` in `Z (k + 1)`.
* **`NMesh.isLocallyClosed_of_top`**: a locally closed top stage makes every stage locally closed,
  and **`NMesh.FlatFramedHauptvermutungLocClosed.of_top`**: the locally closed Hauptvermutung
  needs local closedness of the top stage only.
* **`isPLOn_of_locallyFinite_isPLOn`**: a map that is piecewise linear on the parts of a set cut
  by a family of convex polyhedra, locally finite along the set, is piecewise linear on the set.
* **`PLLocFin.exists_shellCover`**: a locally closed subset of `ℝᵏ` is covered by compact convex
  polyhedra (dyadic cubes `PLLocFin.cube`, of side comparable to the distance to the frontier
  `closure Z \ Z`) that miss the frontier, locally finitely at the points of the set.  So
  **`PLLocFin.isPLOn_of_isPLOn_inter_isCompact`**: piecewise linearity on a locally closed set can
  be checked on its compact pieces `Z ∩ P`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric

namespace FCT.Mesh

/-! ### Locally compact subspaces -/

/-- **A locally compact subspace of a Hausdorff space is locally closed.** -/
theorem isLocallyClosed_of_locallyCompactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} [LocallyCompactSpace s] : IsLocallyClosed s := by
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro x hx
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : s)
  have hKc' : IsCompact ((↑) '' K : Set X) := hKc.image continuous_subtypeVal
  rw [mem_nhds_subtype_iff_nhdsWithin] at hK
  obtain ⟨U, hU, hUK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hK
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  rw [isLocallyClosedAt_iff_exists_inter_closure_subset]
  refine ⟨V, hVo.mem_nhds hxV, fun y hy ↦ ?_⟩
  have hsub : V ∩ s ⊆ (↑) '' K := fun z hz ↦ hUK ⟨hVU hz.1, hz.2⟩
  have hy' : y ∈ closure (V ∩ s) := hVo.inter_closure hy
  have := closure_minimal hsub hKc'.isClosed hy'
  obtain ⟨z, -, rfl⟩ := this
  exact z.2

/-- **Compact local pieces**: near each of its points, a locally closed subset of a proper metric
space meets small closed balls in compact sets. -/
theorem exists_isCompact_inter_closedBall_of_isLocallyClosed {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {s : Set X} (hs : IsLocallyClosed s) {x : X} (hx : x ∈ s) :
    ∃ r > 0, IsCompact (s ∩ closedBall x r) ∧ s ∩ closedBall x r = closure s ∩ closedBall x r := by
  obtain ⟨U, hU, hUs⟩ :=
    isLocallyClosedAt_iff_exists_inter_closure_subset.1 (hs.isLocallyClosedAt hx)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have he : s ∩ closedBall x r = closure s ∩ closedBall x r :=
    Subset.antisymm (inter_subset_inter_left _ subset_closure)
      fun y hy ↦ ⟨hUs ⟨hrU hy.2, hy.1⟩, hy.2⟩
  refine ⟨r, hr, ?_, he⟩
  rw [he]
  exact (isCompact_closedBall x r).of_isClosed_subset (isClosed_closure.inter isClosed_closedBall)
    inter_subset_right

namespace NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Framed homeomorphisms keep local closedness** of the stages. -/
theorem FramedHomeo.isLocallyClosed_iff (E : FramedHomeo Z W) (k : Fin (n + 1)) :
    IsLocallyClosed (Z k) ↔ IsLocallyClosed (W k) := by
  constructor
  · intro h
    have := h.locallyCompactSpace
    have : LocallyCompactSpace (W k) := (E.e k).symm.isClosedEmbedding.locallyCompactSpace
    exact isLocallyClosed_of_locallyCompactSpace
  · intro h
    have := h.locallyCompactSpace
    have : LocallyCompactSpace (Z k) := (E.e k).isClosedEmbedding.locallyCompactSpace
    exact isLocallyClosed_of_locallyCompactSpace

/-! ### Local closedness descends along the stages -/

lemma dist_snoc_le {k : ℕ} {x y : Fin k → ℝ} {a t r : ℝ} (hxy : dist y x ≤ r) (hat : dist t a ≤ r) :
    dist (Fin.snoc y t : Fin (k + 1) → ℝ) (Fin.snoc x a) ≤ r := by
  refine (dist_pi_le_iff (dist_nonneg.trans hat)).2 fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hat
  · simpa using (dist_le_pi_dist y x j).trans hxy

/-- **Local closedness descends along the stages** of the support of a bundle mesh: if the stage
`k + 1` is locally closed, so is the stage `k`. -/
theorem isLocallyClosed_of_succ {M : NMesh n} (hM : M.IsBundleTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) (k : ℕ) (hk : k < n)
    (h : IsLocallyClosed (Z ⟨k + 1, by omega⟩)) : IsLocallyClosed (Z ⟨k, by omega⟩) := by
  have hb := (fibBdd_of_mem hM hMZ) k hk
  set Φ := wfib Z k hk
  set L := fun v ↦ sInf (Φ v)
  set H := fun v ↦ sSup (Φ v)
  have hne : ∀ v : Fin k → ℝ, v ∈ Z ⟨k, by omega⟩ → (Φ v).Nonempty := fun v hv ↦ by
    obtain ⟨a, ha⟩ := (M.mem_iff_exists_snoc hk () v).1 ((hMZ ⟨k, by omega⟩ v).2 hv)
    exact ⟨a, (hMZ ⟨k + 1, by omega⟩ _).1 ha⟩
  have hoc : ∀ v, (Φ v).OrdConnected := fun v ↦ by
    have : Φ v = M.flatFib k ((), v) := by
      ext a
      exact (hMZ ⟨k + 1, by omega⟩ _).symm
    rw [this]
    exact M.ordConnected_flatFib k _
  have hbetween : ∀ v : Fin k → ℝ, v ∈ Z ⟨k, by omega⟩ → ∀ a, L v < a → a < H v → a ∈ Φ v := by
    intro v hv a h1 h2
    obtain ⟨t₁, ht₁, h₁⟩ := exists_lt_of_csInf_lt (hne v hv) h1
    obtain ⟨t₂, ht₂, h₂⟩ := exists_lt_of_lt_csSup (hne v hv) h2
    exact (hoc v).out ht₁ ht₂ ⟨h₁.le, h₂.le⟩
  have hLe : ∀ v : Fin k → ℝ, v ∈ Z ⟨k, by omega⟩ → ∀ t ∈ Φ v, L v ≤ t ∧ t ≤ H v := fun v hv t ht ↦
    ⟨csInf_le (hb.1 v hv).1 ht, le_csSup (hb.1 v hv).2 ht⟩
  have hctL := hb.2.1
  have hctH := hb.2.2
  -- near `x`, the fibres have points near a fixed point `a` of the fibre over `x`
  have hA : ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∃ a ∈ Φ x, ∀ ε > 0, ∃ δ > 0,
      ∀ y : Fin k → ℝ, y ∈ Z ⟨k, by omega⟩ → dist y x < δ → ∃ t ∈ Φ y, dist t a < ε := fun x hx ↦ by
    have hLH : L x ≤ H x := by
      obtain ⟨t, ht⟩ := hne x hx
      exact (hLe x hx t ht).1.trans (hLe x hx t ht).2
    rcases hLH.lt_or_eq with hlt | heq
    · set a := (L x + H x) / 2
      have h1 : L x < a := by simp only [a]; linarith
      have h2 : a < H x := by simp only [a]; linarith
      refine ⟨a, hbetween x hx a h1 h2, fun ε hε ↦ ?_⟩
      have hL := Metric.continuousWithinAt_iff.1 (hctL x hx) (a - L x) (by linarith)
      have hH := Metric.continuousWithinAt_iff.1 (hctH x hx) (H x - a) (by linarith)
      obtain ⟨δ₁, hδ₁, hL⟩ := hL
      obtain ⟨δ₂, hδ₂, hH⟩ := hH
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyx ↦ ⟨a, ?_, by rw [dist_self]; exact hε⟩⟩
      have e₁ := hL hy (hyx.trans_le (min_le_left _ _))
      have e₂ := hH hy (hyx.trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at e₁ e₂
      exact hbetween y hy a (by linarith) (by linarith)
    · obtain ⟨a, ha⟩ := hne x hx
      have hLa : L x = a := le_antisymm (hLe x hx a ha).1 (heq ▸ (hLe x hx a ha).2)
      have hHa : H x = a := heq.symm.trans hLa
      refine ⟨a, ha, fun ε hε ↦ ?_⟩
      obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.1 (hctL x hx) ε hε
      obtain ⟨δ₂, hδ₂, hH⟩ := Metric.continuousWithinAt_iff.1 (hctH x hx) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyx ↦ ?_⟩
      obtain ⟨t, ht⟩ := hne y hy
      refine ⟨t, ht, ?_⟩
      have e₁ := hL hy (hyx.trans_le (min_le_left _ _))
      have e₂ := hH hy (hyx.trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at e₁ e₂
      have := hLe y hy t ht
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hproj : Continuous (Fin.init : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
    continuous_pi fun i ↦ continuous_apply _
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro x hx
  obtain ⟨a, ha, hδ⟩ := hA x hx
  have hp : (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := ha
  obtain ⟨U, hU, hUs⟩ :=
    isLocallyClosedAt_iff_exists_inter_closure_subset.1 (h.isLocallyClosedAt hp)
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set K := closedBall (Fin.snoc x a : Fin (k + 1) → ℝ) ε
  set C := closure (Z ⟨k + 1, by omega⟩ ∩ K)
  have hCZ : C ⊆ Z ⟨k + 1, by omega⟩ := fun q hq ↦ by
    have h1 := closure_inter_subset_inter_closure _ _ hq
    rw [isClosed_closedBall.closure_eq] at h1
    exact hUs ⟨hεU h1.2, h1.1⟩
  have hCc : IsCompact C :=
    (isCompact_closedBall _ ε).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_closedBall)
  have hIc : IsClosed (Fin.init '' C) := (hCc.image hproj).isClosed
  have hIZ : Fin.init '' C ⊆ Z ⟨k, by omega⟩ := by
    rintro _ ⟨q, hq, rfl⟩
    exact projClosed_of_mem hMZ k hk q (hCZ hq)
  obtain ⟨δ, hδ0, hδ⟩ := hδ ε hε
  rw [isLocallyClosedAt_iff_exists_inter_closure_subset]
  refine ⟨ball x (min δ ε), ball_mem_nhds x (lt_min hδ0 hε), fun y hy ↦ ?_⟩
  have hsub : ball x (min δ ε) ∩ Z ⟨k, by omega⟩ ⊆ Fin.init '' C := fun y' hy' ↦ by
    have hy'x : dist y' x < min δ ε := hy'.1
    obtain ⟨t, ht, hta⟩ := hδ y' hy'.2 (hy'x.trans_le (min_le_left _ _))
    refine ⟨Fin.snoc y' t, subset_closure ⟨ht, ?_⟩, Fin.init_snoc _ _⟩
    exact dist_snoc_le (hy'x.trans_le (min_le_right _ _)).le hta.le
  exact hIZ (closure_minimal hsub hIc (isOpen_ball.inter_closure hy))

/-- **A locally closed top stage makes every stage locally closed** (supports of bundle
meshes). -/
theorem isLocallyClosed_of_top {M : NMesh n} (hM : M.IsBundleTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (h : IsLocallyClosed (Z (Fin.last n))) (k : Fin (n + 1)) : IsLocallyClosed (Z k) := by
  have key : ∀ m (hm : m ≤ n), IsLocallyClosed (Z ⟨n - m, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; exact h
    | succ m ih =>
      intro hm
      have e : (⟨n - (m + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - m, by omega⟩ :=
        Fin.ext (by simp only; omega)
      refine isLocallyClosed_of_succ hM hMZ (n - (m + 1)) (by omega) ?_
      rw [e]
      exact ih (by omega)
  have e : k = ⟨n - (n - k.1), by omega⟩ := Fin.ext (by simp only; omega)
  rw [e]
  exact key _ (by omega)

/-- **The locally closed Hauptvermutung needs local closedness of the top stage only.** -/
theorem FlatFramedHauptvermutungLocClosed.of_top (h : FlatFramedHauptvermutungLocClosed n)
    (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last n) → I)
    (g : W (Fin.last n) → I) (hf : IsPLStrat f) (hg : IsPLStrat g)
    (hM : ∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f)
    (hN : ∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g)
    (hZ : IsLocallyClosed (Z (Fin.last n))) (E : FramedHomeo Z W)
    (hE : ∀ z, g (E.e _ z) = f z) :
    ∃ E' : FramedHomeo Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z := by
  obtain ⟨M, hMB, hMR⟩ := hM
  exact h Z W I f g hf hg ⟨M, hMB, hMR⟩ hN (isLocallyClosed_of_top hMB hMR.supp hZ) E hE

end NMesh

/-! ### Locally finite gluing of piecewise linear maps -/

section Glue

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {f : E → F} {s : Set E}

/-- Near a point of `s`, a map piecewise linear on the part of `s` in a convex polyhedron is
piecewise affine on that part. -/
lemma exists_nhds_isPiecewiseAffineOn {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hf : TauCeti.IsPLOn f (s ∩ P)) {x : E} (hx : x ∈ s) :
    ∃ U ∈ 𝓝 x, TauCeti.IsPiecewiseAffineOn f (s ∩ P ∩ U) := by
  by_cases hxP : x ∈ P
  · obtain ⟨V, hV, hpa⟩ := TauCeti.isPLOn_iff.1 hf x ⟨hx, hxP⟩
    obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
    exact ⟨U, hU, hpa.mono fun y hy ↦ hUV ⟨hy.2, hy.1⟩⟩
  · refine ⟨Pᶜ, hP.isClosed.isOpen_compl.mem_nhds hxP, ?_⟩
    exact ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ E (f x)) ∅).congr fun _ h ↦ h.elim).mono
      fun y hy ↦ hy.2 hy.1.2

/-- **Locally finite gluing**: a map that is piecewise linear on the parts of `s` cut by a family
of convex polyhedra covering `s`, locally finite along `s`, is piecewise linear on `s`. -/
theorem isPLOn_of_locallyFinite_isPLOn {ι : Type*} {P : ι → Set E}
    (hP : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    (hlf : ∀ x ∈ s, ∃ U ∈ 𝓝 x, {i | (P i ∩ U).Nonempty}.Finite) (hcov : s ⊆ ⋃ i, P i)
    (hf : ∀ i, TauCeti.IsPLOn f (s ∩ P i)) : TauCeti.IsPLOn f s := by
  rw [TauCeti.isPLOn_iff]
  intro x hx
  obtain ⟨U, hU, hfin⟩ := hlf x hx
  set J := {i | (P i ∩ U).Nonempty}
  have : Finite J := hfin.to_subtype
  choose V hV hpa using fun i : J ↦ exists_nhds_isPiecewiseAffineOn (hP i) (hf i) hx
  have hW : U ∩ ⋂ i : J, V i ∈ 𝓝 x := inter_mem hU (iInter_mem.2 hV)
  choose m C A hC hcovi heq using fun i : J ↦ TauCeti.isPiecewiseAffineOn_iff.1 (hpa i)
  refine ⟨s ∩ (U ∩ ⋂ i : J, V i), inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hW),
    TauCeti.isPiecewiseAffineOn_of_finite (ι := Σ i : J, Fin (m i))
      (C := fun p ↦ C p.1 p.2 ∩ P p.1) (A := fun p ↦ A p.1 p.2)
      (fun p ↦ (hC p.1 p.2).inter (hP p.1)) ?_ ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy.1)
    have hiJ : i ∈ J := ⟨y, hi, hy.2.1⟩
    have hyV : y ∈ s ∩ P i ∩ V ⟨i, hiJ⟩ := ⟨⟨hy.1, hi⟩, mem_iInter.1 hy.2.2 ⟨i, hiJ⟩⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcovi ⟨i, hiJ⟩ hyV)
    exact mem_iUnion.2 ⟨⟨⟨i, hiJ⟩, l⟩, hl, hi⟩
  · rintro ⟨i, l⟩ y ⟨hy, hyC, hyP⟩
    exact heq i l ⟨⟨⟨hy.1, hyP⟩, mem_iInter.1 hy.2.2 i⟩, hyC⟩

end Glue

/-! ### Shell covers of locally closed sets -/

namespace PLLocFin

/-- The closed dyadic cube of side `2⁻¹ ^ (j + 2)` with lower corner `m • 2⁻¹ ^ (j + 2)`. -/
def cube {k : ℕ} (j : ℕ) (m : Fin k → ℤ) : Set (Fin k → ℝ) :=
  Set.pi univ fun i ↦ Icc (m i * (2⁻¹ : ℝ) ^ (j + 2)) ((m i + 1) * (2⁻¹ : ℝ) ^ (j + 2))

lemma dist_le_of_mem_cube {k j : ℕ} {m : Fin k → ℤ} {x y : Fin k → ℝ} (hx : x ∈ cube j m)
    (hy : y ∈ cube j m) : dist x y ≤ (2⁻¹ : ℝ) ^ (j + 2) := by
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  obtain ⟨hx1, hx2⟩ : (m i : ℝ) * (2⁻¹ : ℝ) ^ (j + 2) ≤ x i ∧
      x i ≤ ((m i : ℝ) + 1) * (2⁻¹ : ℝ) ^ (j + 2) := hx i (mem_univ _)
  obtain ⟨hy1, hy2⟩ : (m i : ℝ) * (2⁻¹ : ℝ) ^ (j + 2) ≤ y i ∧
      y i ≤ ((m i : ℝ) + 1) * (2⁻¹ : ℝ) ^ (j + 2) := hy i (mem_univ _)
  rw [add_mul, one_mul] at hx2 hy2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

lemma mem_cube_floor {k : ℕ} (j : ℕ) (x : Fin k → ℝ) :
    x ∈ cube j (fun i ↦ ⌊x i / (2⁻¹ : ℝ) ^ (j + 2)⌋) := by
  intro i _
  have hs : (0 : ℝ) < (2⁻¹ : ℝ) ^ (j + 2) := by positivity
  constructor
  · have := Int.floor_le (x i / (2⁻¹ : ℝ) ^ (j + 2))
    rwa [le_div_iff₀ hs] at this
  · have := (Int.lt_floor_add_one (x i / (2⁻¹ : ℝ) ^ (j + 2))).le
    rwa [div_le_iff₀ hs] at this

/-- Finitely many cubes of one size meet a unit ball. -/
lemma finite_cube_inter_ball {k : ℕ} (j : ℕ) (z : Fin k → ℝ) :
    {m : Fin k → ℤ | (cube j m ∩ ball z 1).Nonempty}.Finite := by
  set s : ℝ := (2⁻¹ : ℝ) ^ (j + 2)
  have hs : 0 < s := by positivity
  set N : Fin k → ℤ := fun i ↦ ⌈(|z i| + 1) / s⌉ + 1
  refine (Set.Finite.pi (t := fun i ↦ Icc (-N i) (N i)) fun i ↦ finite_Icc _ _).subset ?_
  rintro m ⟨y, hyQ, hyz⟩ i -
  obtain ⟨hy1, hy2⟩ : (m i : ℝ) * s ≤ y i ∧ y i ≤ ((m i : ℝ) + 1) * s := hyQ i (mem_univ _)
  have hyz' : |y i - z i| < 1 := by
    have := (dist_le_pi_dist y z i).trans_lt (mem_ball.1 hyz)
    rwa [Real.dist_eq] at this
  rw [abs_lt] at hyz'
  have hzi := le_abs_self (z i)
  have hzi' := neg_abs_le (z i)
  have hc : (|z i| + 1) / s ≤ (⌈(|z i| + 1) / s⌉ : ℝ) := Int.le_ceil _
  have h1 : (m i : ℝ) ≤ (|z i| + 1) / s := by
    rw [le_div_iff₀ hs]; linarith
  have h2 : (-(|z i| + 1)) / s ≤ (m i : ℝ) + 1 := by
    rw [div_le_iff₀ hs]; linarith
  have h2' := neg_div s (|z i| + 1)
  constructor
  · have : (-(N i) : ℝ) ≤ m i := by simp only [N]; push_cast; linarith
    exact_mod_cast this
  · have : (m i : ℝ) ≤ N i := by simp only [N]; push_cast; linarith
    exact_mod_cast this

/-- **Shell covers**: a locally closed subset `Z` of `ℝᵏ` is covered by a family of compact convex
polyhedra (dyadic cubes) that miss the frontier `closure Z \ Z` and accumulate only there: the
family is locally finite at the points of `Z`.  Each piece meets `Z` in a compact set. -/
theorem exists_shellCover {k : ℕ} {Z : Set (Fin k → ℝ)} (hZ : IsLocallyClosed Z) :
    ∃ (ι : Type) (P : ι → Set (Fin k → ℝ)), (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧
      (∀ i, IsCompact (P i)) ∧ (∀ i, closure Z ∩ P i ⊆ Z) ∧
      (∀ x ∈ Z, ∃ U ∈ 𝓝 x, {i | (P i ∩ U).Nonempty}.Finite) ∧ Z ⊆ ⋃ i, P i := by
  set D := closure Z \ Z
  have hD : IsClosed D := isOpen_compl_iff.1 (hZ.isOpen_coborder : IsOpen (closure Z \ Z)ᶜ)
  obtain ⟨ρ, hρ1, hρL, hρZ, hρD⟩ : ∃ ρ : (Fin k → ℝ) → ℝ, (∀ x, ρ x ≤ 1) ∧
      (∀ x y, ρ x ≤ ρ y + dist x y) ∧ (∀ z ∈ Z, 0 < ρ z) ∧ (∀ x, 0 < ρ x → x ∉ D) := by
    by_cases hne : D.Nonempty
    · refine ⟨fun x ↦ min 1 (infDist x D), fun x ↦ min_le_left _ _, fun x y ↦ ?_,
        fun z hz ↦ ?_, fun x hx hxD ↦ ?_⟩
      · have := infDist_le_infDist_add_dist (x := x) (y := y) (s := D)
        calc min 1 (infDist x D) ≤ min (1 + dist x y) (infDist y D + dist x y) :=
              min_le_min (by linarith [dist_nonneg (x := x) (y := y)]) this
          _ = min 1 (infDist y D) + dist x y := min_add_add_right _ _ _
      · refine lt_min one_pos ((infDist_pos_iff_notMem_closure hne).1 ?_)
        rw [hD.closure_eq]
        exact fun h ↦ h.2 hz
      · simp only [infDist_zero_of_mem hxD, min_eq_right zero_le_one, lt_self_iff_false] at hx
    · exact ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ one_pos,
        fun x _ hx ↦ hne ⟨x, hx⟩⟩
  let good : ℕ × (Fin k → ℤ) → Prop := fun p ↦ ∃ x ∈ cube p.1 p.2, x ∈ Z ∧
    (2⁻¹ : ℝ) ^ (p.1 + 1) ≤ ρ x ∧ ρ x ≤ (2⁻¹ : ℝ) ^ p.1
  refine ⟨{p // good p}, fun p ↦ cube p.1.1 p.1.2,
    fun p ↦ TauCeti.isConvexPolyhedron_pi_Icc (fun i ↦ _) (fun i ↦ _),
    fun p ↦ isCompact_univ_pi fun i ↦ isCompact_Icc, ?_, ?_, ?_⟩
  · intro p y hy
    obtain ⟨hyc, hyQ⟩ := hy
    obtain ⟨x, hxQ, -, hx1, -⟩ := p.2
    set j := p.1.1
    have h1 := hρL x y
    have h2 := dist_le_of_mem_cube hxQ hyQ
    have h3 : (2⁻¹ : ℝ) ^ (j + 2) = (2⁻¹ : ℝ) ^ (j + 1) * 2⁻¹ := pow_succ _ _
    have h4 : (0 : ℝ) < (2⁻¹ : ℝ) ^ (j + 1) := by positivity
    have hpos : 0 < ρ y := by linarith
    by_contra hy
    exact hρD y hpos ⟨hyc, hy⟩
  · intro z hz
    set δ := ρ z
    have hδ : 0 < δ := hρZ z hz
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity)
      (show (2⁻¹ : ℝ) < 1 by norm_num)
    refine ⟨ball z (δ / 4), ball_mem_nhds z (by positivity), ?_⟩
    have hS : {p : ℕ × (Fin k → ℤ) | p.1 ≤ J ∧ (cube p.1 p.2 ∩ ball z 1).Nonempty}.Finite := by
      refine ((finite_le_nat J).biUnion fun j _ ↦
        (finite_cube_inter_ball j z).image (Prod.mk j)).subset ?_
      rintro ⟨j, m⟩ ⟨hj, hm⟩
      exact mem_iUnion₂.2 ⟨j, hj, m, hm, rfl⟩
    refine (hS.preimage Subtype.val_injective.injOn).subset ?_
    intro p hp
    obtain ⟨y, hyQ, hyz⟩ := hp
    obtain ⟨x, hxQ, -, -, hx2⟩ := p.2
    set j := p.1.1
    have hδ1 : δ ≤ 1 := hρ1 z
    have hyz' : dist y z < δ / 4 := hyz
    refine ⟨?_, y, hyQ, mem_ball.2 (hyz'.trans (by linarith))⟩
    simp only at hx2 hxQ hyQ ⊢
    by_contra hjJ
    have hpow : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ J :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := dist_le_of_mem_cube hxQ hyQ
    have h3 : (2⁻¹ : ℝ) ^ (j + 2) ≤ (2⁻¹ : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h5 := hρL z x
    have h6 := dist_triangle z y x
    rw [dist_comm z y, dist_comm y x] at h6
    have hδz : δ = ρ z := rfl
    linarith
  · intro z hz
    have hδ : 0 < ρ z := hρZ z hz
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one hδ (hρ1 z)
      (show (0 : ℝ) < 2⁻¹ by norm_num) (show (2⁻¹ : ℝ) < 1 by norm_num)
    exact mem_iUnion.2 ⟨⟨(j, _), z, mem_cube_floor j z, hz, hj1.le, hj2⟩, mem_cube_floor j z⟩

/-- **Piecewise linearity on a locally closed set is checked on compact polyhedral pieces**: a map
that is piecewise linear on `Z ∩ P` for every compact convex polyhedron `P` missing the frontier
`closure Z \ Z` is piecewise linear on `Z` (`exists_shellCover`,
`isPLOn_of_locallyFinite_isPLOn`). -/
theorem isPLOn_of_isPLOn_inter_isCompact {k : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {Z : Set (Fin k → ℝ)} (hZ : IsLocallyClosed Z) {f : (Fin k → ℝ) → F}
    (hf : ∀ P : Set (Fin k → ℝ), TauCeti.IsConvexPolyhedron P → IsCompact P →
      closure Z ∩ P ⊆ Z → TauCeti.IsPLOn f (Z ∩ P)) : TauCeti.IsPLOn f Z := by
  obtain ⟨ι, P, hP, hPc, hPZ, hlf, hcov⟩ := exists_shellCover hZ
  exact isPLOn_of_locallyFinite_isPLOn hP hlf hcov fun i ↦ hf (P i) (hP i) (hPc i) (hPZ i)

end PLLocFin

end FCT.Mesh
