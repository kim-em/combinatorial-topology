module

public import FCT.ManifoldDiagram.CornerBox

/-!
# Corner box charts

MD arXiv:2208.13758, Rmk. 2.1.9, compact case (Defn. 2.1.11): an increasing radial corner chart
`U` at a corner point `p`, into the supports of a closed mesh `M`, shrinks to a chart onto a closed
box star of `M`, which carries a refining bundle mesh on the corner cube with a cell-tracking lower
embedding into `ETrs M`.

* Chart bounds: `FramedCornerEmb.inv` (a continuous left inverse of a stage map on its range),
  `restrP`, `val_restrP`, and the bounds `chartLo p i δ w = U.fib i (U⁻¹ w) (p i - δ)`,
  `chartHi p i δ w = U.fib i (U⁻¹ w) (p i + δ)`.  At the image of a corner point the lower end is
  open exactly off the `lo` coordinates (`loOpen_chart_iff`, `hiOpen_chart_iff`, by
  `fib_neg_one`/`fib_one`), and the chart bounds are box bounds (**`boxBounds_chart`**).
* Corner boxes (`CornerBoxCoord`): in each coordinate the points within `δ` of `p` at the open
  ends (`boxO`), with an affine chart `t ↦ affB t + affA` of the corner interval onto it.
* **`mem_box_iff`**: a box star cut out by the chart bounds (`exists_cboxStar`) is the image of the
  corner box under the chart, level by level (`fib_box_iff`, by the intermediate value theorem).
* **`NMesh.exists_lowerEmb_cstarMeshC`**: the closed shrunk-star submesh with any shrinking choice
  is a lower subtower of `ETrs M`, carrying the cell of each point to the cell of its image.
* **`NMesh.exists_cornerBoxChart`**: the chart `U' = U.aff hA` onto the box star is again an
  increasing radial corner chart at a corner point, the box star pushes along it to a bundle mesh
  with singular limits on the corner cube, and the composite lower embedding tracks cells along
  `U'`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss Set.Notation

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily

variable {n : ℕ}

/-! ### Chart bounds -/

/-- A positive lower bound of finitely many positive numbers. -/
lemma _root_.FCT.Mesh.exists_pos_le_fin {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ ρ, 0 < ρ ∧ ∀ i, ρ ≤ t i := by
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ t Finset.univ_nonempty
    exact ⟨t i₀, ht i₀, fun i => hi₀ i (Finset.mem_univ _)⟩

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {σ : Fin n → Corner}

namespace FramedCornerEmb

variable (U : FramedCornerEmb Z σ)

/-- The first `j` coordinates of a point of the corner cube. -/
def restrP (p : cornerCube (Corner.restr σ (Fin.last n))) (j : ℕ) (hj : j ≤ n) :
    cornerCube (Corner.restr σ ⟨j, by omega⟩) :=
  ⟨MeshTower.restrV p.1 j hj, fun i => p.2 (Fin.castLE hj i)⟩

/-- **Stage maps commute with forgetting coordinates.** -/
theorem val_restrP (p : cornerCube (Corner.restr σ (Fin.last n))) :
    ∀ (d j : ℕ) (hj : j + d = n),
      U.val j (by omega) (restrP p j (by omega)) = MeshTower.restrV (U.val n le_rfl p) j (by omega)
  | 0, j, hj => by
    subst hj
    rfl
  | d + 1, j, hj => by
    have ih := val_restrP p d (j + 1) (by omega)
    have e := U.val_init j (by omega) (restrP p (j + 1) (by omega))
    rw [ih] at e
    exact e

/-- A left inverse of the `j`-th stage map, on its range. -/
noncomputable def inv (j : ℕ) (hj : j ≤ n) (w : Fin j → ℝ) :
    cornerCube (Corner.restr σ ⟨j, by omega⟩) :=
  open Classical in
  if h : w ∈ range (U.val j hj) then h.choose else ⟨0, zero_mem_cornerCube _⟩

lemma val_inv (j : ℕ) (hj : j ≤ n) {w : Fin j → ℝ} (h : w ∈ range (U.val j hj)) :
    U.val j hj (U.inv j hj w) = w := by
  simp only [inv, h, ↓reduceDIte]
  exact h.choose_spec

lemma inv_val (j : ℕ) (hj : j ≤ n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    U.inv j hj (U.val j hj x) = x :=
  U.injective_val j hj (U.val_inv j hj ⟨x, rfl⟩)

lemma continuousOn_inv (hZ : ClosedSupp Z) (j : ℕ) (hj : j ≤ n) :
    ContinuousOn (U.inv j hj) (range (U.val j hj)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set e := (U.isEmbedding_val hZ j hj).toHomeomorph
  refine e.symm.continuous.congr fun w => ?_
  apply U.injective_val j hj
  rw [domRestrict_apply, U.val_inv j hj w.2]
  have := congrArg Subtype.val (e.apply_symm_apply w)
  rwa [IsEmbedding.toHomeomorph_apply_coe] at this

open Classical in
/-- **The lower chart bounds**: `L i δ w = U.fib i (U⁻¹ w) (p i - δ)` (and `0` where this does not
make sense). -/
def chartLo (p : cornerCube (Corner.restr σ (Fin.last n))) (i : ℕ) (δ : ℝ)
    (x : PUnit.{1} × (Fin i → ℝ)) : ℝ :=
  if hi : i < n then
    if p.1 ⟨i, hi⟩ - δ ∈ (σ ⟨i, hi⟩).interval then
      U.fib i hi (U.inv i hi.le x.2) (p.1 ⟨i, hi⟩ - δ)
    else 0
  else 0

open Classical in
/-- **The upper chart bounds**: `H i δ w = U.fib i (U⁻¹ w) (p i + δ)`. -/
def chartHi (p : cornerCube (Corner.restr σ (Fin.last n))) (i : ℕ) (δ : ℝ)
    (x : PUnit.{1} × (Fin i → ℝ)) : ℝ :=
  if hi : i < n then
    if p.1 ⟨i, hi⟩ + δ ∈ (σ ⟨i, hi⟩).interval then
      U.fib i hi (U.inv i hi.le x.2) (p.1 ⟨i, hi⟩ + δ)
    else 0
  else 0

lemma chartLo_of_mem (p : cornerCube (Corner.restr σ (Fin.last n))) {i : ℕ} (hi : i < n) {δ : ℝ}
    (hm : p.1 ⟨i, hi⟩ - δ ∈ (σ ⟨i, hi⟩).interval) (x : PUnit.{1} × (Fin i → ℝ)) :
    U.chartLo p i δ x = U.fib i hi (U.inv i hi.le x.2) (p.1 ⟨i, hi⟩ - δ) := by
  simp only [chartLo, hi, hm, ↓reduceDIte, ↓reduceIte]

lemma chartHi_of_mem (p : cornerCube (Corner.restr σ (Fin.last n))) {i : ℕ} (hi : i < n) {δ : ℝ}
    (hm : p.1 ⟨i, hi⟩ + δ ∈ (σ ⟨i, hi⟩).interval) (x : PUnit.{1} × (Fin i → ℝ)) :
    U.chartHi p i δ x = U.fib i hi (U.inv i hi.le x.2) (p.1 ⟨i, hi⟩ + δ) := by
  simp only [chartHi, hi, hm, ↓reduceDIte, ↓reduceIte]

/-- **Radii for corner boxes**: a radius `ρ ≤ 1 / 2` keeping `p i - ρ` and `p i + ρ` inside the
corner interval at the open ends. -/
lemma exists_cornerRad (p : cornerCube (Corner.restr σ (Fin.last n))) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ i : Fin n,
      (σ i ≠ .lo → -1 < p.1 i - ρ) ∧ (σ i ≠ .hi → p.1 i + ρ < 1) := by
  have hp : ∀ i : Fin n, (σ i ≠ .lo → -1 < p.1 i) ∧ (σ i ≠ .hi → p.1 i < 1) := by
    intro i
    have h := p.2 i
    change p.1 i ∈ (σ i).interval at h
    cases hσ : σ i <;> rw [hσ] at h
    · exact ⟨fun _ => h.1, fun _ => h.2⟩
    · exact ⟨fun h' => absurd rfl h', fun _ => h.2⟩
    · exact ⟨fun _ => h.1, fun h' => absurd rfl h'⟩
  open Classical in
  obtain ⟨ρ₀, hρ₀, hle⟩ := exists_pos_le_fin
    (fun i => min (if σ i ≠ .lo then p.1 i + 1 else 2) (if σ i ≠ .hi then 1 - p.1 i else 2))
    (fun i => by
      refine lt_min ?_ ?_
      · by_cases h : σ i ≠ .lo
        · rw [ite_eq_left h]; linarith [(hp i).1 h]
        · rw [ite_eq_right h]; norm_num
      · by_cases h : σ i ≠ .hi
        · rw [ite_eq_left h]; linarith [(hp i).2 h]
        · rw [ite_eq_right h]; norm_num)
  refine ⟨min (1 / 2) (ρ₀ / 2), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h₁ := (hle i).trans (min_le_left _ _)
    rw [ite_eq_left h] at h₁
    have := min_le_right (1 / 2 : ℝ) (ρ₀ / 2)
    linarith
  · have h₁ := (hle i).trans (min_le_right _ _)
    rw [ite_eq_left h] at h₁
    have := min_le_right (1 / 2 : ℝ) (ρ₀ / 2)
    linarith

/-- The coordinates of the image of `p` are the fibre maps at the coordinates of `p`. -/
lemma val_coord (p : cornerCube (Corner.restr σ (Fin.last n))) (i : ℕ) (hi : i < n) :
    U.val n le_rfl p ⟨i, hi⟩ = U.fib i hi (restrP p i hi.le) (p.1 ⟨i, hi⟩) := by
  have e := congrFun (U.val_restrP p (n - (i + 1)) (i + 1) (by omega)) (Fin.last i)
  rw [U.val_last_eq_fib] at e
  exact e.symm

lemma corner_lo {p : cornerCube (Corner.restr σ (Fin.last n))}
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) {i : Fin n} (h : σ i = .lo) :
    p.1 i = -1 := by
  have h₁ := p.2 i
  change p.1 i ∈ (σ i).interval at h₁
  rw [h] at h₁
  have h₂ := hpc i (by rw [h]; exact fun e => Corner.noConfusion e)
  by_contra hne
  exact h₂ ⟨lt_of_le_of_ne h₁.1 (Ne.symm hne), h₁.2⟩

lemma corner_hi {p : cornerCube (Corner.restr σ (Fin.last n))}
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) {i : Fin n} (h : σ i = .hi) :
    p.1 i = 1 := by
  have h₁ := p.2 i
  change p.1 i ∈ (σ i).interval at h₁
  rw [h] at h₁
  have h₂ := hpc i (by rw [h]; exact fun e => Corner.noConfusion e)
  by_contra hne
  exact h₂ ⟨h₁.1, lt_of_le_of_ne h₁.2 hne⟩

end FramedCornerEmb

/-! ### Corner boxes and their affine charts -/

namespace CornerBoxCoord

/-- The translation of the affine chart of a corner box coordinate. -/
def affA : Corner → ℝ → ℝ → ℝ
  | .mid, p, _ => p
  | .lo, _, δ => δ / 2 - 1
  | .hi, _, δ => 1 - δ / 2

/-- The scaling of the affine chart of a corner box coordinate. -/
def affB : Corner → ℝ → ℝ
  | .mid, δ => δ
  | .lo, δ => δ / 2
  | .hi, δ => δ / 2

/-- The corner box coordinate: within `δ` of `p` at the open ends. -/
def boxO (c : Corner) (p δ : ℝ) : Set ℝ := {t | (c ≠ .lo → p - δ < t) ∧ (c ≠ .hi → t < p + δ)}

/-- The coordinate of the corner point of type `c`. -/
def pt : Corner → ℝ
  | .mid => 0
  | .lo => -1
  | .hi => 1

variable {c : Corner} {p δ : ℝ}

lemma affB_pos (hδ : 0 < δ) : 0 < affB c δ := by
  cases c
  · exact hδ
  · exact half_pos hδ
  · exact half_pos hδ

lemma isOpen_boxO : IsOpen (boxO c p δ) := by
  cases c
  · have e : boxO .mid p δ = Ioo (p - δ) (p + δ) := by
      ext t; simp [boxO]
    rw [e]; exact isOpen_Ioo
  · have e : boxO .lo p δ = Iio (p + δ) := by
      ext t; simp [boxO]
    rw [e]; exact isOpen_Iio
  · have e : boxO .hi p δ = Ioi (p - δ) := by
      ext t; simp [boxO]
    rw [e]; exact isOpen_Ioi

section Coord

variable (hp : p ∈ c.interval) (hpc : c ≠ .mid → p ∉ Ioo (-1 : ℝ) 1) (hδ : 0 < δ)
  (hρ : (c ≠ .lo → -1 < p - δ) ∧ (c ≠ .hi → p + δ < 1))

include hp hpc hδ hρ

lemma maps_and_mapsO {t : ℝ} (ht : t ∈ c.interval) :
    affB c δ * t + affA c p δ ∈ c.interval ∧ affB c δ * t + affA c p δ ∈ boxO c p δ := by
  cases c
  · have h1 := hρ.1 (by decide)
    have h2 := hρ.2 (by decide)
    obtain ⟨ht1, ht2⟩ := ht
    simp only [affB, affA, boxO, Corner.interval, mem_Ioo, mem_ofPred_eq, ne_eq,
      not_false_eq_true, forall_const, reduceCtorEq]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · have hp' : p = -1 := by
      by_contra hne
      exact hpc (by decide) ⟨lt_of_le_of_ne hp.1 (Ne.symm hne), hp.2⟩
    have h2 := hρ.2 (by decide)
    obtain ⟨ht1, ht2⟩ := ht
    simp only [affB, affA, boxO, Corner.interval, mem_Ico, mem_ofPred_eq, ne_eq,
      not_false_eq_true, forall_const, reduceCtorEq, not_true_eq_false, IsEmpty.forall_iff,
      true_and]
    subst hp'
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  · have hp' : p = 1 := by
      by_contra hne
      exact hpc (by decide) ⟨hp.1, lt_of_le_of_ne hp.2 hne⟩
    have h1 := hρ.1 (by decide)
    obtain ⟨ht1, ht2⟩ := ht
    simp only [affB, affA, boxO, Corner.interval, mem_Ioc, mem_ofPred_eq, ne_eq,
      not_false_eq_true, forall_const, reduceCtorEq, not_true_eq_false, IsEmpty.forall_iff,
      and_true]
    subst hp'
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

lemma back {s : ℝ} (hs : s ∈ c.interval) (hO : s ∈ boxO c p δ) :
    (s - affA c p δ) / affB c δ ∈ c.interval := by
  have hb := affB_pos (c := c) hδ
  cases c
  · obtain ⟨h1, h2⟩ := hO
    have h1 := h1 (by decide)
    have h2 := h2 (by decide)
    simp only [affB, affA, Corner.interval, mem_Ioo] at hb ⊢
    rw [lt_div_iff₀ hb, div_lt_iff₀ hb]
    constructor <;> linarith
  · have hp' : p = -1 := by
      by_contra hne
      exact hpc (by decide) ⟨lt_of_le_of_ne hp.1 (Ne.symm hne), hp.2⟩
    have h2 := hO.2 (by decide)
    obtain ⟨hs1, -⟩ := hs
    simp only [affB, affA, Corner.interval, mem_Ico] at hb ⊢
    rw [le_div_iff₀ hb, div_lt_iff₀ hb]
    constructor <;> linarith
  · have hp' : p = 1 := by
      by_contra hne
      exact hpc (by decide) ⟨hp.1, lt_of_le_of_ne hp.2 hne⟩
    have h1 := hO.1 (by decide)
    obtain ⟨-, hs2⟩ := hs
    simp only [affB, affA, Corner.interval, mem_Ioc] at hb ⊢
    rw [lt_div_iff₀ hb, div_le_iff₀ hb]
    constructor <;> linarith

omit hδ hρ in
lemma affine_pt : affB c δ * pt c + affA c p δ = p := by
  cases c
  · simp [affB, affA, pt]
  · have hp' : p = -1 := by
      by_contra hne
      exact hpc (by decide) ⟨lt_of_le_of_ne hp.1 (Ne.symm hne), hp.2⟩
    simp only [affB, affA, pt, hp']; ring
  · have hp' : p = 1 := by
      by_contra hne
      exact hpc (by decide) ⟨hp.1, lt_of_le_of_ne hp.2 hne⟩
    simp only [affB, affA, pt, hp']; ring

end Coord

lemma pt_mem (c : Corner) : pt c ∈ c.interval := by
  cases c
  · exact ⟨by norm_num [pt], by norm_num [pt]⟩
  · exact ⟨by norm_num [pt], by norm_num [pt]⟩
  · exact ⟨by norm_num [pt], by norm_num [pt]⟩

lemma pt_not_mem (c : Corner) (hc : c ≠ .mid) : pt c ∉ Ioo (-1 : ℝ) 1 := by
  cases c
  · exact absurd rfl hc
  · simp [pt]
  · simp [pt]

end CornerBoxCoord

/-! ### The chart bounds are box bounds -/

section Bounds

open MeshTower

variable {M : NMesh n} (hC : M.IsClosedTower)
  (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
  (U : FramedCornerEmb Z σ) (hI : U.IsIncr) (p : cornerCube (Corner.restr σ (Fin.last n)))
  (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) (zM : M.TopSp)
  (hz : (M.topFlat zM).1.2 = U.val n le_rfl p)

include hz in
lemma flatPt_chart (i : ℕ) (hi : i ≤ n) :
    (M.flatPt zM i hi).2 = U.val i hi (FramedCornerEmb.restrP p i hi) := by
  rw [U.val_restrP p (n - i) i (by omega)]
  change (fun j => (M.topFlat zM).1.2 (Fin.castLE hi j)) = _
  rw [hz]
  rfl

include hz in
lemma topFlat_chart (i : ℕ) (hi : i < n) :
    (M.topFlat zM).1.2 ⟨i, hi⟩ = U.fib i hi (FramedCornerEmb.restrP p i hi.le) (p.1 ⟨i, hi⟩) := by
  rw [hz, U.val_coord p i hi]

include hC hMZ hz hI hpc in
/-- **At the image of a corner point, the lower end is open exactly off the `lo` coordinates.** -/
theorem loOpen_chart_iff (i : ℕ) (hi : i < n) :
    M.LoOpen zM i hi ↔ σ ⟨i, hi⟩ ≠ .lo := by
  set hZ := closedSupp_of_mem hC hMZ
  have hlo : M.loAt i (M.flatPt zM i hi.le) =
      hZ.lo i (U.val i hi.le (FramedCornerEmb.restrP p i hi.le)) := by
    rw [← flatPt_chart U p zM hz i hi.le]
    rfl
  unfold LoOpen
  rw [hlo, topFlat_chart U p zM hz i hi]
  constructor
  · intro h hσ
    apply h
    rw [FramedCornerEmb.corner_lo hpc hσ]
    exact U.fib_neg_one hZ hI i hi hσ _
  · intro hσ
    have hp := p.2 ⟨i, hi⟩
    change p.1 ⟨i, hi⟩ ∈ (σ ⟨i, hi⟩).interval at hp
    have hp1 : -1 < p.1 ⟨i, hi⟩ := by
      cases h : σ ⟨i, hi⟩ <;> rw [h] at hp
      · exact hp.1
      · exact absurd h hσ
      · exact hp.1
    have hp2 := ((σ ⟨i, hi⟩).interval_subset_Icc hp).2
    set t := (p.1 ⟨i, hi⟩ - 1) / 2
    have ht : t ∈ (σ ⟨i, hi⟩).interval :=
      (σ ⟨i, hi⟩).Ioo_subset_interval ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
    have h₁ := (U.fib_mem_Icc hZ i hi (FramedCornerEmb.restrP p i hi.le) ht).1
    have h₂ := hI i hi (FramedCornerEmb.restrP p i hi.le) ht hp (by simp only [t]; linarith)
    exact (lt_of_le_of_lt h₁ h₂).ne'

include hC hMZ hz hI hpc in
/-- **At the image of a corner point, the upper end is open exactly off the `hi` coordinates.** -/
theorem hiOpen_chart_iff (i : ℕ) (hi : i < n) :
    M.HiOpen zM i hi ↔ σ ⟨i, hi⟩ ≠ .hi := by
  set hZ := closedSupp_of_mem hC hMZ
  have hhi : M.hiAt i (M.flatPt zM i hi.le) =
      hZ.hi i (U.val i hi.le (FramedCornerEmb.restrP p i hi.le)) := by
    rw [← flatPt_chart U p zM hz i hi.le]
    rfl
  unfold HiOpen
  rw [hhi, topFlat_chart U p zM hz i hi]
  constructor
  · intro h hσ
    apply h
    rw [FramedCornerEmb.corner_hi hpc hσ]
    exact U.fib_one hZ hI i hi hσ _
  · intro hσ
    have hp := p.2 ⟨i, hi⟩
    change p.1 ⟨i, hi⟩ ∈ (σ ⟨i, hi⟩).interval at hp
    have hp1 : p.1 ⟨i, hi⟩ < 1 := by
      cases h : σ ⟨i, hi⟩ <;> rw [h] at hp
      · exact hp.2
      · exact hp.2
      · exact absurd h hσ
    have hp2 := ((σ ⟨i, hi⟩).interval_subset_Icc hp).1
    set t := (p.1 ⟨i, hi⟩ + 1) / 2
    have ht : t ∈ (σ ⟨i, hi⟩).interval :=
      (σ ⟨i, hi⟩).Ioo_subset_interval ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
    have h₁ := (U.fib_mem_Icc hZ i hi (FramedCornerEmb.restrP p i hi.le) ht).2
    have h₂ := hI i hi (FramedCornerEmb.restrP p i hi.le) hp ht (by simp only [t]; linarith)
    exact (lt_of_lt_of_le h₂ h₁).ne

include hC hMZ hz hI hpc in
/-- **The chart bounds are box bounds** at the image of a corner point. -/
theorem boxBounds_chart {ρ : ℝ} (hρ : 0 < ρ)
    (hρp : ∀ i : Fin n, (σ i ≠ .lo → -1 < p.1 i - ρ) ∧ (σ i ≠ .hi → p.1 i + ρ < 1)) :
    M.BoxBounds zM (U.chartLo p) (U.chartHi p) := by
  set hZ := closedSupp_of_mem hC hMZ
  refine ⟨fun i hi δ hδ => ?_, fun i hi η hη => ?_⟩
  · obtain ⟨O', hO', hOe⟩ := isOpen_induced_iff.1
      (U.isOpenMap_φ hZ (n - i) i (by omega)).isOpen_range
    have hR : ∀ x : PUnit.{1} × (Fin i → ℝ), x ∈ {x | M.Mem i x} ∩ Prod.snd ⁻¹' O' →
        x.2 ∈ range (U.val i hi.le) := by
      rintro ⟨⟨⟩, w⟩ ⟨hx, hw⟩
      have hwZ : w ∈ Z ⟨i, by omega⟩ := (hMZ ⟨i, by omega⟩ w).1 hx
      have : (⟨w, hwZ⟩ : Z ⟨i, Nat.lt_succ_of_lt hi⟩) ∈ Subtype.val ⁻¹' O' := hw
      rw [hOe] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, congrArg Subtype.val hy⟩
    refine ⟨Prod.snd ⁻¹' O', hO'.preimage continuous_snd, ?_, ?_, ?_⟩
    · change (M.flatPt zM i hi.le).2 ∈ O'
      rw [flatPt_chart U p zM hz i hi.le]
      have : U.φ ⟨i, Nat.lt_succ_of_lt hi⟩ (FramedCornerEmb.restrP p i hi.le) ∈
          Subtype.val ⁻¹' O' := by
        rw [hOe]; exact mem_range_self _
      exact this
    · by_cases hm : p.1 ⟨i, hi⟩ - δ ∈ (σ ⟨i, hi⟩).interval
      · have e : U.chartLo p i δ = fun x => U.fib i hi (U.inv i hi.le x.2) (p.1 ⟨i, hi⟩ - δ) :=
          funext (U.chartLo_of_mem p hi hm)
        rw [e]
        exact (U.continuous_fib_left i hi hm).comp_continuousOn
          ((U.continuousOn_inv hZ i hi.le).comp continuous_snd.continuousOn hR)
      · have e : U.chartLo p i δ = fun _ => 0 := funext fun x => by
          simp only [FramedCornerEmb.chartLo, hi, hm, ↓reduceDIte, ↓reduceIte]
        rw [e]
        exact continuousOn_const
    · by_cases hm : p.1 ⟨i, hi⟩ + δ ∈ (σ ⟨i, hi⟩).interval
      · have e : U.chartHi p i δ = fun x => U.fib i hi (U.inv i hi.le x.2) (p.1 ⟨i, hi⟩ + δ) :=
          funext (U.chartHi_of_mem p hi hm)
        rw [e]
        exact (U.continuous_fib_left i hi hm).comp_continuousOn
          ((U.continuousOn_inv hZ i hi.le).comp continuous_snd.continuousOn hR)
      · have e : U.chartHi p i δ = fun _ => 0 := funext fun x => by
          simp only [FramedCornerEmb.chartHi, hi, hm, ↓reduceDIte, ↓reduceIte]
        rw [e]
        exact continuousOn_const
  · set x := FramedCornerEmb.restrP p i hi.le
    set φ := U.fib i hi x
    have hp := p.2 ⟨i, hi⟩
    change p.1 ⟨i, hi⟩ ∈ (σ ⟨i, hi⟩).interval at hp
    have hpI := (σ ⟨i, hi⟩).interval_subset_Icc hp
    obtain ⟨ε, hε, hcont⟩ := Metric.continuousWithinAt_iff.1
      (U.continuousOn_fib i hi x _ hp) η hη
    set δ := min (min η ρ) (ε / 2)
    have hδ : 0 < δ := lt_min (lt_min hη hρ) (half_pos hε)
    have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    have hδρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
    have hδε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    have hinv : U.inv i hi.le (M.flatPt zM i hi.le).2 = x := by
      rw [flatPt_chart U p zM hz i hi.le]; exact U.inv_val i hi.le x
    have hc := topFlat_chart U p zM hz i hi
    refine ⟨δ, hδ, hδη, fun ho => ?_, fun ho => ?_⟩
    · have hσ := (loOpen_chart_iff hC hMZ U hI p hpc zM hz i hi).1 ho
      have hm : p.1 ⟨i, hi⟩ - δ ∈ (σ ⟨i, hi⟩).interval :=
        (σ ⟨i, hi⟩).Ioo_subset_interval ⟨by linarith [(hρp ⟨i, hi⟩).1 hσ], by linarith [hpI.2]⟩
      rw [U.chartLo_of_mem p hi hm, hinv, hc]
      have h₁ := hcont hm (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h₁
      exact ⟨by linarith [h₁.1], hI i hi x hm hp (by linarith)⟩
    · have hσ := (hiOpen_chart_iff hC hMZ U hI p hpc zM hz i hi).1 ho
      have hm : p.1 ⟨i, hi⟩ + δ ∈ (σ ⟨i, hi⟩).interval :=
        (σ ⟨i, hi⟩).Ioo_subset_interval ⟨by linarith [hpI.1], by linarith [(hρp ⟨i, hi⟩).2 hσ]⟩
      rw [U.chartHi_of_mem p hi hm, hinv, hc]
      have h₁ := hcont hm (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h₁
      exact ⟨hI i hi x hp hm (by linarith), by linarith [h₁.2]⟩

end Bounds

/-! ### The box star is the image of a corner box -/

section BoxSupp

open MeshTower CornerBoxCoord

variable (hZ : ClosedSupp Z) (U : FramedCornerEmb Z σ) (hI : U.IsIncr)

include hZ hI in
/-- **Fibres of a box**: over the image of `x`, the points of the supports between the chart
bounds at the open ends are the images of the corner box coordinate. -/
theorem fib_box_iff (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩))
    {p δ : ℝ} (hδ : 0 < δ) (hp : p ∈ (σ ⟨j, hj⟩).interval)
    (hpc : σ ⟨j, hj⟩ ≠ .mid → p ∉ Ioo (-1 : ℝ) 1)
    (hρ : (σ ⟨j, hj⟩ ≠ .lo → -1 < p - δ) ∧ (σ ⟨j, hj⟩ ≠ .hi → p + δ < 1)) (s : ℝ) :
    ((Fin.snoc (U.val j hj.le x) s : Fin (j + 1) → ℝ) ∈ Z ⟨j + 1, by omega⟩ ∧
        (σ ⟨j, hj⟩ ≠ .lo → U.fib j hj x (p - δ) < s) ∧
        (σ ⟨j, hj⟩ ≠ .hi → s < U.fib j hj x (p + δ))) ↔
      ∃ t, t ∈ (σ ⟨j, hj⟩).interval ∧ t ∈ boxO (σ ⟨j, hj⟩) p δ ∧ U.fib j hj x t = s := by
  set φ := U.fib j hj x
  have mono := hI j hj x
  have cont := U.continuousOn_fib j hj x
  have hpI := (σ ⟨j, hj⟩).interval_subset_Icc hp
  have hlo : σ ⟨j, hj⟩ ≠ .lo → p - δ ∈ (σ ⟨j, hj⟩).interval := fun h =>
    (σ ⟨j, hj⟩).Ioo_subset_interval ⟨hρ.1 h, by linarith [hpI.2]⟩
  have hhi : σ ⟨j, hj⟩ ≠ .hi → p + δ ∈ (σ ⟨j, hj⟩).interval := fun h =>
    (σ ⟨j, hj⟩).Ioo_subset_interval ⟨by linarith [hpI.1], hρ.2 h⟩
  have hmem := hZ.mem_snoc j hj (U.val j hj.le x) (U.φ ⟨j, by omega⟩ x).2 s
  constructor
  · rintro ⟨hs, h₁, h₂⟩
    have hs' := hmem.1 hs
    have hsub : ∀ {a b : ℝ}, a ∈ (σ ⟨j, hj⟩).interval → b ∈ (σ ⟨j, hj⟩).interval →
        Icc a b ⊆ (σ ⟨j, hj⟩).interval := fun ha hb =>
      (σ ⟨j, hj⟩).ordConnected_interval.out ha hb
    cases hc : σ ⟨j, hj⟩
    · have ha := hlo (by rw [hc]; decide)
      have hb := hhi (by rw [hc]; decide)
      have h₁ := h₁ (by rw [hc]; decide)
      have h₂ := h₂ (by rw [hc]; decide)
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith) (cont.mono (hsub ha hb))
        ⟨h₁.le, h₂.le⟩
      have ht1 : p - δ < t := lt_of_le_of_ne ht.1 fun h => by rw [← h] at e; linarith
      have ht2 : t < p + δ := lt_of_le_of_ne ht.2 fun h => by rw [h] at e; linarith
      refine ⟨t, ?_, ⟨fun _ => ht1, fun _ => ht2⟩, e⟩
      rw [← hc]; exact hsub ha hb ht
    · have hp' : p = -1 := by
        rw [hc] at hp
        by_contra hne
        exact hpc (by rw [hc]; decide) ⟨lt_of_le_of_ne hp.1 (Ne.symm hne), hp.2⟩
      have ha : (-1 : ℝ) ∈ (σ ⟨j, hj⟩).interval := by rw [hc]; exact ⟨le_rfl, by norm_num⟩
      have hb := hhi (by rw [hc]; decide)
      have h₂ := h₂ (by rw [hc]; decide)
      have e₀ : φ (-1) = hZ.lo j (U.val j hj.le x) := U.fib_neg_one hZ hI j hj hc x
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith) (cont.mono (hsub ha hb))
        ⟨e₀.le.trans hs'.1, h₂.le⟩
      have ht2 : t < p + δ := lt_of_le_of_ne ht.2 fun h => by rw [h] at e; linarith
      refine ⟨t, ?_, ⟨fun h => absurd rfl h, fun _ => ht2⟩, e⟩
      rw [← hc]; exact hsub ha hb ht
    · have hp' : p = 1 := by
        rw [hc] at hp
        by_contra hne
        exact hpc (by rw [hc]; decide) ⟨hp.1, lt_of_le_of_ne hp.2 hne⟩
      have hb : (1 : ℝ) ∈ (σ ⟨j, hj⟩).interval := by rw [hc]; exact ⟨by norm_num, le_rfl⟩
      have ha := hlo (by rw [hc]; decide)
      have h₁ := h₁ (by rw [hc]; decide)
      have e₀ : φ 1 = hZ.hi j (U.val j hj.le x) := U.fib_one hZ hI j hj hc x
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith) (cont.mono (hsub ha hb))
        ⟨h₁.le, hs'.2.trans e₀.ge⟩
      have ht1 : p - δ < t := lt_of_le_of_ne ht.1 fun h => by rw [← h] at e; linarith
      refine ⟨t, ?_, ⟨fun _ => ht1, fun h => absurd rfl h⟩, e⟩
      rw [← hc]; exact hsub ha hb ht
  · rintro ⟨t, ht, hO, rfl⟩
    refine ⟨hmem.2 (U.fib_mem_Icc hZ j hj x ht), fun h => mono (hlo h) ht (hO.1 h),
      fun h => mono ht (hhi h) (hO.2 h)⟩

variable {M : NMesh n} (hC : M.IsClosedTower)
  (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
  (p : cornerCube (Corner.restr σ (Fin.last n)))
  (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) (zM : M.TopSp)
  (hz : (M.topFlat zM).1.2 = U.val n le_rfl p) {ρ : ℝ}
  (hρp : ∀ i : Fin n, (σ i ≠ .lo → -1 < p.1 i - ρ) ∧ (σ i ≠ .hi → p.1 i + ρ < 1))
  (δ : Fin n → ℝ) (hδ : ∀ i, 0 < δ i ∧ δ i ≤ ρ)

include hρp hδ in
lemma rad_coord (i : Fin n) :
    (σ i ≠ .lo → -1 < p.1 i - δ i) ∧ (σ i ≠ .hi → p.1 i + δ i < 1) :=
  ⟨fun h => by linarith [(hρp i).1 h, (hδ i).2], fun h => by linarith [(hρp i).2 h, (hδ i).2]⟩

include hρp hδ in
lemma chartLo_val (k : ℕ) (hk : k < n) (y : cornerCube (Corner.restr σ ⟨k, by omega⟩))
    (hσ : σ ⟨k, hk⟩ ≠ .lo) :
    U.chartLo p k (δ ⟨k, hk⟩) ((), U.val k hk.le y) = U.fib k hk y (p.1 ⟨k, hk⟩ - δ ⟨k, hk⟩) := by
  have hpI := (σ ⟨k, hk⟩).interval_subset_Icc (p.2 ⟨k, hk⟩)
  have hm : p.1 ⟨k, hk⟩ - δ ⟨k, hk⟩ ∈ (σ ⟨k, hk⟩).interval :=
    (σ ⟨k, hk⟩).Ioo_subset_interval ⟨(rad_coord p hρp δ hδ ⟨k, hk⟩).1 hσ,
      by linarith [hpI.2, (hδ ⟨k, hk⟩).1]⟩
  rw [U.chartLo_of_mem p hk hm, U.inv_val]

include hρp hδ in
lemma chartHi_val (k : ℕ) (hk : k < n) (y : cornerCube (Corner.restr σ ⟨k, by omega⟩))
    (hσ : σ ⟨k, hk⟩ ≠ .hi) :
    U.chartHi p k (δ ⟨k, hk⟩) ((), U.val k hk.le y) = U.fib k hk y (p.1 ⟨k, hk⟩ + δ ⟨k, hk⟩) := by
  have hpI := (σ ⟨k, hk⟩).interval_subset_Icc (p.2 ⟨k, hk⟩)
  have hm : p.1 ⟨k, hk⟩ + δ ⟨k, hk⟩ ∈ (σ ⟨k, hk⟩).interval :=
    (σ ⟨k, hk⟩).Ioo_subset_interval ⟨by linarith [hpI.1, (hδ ⟨k, hk⟩).1],
      (rad_coord p hρp δ hδ ⟨k, hk⟩).2 hσ⟩
  rw [U.chartHi_of_mem p hk hm, U.inv_val]

include hZ hI hC hMZ hpc hz hρp hδ in
/-- **The box star is the image of a corner box**: a mesh `S` whose stages are the points of the
stages of `M` strictly between the chart bounds at the open ends (`exists_cboxStar`) has as
stages the images of the corner boxes `∏ boxO (σ i) (p i) (δ i)` under the chart. -/
theorem mem_box_iff {S : NMesh n}
    (hS : ∀ (k : ℕ) (hk : k ≤ n) (v : Fin k → ℝ), S.Mem k ((), v) ↔ M.Mem k ((), v) ∧
      ∀ i : Fin k,
        (M.LoOpen zM i (lt_of_lt_of_le i.2 hk) →
          U.chartLo p i (δ (Fin.castLE hk i)) ((), restrV v i i.2.le) < v i) ∧
        (M.HiOpen zM i (lt_of_lt_of_le i.2 hk) →
          v i < U.chartHi p i (δ (Fin.castLE hk i)) ((), restrV v i i.2.le))) :
    ∀ (k : ℕ) (hk : k ≤ n) (v : Fin k → ℝ), S.Mem k ((), v) ↔
      ∃ y : cornerCube (Corner.restr σ ⟨k, by omega⟩),
        (∀ i : Fin k, y.1 i ∈ boxO (σ (Fin.castLE hk i)) (p.1 (Fin.castLE hk i))
          (δ (Fin.castLE hk i))) ∧ U.val k hk y = v := by
  intro k
  induction k with
  | zero =>
    intro hk v
    refine iff_of_true (S.mem_zero _) ⟨⟨v, fun i => i.elim0⟩, fun i => i.elim0,
      funext fun i => i.elim0⟩
  | succ k ih =>
    intro hk v
    have hk' : k < n := hk
    set v₀ : Fin k → ℝ := Fin.init v
    set s := v (Fin.last k)
    have hv : v = Fin.snoc v₀ s := (Fin.snoc_init_self v).symm
    have hIH := ih hk'.le v₀
    rw [hS k hk'.le v₀] at hIH
    rw [hS (k + 1) hk v, Fin.forall_fin_succ']
    have hlo := loOpen_chart_iff hC hMZ U hI p hpc zM hz k hk'
    have hhi := hiOpen_chart_iff hC hMZ U hI p hpc zM hz k hk'
    have hcoord := fun (y : cornerCube (Corner.restr σ ⟨k, by omega⟩)) =>
      fib_box_iff hZ U hI k hk' y (p := p.1 ⟨k, hk'⟩) (δ := δ ⟨k, hk'⟩)
        (hδ ⟨k, hk'⟩).1 (p.2 ⟨k, hk'⟩) (hpc ⟨k, hk'⟩) (rad_coord p hρp δ hδ ⟨k, hk'⟩)
    constructor
    · rintro ⟨hMv, hcs, hlast⟩
      have hvZ : v ∈ Z ⟨k + 1, by omega⟩ := (hMZ ⟨k + 1, by omega⟩ v).1 hMv
      have hMv₀ : M.Mem k ((), v₀) := (hMZ ⟨k, by omega⟩ v₀).2 (hZ.proj k hk' v hvZ)
      obtain ⟨y, hy, hyv⟩ := hIH.1 ⟨hMv₀, hcs⟩
      have hlast' : (M.LoOpen zM k hk' → U.chartLo p k (δ ⟨k, hk'⟩) ((), v₀) < s) ∧
          (M.HiOpen zM k hk' → s < U.chartHi p k (δ ⟨k, hk'⟩) ((), v₀)) := hlast
      rw [← hyv] at hlast'
      obtain ⟨t, ht, hO, hft⟩ := (hcoord y s).1 ⟨by rw [hyv, ← hv]; exact hvZ,
        fun h => by
          rw [← chartLo_val U p hρp δ hδ k hk' y h]; exact hlast'.1 (hlo.2 h),
        fun h => by
          rw [← chartHi_val U p hρp δ hδ k hk' y h]; exact hlast'.2 (hhi.2 h)⟩
      refine ⟨⟨Fin.snoc y.1 t, snoc_mem_cornerCube hk' y.2 ht⟩, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun l => ?_) i
        · simp only [Fin.snoc_last]
          exact hO
        · simp only [Fin.snoc_castSucc]
          exact hy l
      · rw [U.val_snoc k hk' y ht, hyv, hft]
        exact hv.symm
    · rintro ⟨y', hy', hy'v⟩
      set y : cornerCube (Corner.restr σ ⟨k, by omega⟩) :=
        ⟨Fin.init y'.1, init_mem_cornerCube hk' y'.2⟩
      have hyv : U.val k hk'.le y = v₀ := by rw [U.val_init k hk' y', hy'v]
      have hMv : M.Mem (k + 1) ((), v) :=
        (hMZ ⟨k + 1, by omega⟩ v).2 (by rw [← hy'v]; exact (U.φ _ y').2)
      obtain ⟨hMv₀, hcs⟩ := hIH.2 ⟨y, fun i => hy' i.castSucc, hyv⟩
      have hft : U.fib k hk' y (y'.1 (Fin.last k)) = s := by
        rw [← U.val_last_eq_fib k hk' y', hy'v]
      obtain ⟨-, h₁, h₂⟩ := (hcoord y s).2 ⟨_, y'.2 (Fin.last k), hy' (Fin.last k), hft⟩
      refine ⟨hMv, hcs, ?_⟩
      change (M.LoOpen zM k hk' → U.chartLo p k (δ ⟨k, hk'⟩) ((), v₀) < s) ∧
          (M.HiOpen zM k hk' → s < U.chartHi p k (δ ⟨k, hk'⟩) ((), v₀))
      rw [← hyv]
      exact ⟨fun h => by rw [chartLo_val U p hρp δ hδ k hk' y (hlo.1 h)]; exact h₁ (hlo.1 h),
        fun h => by rw [chartHi_val U p hρp δ hδ k hk' y (hhi.1 h)]; exact h₂ (hhi.1 h)⟩

end BoxSupp

/-! ### Closed shrunk stars with a general choice are lower subtowers -/

section LowerEmb

variable (M : NMesh n) (hC : M.IsClosedTower) (hM : M.HasEntrBundles) (z : M.TopSp)
  (C : CShrinkChoice M hC hM z)

/-- The top inclusion of the closed shrunk-star submesh with shrinking choice `C`. -/
def cstarInclC : StarBase M.topStrat (FPos.of M.topStrat z) (M.cstarMeshC hC hM z C).topStrat :=
  cstarTopBase M hC hM _ z _ _ _ C

lemma topFlat_cstarInclC (w : (M.cstarMeshC hC hM z C).TopSp) :
    (M.topFlat ((M.cstarInclC hC hM z C).ι w)).1.2 = ((M.cstarMeshC hC hM z C).topFlat w).1.2 :=
  congrArg Prod.snd (topFlat_cstarTop M hC hM _ z _ _ _ C w)

/-- **The closed shrunk star with any shrinking choice is a lower subtower** (MD
arXiv:2208.13758, proof of Thm. 2.3.8): the entrance path truss of the closed shrunk-star
submesh with choice `C` is a lower embedding into `ETrs M`, sending the cell of each point to the
cell of its image (the closed analogue of `exists_lowerEmb_starMesh_braceCell`). -/
theorem exists_lowerEmb_cstarMeshC (hN : (M.cstarMeshC hC hM z C).HasEntrBundles) :
    ∃ φ : (ETrsGen (M.cstarMeshC hC hM z C) hN).top →o (ETrsGen M hM).top,
      (ETrsGen (M.cstarMeshC hC hM z C) hN).toSnoc.IsLowerEmbOver (ETrsGen M hM).toSnoc
        OrderHom.id φ ∧
      ∀ w, φ (cellOf (M.cstarMeshC hC hM z C) hN w) =
        cellOf M hM ((M.cstarInclC hC hM z C).ι w) := by
  set x := cellAt M hM z
  let I₁ := cstarTowerIso M hC hM finite_range_pointStrat z (pointStarBase _) PUnit.unit rfl C hN
  let I₂ := braceIsoT M hM z _ rfl (proj_cellAt M hM z).symm
  have h₁₂ := (Tower.Iso.isLowerEmbOver_toSnoc I₁).trans (Tower.Iso.isLowerEmbOver_toSnoc I₂)
  have h₃ := STower.IsLowerEmbOver.of_sigma_eq (Tower.toSnoc_braceT (ETrsGen M hM) x _ rfl) h₁₂
  have h₄ := h₃.trans (STower.isLowerEmbOver_localBraceOver _ x _ rfl)
  have e : ((OrderHom.iicVal ((ETrsGen M hM).toSnoc.proj x)).comp
      ((iicCongr (proj_cellAt M hM z).symm).toHom'.comp (pointStarBase _).α.toHom')) =
      OrderHom.id := OrderHom.ext _ _ (funext fun _ => fpos_pointStrat_subsingleton _ _)
  rw [e] at h₄
  refine ⟨_, h₄, fun w => ?_⟩
  have hb : ∀ q : Set.Iic x, HEq (_root_.cast (Tower.braceTopEq (ETrsGen M hM) x _ rfl)
      ((I₂.topIso) (I₁.topIso (cellOf _ hN w)))) q →
        q.1 = cellOf M hM ((M.cstarInclC hC hM z C).ι w) := by
    intro q hq
    apply (topIso M hM).injective
    rw [topIso_braceIsoT M hM z _ rfl (proj_cellAt M _ z).symm _ q ((cast_heq _ _).symm.trans hq)]
    have h := braceTopIso_cstarTowerIso M hC hM finite_range_pointStrat z (pointStarBase _)
      PUnit.unit rfl C hN (cellOf _ hN w)
    refine (congrArg Subtype.val h).trans ?_
    unfold cellOf
    erw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact (StarBase.fpos_of (M.cstarInclC hC hM z C) w).symm
  refine (congrArg Subtype.val (eq_of_heq ?_)).trans (hb _ HEq.rfl)
  exact (STower.heq_sigmaTopIso _ _).trans (cast_heq _ _).symm

end LowerEmb

/-! ### Corner box charts -/

section BoxChart

open MeshTower CornerBoxCoord

/-- **The supports of the corner cube mesh are corner cubes**, with bounded fibres. -/
lemma fibBdd_cornerCube (σ : Fin n → Corner) : FibBdd (fun j => cornerCube (Corner.restr σ j)) := by
  have hW : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ),
      (cornerCubeMesh n σ).Mem j ((), v) ↔ v ∈ cornerCube (Corner.restr σ j) := by
    intro j v
    rw [mem_cornerCubeMesh_iff, mem_cornerCubeSupp_iff]
    refine forall_congr' fun i => ?_
    rw [cornerAt_eq σ i (lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.1 j.isLt))]
    rfl
  exact fibBdd_of_mem (isBundleTower_cornerCubeMesh n σ).1 hW

variable {I : Type*} {f : Z (Fin.last n) → I}

/-- **Increasing radial corner charts at corner points shrink to corner box charts with refining
meshes** (MD arXiv:2208.13758, Rmk. 2.1.9, compact case, the descent of the chart to meshes; the
corner form of `exists_radialBoxChart`).  Let `U` be an increasing radial corner chart at a corner
point `p` for a closed mesh `M` refining `f`.  A closed box star `S` of `M` at `U p` cut out by the
chart bounds (`exists_cboxStar`, `boxBounds_chart`) is the image of a corner box around `p`
(`mem_box_iff`); rescaling the box onto the corner cube (`IsCornerAff`) gives a radial chart `U'`
onto `S`, along which `S` pushes to a bundle mesh `P` with singular limits on the corner cube,
with a cell-tracking lower embedding `ETrs P ↪ ETrs S ↪ ETrs M`
(`exists_lowerEmb_of_stageSetoid'`, `exists_lowerEmb_cstarMeshC`). -/
theorem exists_cornerBoxChart (M : NMesh n) (hC : M.IsClosedTower) (hM : M.HasEntrBundles)
    (hR : M.Refines Z f) {k m : ℕ} (h : k + m = n) (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid)
    (U : FramedCornerEmb Z σ) (hU : FramedCornerEmb.IsCornerRadialChart f h U) (hI : U.IsIncr)
    (p : cornerCube (Corner.restr σ (Fin.last n))) (hp0 : cc h p.1 = 0)
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) :
    ∃ U' : FramedCornerEmb Z σ, FramedCornerEmb.IsCornerRadialChart f h U' ∧
      ∃ p' : cornerCube (Corner.restr σ (Fin.last n)), cc h p'.1 = 0 ∧
        (∀ j : Fin n, σ j ≠ .mid → p'.1 j ∉ Ioo (-1 : ℝ) 1) ∧ U'.φ _ p' = U.φ _ p ∧
      ∃ (P : NMesh n) (_ : P.IsBundleTower) (_ : P.HasSingularLimits) (hP : P.HasEntrBundles)
        (hPZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ),
          P.Mem k ((), v) ↔ v ∈ cornerCube (Corner.restr σ k))
        (φ : (ETrsGen P hP).top →o (ETrsGen M hM).top),
        (ETrsGen P hP).toSnoc.IsLowerEmbOver (ETrsGen M hM).toSnoc OrderHom.id φ ∧
        ∀ v, φ (cellOf P hP ((P.zHomeo hPZ).symm v)) =
          cellOf M hM ((M.zHomeo hR.supp).symm (U'.φ _ v)) := by
  classical
  have hMZ := hR.supp
  set hZ := closedSupp_of_mem hC hMZ
  set zM := (M.zHomeo hMZ).symm (U.φ _ p)
  have hz : (M.topFlat zM).1.2 = U.val n le_rfl p :=
    congrArg Prod.snd (topFlat_zHomeo_symm (N := M) hMZ (U.φ _ p))
  obtain ⟨ρ, hρ, -, hρp⟩ := FramedCornerEmb.exists_cornerRad p
  obtain ⟨δ, C, hδ, hS⟩ := M.exists_cboxStar hC hM zM (U.chartLo p) (U.chartHi p)
    (boxBounds_chart hC hMZ U hI p hpc zM hz hρ hρp) ρ hρ
  set S := M.cstarMeshC hC hM zM C
  have hbox := mem_box_iff hZ U hI hC hMZ p hpc zM hz hρp δ hδ hS
  -- the affine chart of the box
  set a : Fin n → ℝ := fun i => affA (σ i) (p.1 i) (δ i)
  set b : Fin n → ℝ := fun i => affB (σ i) (δ i)
  have hb : ∀ i, 0 < b i := fun i => affB_pos (hδ i).1
  have hA : FramedCornerEmb.IsCornerAff σ σ a b (fun i => boxO (σ i) (p.1 i) (δ i)) :=
    ⟨fun i => (hb i).ne', fun _ => isOpen_boxO,
      fun i _ ht => (maps_and_mapsO (p.2 i) (hpc i) (hδ i).1 (rad_coord p hρp δ hδ i) ht).1,
      fun i _ ht => (maps_and_mapsO (p.2 i) (hpc i) (hδ i).1 (rad_coord p hρp δ hδ i) ht).2,
      fun i _ hs hO => back (p.2 i) (hpc i) (hδ i).1 (rad_coord p hρp δ hδ i) hs hO⟩
  set U' := U.aff hA
  have hI' : U'.IsIncr := by
    intro j hj x t ht t' ht' htt
    rw [U.fib_aff hA j hj x ht, U.fib_aff hA j hj x ht']
    exact hI j hj _ (hA.maps _ t ht) (hA.maps _ t' ht')
      (by have := hb ⟨j, hj⟩; nlinarith)
  have hp0' : ∀ j : Fin n, k ≤ j.val → p.1 j = 0 := fun j hj => by
    have := congrFun hp0 ⟨j.val - k, by omega⟩
    simp only [cc, Pi.zero_apply] at this
    rw [← this]
    exact congrArg p.1 (Fin.ext (by simp only; omega))
  have hU' : FramedCornerEmb.IsCornerRadialChart f h U' :=
    FramedCornerEmb.IsCornerRadialChart.aff U hU hA fun j hj => by
      change affA (σ j) (p.1 j) (δ j) = 0
      rw [hσ j hj]
      exact hp0' j hj
  -- the corner point
  set p' : cornerCube (Corner.restr σ (Fin.last n)) := ⟨fun i => pt (σ i), fun i => pt_mem _⟩
  have hAp : hA.top p' = p := Subtype.ext (funext fun i => affine_pt (p.2 i) (hpc i))
  have hp'0 : cc h p'.1 = 0 := funext fun i => by
    change pt (σ ⟨k + i, _⟩) = 0
    rw [hσ _ (by simp)]
    rfl
  have hp'c : ∀ j : Fin n, σ j ≠ .mid → p'.1 j ∉ Ioo (-1 : ℝ) 1 := fun j hj => pt_not_mem _ hj
  have hp'z : U'.φ _ p' = U.φ _ p := by
    rw [FramedCornerEmb.aff_φ_last, hAp]
  -- the supports of the box star and their preimages
  set W : ∀ k : Fin (n + 1), Set (Fin k → ℝ) := fun k => {v | S.Mem k ((), v)}
  have hSW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), S.Mem k ((), v) ↔ v ∈ W k := fun _ _ => Iff.rfl
  have hWr : ∀ k : Fin (n + 1), W k ⊆ range (U'.val k (Nat.lt_succ_iff.1 k.2)) := by
    intro k v hv
    obtain ⟨y, hy, hyv⟩ := (hbox k (Nat.lt_succ_iff.1 k.2) v).1 hv
    set x : Fin k → ℝ := fun i => (y.1 i - a (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)) /
        b (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)
    have hx : x ∈ cornerCube (Corner.restr σ k) := fun i => hA.back _ _ (y.2 i) (hy i)
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [← hyv]
    have e : (⟨FramedCornerEmb.affV a b k (Nat.lt_succ_iff.1 k.2) x,
        hA.affV_mem k (Nat.lt_succ_iff.1 k.2) hx⟩ : cornerCube (Corner.restr σ ⟨k, k.2⟩)) = y := by
      apply Subtype.ext
      funext i
      change b _ * ((y.1 i - a _) / b _) + a _ = y.1 i
      field_simp [(hb (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)).ne']
      ring
    exact congrArg (U.val k (Nat.lt_succ_iff.1 k.2)) e
  have hpre : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ),
      v ∈ U'.pre W k ↔ v ∈ cornerCube (Corner.restr σ k) := by
    intro k v
    refine ⟨fun ⟨hv, _⟩ => hv, fun hv => ⟨hv, (hbox k (Nat.lt_succ_iff.1 k.2) _).2
      ⟨⟨FramedCornerEmb.affV a b k (Nat.lt_succ_iff.1 k.2) v,
        hA.affV_mem k (Nat.lt_succ_iff.1 k.2) hv⟩, fun i => hA.mapsO _ _ (hv i), rfl⟩⟩⟩
  have hWp : FramedHomeo.ProjClosed W := projClosed_of_mem hSW
  set E := U'.preHomeo hZ hI' W hWr
  set E' := E.symm (U'.projClosed_pre hWp)
  have hFib : FibBdd (U'.pre W) := by
    have e : U'.pre W = fun j => cornerCube (Corner.restr σ j) :=
      funext fun k => Set.ext (hpre k)
    rw [e]
    exact fibBdd_cornerCube σ
  have h3 := isBundleTower_cstarTower M hC hM finite_range_pointStrat zM (pointStarBase _)
    PUnit.unit rfl C
  obtain ⟨hSB, hSL, hSE⟩ : S.IsBundleTower ∧ S.HasSingularLimits ∧ S.HasEntrBundles :=
    ⟨h3.1, h3.2.1, h3.2.2.1⟩
  obtain ⟨P, hPB, -, hPL, hPW, hPs⟩ := exists_pushTower' hSB hSW E' hFib
  have hPL := hPL hSL
  have hP := hasEntrBundles_of_isBundleTower P hPB hPL
  obtain ⟨φ₁, hφ₁, hc₁⟩ := exists_lowerEmb_of_stageSetoid' hSE hP hSW hPW E' hPs
  obtain ⟨φ₂, hφ₂, hc₂⟩ := M.exists_lowerEmb_cstarMeshC hC hM zM C hSE
  have hPZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ),
      P.Mem k ((), v) ↔ v ∈ cornerCube (Corner.restr σ k) := fun k v => (hPW k v).trans (hpre k v)
  refine ⟨U', hU', p', hp'0, hp'c, hp'z, P, hPB, hPL, hP, hPZ, φ₂.comp φ₁, hφ₁.trans hφ₂,
    fun v => ?_⟩
  have e₁ : (P.zHomeo hPZ).symm v = (P.zHomeo hPW).symm ⟨v.1, (hpre _ _).2 v.2⟩ := rfl
  change φ₂ (φ₁ (cellOf P hP ((P.zHomeo hPZ).symm v))) = _
  rw [e₁, hc₁, hc₂]
  congr 1
  rw [Homeomorph.eq_symm_apply]
  apply Subtype.ext
  change (M.topFlat _).1.2 = (U'.φ (Fin.last n) v).1
  rw [topFlat_cstarInclC]
  refine (congrArg Prod.snd (topFlat_zHomeo_symm (N := S) hSW _)).trans ?_
  rfl

end BoxChart

end NMesh

end FCT.Mesh
