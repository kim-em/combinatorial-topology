module

public import FCT.Coarsening.PLTower
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Glue

/-!
# A framed homeomorphism with no piecewise linear replacement

Two stagewise supports `Z, W ⊆ ℝ³` (stages in `ℝ⁰, ℝ¹, ℝ², ℝ³`) that are framed homeomorphic, but
admit no framed homeomorphism `Z → W` whose top stage map is piecewise linear on `Z` (Tau Ceti
`IsPLOn`, as in `NMesh.FramedHomeo.IsPL`).

* `Z 1 = W 1 = [0, 1)`;
* `Z 2 = W 2 = {0} ∪ {0 < y < x < 1}`;
* `Z 3 = {0} ∪ {0 < z < y < x < 1}`, the open simplex with vertices `0, e₀, e₀ + e₁,
  e₀ + e₁ + e₂` together with its vertex `0`;
* `W 3 = {0} ∪ {0 < y, 0 < w, y + w < x < 1}`, the open simplex with vertices `0, e₀, e₀ + e₁,
  e₀ + e₂` together with its vertex `0`.

The fibre of `Z 3` over `(x, y)` is `(0, y)`, that of `W 3` is `(0, x - y)`.
`HauptCounter.framedHomeo` rescales the fibres: `(x, y, z) ↦ (x, y, z (x - y) / y)`.

**`HauptCounter.not_isPL`**: no framed homeomorphism `Z → W` is piecewise linear.  The point `0`
lies in `Z 3`, so a piecewise linear map is given near `0` by finitely many affine maps.  Over
`(x, y)` with `x` small and fixed, the fibre `(0, y)` of `Z 3` must be carried onto a fibre of
`W 3` of length close to the image of `x` under the first stage map, which stays positive as
`y → 0`, while finitely many affine maps can only stretch a segment of length `y` to total length
`O(y)` (a Lebesgue measure count).

The supports are not locally compact at `0`: points of the frontier (the open fibre ends over
`y → 0`) accumulate at the point `0` of `Z 3`.

The rest of the hypotheses of `NMesh.FlatFramedHauptvermutung 3` hold, so
**`HauptCounter.not_flatFramedHauptvermutung_three`**: `¬ NMesh.FlatFramedHauptvermutung 3`.
Padded by point fibres it refutes the statement in every dimension `n ≥ 3`
(`NMesh.not_flatFramedHauptvermutung`, FCT/Coarsening/HauptPad.lean).

* **`HauptCounter.isPLStrat_Z`**, **`HauptCounter.isPLStrat_W`**: both top stages are piecewise
  linear stratifications (one label), from **`HauptCounter.isPLStrat_vertex_union_openSimplex`**: a
  vertex of a simplex together with the open simplex is a union of open simplices of the complex
  of faces of the simplex.
* **`HauptCounter.meshZ`**, **`HauptCounter.meshW`**: refining bundle 3-meshes
  (`isBundleTower_meshZ`, `refines_meshZ`, and the same for `W`).  The first stage is
  `HauptCounter.fam1` (the fibre `[0, 1)` over the point); the second and third stages are
  **`HauptCounter.apexFam`**: over a point that is a stratum on its own the fibre is the point `0`,
  elsewhere it is an open interval `(0, h b)` with `h` continuous, positive away from the point and
  zero at it (**`HauptCounter.isBundle_apexFam`**).

**`HauptCounter.not_isLocallyClosed_Z3`**: `Z 3` is not locally closed.  For compact supports the
Hauptvermutung holds in every dimension (`NMesh.flatFramedHauptvermutungCompact`); the named Prop
**`NMesh.FlatFramedHauptvermutungLocClosed n`** is the form for locally closed (equivalently,
locally compact) supports, which covers closed and open supports
(`FlatFramedHauptvermutungLocClosed.compact`).
-/

@[expose] public section

noncomputable section

open Set Function Metric MeasureTheory Filter Topology

namespace FCT.Mesh.HauptCounter

/-! ### The supports -/

/-- The first stage, `[0, 1)`. -/
def Z1 : Set (Fin 1 → ℝ) := {v | 0 ≤ v 0 ∧ v 0 < 1}

/-- The second stage, `{0} ∪ {0 < y < x < 1}`. -/
def Z2 : Set (Fin 2 → ℝ) := {v | v = 0 ∨ (0 < v 1 ∧ v 1 < v 0 ∧ v 0 < 1)}

/-- The top stage of the source, `{0} ∪ {0 < z < y < x < 1}`. -/
def Z3 : Set (Fin 3 → ℝ) := {v | v = 0 ∨ (0 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0 ∧ v 0 < 1)}

/-- The top stage of the target, `{0} ∪ {0 < y, 0 < w, y + w < x < 1}`. -/
def W3 : Set (Fin 3 → ℝ) := {v | v = 0 ∨ (0 < v 1 ∧ 0 < v 2 ∧ v 1 + v 2 < v 0 ∧ v 0 < 1)}

/-- The source supports. -/
def Z : ∀ k : Fin 4, Set (Fin k → ℝ)
  | ⟨0, _⟩ => Set.univ
  | ⟨1, _⟩ => Z1
  | ⟨2, _⟩ => Z2
  | ⟨3, _⟩ => Z3

/-- The target supports. -/
def W : ∀ k : Fin 4, Set (Fin k → ℝ)
  | ⟨0, _⟩ => Set.univ
  | ⟨1, _⟩ => Z1
  | ⟨2, _⟩ => Z2
  | ⟨3, _⟩ => W3

lemma vec2_ext {v w : Fin 2 → ℝ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i
  exacts [h0, h1]

lemma vec3_ext {v w : Fin 3 → ℝ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i
  exacts [h0, h1, h2]

lemma init_mem_Z1 {v : Fin 2 → ℝ} (hv : v ∈ Z2) : Fin.init v ∈ Z1 := by
  rcases hv with rfl | ⟨h1, h2, h3⟩
  · exact ⟨le_rfl, by norm_num [Fin.init]⟩
  · exact ⟨(h1.trans h2).le, h3⟩

lemma init_mem_Z2 {v : Fin 3 → ℝ} (hv : v ∈ Z3) : Fin.init v ∈ Z2 := by
  rcases hv with rfl | ⟨h1, h2, h3, h4⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h1.trans h2, h3, h4⟩

lemma init_mem_Z2' {v : Fin 3 → ℝ} (hv : v ∈ W3) : Fin.init v ∈ Z2 := by
  rcases hv with rfl | ⟨h1, h2, h3, h4⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h1, by change v 1 < v 0; linarith, h4⟩

/-! ### No piecewise linear framed homeomorphism -/

/-- **The obstruction**, for stage maps with plain types: no top stage map over framed stage maps
`e₁, e₂` that is increasing on the fibres of the second stage is piecewise linear near `0`. -/
theorem false_of_isPLOn (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hF : TauCeti.IsPLOn F Z3)
    (e1 : Z1 ≃ₜ Z1) (e2 : Z2 ≃ₜ Z2) (e3 : Z3 ≃ₜ W3) (hFE : ∀ u : Z3, F u.1 = (e3 u).1)
    (fr1 : ∀ z : Z2, Fin.init (e2 z).1 = (e1 ⟨Fin.init z.1, init_mem_Z1 z.2⟩).1)
    (fr2 : ∀ u : Z3, Fin.init (e3 u).1 = (e2 ⟨Fin.init u.1, init_mem_Z2 u.2⟩).1)
    (mono1 : ∀ z z' : Z2, z.1 0 = z'.1 0 → z.1 1 < z'.1 1 → (e2 z).1 1 < (e2 z').1 1) :
    False := by
  obtain ⟨V, hV, hpa⟩ := TauCeti.isPLOn_iff.1 hF 0 (Or.inl rfl)
  obtain ⟨N, C, A, -, hcov, hA⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hpa
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hV
  set x : ℝ := min (δ / 2) (1 / 2) with hxdef
  have hx0 : 0 < x := lt_min (by linarith) (by norm_num)
  have hxδ : x < δ := (min_le_left _ _).trans_lt (by linarith)
  have hx1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
  -- the base point `x` and the points `(x, y)` of the second stage
  have ha : (![x] : Fin 1 → ℝ) ∈ Z1 := ⟨hx0.le, hx1⟩
  have hp : ∀ y, 0 < y → y < x → (![x, y] : Fin 2 → ℝ) ∈ Z2 := fun y hy hyx ↦
    Or.inr ⟨hy, hyx, hx1⟩
  set x' : ℝ := (e1 ⟨![x], ha⟩).1 0 with hx'def
  have hinit : ∀ y (hy : (![x, y] : Fin 2 → ℝ) ∈ Z2),
      (e2 ⟨![x, y], hy⟩).1 0 = x' := fun y hy ↦ by
    have h := congrFun (fr1 ⟨![x, y], hy⟩) 0
    have e : (⟨Fin.init ![x, y], init_mem_Z1 hy⟩ : Z1) = ⟨![x], ha⟩ :=
      Subtype.ext (by ext i; fin_cases i; rfl)
    rw [e] at h
    exact h
  -- `x' > 0`, by injectivity of `e₂` on the fibre over `x`
  have hx'0 : 0 < x' := by
    by_contra hneg
    have hzero : ∀ y (hy : (![x, y] : Fin 2 → ℝ) ∈ Z2), (e2 ⟨![x, y], hy⟩).1 = 0 := fun y hy ↦ by
      rcases (e2 ⟨![x, y], hy⟩).2 with h | ⟨h1, h2, -⟩
      · exact h
      · rw [hinit y hy] at h2; exact absurd (h1.trans h2) hneg
    have h1 := hzero (x / 3) (hp _ (by linarith) (by linarith))
    have h2 := hzero (2 * x / 3) (hp _ (by linarith) (by linarith))
    have := congrArg (fun v : Z2 ↦ v.1 1) (e2.injective (Subtype.ext (h1.trans h2.symm)))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  have hx'1 : x' < 1 := (e1 ⟨![x], ha⟩).2.2
  -- the preimage of `(x', x'/2)`
  have hq : (![x', x' / 2] : Fin 2 → ℝ) ∈ Z2 := Or.inr ⟨by simp; linarith, by simp; linarith,
    by simpa using hx'1⟩
  set p₀ := e2.symm ⟨![x', x' / 2], hq⟩ with hp₀def
  have hp₀e : e2 p₀ = ⟨![x', x' / 2], hq⟩ := e2.apply_symm_apply _
  have hp₀x : p₀.1 0 = x := by
    have h := fr1 p₀
    rw [hp₀e] at h
    have h' : e1 ⟨Fin.init p₀.1, init_mem_Z1 p₀.2⟩ = e1 ⟨![x], ha⟩ := Subtype.ext (by
      rw [← h]; ext i; fin_cases i; rfl)
    have := congrArg (fun v : Z1 ↦ v.1 0) (e1.injective h')
    simpa [Fin.init] using this
  set y₀ := p₀.1 1 with hy₀def
  have hy₀ : 0 < y₀ ∧ y₀ < x := by
    rcases p₀.2 with h | ⟨h1, h2, -⟩
    · have := congrFun h 0; rw [hp₀x] at this; simp at this; linarith
    · rw [hp₀x] at h2; exact ⟨h1, h2⟩
  -- the Lipschitz constant of the finitely many affine pieces
  set Λ : ℝ := ∑ i, ‖(A i).contLinear‖ with hΛdef
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set y : ℝ := min (y₀ / 2) (x' / (2 * Λ + 2)) with hydef
  have hy0 : 0 < y := lt_min (by linarith [hy₀.1]) (div_pos hx'0 (by linarith))
  have hyy₀ : y < y₀ := (min_le_left _ _).trans_lt (by linarith [hy₀.1])
  have hyx : y < x := hyy₀.trans hy₀.2
  have hΛy : Λ * y < x' / 2 := by
    have h1 : y ≤ x' / (2 * Λ + 2) := min_le_right _ _
    have h2 : Λ * y ≤ Λ * (x' / (2 * Λ + 2)) := mul_le_mul_of_nonneg_left h1 hΛ
    have h3 : Λ * (x' / (2 * Λ + 2)) < x' / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  -- the image `(x', y')` of `(x, y)`
  set py : Z2 := ⟨![x, y], hp y hy0 hyx⟩ with hpydef
  set y' : ℝ := (e2 py).1 1 with hy'def
  have hy'x : y' < x' / 2 := by
    have := mono1 py p₀ (by simp [py, hp₀x]) (by simpa [py] using hyy₀)
    rw [hp₀e] at this
    simpa using this
  have hey : (e2 py).1 = ![x', y'] := vec2_ext (hinit y _) rfl
  have hy'0 : 0 < y' := by
    rcases (e2 py).2 with h | ⟨h1, -, -⟩
    · have := congrFun h 0; rw [hinit y _] at this; simp at this; linarith
    · exact h1
  -- the fibre over `(x, y)` lies in the neighbourhood `V` of `0`
  set S : Set (Fin 3 → ℝ) := {u | u 0 = x ∧ u 1 = y ∧ 0 < u 2 ∧ u 2 < y} with hSdef
  have hSV : S ⊆ V := fun u hu ↦ by
    refine hball ⟨?_, Or.inr ⟨hu.2.2.1, hu.2.1 ▸ hu.2.2.2, hu.1 ▸ hu.2.1 ▸ hyx, hu.1 ▸ hx1⟩⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    intro i; fin_cases i
    · simp [hu.1, abs_of_pos hx0, hxδ]
    · simp [hu.2.1, abs_of_pos hy0]; linarith
    · simp [abs_of_pos hu.2.2.1]; linarith [hu.2.2.2]
  -- the image of the fibre covers `(0, x' - y')`
  have hcover : Ioo 0 (x' - y') ⊆ ⋃ i, (fun u ↦ A i u 2) '' (S ∩ C i) := by
    intro t ht
    have hw : (![x', y', t] : Fin 3 → ℝ) ∈ W3 := Or.inr ⟨by simpa using hy'0, by simpa using ht.1,
      by simp; linarith [ht.2], by simpa using hx'1⟩
    set u := e3.symm ⟨_, hw⟩ with hudef
    have hue : e3 u = ⟨_, hw⟩ := e3.apply_symm_apply _
    have hu2 : e2 ⟨Fin.init u.1, init_mem_Z2 u.2⟩ = e2 py := by
      apply Subtype.ext
      rw [← fr2 u, hue, hey]
      ext i; fin_cases i <;> rfl
    have hu' : Fin.init u.1 = ![x, y] := congrArg Subtype.val (e2.injective hu2)
    have hu0 : u.1 0 = x := by simpa [Fin.init] using congrFun hu' 0
    have hu1 : u.1 1 = y := by simpa [Fin.init] using congrFun hu' 1
    have huS : u.1 ∈ S := by
      rcases u.2 with h | ⟨h1, h2, -, -⟩
      · have := congrFun h 0; rw [hu0] at this; simp at this; linarith
      · exact ⟨hu0, hu1, h1, hu1 ▸ h2⟩
    have hFu : F u.1 = ![x', y', t] := by rw [hFE, hue]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hSV huS))
    refine mem_iUnion.2 ⟨i, u.1, ⟨huS, hi⟩, ?_⟩
    show A i u.1 2 = t
    rw [← hA i ⟨hSV huS, hi⟩, hFu]
    rfl
  -- each piece stretches the fibre by at most its Lipschitz constant
  have hdiam : ∀ i, ediam ((fun u ↦ A i u 2) '' (S ∩ C i)) ≤
      ENNReal.ofReal (‖(A i).contLinear‖ * y) := fun i ↦ by
    refine ediam_le ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have huu : ‖u - u'‖ ≤ y := by
      refine (pi_norm_le_iff_of_nonneg hy0.le).2 fun j ↦ ?_
      fin_cases j
      · simp [hu.1.1, hu'.1.1]; exact hy0.le
      · simp [hu.1.2.1, hu'.1.2.1]; exact hy0.le
      · show ‖u 2 - u' 2‖ ≤ y
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hu.1.2.2.1, hu.1.2.2.2, hu'.1.2.2.1, hu'.1.2.2.2]
    calc |A i u 2 - A i u' 2| = ‖(A i u - A i u') 2‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖A i u - A i u'‖ := norm_le_pi_norm _ _
      _ = ‖(A i).contLinear (u - u')‖ := by rw [← vsub_eq_sub, ← vsub_eq_sub,
          ContinuousAffineMap.contLinear_apply_vsub]
      _ ≤ ‖(A i).contLinear‖ * ‖u - u'‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(A i).contLinear‖ * y := mul_le_mul_of_nonneg_left huu (norm_nonneg _)
  -- the measure count
  have hvol : ENNReal.ofReal (x' - y') ≤ ENNReal.ofReal (Λ * y) := by
    calc ENNReal.ofReal (x' - y') = volume (Ioo 0 (x' - y')) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (⋃ i, (fun u ↦ A i u 2) '' (S ∩ C i)) := measure_mono hcover
      _ ≤ ∑ i, volume ((fun u ↦ A i u 2) '' (S ∩ C i)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ENNReal.ofReal (‖(A i).contLinear‖ * y) :=
          Finset.sum_le_sum fun i _ ↦ (Real.volume_le_diam _).trans (hdiam i)
      _ = ENNReal.ofReal (Λ * y) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) hy0.le,
            hΛdef, Finset.sum_mul]
  have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ hy0.le)).1 hvol
  linarith

/-! ### The framed homeomorphism -/

/-- The fibre rescaling `(x, y, z) ↦ (x, y, z (x - y) / y)`. -/
def fwd (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, v 2 * (v 0 - v 1) / v 1]

/-- The inverse rescaling `(x, y, w) ↦ (x, y, w y / (x - y))`. -/
def bwd (w : Fin 3 → ℝ) : Fin 3 → ℝ := ![w 0, w 1, w 2 * w 1 / (w 0 - w 1)]

lemma fwd_zero : fwd 0 = 0 := vec3_ext (by simp [fwd]) (by simp [fwd]) (by simp [fwd])

lemma bwd_zero : bwd 0 = 0 := vec3_ext (by simp [bwd]) (by simp [bwd]) (by simp [bwd])

lemma fwd_mem {v : Fin 3 → ℝ} (hv : v ∈ Z3) : fwd v ∈ W3 := by
  rcases hv with rfl | ⟨k1, k2, k3, k4⟩
  · rw [fwd_zero]; exact Or.inl rfl
  · refine Or.inr ⟨by simpa [fwd] using k1.trans k2, ?_, ?_, by simpa [fwd] using k4⟩
    · simp only [fwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact div_pos (mul_pos k1 (by linarith)) (k1.trans k2)
    · simp only [fwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hy : 0 < v 1 := k1.trans k2
      have : v 2 * (v 0 - v 1) / v 1 < v 0 - v 1 := by
        rw [div_lt_iff₀ hy]; nlinarith
      linarith

lemma bwd_mem {w : Fin 3 → ℝ} (hw : w ∈ W3) : bwd w ∈ Z3 := by
  rcases hw with rfl | ⟨k1, k2, k3, k4⟩
  · rw [bwd_zero]; exact Or.inl rfl
  · have hd : 0 < w 0 - w 1 := by linarith
    refine Or.inr ⟨?_, ?_, by simp [bwd]; linarith, by simpa [bwd] using k4⟩
    · simp only [bwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact div_pos (mul_pos k2 k1) hd
    · show w 2 * w 1 / (w 0 - w 1) < w 1
      rw [div_lt_iff₀ hd]
      nlinarith [mul_lt_mul_of_pos_left (show w 2 < w 0 - w 1 by linarith) k1]

lemma bwd_fwd {v : Fin 3 → ℝ} (hv : v ∈ Z3) : bwd (fwd v) = v := by
  rcases hv with rfl | ⟨k1, k2, k3, -⟩
  · rw [fwd_zero, bwd_zero]
  · have hy : v 1 ≠ 0 := (k1.trans k2).ne'
    have hd : v 0 - v 1 ≠ 0 := by linarith
    refine vec3_ext (by simp [fwd, bwd]) (by simp [fwd, bwd]) ?_
    simp only [fwd, bwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp

lemma fwd_bwd {w : Fin 3 → ℝ} (hw : w ∈ W3) : fwd (bwd w) = w := by
  rcases hw with rfl | ⟨k1, k2, k3, -⟩
  · rw [bwd_zero, fwd_zero]
  · have hy : w 1 ≠ 0 := k1.ne'
    have hd : w 0 - w 1 ≠ 0 := by linarith
    refine vec3_ext (by simp [fwd, bwd]) (by simp [fwd, bwd]) ?_
    simp only [fwd, bwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp

lemma norm_le_of_coords {u v : Fin 3 → ℝ} (h0 : |u 0| ≤ ‖v‖) (k1 : |u 1| ≤ ‖v‖)
    (k2 : |u 2| ≤ ‖v‖) : ‖u‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  fin_cases i
  exacts [h0, k1, k2]

lemma abs_le_norm3 (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i

/-- A map fixing `0` and not increasing norms on `s` is continuous within `s` at `0`. -/
lemma continuousWithinAt_zero {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {s : Set (Fin 3 → ℝ)}
    (h0 : f 0 = 0) (h : ∀ u ∈ s, ‖f u‖ ≤ ‖u‖) : ContinuousWithinAt f s 0 := by
  refine Metric.continuousWithinAt_iff.2 fun ε hε ↦ ⟨ε, hε, fun {u} hu hd ↦ ?_⟩
  rw [dist_zero_right] at hd
  rw [h0, dist_zero_right]
  exact (h u hu).trans_lt hd

lemma continuousOn_fwd : ContinuousOn fwd Z3 := by
  intro v hv
  rcases hv with rfl | ⟨k1, k2, -, -⟩
  · refine continuousWithinAt_zero fwd_zero fun u hu ↦ ?_
    refine norm_le_of_coords (by simpa [fwd] using abs_le_norm3 u 0)
      (by simpa [fwd] using abs_le_norm3 u 1) ?_
    rcases hu with rfl | ⟨k1, k2, k3, -⟩
    · simp [fwd]
    · simp only [fwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hy : 0 < u 1 := k1.trans k2
      rw [abs_of_pos (div_pos (mul_pos k1 (by linarith)) hy)]
      refine le_trans ?_ (abs_le_norm3 u 0)
      rw [div_le_iff₀ hy]
      have : 0 ≤ u 0 := by linarith
      calc u 2 * (u 0 - u 1) ≤ u 1 * (u 0 - u 1) :=
            mul_le_mul_of_nonneg_right k2.le (by linarith)
        _ ≤ |u 0| * u 1 := by rw [abs_of_nonneg this]; nlinarith
  · refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact (continuous_apply 0).continuousAt
    · exact (continuous_apply 1).continuousAt
    · show ContinuousAt (fun v : Fin 3 → ℝ ↦ v 2 * (v 0 - v 1) / v 1) v
      exact ((continuous_apply 2).continuousAt.mul ((continuous_apply 0).continuousAt.sub
        (continuous_apply 1).continuousAt)).div (continuous_apply 1).continuousAt
        (k1.trans k2).ne'

lemma continuousOn_bwd : ContinuousOn bwd W3 := by
  intro w hw
  rcases hw with rfl | ⟨k1, k2, k3, -⟩
  · refine continuousWithinAt_zero bwd_zero fun u hu ↦ ?_
    refine norm_le_of_coords (by simpa [bwd] using abs_le_norm3 u 0)
      (by simpa [bwd] using abs_le_norm3 u 1) ?_
    rcases hu with rfl | ⟨k1, k2, k3, -⟩
    · simp [bwd]
    · simp only [bwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hd : 0 < u 0 - u 1 := by linarith
      rw [abs_of_pos (div_pos (mul_pos k2 k1) hd)]
      refine le_trans ?_ (abs_le_norm3 u 1)
      rw [div_le_iff₀ hd, abs_of_pos k1]
      nlinarith
  · have hd : w 0 - w 1 ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact (continuous_apply 0).continuousAt
    · exact (continuous_apply 1).continuousAt
    · show ContinuousAt (fun v : Fin 3 → ℝ ↦ v 2 * v 1 / (v 0 - v 1)) w
      exact ((continuous_apply 2).continuousAt.mul (continuous_apply 1).continuousAt).div
        ((continuous_apply 0).continuousAt.sub (continuous_apply 1).continuousAt) hd

/-- The top stage map: the fibre rescaling, a homeomorphism `Z 3 ≃ₜ W 3`. -/
def e3 : Z3 ≃ₜ W3 where
  toFun v := ⟨fwd v.1, fwd_mem v.2⟩
  invFun w := ⟨bwd w.1, bwd_mem w.2⟩
  left_inv v := Subtype.ext (bwd_fwd v.2)
  right_inv w := Subtype.ext (fwd_bwd w.2)
  continuous_toFun :=
    (continuousOn_fwd.comp_continuous continuous_subtypeVal fun v ↦ v.2).subtype_mk _
  continuous_invFun :=
    (continuousOn_bwd.comp_continuous continuous_subtypeVal fun w ↦ w.2).subtype_mk _

/-- The stage maps: identities below the top, the fibre rescaling at the top. -/
def stageMap : ∀ k : Fin 4, Z k ≃ₜ W k
  | ⟨0, _⟩ => Homeomorph.refl _
  | ⟨1, _⟩ => Homeomorph.refl _
  | ⟨2, _⟩ => Homeomorph.refl _
  | ⟨3, _⟩ => e3

lemma init_fwd (v : Fin 3 → ℝ) : Fin.init (fwd v) = Fin.init v := by
  ext i; fin_cases i <;> rfl

/-- **`Z` and `W` are framed homeomorphic**, by the fibre rescaling. -/
def framedHomeo : NMesh.FramedHomeo Z W where
  e := stageMap
  framed k hk z hz := by
    match k, hk with
    | 0, _ => exact Subsingleton.elim _ _
    | 1, _ => rfl
    | 2, _ => exact init_fwd z.1
  mono k hk z z' hzz' hlt := by
    match k, hk with
    | 0, _ => exact hlt
    | 1, _ => exact hlt
    | 2, _ =>
      change fwd z.1 2 < fwd z'.1 2
      have hz : z.1 ∈ Z3 := z.2
      have h0 : z.1 0 = z'.1 0 := congrFun hzz' 0
      have hh1 : z.1 1 = z'.1 1 := congrFun hzz' 1
      simp only [fwd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rcases hz with h | ⟨k1, k2, k3, -⟩
      · -- over `(0, 0)` the fibre is a point
        have hz' : z'.1 ∈ Z3 := z'.2
        rcases hz' with h' | ⟨k1', k2', -, -⟩
        · exact absurd (h ▸ h' ▸ hlt) (lt_irrefl _)
        · have := congrFun h 1; simp at this; linarith
      · rw [← h0, ← hh1]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (by linarith)) (k1.trans k2)

/-- **No framed homeomorphism `Z → W` is piecewise linear**, although `Z` and `W` are framed
homeomorphic (`framedHomeo`). -/
theorem not_isPL (E : NMesh.FramedHomeo Z W) : ¬ E.IsPL := by
  intro hPL
  obtain ⟨F, hF, hFE⟩ := hPL ⟨3, by omega⟩
  refine false_of_isPLOn F hF (E.e ⟨1, by omega⟩) (E.e ⟨2, by omega⟩) (E.e ⟨3, by omega⟩) hFE
    (fun z ↦ E.framed 1 (by omega) z (init_mem_Z1 z.2))
    (fun u ↦ E.framed 2 (by omega) u (init_mem_Z2 u.2)) fun z z' h0 k1 ↦ ?_
  exact E.mono 1 (by omega) z z' (by ext i; fin_cases i; exact h0) k1

/-! ### The supports are piecewise linear -/

section Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points with a dual family of affine functions (`l i (p j) = δᵢⱼ`) are affinely independent. -/
lemma affineIndependent_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → E)
    (l : ι → E →ᵃ[ℝ] ℝ) (h : ∀ i j, l i (p j) = if i = j then 1 else 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w1 w2 hw1 hw2 heq
  funext j
  have := congrArg (l j) heq
  rw [Finset.map_affineCombination _ _ _ hw1, Finset.map_affineCombination _ _ _ hw2,
    Finset.affineCombination_eq_linear_combination _ _ _ hw1,
    Finset.affineCombination_eq_linear_combination _ _ _ hw2] at this
  simpa [h] using this

/-- **The open simplex with one vertex is a piecewise linear stratification** (with one label):
`p` are the vertices, `l` their barycentric coordinates, and the set is the vertex `p i₀` together
with the points of positive barycentric coordinates. -/
theorem isPLStrat_vertex_union_openSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → E)
    (l : ι → E →ᵃ[ℝ] ℝ) (hlp : ∀ i j, l i (p j) = if i = j then 1 else 0)
    (hsum : ∀ v, ∑ i, l i v = 1) (hrep : ∀ v, ∑ i, l i v • p i = v) (i₀ : ι)
    {S : Set E} (hS : ∀ v, v ∈ S ↔ v = p i₀ ∨ ∀ i, 0 < l i v) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧
      ∀ z : S, ∃ s ∈ K.faces, z.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
        ∀ v ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)), v ∈ S := by
  classical
  set σ : Finset E := Finset.univ.image p with hσ
  have hind : AffineIndependent ℝ ((↑) : σ → E) :=
    (affineIndependent_of_dual p l hlp).range.mono (by simp [σ])
  let K := Geometry.SimplicialComplex.ofSimplices (𝕜 := ℝ) (fun _ : Unit ↦ σ) (fun _ ↦ hind)
    (fun _ _ ↦ by simp)
  have hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ s ⊆ σ := fun s ↦ by
    simp [K, Geometry.SimplicialComplex.mem_ofSimplices_faces]
  have hσK : σ ∈ K.faces := (hK σ).2 ⟨⟨_, Finset.mem_image_of_mem p (Finset.mem_univ i₀)⟩, subset_rfl⟩
  -- the zero set of a coordinate contains the facet opposite to its vertex
  have hzero : ∀ (j : ι) (t : Finset E), t ⊆ σ → p j ∉ t →
      convexHull ℝ (t : Set E) ⊆ {v | l j v = 0} := fun j t ht hj ↦ by
    refine convexHull_min (fun v hv ↦ ?_) ((convex_singleton (0 : ℝ)).affine_preimage (l j))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (ht hv)
    have hij : i ≠ j := fun e ↦ hj (e ▸ hv)
    simp [hlp, hij.symm]
  have hnonneg : ∀ (j : ι), convexHull ℝ (σ : Set E) ⊆ {v | 0 ≤ l j v} := fun j ↦ by
    refine convexHull_min (fun v hv ↦ ?_) ((convex_Ici (0 : ℝ)).affine_preimage (l j))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    change 0 ≤ l j (p i)
    rw [hlp]; split_ifs <;> norm_num
  refine ⟨K, (σ.powerset.finite_toSet).subset fun s hs ↦ by simpa using ((hK s).1 hs).2, ?_⟩
  rintro ⟨z, hz⟩
  rcases (hS z).1 hz with rfl | hpos
  · -- the vertex
    refine ⟨{p i₀}, (hK _).2 ⟨Finset.singleton_nonempty _, by simp [σ]⟩, ?_, fun v hv ↦ ?_⟩
    · simp
    · simp only [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton,
        mem_singleton_iff] at hv
      exact (hS v).2 (Or.inl hv)
  · -- the open simplex
    refine ⟨σ, hσK, ?_, fun v hv ↦ (hS v).2 (Or.inr fun j ↦ ?_)⟩
    · have hzc : z ∈ convexHull ℝ (σ : Set E) := by
        rw [← hrep z]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hpos i).le) (hsum z)
          fun i _ ↦ subset_convexHull ℝ _ (by simp [σ])
      obtain ⟨t, ht, htσ, hzt⟩ :=
        Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hσK hzc
      suffices e : t = σ by rwa [e] at hzt
      by_contra hne
      obtain ⟨_, hjσ, hjt⟩ := Finset.exists_of_ssubset (htσ.ssubset_of_ne hne)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hjσ
      have := hzero j t htσ hjt (intrinsicInterior_subset hzt)
      exact (hpos j).ne' this
    · have hvc := intrinsicInterior_subset hv
      refine (hnonneg j hvc).lt_of_ne fun hj ↦ ?_
      set σ' := (Finset.univ.erase j).image p
      have hσ'σ : σ' ⊆ σ := Finset.image_subset_image (Finset.subset_univ _)
      have hσ'K : σ' ∈ K.faces := by
        refine (hK _).2 ⟨?_, hσ'σ⟩
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hem
        have := hsum v
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hem, ← hj] at this
        simp at this
      have hvσ' : v ∈ convexHull ℝ (σ' : Set E) := by
        have hs : ∑ i ∈ Finset.univ.erase j, l i v = 1 := by
          rw [← hsum v, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hj, zero_add]
        have hr : ∑ i ∈ Finset.univ.erase j, l i v • p i = v := by
          conv_rhs => rw [← hrep v, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hj,
            zero_smul, zero_add]
        rw [← hr]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnonneg i hvc) hs
          fun i hi ↦ subset_convexHull ℝ _ (Finset.mem_image_of_mem p hi)
      have hsub := Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull
        hσK hσ'K hv hvσ'
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem p
        (Finset.mem_univ j)))
      have := congrArg (l j) hij
      simp [hlp, (Finset.ne_of_mem_erase hi).symm] at this

end Simplex

/-- The coordinate functions, as affine maps. -/
def coordA (j : Fin 3) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj j : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap

@[simp] lemma coordA_apply (j : Fin 3) (v : Fin 3 → ℝ) : coordA j v = v j := rfl

/-- The vertices of the simplex of `Z 3`. -/
def pZ : Fin 4 → (Fin 3 → ℝ) := ![0, ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]

/-- The barycentric coordinates of the simplex of `Z 3`. -/
def lZ : Fin 4 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  ![AffineMap.const ℝ _ 1 - coordA 0, coordA 0 - coordA 1, coordA 1 - coordA 2, coordA 2]

/-- The vertices of the simplex of `W 3`. -/
def pW : Fin 4 → (Fin 3 → ℝ) := ![0, ![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]

/-- The barycentric coordinates of the simplex of `W 3`. -/
def lW : Fin 4 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  ![AffineMap.const ℝ _ 1 - coordA 0, coordA 0 - coordA 1 - coordA 2, coordA 1, coordA 2]

/-- **The top stage of `Z` is a piecewise linear stratification** (one label). -/
theorem isPLStrat_Z : IsPLStrat (fun _ : Z (Fin.last 3) ↦ ()) := by
  obtain ⟨K, hK, h⟩ := isPLStrat_vertex_union_openSimplex pZ lZ
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lZ, pZ])
    (fun v ↦ by simp [Fin.sum_univ_four, lZ])
    (fun v ↦ by ext k; fin_cases k <;> simp [Fin.sum_univ_four, lZ, pZ]) 0
    (S := Z (Fin.last 3)) fun v ↦ by
      change v ∈ Z3 ↔ _
      simp only [Z3, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, pZ, lZ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, FunLike.coe_sub,
        AffineMap.coe_const, Pi.sub_apply, Function.const_apply, coordA_apply]
      constructor
      · rintro (h | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl h
        · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> (try simp) <;> linarith
      · rintro (h | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl h
        · simp at h1 h2 h3 h4
          exact Or.inr ⟨h4, by linarith, by linarith, by linarith⟩
  exact ⟨K, hK, fun z ↦ let ⟨s, hs, hz, hv⟩ := h z; ⟨s, hs, hz, fun v hv' ↦ ⟨hv v hv', rfl⟩⟩⟩

/-- **The top stage of `W` is a piecewise linear stratification** (one label). -/
theorem isPLStrat_W : IsPLStrat (fun _ : W (Fin.last 3) ↦ ()) := by
  obtain ⟨K, hK, h⟩ := isPLStrat_vertex_union_openSimplex pW lW
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lW, pW])
    (fun v ↦ by simp [Fin.sum_univ_four, lW]; ring)
    (fun v ↦ by ext k; fin_cases k <;> simp [Fin.sum_univ_four, lW, pW]; ring) 0
    (S := W (Fin.last 3)) fun v ↦ by
      change v ∈ W3 ↔ _
      simp only [W3, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, pW, lW]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, FunLike.coe_sub,
        AffineMap.coe_const, Pi.sub_apply, Function.const_apply, coordA_apply]
      constructor
      · rintro (h | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl h
        · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> (try simp) <;> linarith
      · rintro (h | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl h
        · simp at h1 h2 h3 h4
          exact Or.inr ⟨h3, h4, by linarith, by linarith⟩
  exact ⟨K, hK, fun z ↦ let ⟨s, hs, hz, hv⟩ := h z; ⟨s, hs, hz, fun v hv' ↦ ⟨hv v hv', rfl⟩⟩⟩

/-! ### Refining meshes -/

section Families

variable {B : Type} [TopologicalSpace B] {S : Type} {σ : B → S}

/-- Entrance paths out of a stratum that is a single point of a T1 space stay in it. -/
lemma entr_eq_of_singleton [T1Space B] {b₀ : B} (hb₀ : ∀ b, σ b = σ b₀ ↔ b = b₀) {s : S}
    (h : Entr σ (σ b₀) s) : s = σ b₀ := by
  refine h.eq_of_closureMeets fun v ⟨b, hb, hbv⟩ ↦ ?_
  have e : σ ⁻¹' {σ b₀} = {b₀} := Set.ext fun b ↦ by simp [hb₀]
  rw [e, closure_singleton, mem_singleton_iff] at hb
  rw [← Set.mem_singleton_iff.1 hbv, hb]

open Classical in
/-- The **apex family**: over the point `b₀`, a stratum on its own, the fibre is the point `0`;
over every other point `b` it is the open interval `(0, h b)`. -/
def apexFam (b₀ : B) (hb₀ : ∀ b, σ b = σ b₀ ↔ b = b₀) (h : B → ℝ) (hcont : Continuous h)
    (h0 : h b₀ = 0) (hpos : ∀ b, b ≠ b₀ → 0 < h b) : MeshFamily σ where
  lo _ := 0
  hi := h
  loClosed s := s = σ b₀
  hiClosed s := s = σ b₀
  ncut s := if s = σ b₀ then 1 else 0
  cut _ _ _ := 0
  lo_le_hi b := by
    by_cases hb : b = b₀
    · rw [hb, h0]
    · exact (hpos b hb).le
  closed_of_eq b e := by
    by_cases hb : b = b₀
    · rw [hb]; exact ⟨rfl, rfl⟩
    · exact absurd e (hpos b hb).ne
  cut_lt b {i j} hij hj := by split_ifs at hj <;> omega
  cut_mem b {i} hi := by
    have hb : σ b = σ b₀ := by by_contra hne; simp [hne] at hi
    have hb' := (hb₀ b).1 hb
    exact ⟨Or.inr ⟨hb, rfl⟩, Or.inr ⟨hb, by rw [hb', h0]⟩⟩
  lo_cut b hc := ⟨by simp [hc], rfl⟩
  hi_cut b hc := ⟨by simp [hc], by rw [(hb₀ b).1 hc, h0]⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := hcont.continuousOn
  continuousOn_cut _ _ _ := continuousOn_const

variable {b₀ : B} {hb₀ : ∀ b, σ b = σ b₀ ↔ b = b₀} {h : B → ℝ} {hcont : Continuous h}
  {h0 : h b₀ = 0} {hpos : ∀ b, b ≠ b₀ → 0 < h b}

lemma mem_supp_apexFam {b : B} {y : ℝ} :
    y ∈ (apexFam b₀ hb₀ h hcont h0 hpos).supp b ↔ (b = b₀ ∧ y = 0) ∨ (b ≠ b₀ ∧ 0 < y ∧ y < h b) := by
  simp only [MeshFamily.supp, apexFam, mem_ofPred_eq, hb₀]
  by_cases hb : b = b₀
  · subst hb
    simp only [h0, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · linarith
      all_goals first | exact h1 | exact h2
    · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
  · simp [hb]

lemma tot_apexFam_eq_iff (q : (apexFam b₀ hb₀ h hcont h0 hpos).total) :
    (apexFam b₀ hb₀ h hcont h0 hpos).tot q = (σ b₀, 1) ↔ q.1.1 = b₀ ∧ q.1.2 = 0 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, MeshFamily.tot_eq_sing_iff]
  simp [apexFam, hb₀]

/-- The apex family is a 1-mesh bundle. -/
theorem isBundle_apexFam [T1Space B] : (apexFam b₀ hb₀ h hcont h0 hpos).IsBundle := by
  set F := apexFam b₀ hb₀ h hcont h0 hpos
  refine ⟨continuous_const, hcont, fun r s hrs p hpr hsing ↦ ?_⟩
  obtain ⟨i, hi, -⟩ := hsing
  have hr : σ p.1.1 = σ b₀ := by
    by_contra hne
    have : F.ncut (σ p.1.1) = 0 := by simp [F, apexFam, hne]
    exact absurd hi (by rw [MeshFamily.tot_fst, this]; omega)
  subst hpr
  have hs := entr_eq_of_singleton hb₀ (hr ▸ hrs)
  have hp : p.1.1 = b₀ ∧ p.1.2 = 0 := by
    have := (mem_supp_apexFam (hb₀ := hb₀)).1 p.2
    rcases this with h1 | ⟨h1, -⟩
    · exact h1
    · exact absurd ((hb₀ _).1 hr) h1
  have htot : F.tot p = (σ b₀, 1) := (tot_apexFam_eq_iff p).2 hp
  have hq : ∀ q, F.tot q = F.tot p ↔ q = p := fun q ↦ by
    rw [htot, tot_apexFam_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext (h1.trans hp.1.symm) (h2.trans hp.2.symm))
    · rintro rfl; exact hp
  refine ⟨F.tot p, ⟨by rw [htot, hs], Relation.ReflTransGen.refl, ⟨0, ?_, by rw [htot]⟩⟩,
    fun v _ hv ↦ entr_eq_of_singleton hq hv⟩
  rw [htot]; simp [F, apexFam]

end Families

/-- The first stage family: the fibre over the point is `[0, 1)`. -/
def fam1 : MeshFamily pointStrat.{0, 0} where
  lo _ := 0
  hi _ := 1
  loClosed _ := True
  hiClosed _ := False
  ncut _ := 1
  cut _ _ _ := 0
  lo_le_hi _ := zero_le_one
  closed_of_eq _ e := absurd e zero_ne_one
  cut_lt _ {i j} hij hj := by omega
  cut_mem _ {i} _ := ⟨Or.inr ⟨trivial, rfl⟩, Or.inl zero_lt_one⟩
  lo_cut _ _ := ⟨zero_lt_one, rfl⟩
  hi_cut _ hc := hc.elim
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

lemma mem_supp_fam1 {b : PUnit} {y : ℝ} : y ∈ fam1.supp b ↔ 0 ≤ y ∧ y < 1 := by
  simp only [MeshFamily.supp, fam1, mem_ofPred_eq, true_and, false_and, or_false]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1.le, h2⟩
    · exact ⟨h1.ge, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.lt_or_eq.imp id Eq.symm, h2⟩

lemma tot_fam1_eq_iff (q : fam1.total) : fam1.tot q = (PUnit.unit, 1) ↔ q.1.2 = 0 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, MeshFamily.tot_eq_sing_iff]
  simp [fam1, pointStrat]

theorem isBundle_fam1 : fam1.IsBundle := by
  refine ⟨continuous_const, continuous_const, fun r s _ p _ hsing ↦ ?_⟩
  obtain ⟨i, hi, hh⟩ := hsing
  have hi0 : i = 0 := by simpa [fam1] using hi
  subst hi0
  have htot : fam1.tot p = (PUnit.unit, 1) := Prod.ext rfl hh
  have hp := (tot_fam1_eq_iff p).1 htot
  have hq : ∀ q, fam1.tot q = fam1.tot p ↔ q = p := fun q ↦ by
    rw [htot, tot_fam1_eq_iff]
    constructor
    · intro h; exact Subtype.ext (Prod.ext rfl (h.trans hp.symm))
    · rintro rfl; exact hp
  exact ⟨fam1.tot p, ⟨Subsingleton.elim _ _, Relation.ReflTransGen.refl, ⟨0, by simp [fam1], hh⟩⟩,
    fun v _ hv ↦ entr_eq_of_singleton hq hv⟩

/-- The point `0` of the first stage. -/
def b₁ : fam1.total := ⟨(PUnit.unit, 0), mem_supp_fam1.2 ⟨le_rfl, zero_lt_one⟩⟩

lemma tot_fam1_iff (b : fam1.total) : fam1.tot b = fam1.tot b₁ ↔ b = b₁ := by
  rw [(tot_fam1_eq_iff b₁).2 rfl, tot_fam1_eq_iff]
  exact ⟨fun h ↦ Subtype.ext (Prod.ext rfl h), fun h ↦ h ▸ rfl⟩

lemma pos_of_ne_b₁ (b : fam1.total) (hb : b ≠ b₁) : 0 < b.1.2 := by
  refine (mem_supp_fam1.1 b.2).1.lt_of_ne fun e ↦ hb (Subtype.ext (Prod.ext rfl e.symm))

/-- The second stage family: over `x ∈ [0, 1)` the fibre is `{0}` if `x = 0` and `(0, x)`
otherwise. -/
abbrev fam2 : MeshFamily fam1.tot :=
  apexFam b₁ tot_fam1_iff (fun b ↦ b.1.2) (continuous_snd.comp continuous_subtypeVal) rfl
    pos_of_ne_b₁

/-- The point `0` of the second stage. -/
def b₂ : fam2.total := ⟨(b₁, 0), (mem_supp_apexFam (hb₀ := tot_fam1_iff)).2 (Or.inl ⟨rfl, rfl⟩)⟩

lemma tot_fam2_iff (q : fam2.total) : fam2.tot q = fam2.tot b₂ ↔ q = b₂ := by
  rw [(tot_apexFam_eq_iff (hb₀ := tot_fam1_iff) b₂).2 ⟨rfl, rfl⟩,
    tot_apexFam_eq_iff (hb₀ := tot_fam1_iff) q]
  exact ⟨fun h ↦ Subtype.ext (Prod.ext h.1 h.2), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

lemma mem_fam2 (q : fam2.total) : (q.1.1 = b₁ ∧ q.1.2 = 0) ∨
    (q.1.1 ≠ b₁ ∧ 0 < q.1.2 ∧ q.1.2 < q.1.1.1.2) :=
  (mem_supp_apexFam (hb₀ := tot_fam1_iff)).1 q.2

lemma eq_b₂_iff (q : fam2.total) : q = b₂ ↔ q.1.1 = b₁ ∧ q.1.2 = 0 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun h ↦ Subtype.ext (Prod.ext h.1 h.2)⟩

/-- The fibre length `y` of `Z 3`. -/
def hiZ (q : fam2.total) : ℝ := q.1.2

/-- The fibre length `x - y` of `W 3`. -/
def hiW (q : fam2.total) : ℝ := q.1.1.1.2 - q.1.2

lemma pos_hiZ (q : fam2.total) (hq : q ≠ b₂) : 0 < hiZ q := by
  rcases mem_fam2 q with h | h
  · exact absurd ((eq_b₂_iff q).2 h) hq
  · exact h.2.1

lemma pos_hiW (q : fam2.total) (hq : q ≠ b₂) : 0 < hiW q := by
  rcases mem_fam2 q with h | h
  · exact absurd ((eq_b₂_iff q).2 h) hq
  · exact sub_pos.2 h.2.2

/-- The third stage family of `Z`. -/
abbrev fam3Z : MeshFamily fam2.tot :=
  apexFam b₂ tot_fam2_iff hiZ (continuous_snd.comp continuous_subtypeVal) rfl pos_hiZ

/-- The third stage family of `W`. -/
abbrev fam3W : MeshFamily fam2.tot :=
  apexFam b₂ tot_fam2_iff hiW ((continuous_snd.comp (continuous_subtypeVal.comp
    (continuous_fst.comp continuous_subtypeVal))).sub (continuous_snd.comp continuous_subtypeVal))
    (by simp [hiW, b₂, b₁]) pos_hiW

/-- **A refining 3-mesh of `Z`.** -/
def meshZ : NMesh 3 := ⟨fam1, fam2, fam3Z, PUnit.unit⟩

/-- **A refining 3-mesh of `W`.** -/
def meshW : NMesh 3 := ⟨fam1, fam2, fam3W, PUnit.unit⟩

theorem isBundleTower_meshZ : meshZ.IsBundleTower :=
  ⟨isBundle_fam1, isBundle_apexFam, isBundle_apexFam, trivial⟩

theorem isBundleTower_meshW : meshW.IsBundleTower :=
  ⟨isBundle_fam1, isBundle_apexFam, isBundle_apexFam, trivial⟩

lemma eq_b₁_iff {x : ℝ} (h : ((PUnit.unit, x) : PUnit × ℝ) ∈ fam1.total) :
    (⟨(PUnit.unit, x), h⟩ : fam1.total) = b₁ ↔ x = 0 :=
  ⟨fun e ↦ congrArg (fun b : fam1.total ↦ b.1.2) e, fun e ↦ Subtype.ext (Prod.ext rfl e)⟩

lemma mem_fam12 (x y : ℝ) : (∃ h1 : ((PUnit.unit, x) : PUnit × ℝ) ∈ fam1.total,
    ((⟨(PUnit.unit, x), h1⟩ : fam1.total), y) ∈ fam2.total) ↔
    (x = 0 ∧ y = 0) ∨ (0 < y ∧ y < x ∧ x < 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx := mem_supp_fam1.1 h1
    rcases (mem_supp_apexFam (hb₀ := tot_fam1_iff)).1 h2 with ⟨hb, hy⟩ | ⟨-, hy, hyx⟩
    · exact Or.inl ⟨(eq_b₁_iff h1).1 hb, hy⟩
    · exact Or.inr ⟨hy, hyx, hx.2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hy, hyx, hx⟩)
    · exact ⟨b₁.2, (mem_supp_apexFam (hb₀ := tot_fam1_iff)).2 (Or.inl ⟨rfl, rfl⟩)⟩
    · have h1 : ((PUnit.unit, x) : PUnit × ℝ) ∈ fam1.total :=
        mem_supp_fam1.2 ⟨(hy.trans hyx).le, hx⟩
      refine ⟨h1, (mem_supp_apexFam (hb₀ := tot_fam1_iff)).2 (Or.inr ⟨fun e ↦ ?_, hy, hyx⟩)⟩
      have := (eq_b₁_iff h1).1 e
      linarith

lemma eq_b₂_iff' {x y : ℝ} (h1 : ((PUnit.unit, x) : PUnit × ℝ) ∈ fam1.total)
    (h2 : ((⟨(PUnit.unit, x), h1⟩ : fam1.total), y) ∈ fam2.total) :
    (⟨(⟨(PUnit.unit, x), h1⟩, y), h2⟩ : fam2.total) = b₂ ↔ x = 0 ∧ y = 0 := by
  rw [eq_b₂_iff]
  exact and_congr_left' (eq_b₁_iff h1)

lemma mem_fam3Z {x y z : ℝ} (h1 : ((PUnit.unit, x) : PUnit × ℝ) ∈ fam1.total)
    (h2 : ((⟨(PUnit.unit, x), h1⟩ : fam1.total), y) ∈ fam2.total) :
    ((⟨(⟨(PUnit.unit, x), h1⟩, y), h2⟩ : fam2.total), z) ∈ fam3Z.total ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (¬ (x = 0 ∧ y = 0) ∧ 0 < z ∧ z < y) := by
  change z ∈ fam3Z.supp ⟨(⟨(PUnit.unit, x), h1⟩, y), h2⟩ ↔ _
  refine (mem_supp_apexFam (hb₀ := tot_fam2_iff)).trans ?_
  rw [ne_eq, eq_b₂_iff']
  simp only [hiZ, and_assoc]

lemma mem_fam3W {x y z : ℝ} (h1 : ((PUnit.unit, x) : PUnit × ℝ) ∈ fam1.total)
    (h2 : ((⟨(PUnit.unit, x), h1⟩ : fam1.total), y) ∈ fam2.total) :
    ((⟨(⟨(PUnit.unit, x), h1⟩, y), h2⟩ : fam2.total), z) ∈ fam3W.total ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (¬ (x = 0 ∧ y = 0) ∧ 0 < z ∧ z < x - y) := by
  change z ∈ fam3W.supp ⟨(⟨(PUnit.unit, x), h1⟩, y), h2⟩ ↔ _
  refine (mem_supp_apexFam (hb₀ := tot_fam2_iff)).trans ?_
  rw [ne_eq, eq_b₂_iff']
  simp only [hiW, and_assoc]

lemma mem_one_iff (M : NMesh 3) (hM : M.1 = fam1) (v : Fin 1 → ℝ) :
    M.Mem 1 ((), v) ↔ v ∈ Z1 := by
  obtain ⟨F, T⟩ := M
  subst hM
  exact ⟨fun ⟨h, _⟩ ↦ mem_supp_fam1.1 h, fun h ↦ ⟨mem_supp_fam1.2 h, by cases T; trivial⟩⟩

theorem refines_meshZ : meshZ.Refines Z (fun _ ↦ ()) where
  supp := by
    rintro ⟨_ | _ | _ | _ | k, hk⟩ v
    · exact ⟨fun _ ↦ trivial, fun _ ↦ MeshTower.mem_zero _ _⟩
    · exact mem_one_iff meshZ rfl v
    · change (∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
        ∃ _ : ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total, True) ↔ v ∈ Z2
      rw [show (∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
        ∃ _ : ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total, True) ↔
        ∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
          ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total by simp, mem_fam12]
      constructor
      · rintro (⟨h0, h1⟩ | h)
        · exact Or.inl (vec2_ext h0 h1)
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h
    · change (∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
        ∃ h2 : ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total,
        ∃ _ : ((⟨(⟨(PUnit.unit, v 0), h1⟩, v 1), h2⟩ : fam2.total), v 2) ∈ fam3Z.total, True) ↔
        v ∈ Z3
      constructor
      · rintro ⟨h1, h2, h3, -⟩
        rcases (mem_fam3Z h1 h2).1 h3 with ⟨e0, e1, e2⟩ | ⟨hne, hz, hzy⟩
        · exact Or.inl (vec3_ext e0 e1 e2)
        · rcases (mem_fam12 _ _).1 ⟨h1, h2⟩ with h | ⟨hy, hyx, hx⟩
          · exact absurd h hne
          · exact Or.inr ⟨hz, hzy, hyx, hx⟩
      · rintro (rfl | ⟨hz, hzy, hyx, hx⟩)
        · obtain ⟨h1, h2⟩ := (mem_fam12 0 0).2 (Or.inl ⟨rfl, rfl⟩)
          exact ⟨h1, h2, (mem_fam3Z h1 h2).2 (Or.inl ⟨rfl, rfl, rfl⟩), trivial⟩
        · obtain ⟨h1, h2⟩ := (mem_fam12 (v 0) (v 1)).2 (Or.inr ⟨hz.trans hzy, hyx, hx⟩)
          refine ⟨h1, h2, (mem_fam3Z h1 h2).2 (Or.inr ⟨fun e ↦ ?_, hz, hzy⟩), trivial⟩
          linarith [e.2]
    · omega
  le _ _ _ := rfl

theorem refines_meshW : meshW.Refines W (fun _ ↦ ()) where
  supp := by
    rintro ⟨_ | _ | _ | _ | k, hk⟩ v
    · exact ⟨fun _ ↦ trivial, fun _ ↦ MeshTower.mem_zero _ _⟩
    · exact mem_one_iff meshW rfl v
    · change (∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
        ∃ _ : ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total, True) ↔ v ∈ Z2
      rw [show (∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
        ∃ _ : ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total, True) ↔
        ∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
          ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total by simp, mem_fam12]
      constructor
      · rintro (⟨h0, h1⟩ | h)
        · exact Or.inl (vec2_ext h0 h1)
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h
    · change (∃ h1 : ((PUnit.unit, v 0) : PUnit × ℝ) ∈ fam1.total,
        ∃ h2 : ((⟨(PUnit.unit, v 0), h1⟩ : fam1.total), v 1) ∈ fam2.total,
        ∃ _ : ((⟨(⟨(PUnit.unit, v 0), h1⟩, v 1), h2⟩ : fam2.total), v 2) ∈ fam3W.total, True) ↔
        v ∈ W3
      constructor
      · rintro ⟨h1, h2, h3, -⟩
        rcases (mem_fam3W h1 h2).1 h3 with ⟨e0, e1, e2⟩ | ⟨hne, hz, hzy⟩
        · exact Or.inl (vec3_ext e0 e1 e2)
        · rcases (mem_fam12 _ _).1 ⟨h1, h2⟩ with h | ⟨hy, hyx, hx⟩
          · exact absurd h hne
          · exact Or.inr ⟨hy, hz, by linarith, hx⟩
      · rintro (rfl | ⟨hy, hz, hyz, hx⟩)
        · obtain ⟨h1, h2⟩ := (mem_fam12 0 0).2 (Or.inl ⟨rfl, rfl⟩)
          exact ⟨h1, h2, (mem_fam3W h1 h2).2 (Or.inl ⟨rfl, rfl, rfl⟩), trivial⟩
        · obtain ⟨h1, h2⟩ := (mem_fam12 (v 0) (v 1)).2 (Or.inr ⟨hy, by linarith, hx⟩)
          refine ⟨h1, h2, (mem_fam3W h1 h2).2 (Or.inr ⟨fun e ↦ ?_, hz, by linarith⟩), trivial⟩
          linarith [e.2]
    · omega
  le _ _ _ := rfl

/-- **The flat framed Hauptvermutung fails in dimension 3** for supports that are not locally
compact: `Z` and `W` are piecewise linear stratifications (one label) with refining bundle
3-meshes, framed homeomorphic by `framedHomeo`, but no framed homeomorphism between them is
piecewise linear (`not_isPL`). -/
theorem not_flatFramedHauptvermutung_three : ¬ NMesh.FlatFramedHauptvermutung 3 := by
  intro h
  obtain ⟨E, hE, -⟩ := h Z W Unit (fun _ ↦ ()) (fun _ ↦ ()) isPLStrat_Z isPLStrat_W
    ⟨meshZ, isBundleTower_meshZ, refines_meshZ⟩ ⟨meshW, isBundleTower_meshW, refines_meshW⟩
    framedHomeo (fun _ ↦ rfl)
  exact not_isPL E hE

/-- **`Z 3` is not locally closed**: the frontier point `(x, 0, 0)` of `Z 3`, for small `x > 0`,
is arbitrarily close to the point `0` of `Z 3`. -/
theorem not_isLocallyClosed_Z3 : ¬ IsLocallyClosed Z3 := by
  rintro ⟨U, C, hU, hC, hZ⟩
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by
    have h0 : (0 : Fin 3 → ℝ) ∈ Z3 := Or.inl rfl
    rw [hZ] at h0; exact h0.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  set x : ℝ := min (ε / 2) (1 / 2) with hxdef
  have hx0 : 0 < x := lt_min (by linarith) (by norm_num)
  have hxε : x < ε := (min_le_left _ _).trans_lt (by linarith)
  have hx1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set p : Fin 3 → ℝ := ![x, 0, 0]
  have hpU : p ∈ U := hball (by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
    intro i; fin_cases i <;> simp [p, abs_of_pos hx0, hxε, hε])
  have hpC : p ∈ C := by
    refine closure_minimal (s := Z3) (fun v hv ↦ by rw [hZ] at hv; exact hv.2) hC
      (Metric.mem_closure_iff.2 fun δ hδ ↦ ?_)
    set t : ℝ := min (δ / 2) (x / 2)
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
    have htx : t < x := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨![x, t, t / 2], Or.inr ⟨by simp; linarith, by simp; linarith, by simpa using htx,
      by simpa using hx1⟩, ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro i; fin_cases i <;>
      simp [p, Real.dist_eq, abs_of_pos ht0, abs_of_pos (half_pos ht0)] <;> linarith
  have hpZ : p ∈ Z3 := by rw [hZ]; exact ⟨hpU, hpC⟩
  rcases hpZ with h | ⟨h, -⟩
  · have := congrFun h 0; simp [p] at this; linarith
  · simp [p] at h

end FCT.Mesh.HauptCounter

namespace FCT.Mesh.NMesh

/-- **The flat framed Hauptvermutung for locally closed supports** in dimension `n`:
`FlatFramedHauptvermutung` with the stagewise supports of the source locally closed (equivalently,
locally compact).  A named Prop, not proved here; it covers closed and open supports.  Without the
hypothesis it fails for `n = 3` (`HauptCounter.not_flatFramedHauptvermutung_three`, whose source
support is not locally closed, `HauptCounter.not_isLocallyClosed_Z3`), and for every `n ≥ 3`
(`NMesh.not_flatFramedHauptvermutung`).  Local closedness of the top stage suffices
(`FlatFramedHauptvermutungLocClosed.of_top`, FCT/Coarsening/LocClosed.lean). -/
def FlatFramedHauptvermutungLocClosed (n : ℕ) : Prop :=
  ∀ (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last n) → I)
    (g : W (Fin.last n) → I),
    IsPLStrat f → IsPLStrat g →
    (∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f) →
    (∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) →
    (∀ k, IsLocallyClosed (Z k)) →
    ∀ E : FramedHomeo Z W, (∀ z, g (E.e _ z) = f z) →
      ∃ E' : FramedHomeo Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z

/-- The locally closed form implies the compact form. -/
theorem FlatFramedHauptvermutungLocClosed.compact {n : ℕ}
    (h : FlatFramedHauptvermutungLocClosed n) : FlatFramedHauptvermutungCompact n :=
  fun Z W I f g hf hg hM hN hZ E hE ↦
    h Z W I f g hf hg hM hN (fun k ↦ (hZ k).isClosed.isLocallyClosed) E hE

end FCT.Mesh.NMesh
