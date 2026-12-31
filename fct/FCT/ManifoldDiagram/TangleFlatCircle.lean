module

public import FCT.ManifoldDiagram.TangleFlatLow
public import FCT.Alexander.PLCircle
public import FCT.Alexander.Gluing
public import TauCeti.Topology.PL.HausdorffDimension
public import FCT.Geometry.CubeHomogeneity
public import FCT.Geometry.StarChart
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A PL circle in a PL `2`-sphere is standard

The circle-in-`2`-sphere case (`r = 3`, `s = 2`) of the standard PL pair hypothesis
`SpherePairStandard` used for the comparison of Wei tangles with MD tangle trusses
(MD arXiv:2208.13758 §3.1): a PL circle in a standard PL `2`-sphere is standard.  This is the
PL Schoenflies theorem in the plane (Moise, *Geometric topology in dimensions 2 and 3*, Ch. 3),
transported to the boundary of the cube.

## Strategy

Let `C ⊆ ∂[-1,1]³` be a PL circle.

* A Hausdorff-dimension count (`IsPLOn.dimH_image_le`) gives a point `p` of the open top face off
  `C`, and a small square lid around `p` missing `C`.  A shear moves `p` to the centre of the top
  face.
* Pseudo-radial projection (`exists_plHomeo_frontier_setOf_forall_le_one`) carries `∂[-1,1]³`
  onto the boundary of a pyramid whose lid is the square; vertical projection of the rest of the
  pyramid boundary is a PL homeomorphism onto a planar region, carrying `C` to a planar PL circle.
* The planar PL Schoenflies theorem with ambient support (`PLHomeo.isPLStandard`) straightens that
  circle onto the boundary of a solid polygon `R` by a PL automorphism supported in a disc.
* `exists_lidMap` lifts the result back to the boundary of a bounded polyhedron `{∀ j, n j ≤ 1}`
  whose intersection with the plane `x₂ = 0` is exactly the image of `C` (the graph of a PL
  function `ζ` vanishing exactly on `∂R`, capped by the lid); a second pseudo-radial projection
  (`IsStarChart`, `StandardSpherePair.of_isStarChart`) carries it to `∂[-1,1]³` keeping
  `coordinatePlane 3 2` fixed.

## Main results

* `exists_isStarChart_of_plCircle`: a PL circle on `∂[-1,1]³` is carried onto the equator
  `∂[-1,1]³ ∩ coordinatePlane 3 2` by a PL ray-bijective map.
* `StandardSpherePair.circle`: if `spanned T` is a standard PL `2`-sphere and `spanned S`,
  `S ⊆ T`, is a standard PL circle, then `(spanned T, spanned S)` is a standard `(3, 2)` pair.
* `spherePairStandard_circle`, `LSTower.standardLinkPairAt_of_circle`: the corresponding cases of
  `SpherePairStandard` and `StandardLinkPairAt` (`n - k = 3`, `m - k = 2`), with PL-ness of the
  (topological) poset circle as the remaining hypothesis.
* `LSTower.IsTangleTruss.isTangle_of_plCircle`: an MD `2`-tangle truss in dimension `3` is a Wei
  `2`-tangle once its critical marked links are PL circles.

The hypothesis that a finite poset `1`-sphere spans a standard PL circle (a `1`-dimensional
recognition statement) is not proved here.  For `n - k ≥ 4` the corresponding pair need not be
standard (knotted circles), so the codimension-one restriction is essential.
-/

@[expose] public section

open Set Metric Function TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

/-! ### Coordinates of `ℝ³` -/

section Coords

/-- The horizontal part `(v₀, v₁)` of a point of `ℝ³`. -/
noncomputable def hor : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

/-- The point of `ℝ³` with horizontal part `u` and height `t`, as a linear map of `(u, t)`. -/
noncomputable def joinL : ((Fin 2 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => Fin.lastCases (ContinuousLinearMap.snd ℝ _ _)
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) i

@[simp] lemma hor_apply (v : Fin 3 → ℝ) (i : Fin 2) : hor v i = v i.castSucc := rfl

lemma joinL_apply (u : Fin 2 → ℝ) (t : ℝ) : joinL (u, t) = Fin.snoc u t := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [joinL, ContinuousLinearMap.pi_apply, Fin.lastCases_last, Fin.snoc_last,
      ContinuousLinearMap.coe_snd']
  · simp [joinL]

@[simp] lemma hor_snoc (u : Fin 2 → ℝ) (t : ℝ) : hor (Fin.snoc u t : Fin 3 → ℝ) = u := by
  funext i; simp

lemma snoc_hor (v : Fin 3 → ℝ) : (Fin.snoc (hor v) (v (Fin.last 2)) : Fin 3 → ℝ) = v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
  · simp

lemma eq_snoc_iff {v : Fin 3 → ℝ} {u : Fin 2 → ℝ} {t : ℝ} :
    v = Fin.snoc u t ↔ hor v = u ∧ v (Fin.last 2) = t := by
  constructor
  · rintro rfl; exact ⟨hor_snoc u t, Fin.snoc_last _ _⟩
  · rintro ⟨rfl, rfl⟩; exact (snoc_hor v).symm

lemma ext_hor {v w : Fin 3 → ℝ} (h : hor v = hor w) (h' : v (Fin.last 2) = w (Fin.last 2)) :
    v = w := by
  rw [← snoc_hor v, h, h', snoc_hor]

lemma mem_coordinatePlane_three_two {v : Fin 3 → ℝ} :
    v ∈ coordinatePlane 3 2 ↔ v (Fin.last 2) = 0 := by
  refine ⟨fun h => h _ (by simp), fun h i hi => ?_⟩
  have : i = Fin.last 2 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
  rw [this, h]

lemma norm_le_of_hor {v : Fin 3 → ℝ} {B : ℝ} (h1 : ‖hor v‖ ≤ B) (h2 : |v (Fin.last 2)| ≤ B) :
    ‖v‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans h1
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rwa [Real.norm_eq_abs]
  · exact (norm_le_pi_norm (hor v) j).trans h1

lemma norm_hor_le (v : Fin 3 → ℝ) : ‖hor v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm v _

lemma abs_last_le (v : Fin 3 → ℝ) : |v (Fin.last 2)| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v _

/-- The sup norm of `ℝ³` is the larger of the norm of the horizontal part and the height. -/
lemma norm_eq_max_hor (v : Fin 3 → ℝ) : ‖v‖ = max ‖hor v‖ |v (Fin.last 2)| :=
  le_antisymm (norm_le_of_hor (le_max_left _ _) (le_max_right _ _))
    (max_le (norm_hor_le v) (abs_last_le v))

lemma isPLOn_snoc {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {s : Set E}
    {f : E → Fin 2 → ℝ} {g : E → ℝ} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => (Fin.snoc (f x) (g x) : Fin 3 → ℝ)) s :=
  ((TauCeti.isPLOn_continuousAffineMap joinL.toContinuousAffineMap univ).comp (hf.prodMk hg)
    fun _ _ => mem_univ _).congr fun _ _ => (joinL_apply _ _).symm

lemma isPLOn_max' {n : ℕ} {s : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => max (f x) (g x)) s := by
  have h := isPLOn_max_zero (hg.add' (hf.smul_const' (-1 : ℝ)))
  refine (hf.add' h).congr fun x _ => ?_
  simp only [smul_eq_mul]
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

end Coords

/-! ### Polyhedra between a lid and a graph -/

section LidGraph

variable {I : Type*} [Fintype I] (a : I → (Fin 2 → ℝ) →L[ℝ] ℝ) (b : I → ℝ)

/-- The forms of the polyhedron `{ζ (hor v) ≤ v₂ ≤ 1}`, `ζ = maxᵢ (aᵢ + bᵢ)` with `bᵢ < 0`: the
lid `v₂ ≤ 1` and, for each `i`, `aᵢ (hor v) + bᵢ ≤ v₂`, rescaled to `≤ 1`. -/
noncomputable def lidForms : Option I → (Fin 3 → ℝ) →L[ℝ] ℝ
  | none => ContinuousLinearMap.proj (Fin.last 2)
  | some i => (-b i)⁻¹ • ((a i).comp hor - ContinuousLinearMap.proj (Fin.last 2))

/-- The boundary of `{ζ (hor v) ≤ v₂ ≤ 1}`: the lid `v₂ = 1` and the graph `v₂ = ζ (hor v)`. -/
def lidGraph (ζ : (Fin 2 → ℝ) → ℝ) : Set (Fin 3 → ℝ) :=
  {v | ζ (hor v) ≤ v (Fin.last 2) ∧ v (Fin.last 2) ≤ 1 ∧
    (v (Fin.last 2) = 1 ∨ v (Fin.last 2) = ζ (hor v))}

variable {a b} {ζ : (Fin 2 → ℝ) → ℝ} (hb : ∀ i, b i < 0)
  (hle : ∀ u i, a i u + b i ≤ ζ u) (hex : ∀ u, ∃ i, a i u + b i = ζ u)

omit [Fintype I] in
lemma lidForms_none (v : Fin 3 → ℝ) : lidForms a b none v = v (Fin.last 2) := rfl

omit [Fintype I] in
lemma lidForms_some (i : I) (v : Fin 3 → ℝ) :
    lidForms a b (some i) v = (-b i)⁻¹ * (a i (hor v) - v (Fin.last 2)) := rfl

omit [Fintype I] in
include hb in
lemma lidForms_some_le_one_iff (i : I) (v : Fin 3 → ℝ) :
    lidForms a b (some i) v ≤ 1 ↔ a i (hor v) + b i ≤ v (Fin.last 2) := by
  rw [lidForms_some, inv_mul_le_iff₀ (neg_pos.2 (hb i))]
  constructor <;> intro h <;> linarith

omit [Fintype I] in
include hb in
lemma lidForms_some_lt_one_iff (i : I) (v : Fin 3 → ℝ) :
    lidForms a b (some i) v < 1 ↔ a i (hor v) + b i < v (Fin.last 2) := by
  rw [lidForms_some, inv_mul_lt_iff₀ (neg_pos.2 (hb i))]
  constructor <;> intro h <;> linarith

omit [Fintype I] in
include hb hle hex in
lemma lidForms_le_one_iff (v : Fin 3 → ℝ) :
    (∀ j, lidForms a b j v ≤ 1) ↔ ζ (hor v) ≤ v (Fin.last 2) ∧ v (Fin.last 2) ≤ 1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hex (hor v)
    exact ⟨hi ▸ (lidForms_some_le_one_iff hb i v).1 (h (some i)), h none⟩
  · rintro ⟨h1, h2⟩ (_ | i)
    · exact h2
    · exact (lidForms_some_le_one_iff hb i v).2 ((hle _ i).trans h1)

include hb hle hex in
/-- The gauge of `{ζ (hor v) ≤ v₂ ≤ 1}` is `1` exactly on the lid and the graph. -/
lemma polyGauge_lidForms_eq_one_iff (v : Fin 3 → ℝ) :
    polyGauge (lidForms a b) v = 1 ↔ v ∈ lidGraph ζ := by
  have hle1 : polyGauge (lidForms a b) v ≤ 1 ↔ ζ (hor v) ≤ v (Fin.last 2) ∧ v (Fin.last 2) ≤ 1 := by
    rw [polyGauge_le_iff, lidForms_le_one_iff hb hle hex]
    exact and_iff_right zero_le_one
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hle1.1 h.le
    refine ⟨h1, h2, ?_⟩
    by_contra hne
    push Not at hne
    have hlt : polyGauge (lidForms a b) v < 1 := by
      unfold polyGauge
      rw [Finset.sup'_lt_iff]
      rintro (_ | _ | i) -
      · exact zero_lt_one
      · exact lt_of_le_of_ne h2 hne.1
      · exact (lidForms_some_lt_one_iff hb i v).2
          ((hle _ i).trans_lt (lt_of_le_of_ne h1 (Ne.symm hne.2)))
    exact absurd h hlt.ne
  · rintro ⟨h1, h2, h3⟩
    refine le_antisymm (hle1.2 ⟨h1, h2⟩) ?_
    rcases h3 with h3 | h3
    · exact h3 ▸ le_polyGauge (lidForms a b) v none
    · obtain ⟨i, hi⟩ := hex (hor v)
      have : lidForms a b (some i) v = 1 := by
        have e : a i (hor v) - v (Fin.last 2) = -b i := by linarith
        rw [lidForms_some, e, inv_mul_cancel₀ (neg_pos.2 (hb i)).ne']
      exact this ▸ le_polyGauge (lidForms a b) v (some i)

omit [Fintype I] in
include hb hle hex in
lemma isBounded_lidForms (h : Bornology.IsBounded {u | ζ u ≤ 1}) :
    Bornology.IsBounded {v : Fin 3 → ℝ | ∀ j, lidForms a b j v ≤ 1} := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h
  obtain ⟨i₀, -⟩ := hex 0
  refine isBounded_iff_forall_norm_le.2 ⟨max R (max 1 (‖a i₀‖ * R - b i₀)), fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := (lidForms_le_one_iff hb hle hex v).1 hv
  have hu : ‖hor v‖ ≤ R := hR _ (h1.trans h2)
  have hlo : -(‖a i₀‖ * R) + b i₀ ≤ v (Fin.last 2) := by
    have := (neg_abs_le (a i₀ (hor v))).trans' (neg_le_neg ((a i₀).le_opNorm (hor v)))
    have h3 := hle (hor v) i₀
    nlinarith [norm_nonneg (a i₀), mul_le_mul_of_nonneg_left hu (norm_nonneg (a i₀)),
      Real.norm_eq_abs (a i₀ (hor v))]
  refine norm_le_of_hor (hu.trans (le_max_left _ _)) ?_
  rw [abs_le]
  constructor
  · have := le_max_right R (max 1 (‖a i₀‖ * R - b i₀))
    have := le_max_right 1 (‖a i₀‖ * R - b i₀)
    linarith
  · have := le_max_right R (max 1 (‖a i₀‖ * R - b i₀))
    have := le_max_left 1 (‖a i₀‖ * R - b i₀)
    linarith

end LidGraph

/-! ### The inverted pyramid -/

section Pyramid

/-- The sign `±1` of a Boolean. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

lemma sgnB_mul_le_abs (b : Bool) (x : ℝ) : sgnB b * x ≤ |x| := by
  cases b
  · simp only [sgnB, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; exact neg_le_abs x
  · simp only [sgnB, ↓reduceIte, one_mul]; exact le_abs_self x

lemma exists_sgnB_mul_eq_abs (x : ℝ) : ∃ b, sgnB b * x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨true, by simp [sgnB, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sgnB, abs_of_nonpos h]⟩

/-- The height `2 ‖u‖ / ε - 1` of the sides of the inverted pyramid over the square of
radius `ε` with apex `(0, -1)`. -/
noncomputable def pyrHeight (ε : ℝ) (u : Fin 2 → ℝ) : ℝ := 2 / ε * ‖u‖ - 1

/-- The linear parts `± 2 uₖ / ε` of the sides of the inverted pyramid. -/
noncomputable def pyrForm (ε : ℝ) (k : Fin 2 × Bool) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (2 / ε * sgnB k.2) • ContinuousLinearMap.proj k.1

lemma pyrForm_apply (ε : ℝ) (k : Fin 2 × Bool) (u : Fin 2 → ℝ) :
    pyrForm ε k u = 2 / ε * (sgnB k.2 * u k.1) := by
  change (2 / ε * sgnB k.2) * u k.1 = _
  ring

variable {ε : ℝ}

lemma pyrForm_le (hε : 0 < ε) (u : Fin 2 → ℝ) (k : Fin 2 × Bool) :
    pyrForm ε k u + (-1) ≤ pyrHeight ε u := by
  rw [pyrForm_apply, pyrHeight]
  have h1 : sgnB k.2 * u k.1 ≤ ‖u‖ :=
    (sgnB_mul_le_abs k.2 (u k.1)).trans (Real.norm_eq_abs (u k.1) ▸ norm_le_pi_norm u k.1)
  have h2 : 0 < 2 / ε := by positivity
  nlinarith

lemma exists_pyrForm_eq (u : Fin 2 → ℝ) : ∃ k, pyrForm ε k u + (-1) = pyrHeight ε u := by
  by_cases hu : u = 0
  · exact ⟨(0, true), by simp [hu, pyrForm_apply, pyrHeight]⟩
  · obtain ⟨i, hi⟩ := exists_abs_eq_norm u hu
    obtain ⟨b, hb⟩ := exists_sgnB_mul_eq_abs (u i)
    exact ⟨(i, b), by rw [pyrForm_apply, hb, hi, pyrHeight]; ring⟩

lemma pyrHeight_le_one_iff (hε : 0 < ε) (u : Fin 2 → ℝ) : pyrHeight ε u ≤ 1 ↔ ‖u‖ ≤ ε := by
  rw [pyrHeight, sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ hε]
  constructor <;> intro h <;> linarith

lemma pyrHeight_lt_one_iff (hε : 0 < ε) (u : Fin 2 → ℝ) : pyrHeight ε u < 1 ↔ ‖u‖ < ε := by
  rw [pyrHeight, sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hε]
  constructor <;> intro h <;> linarith

lemma isPLOn_pyrHeight (s : Set (Fin 2 → ℝ)) : TauCeti.IsPLOn (pyrHeight ε) s :=
  (((isPLOn_norm s).smul_const' (2 / ε)).add' (isPLOn_const' (-1) s)).congr fun u _ => by
    simp only [pyrHeight, smul_eq_mul]; ring

/-- The lid `{v₂ = 1, ‖hor v‖ ≤ ε}` of the inverted pyramid. -/
def pyrLid (ε : ℝ) : Set (Fin 3 → ℝ) := {v | v (Fin.last 2) = 1 ∧ ‖hor v‖ ≤ ε}

lemma isConvexPolyhedron_pyrLid (hε : 0 < ε) : TauCeti.IsConvexPolyhedron (pyrLid ε) := by
  let g : Bool ⊕ (Fin 2 × Bool) → (Fin 3 → ℝ) →ᴬ[ℝ] ℝ
    | .inl true => (ContinuousLinearMap.proj (Fin.last 2)).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ 1
    | .inl false => ContinuousAffineMap.const ℝ _ 1 -
        (ContinuousLinearMap.proj (Fin.last 2)).toContinuousAffineMap
    | .inr k => (sgnB k.2 • (ContinuousLinearMap.proj k.1.castSucc)).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ ε
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext v
  have e1 : g (.inl true) v = v (Fin.last 2) - 1 := rfl
  have e2 : g (.inl false) v = 1 - v (Fin.last 2) := rfl
  have e3 (k : Fin 2 × Bool) : g (.inr k) v = sgnB k.2 * v k.1.castSucc - ε := rfl
  change (v (Fin.last 2) = 1 ∧ ‖hor v‖ ≤ ε) ↔ ∀ i, g i v ≤ 0
  constructor
  · rintro ⟨h1, h2⟩ ((_ | _) | k)
    · rw [e2, h1, sub_self]
    · rw [e1, h1, sub_self]
    · rw [e3, sub_nonpos]
      exact (sgnB_mul_le_abs _ _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (hor v) k.1).trans h2)
  · intro h
    have h1 := h (.inl true); have h2 := h (.inl false)
    rw [e1] at h1; rw [e2] at h2
    refine ⟨by linarith, (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_⟩
    have h3 := h (.inr (i, true)); have h4 := h (.inr (i, false))
    rw [e3] at h3 h4
    simp only [sgnB, ↓reduceIte, one_mul, Bool.false_eq_true, neg_mul] at h3 h4
    rw [Real.norm_eq_abs, abs_le, hor_apply]
    constructor <;> linarith

end Pyramid

/-! ### Lifting a standard planar circle to a star chart of the pyramid -/

section Lift

variable {ε : ℝ}

lemma hor_add_joinL (w : Fin 3 → ℝ) (r : Fin 2 → ℝ) : hor (w + joinL (r, 0)) = hor w + r := by
  rw [map_add, joinL_apply, hor_snoc]

lemma last_add_joinL (w : Fin 3 → ℝ) (r : Fin 2 → ℝ) :
    (w + joinL (r, 0)) (Fin.last 2) = w (Fin.last 2) := by
  rw [Pi.add_apply, joinL_apply, Fin.snoc_last, add_zero]

/-- Translating the lid-graph sphere horizontally. -/
lemma mem_lidGraph_translate {ζ : (Fin 2 → ℝ) → ℝ} (r : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    w ∈ lidGraph (fun u => ζ (u + r)) ↔ w + joinL (r, 0) ∈ lidGraph ζ := by
  simp only [lidGraph, mem_ofPred_eq, hor_add_joinL, last_add_joinL]

lemma lidGraph_pyr_cases (hε : 0 < ε) {v : Fin 3 → ℝ} (hv : v ∈ lidGraph (pyrHeight ε)) :
    v ∈ pyrLid ε ∨ (v (Fin.last 2) = pyrHeight ε (hor v) ∧ ‖hor v‖ < ε) := by
  obtain ⟨h1, h2, h3⟩ := hv
  rcases eq_or_lt_of_le h2 with h | h
  · exact Or.inl ⟨h, (pyrHeight_le_one_iff hε _).1 (h1.trans h2)⟩
  · rcases h3 with h3 | h3
    · exact absurd h3 h.ne
    · exact Or.inr ⟨h3, (pyrHeight_lt_one_iff hε _).1 (h3 ▸ h)⟩

/-- **The lift.** Let `H` be an ambient bi-PL automorphism of the plane supported in the open
square of radius `ε`, and `R` a solid polytope in that square.  Then there is a PL injection `M`
of the inverted pyramid sphere `lidGraph (pyrHeight ε)` onto the frontier of a bounded polyhedron
around the origin, fixing heights on the lid, such that a point is sent to height `0` exactly when
it lies on the sides below a point `u` with `H u ∈ frontier R`.  The sides `(u, pyrHeight u)` go
to the graph `(H u - r, ζ (H u))` of a convex PL function `ζ` vanishing exactly on `frontier R`,
equal to `1` on the boundary of the square. -/
theorem exists_lidMap (hε : 0 < ε) (H : PLAuto (Fin 2 → ℝ)) (hH : H.IsSupportedIn (ball 0 ε))
    {R : Set (Fin 2 → ℝ)} (hR : IsSolidPolytope R) (hRW : R ⊆ ball 0 ε) :
    ∃ (J : Type) (_ : Fintype J) (n : J → (Fin 3 → ℝ) →L[ℝ] ℝ) (M : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      Bornology.IsBounded {v | ∀ j, n j v ≤ 1} ∧ TauCeti.IsPLOn M (lidGraph (pyrHeight ε)) ∧
      InjOn M (lidGraph (pyrHeight ε)) ∧
      (∀ v ∈ lidGraph (pyrHeight ε), polyGauge n (M v) = 1) ∧
      (∀ w, polyGauge n w = 1 → ∃ v ∈ lidGraph (pyrHeight ε), M v = w) ∧
      ∀ v ∈ lidGraph (pyrHeight ε),
        M v (Fin.last 2) = 0 ↔ v (Fin.last 2) < 1 ∧ H (hor v) ∈ frontier R := by
  classical
  obtain ⟨m, ℓR, r, hbR, hReq⟩ := hR.exists_eq_image_setOf
  set e := ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) r
  let gR : (Fin 2 → ℝ) → ℝ := fun v => polyGauge ℓR (v - r)
  have hmem_e (S : Set (Fin 2 → ℝ)) (v : Fin 2 → ℝ) : v ∈ e '' S ↔ v - r ∈ S := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [constVAdd_apply, add_sub_cancel_left]
    · intro h
      exact ⟨v - r, h, by rw [constVAdd_apply, add_sub_cancel]⟩
  have hmemR (v : Fin 2 → ℝ) : v ∈ R ↔ gR v ≤ 1 := by
    rw [hReq, hmem_e, polyGauge_le_iff]
    exact (and_iff_right zero_le_one).symm
  have hfrR (v : Fin 2 → ℝ) : v ∈ frontier R ↔ gR v = 1 := by
    rw [hReq]
    change v ∈ frontier (e.toHomeomorph '' _) ↔ _
    rw [← e.toHomeomorph.image_frontier, frontier_setOf_forall_le_one hbR]
    exact hmem_e _ v
  have hrR : r ∈ R := by
    rw [hmemR]
    change polyGauge ℓR (r - r) ≤ 1
    rw [sub_self, RadialTriangulation.polyGauge_zero]
    exact zero_le_one
  have hRc : IsCompact R := Metric.isCompact_of_isClosed_isBounded
    hR.isConvexPolyhedron.isClosed hR.isBounded
  obtain ⟨v₀, hv₀, hmax⟩ := hRc.exists_isMaxOn ⟨r, hrR⟩ continuous_norm.continuousOn
  have hv₀ε : ‖v₀‖ < ε := mem_ball_zero_iff.1 (hRW hv₀)
  set ρ := 2 / ε * ‖v₀‖ - 1 with hρ
  have hρ1 : ρ < 1 := (pyrHeight_lt_one_iff hε v₀).2 hv₀ε
  have hRρ (v : Fin 2 → ℝ) (hv : v ∈ R) : pyrHeight ε v ≤ ρ := by
    have := hmax hv
    simp only [mem_ofPred_eq] at this
    rw [pyrHeight, hρ]
    have : 0 < 2 / ε := by positivity
    nlinarith
  set ν := 2 / (1 - ρ) with hν
  have hνpos : 0 < ν := div_pos two_pos (by linarith)
  have hνρ : ν * (ρ - 1) + 1 = -1 := by
    rw [hν, div_mul_eq_mul_div, show ρ - 1 = -(1 - ρ) by ring, mul_neg,
      neg_div, mul_div_cancel_right₀ _ (by linarith : (1 - ρ) ≠ 0)]
    ring
  have hgRpl : TauCeti.IsPLOn gR univ :=
    ((isPLOn_polyGauge ℓR univ).comp (isPLOn_addConst (-r) univ) fun _ _ => mem_univ _).congr
      fun v _ => by simp only [gR, comp_apply, sub_eq_add_neg]
  have hgRc : Continuous gR := continuousOn_univ.1 hgRpl.continuousOn
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) ε).exists_bound_of_continuousOn
    hgRc.continuousOn
  set lam := (max G 0 + 1)⁻¹ with hlam
  have hlampos : 0 < lam := inv_pos.2 (by positivity)
  have hlamG (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ ε) : lam * gR v < 1 := by
    have h1 : gR v ≤ max G 0 := ((Real.le_norm_self _).trans (hG v (mem_closedBall_zero_iff.2 hv))).trans
      (le_max_left _ _)
    rw [hlam, inv_mul_lt_iff₀ (by positivity)]
    linarith
  -- the convex PL function on the plane
  let ζK : (Fin 2 → ℝ) → ℝ := fun v => max (lam * (gR v - 1)) (ν * (pyrHeight ε v - 1) + 1)
  have hK2 (v : Fin 2 → ℝ) : ν * (pyrHeight ε v - 1) + 1 ≤ 1 ↔ ‖v‖ ≤ ε := by
    rw [← pyrHeight_le_one_iff hε]
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  have hK2' (v : Fin 2 → ℝ) : ν * (pyrHeight ε v - 1) + 1 < 1 ↔ ‖v‖ < ε := by
    rw [← pyrHeight_lt_one_iff hε]
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  have hK_le (v : Fin 2 → ℝ) : ζK v ≤ 1 ↔ ‖v‖ ≤ ε := by
    refine ⟨fun h => (hK2 v).1 ((le_max_right _ _).trans h), fun h => max_le ?_ ((hK2 v).2 h)⟩
    nlinarith [hlamG v h]
  have hK_lt (v : Fin 2 → ℝ) : ζK v < 1 ↔ ‖v‖ < ε := by
    refine ⟨fun h => (hK2' v).1 ((le_max_right _ _).trans_lt h), fun h => max_lt ?_ ((hK2' v).2 h)⟩
    nlinarith [hlamG v h.le]
  have hK_eq (v : Fin 2 → ℝ) (hv : ‖v‖ = ε) : ζK v = 1 :=
    le_antisymm ((hK_le v).2 hv.le) (le_max_of_le_right (by
      rw [pyrHeight, hv, div_mul_cancel₀ _ hε.ne']; ring_nf; rfl))
  have hK0 (v : Fin 2 → ℝ) : ζK v = 0 ↔ v ∈ frontier R := by
    rw [hfrR]
    by_cases hvR : v ∈ R
    · have h2 : ν * (pyrHeight ε v - 1) + 1 < 0 := by
        have := hRρ v hvR; nlinarith
      have h1 := (hmemR v).1 hvR
      constructor
      · intro h
        have : lam * (gR v - 1) = 0 := by
          rcases le_total (lam * (gR v - 1)) (ν * (pyrHeight ε v - 1) + 1) with h' | h'
          · rw [show ζK v = _ from max_eq_right h'] at h; linarith
          · rw [show ζK v = _ from max_eq_left h'] at h; exact h
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' hlampos.ne'
        · linarith
      · intro h
        change max _ _ = 0
        rw [h, sub_self, mul_zero, max_eq_left h2.le]
    · have h1 : 1 < gR v := lt_of_not_ge fun h => hvR ((hmemR v).2 h)
      have : 0 < ζK v := lt_max_of_lt_left (mul_pos hlampos (by linarith))
      exact ⟨fun h => absurd h this.ne', fun h => absurd h h1.ne'⟩
  have hKpl : TauCeti.IsPLOn ζK univ := by
    refine isPLOn_max' ?_ ?_
    · exact ((hgRpl.smul_const' lam).add' (isPLOn_const' (-lam) univ)).congr fun v _ => by
        simp only [smul_eq_mul]; ring
    · exact (((isPLOn_pyrHeight univ).smul_const' ν).add' (isPLOn_const' (1 - ν) univ)).congr
        fun v _ => by simp only [smul_eq_mul]; ring
  -- the polyhedron `{ζK (w + r) ≤ w₂ ≤ 1}` as a lid-graph polyhedron
  let a' : Option (Fin m) ⊕ (Fin 2 × Bool) → (Fin 2 → ℝ) →L[ℝ] ℝ
    | .inl o => lam • (o.elim 0 ℓR : (Fin 2 → ℝ) →L[ℝ] ℝ)
    | .inr k => ν • pyrForm ε k
  let b' : Option (Fin m) ⊕ (Fin 2 × Bool) → ℝ
    | .inl _ => -lam
    | .inr k => ν * (pyrForm ε k r + (-1) - 1) + 1
  let ζ' : (Fin 2 → ℝ) → ℝ := fun w => ζK (w + r)
  have ha'l (o : Option (Fin m)) (w : Fin 2 → ℝ) :
      a' (.inl o) w = lam * (o.elim 0 ℓR : (Fin 2 → ℝ) →L[ℝ] ℝ) w := rfl
  have ha'r (k : Fin 2 × Bool) (w : Fin 2 → ℝ) : a' (.inr k) w = ν * pyrForm ε k w := rfl
  have hgRw (w : Fin 2 → ℝ) : gR (w + r) = polyGauge ℓR w := by
    simp only [gR, add_sub_cancel_right]
  have hb' : ∀ i, b' i < 0 := by
    rintro (o | k)
    · exact neg_neg_of_pos hlampos
    · change ν * (pyrForm ε k r + (-1) - 1) + 1 < 0
      have := (pyrForm_le hε r k).trans (hRρ r hrR)
      nlinarith
  have hle' : ∀ w i, a' i w + b' i ≤ ζ' w := by
    rintro w (o | k)
    · refine le_max_of_le_left ?_
      rw [ha'l, hgRw]
      change _ + -lam ≤ _
      have : (o.elim 0 ℓR : (Fin 2 → ℝ) →L[ℝ] ℝ) w ≤ polyGauge ℓR w :=
        Finset.le_sup' (fun o : Option (Fin m) => (o.elim 0 ℓR : (Fin 2 → ℝ) →L[ℝ] ℝ) w)
          (Finset.mem_univ o)
      nlinarith
    · refine le_max_of_le_right ?_
      rw [ha'r]
      change _ + (ν * (pyrForm ε k r + (-1) - 1) + 1) ≤ _
      have := pyrForm_le hε (w + r) k
      rw [map_add] at this
      nlinarith
  have hex' : ∀ w, ∃ i, a' i w + b' i = ζ' w := by
    intro w
    rcases le_total (lam * (gR (w + r) - 1)) (ν * (pyrHeight ε (w + r) - 1) + 1) with h | h
    · obtain ⟨k, hk⟩ := exists_pyrForm_eq (ε := ε) (w + r)
      refine ⟨.inr k, ?_⟩
      change ν * pyrForm ε k w + (ν * (pyrForm ε k r + (-1) - 1) + 1) = max _ _
      rw [max_eq_right h, ← hk, map_add]
      ring
    · obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun o : Option (Fin m) => (o.elim 0 ℓR : (Fin 2 → ℝ) →L[ℝ] ℝ) w)
      refine ⟨.inl o, ?_⟩
      change lam * _ + -lam = max _ _
      rw [max_eq_left h, hgRw]
      change _ = lam * ((Finset.univ.sup' _ _) - 1)
      rw [ho]
      show lam * (o.elim 0 ℓR : (Fin 2 → ℝ) →L[ℝ] ℝ) w + -lam =
        lam * ((o.elim 0 ℓR : (Fin 2 → ℝ) →L[ℝ] ℝ) w - 1)
      ring
  have hbd' : Bornology.IsBounded {w | ζ' w ≤ 1} := by
    refine isBounded_iff_forall_norm_le.2 ⟨ε + ‖r‖, fun w hw => ?_⟩
    have := (hK_le (w + r)).1 hw
    calc ‖w‖ = ‖(w + r) - r‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖w + r‖ + ‖r‖ := norm_sub_le _ _
      _ ≤ ε + ‖r‖ := by linarith
  let n := lidForms a' b'
  have hgauge (w : Fin 3 → ℝ) : polyGauge n w = 1 ↔ w + joinL (r, 0) ∈ lidGraph ζK :=
    (polyGauge_lidForms_eq_one_iff hb' hle' hex' w).trans (mem_lidGraph_translate r w)
  -- the map
  let f₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v => Fin.snoc (H (hor v)) (ζK (H (hor v)))
  let M₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := (pyrLid ε).piecewise id f₂
  let M : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v => M₀ v - joinL (r, 0)
  have hMM₀ (v : Fin 3 → ℝ) : M v + joinL (r, 0) = M₀ v := sub_add_cancel _ _
  have hM₀l {v : Fin 3 → ℝ} (hv : v ∈ pyrLid ε) : M₀ v = v := piecewise_eq_of_mem _ _ _ hv
  have hM₀s {v : Fin 3 → ℝ} (hv : v ∉ pyrLid ε) : M₀ v = f₂ v := piecewise_eq_of_notMem _ _ _ hv
  have hHW {u : Fin 2 → ℝ} (hu : ‖u‖ < ε) : ‖H u‖ < ε :=
    mem_ball_zero_iff.1 (hH.mapsTo (mem_ball_zero_iff.2 hu))
  have hnotlid {v : Fin 3 → ℝ} (hv : v (Fin.last 2) = pyrHeight ε (hor v)) (hu : ‖hor v‖ < ε) :
      v ∉ pyrLid ε := fun h => by
    have := (pyrHeight_lt_one_iff hε _).2 hu
    rw [← hv, h.1] at this
    exact lt_irrefl _ this
  have hM₀mem (v : Fin 3 → ℝ) (hv : v ∈ lidGraph (pyrHeight ε)) : M₀ v ∈ lidGraph ζK := by
    rcases lidGraph_pyr_cases hε hv with hl | ⟨h1, h2⟩
    · rw [hM₀l hl]
      exact ⟨hl.1 ▸ (hK_le _).2 hl.2, hl.1.le, Or.inl hl.1⟩
    · rw [hM₀s (hnotlid h1 h2)]
      have e1 : hor (f₂ v) = H (hor v) := hor_snoc _ _
      have e2 : f₂ v (Fin.last 2) = ζK (H (hor v)) := Fin.snoc_last _ _
      show ζK (hor (f₂ v)) ≤ f₂ v (Fin.last 2) ∧ f₂ v (Fin.last 2) ≤ 1 ∧
        (f₂ v (Fin.last 2) = 1 ∨ f₂ v (Fin.last 2) = ζK (hor (f₂ v)))
      rw [e1, e2]
      exact ⟨le_rfl, (hK_le _).2 (hHW h2).le, Or.inr rfl⟩
  -- PL
  let Wside : Set (Fin 3 → ℝ) := {v | v (Fin.last 2) ≤ pyrHeight ε (hor v)}
  have hWside : IsPolyhedralSet Wside := by
    have : Wside = ⋃ k : Fin 2 × Bool, {v : Fin 3 → ℝ | ∀ _ : Unit,
        (((ContinuousLinearMap.proj (Fin.last 2) - (pyrForm ε k).comp hor :
          (Fin 3 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap + ContinuousAffineMap.const ℝ (Fin 3 → ℝ) (1 : ℝ) :
            (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) v) ≤ 0} := by
      ext v
      simp only [Wside, mem_ofPred_eq, mem_iUnion, forall_const]
      change _ ↔ ∃ k, v (Fin.last 2) - pyrForm ε k (hor v) + 1 ≤ 0
      constructor
      · intro h
        obtain ⟨k, hk⟩ := exists_pyrForm_eq (ε := ε) (hor v)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have := pyrForm_le hε (hor v) k
        linarith
    rw [this]
    exact isPolyhedralSet_iUnion fun k => TauCeti.isConvexPolyhedron_setOf_forall _
  have hf₂pl : TauCeti.IsPLOn f₂ univ := by
    have hH' : TauCeti.IsPLOn (fun v : Fin 3 → ℝ => H (hor v)) univ :=
      H.isPLOn.comp (TauCeti.isPLOn_continuousAffineMap hor.toContinuousAffineMap univ)
        fun _ _ => mem_univ _
    exact isPLOn_snoc hH' (hKpl.comp hH' fun _ _ => mem_univ _)
  have hM₀pl : TauCeti.IsPLOn M₀ (pyrLid ε ∪ Wside) := by
    refine isPLOn_piecewise (isConvexPolyhedron_pyrLid hε).isPolyhedralSet hWside
      (TauCeti.isPLOn_id _) (hf₂pl.mono (subset_univ _)) fun v ⟨hl, hw⟩ => ?_
    have h1 : pyrHeight ε (hor v) = 1 :=
      le_antisymm ((pyrHeight_le_one_iff hε _).2 hl.2) (hl.1 ▸ hw)
    have h2 : ‖hor v‖ = ε := by
      rw [pyrHeight, sub_eq_iff_eq_add, div_mul_eq_mul_div, div_eq_iff hε.ne'] at h1
      linarith
    have hfix : H (hor v) = hor v := hH _ (by rw [mem_ball_zero_iff, h2]; exact lt_irrefl _)
    change v = Fin.snoc (H (hor v)) (ζK (H (hor v)))
    rw [hfix, hK_eq _ h2, ← hl.1, snoc_hor]
  have hMpl : TauCeti.IsPLOn M (lidGraph (pyrHeight ε)) := by
    have := ((isPLOn_addConst (-joinL (r, 0)) univ).comp hM₀pl fun _ _ => mem_univ _)
    refine (this.mono fun v hv => ?_).congr fun v _ => ?_
    · rcases lidGraph_pyr_cases hε hv with hl | ⟨h1, -⟩
      · exact Or.inl hl
      · exact Or.inr h1.le
    · simp only [M, comp_apply, sub_eq_add_neg]
  have hMlast (v : Fin 3 → ℝ) : M v (Fin.last 2) = M₀ v (Fin.last 2) := by
    simp only [M, Pi.sub_apply, joinL_apply, Fin.snoc_last, sub_zero]
  refine ⟨_, inferInstance, n, M, isBounded_lidForms hb' hle' hex' hbd', hMpl, ?_, fun v hv => ?_,
    fun w hw => ?_, fun v hv => ?_⟩
  · -- injectivity
    intro v hv v' hv' hvv
    have h0 : M₀ v = M₀ v' := by rw [← hMM₀, ← hMM₀, hvv]
    rcases lidGraph_pyr_cases hε hv with hl | ⟨h1, h2⟩ <;>
      rcases lidGraph_pyr_cases hε hv' with hl' | ⟨h1', h2'⟩
    · rwa [hM₀l hl, hM₀l hl'] at h0
    · rw [hM₀l hl, hM₀s (hnotlid h1' h2')] at h0
      have := congrFun h0 (Fin.last 2)
      simp only [f₂, Fin.snoc_last] at this
      rw [hl.1] at this
      exact absurd this ((hK_lt _).2 (hHW h2')).ne'
    · rw [hM₀l hl', hM₀s (hnotlid h1 h2)] at h0
      have := congrFun h0 (Fin.last 2)
      simp only [f₂, Fin.snoc_last] at this
      rw [hl'.1] at this
      exact absurd this ((hK_lt _).2 (hHW h2)).ne
    · rw [hM₀s (hnotlid h1 h2), hM₀s (hnotlid h1' h2')] at h0
      have hh : hor v = hor v' := H.injective (by
        have := congrArg hor h0
        simpa only [f₂, hor_snoc] using this)
      exact ext_hor hh (by rw [h1, h1', hh])
  · -- into the frontier
    rw [hgauge, hMM₀]
    exact hM₀mem v hv
  · -- onto the frontier
    have hw' := (hgauge w).1 hw
    set w' := w + joinL (r, 0) with hw'def
    have hwM (v : Fin 3 → ℝ) (h : M₀ v = w') : M v = w := by
      rw [← add_right_cancel_iff (a := joinL (r, 0)), hMM₀, h]
    obtain ⟨h1, h2, h3⟩ := hw'
    by_cases hl : w' (Fin.last 2) = 1
    · have hn : ‖hor w'‖ ≤ ε := (hK_le _).1 (h1.trans h2)
      refine ⟨w', ⟨hl ▸ (pyrHeight_le_one_iff hε _).2 hn, h2, Or.inl hl⟩, hwM _ (hM₀l ⟨hl, hn⟩)⟩
    · have h3' : w' (Fin.last 2) = ζK (hor w') := h3.resolve_left hl
      have hn : ‖hor w'‖ < ε := (hK_lt _).1 (h3' ▸ lt_of_le_of_ne h2 hl)
      obtain ⟨u, hu, hHu⟩ : hor w' ∈ H '' ball 0 ε := hH.image_eq.symm ▸ mem_ball_zero_iff.2 hn
      have hun : ‖u‖ < ε := mem_ball_zero_iff.1 hu
      let v : Fin 3 → ℝ := Fin.snoc u (pyrHeight ε u)
      have hvh : hor v = u := hor_snoc _ _
      have hvl : v (Fin.last 2) = pyrHeight ε u := Fin.snoc_last _ _
      have hvL : v ∈ lidGraph (pyrHeight ε) := by
        show pyrHeight ε (hor v) ≤ v (Fin.last 2) ∧ v (Fin.last 2) ≤ 1 ∧
          (v (Fin.last 2) = 1 ∨ v (Fin.last 2) = pyrHeight ε (hor v))
        rw [hvh, hvl]
        exact ⟨le_rfl, ((pyrHeight_lt_one_iff hε u).2 hun).le, Or.inr rfl⟩
      refine ⟨v, hvL, hwM _ ?_⟩
      rw [hM₀s (hnotlid (by rw [hvh, hvl]) (hvh ▸ hun))]
      change Fin.snoc (H (hor v)) (ζK (H (hor v))) = w'
      rw [hvh, hHu, ← h3', snoc_hor]
  · -- the marked circle
    rw [hMlast]
    rcases lidGraph_pyr_cases hε hv with hl | ⟨h1, h2⟩
    · rw [hM₀l hl, hl.1]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h.1 (lt_irrefl _)⟩
    · rw [hM₀s (hnotlid h1 h2)]
      change ζK (H (hor v)) = 0 ↔ _
      rw [hK0, h1]
      exact (and_iff_right ((pyrHeight_lt_one_iff hε _).2 h2)).symm

end Lift

/-! ### Star charts -/

section StarChart

variable {r : ℕ}

/-- A **star chart** of `X ⊆ ℝʳ`: a map `Λ`, PL on `X`, with values in `ℝʳ ∖ 0`, such that
`(x, t) ↦ t • Λ x` is a bijection of `X × (0, ∞)` onto `ℝʳ ∖ 0` (the hypotheses of the
pseudo-radial projection `standardSpherePair_of_cone`). -/
structure IsStarChart (X : Set (Fin r → ℝ)) (Λ : (Fin r → ℝ) → (Fin r → ℝ)) : Prop where
  isPLOn : TauCeti.IsPLOn Λ X
  ne_zero : ∀ x ∈ X, Λ x ≠ 0
  inj : ∀ x ∈ X, ∀ y ∈ X, ∀ c : ℝ, 0 < c → Λ x = c • Λ y → x = y
  surj : ∀ q : Fin r → ℝ, q ≠ 0 → ∃ x ∈ X, ∃ c : ℝ, 0 < c ∧ Λ x = c • q

/-- **Star charts from gauges**: a PL map that is a bijection of `X` onto the frontier
`polyGauge n = 1` of a bounded polyhedron `{v | ∀ j, n j v ≤ 1}` is a star chart. -/
theorem IsStarChart.of_polyGauge {J : Type*} [Fintype J] {n : J → (Fin r → ℝ) →L[ℝ] ℝ}
    (hn : Bornology.IsBounded {v : Fin r → ℝ | ∀ j, n j v ≤ 1}) {X : Set (Fin r → ℝ)}
    {Λ : (Fin r → ℝ) → (Fin r → ℝ)} (hΛ : TauCeti.IsPLOn Λ X)
    (hmaps : ∀ x ∈ X, polyGauge n (Λ x) = 1) (hinj : InjOn Λ X)
    (hsurj : ∀ v, polyGauge n v = 1 → ∃ x ∈ X, Λ x = v) : IsStarChart X Λ where
  isPLOn := hΛ
  ne_zero x hx h := by
    have := hmaps x hx
    rw [h, RadialTriangulation.polyGauge_zero] at this
    exact zero_ne_one this
  inj x hx y hy c hc h := by
    have h1 := hmaps x hx
    rw [h, RadialTriangulation.polyGauge_smul n hc.le, hmaps y hy, mul_one] at h1
    rw [h1, one_smul] at h
    exact hinj hx hy h
  surj q hq := by
    have hpos := polyGauge_pos_of_isBounded hn hq
    obtain ⟨x, hx, hxq⟩ := hsurj ((polyGauge n q)⁻¹ • q) (by
      rw [RadialTriangulation.polyGauge_smul n (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne'])
    exact ⟨x, hx, _, inv_pos.2 hpos, hxq⟩

/-- Star charts pull back along linear automorphisms. -/
theorem IsStarChart.comp_linearEquiv {X : Set (Fin r → ℝ)} {Λ : (Fin r → ℝ) → (Fin r → ℝ)}
    (L : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)) (h : IsStarChart (L '' X) Λ) :
    IsStarChart X (Λ ∘ L) where
  isPLOn := h.isPLOn.comp (TauCeti.isPLOn_continuousAffineMap
    (L : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)).toContinuousAffineMap X) fun x hx => mem_image_of_mem L hx
  ne_zero x hx := h.ne_zero _ (mem_image_of_mem L hx)
  inj x hx y hy c hc e := L.injective (h.inj _ (mem_image_of_mem L hx) _ (mem_image_of_mem L hy) c hc e)
  surj q hq := by
    obtain ⟨_, ⟨x, hx, rfl⟩, c, hc, e⟩ := h.surj q hq
    exact ⟨x, hx, c, hc, e⟩

end StarChart

/-! ### A PL circle in a polyhedral sphere avoiding a lid -/

section Core

variable {ε : ℝ}

lemma isBounded_pyr (hε : 0 < ε) : Bornology.IsBounded
    {x : Fin 3 → ℝ | ∀ j, lidForms (pyrForm ε) (fun _ => (-1 : ℝ)) j x ≤ 1} :=
  isBounded_lidForms (fun _ => neg_one_lt_zero) (pyrForm_le hε) exists_pyrForm_eq
    (isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := ε) |>.subset fun u hu =>
      mem_closedBall_zero_iff.2 ((pyrHeight_le_one_iff hε u).1 hu))

lemma frontier_pyr (hε : 0 < ε) :
    frontier {x : Fin 3 → ℝ | ∀ j, lidForms (pyrForm ε) (fun _ => (-1 : ℝ)) j x ≤ 1} =
      lidGraph (pyrHeight ε) := by
  rw [frontier_setOf_forall_le_one (isBounded_pyr hε)]
  ext x
  exact polyGauge_lidForms_eq_one_iff (fun _ => neg_one_lt_zero) (pyrForm_le hε)
    exists_pyrForm_eq x

lemma mem_gaugeRegion_pyr_of_mem_pyrLid (hε : 0 < ε) {y : Fin 3 → ℝ}
    (hy : y ∈ lidGraph (pyrHeight ε)) (hl : y ∈ pyrLid ε) :
    y ∈ gaugeRegion (lidForms (pyrForm ε) (fun _ => (-1 : ℝ))) none := by
  refine ⟨by rw [lidForms_none, hl.1]; exact zero_le_one, ?_⟩
  rintro (_ | k)
  · exact le_rfl
  · rw [lidForms_none, hl.1]
    exact (lidForms_some_le_one_iff (fun _ => neg_one_lt_zero) k y).2
      ((pyrForm_le hε _ k).trans hy.1)

lemma norm_hor_le_of_mem_gaugeRegion_pyr (hε : 0 < ε) {x : Fin 3 → ℝ}
    (hx : x ∈ gaugeRegion (lidForms (pyrForm ε) (fun _ => (-1 : ℝ))) none) :
    0 ≤ x (Fin.last 2) ∧ ‖hor x‖ ≤ ε * x (Fin.last 2) := by
  obtain ⟨h0, hk⟩ := hx
  rw [lidForms_none] at h0
  refine ⟨h0, (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le h0)).2 fun i => ?_⟩
  have key (b : Bool) : sgnB b * x i.castSucc ≤ ε * x (Fin.last 2) := by
    have := hk (some (i, b))
    rw [lidForms_none, lidForms_some, pyrForm_apply, neg_neg, inv_one, one_mul, hor_apply] at this
    have h2 : 2 / ε * (sgnB b * x i.castSucc) ≤ 2 * x (Fin.last 2) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h2
    linarith
  have h1 := key true; have h2 := key false
  simp only [sgnB, ↓reduceIte, one_mul, Bool.false_eq_true, neg_mul] at h1 h2
  rw [Real.norm_eq_abs, abs_le, hor_apply]
  constructor <;> linarith

/-- **A PL circle avoiding a lid is standard** (the core of `exists_isStarChart_of_plCircle`).
Let `Σ` be the frontier of a bounded polyhedron `{x | ∀ j, ℓ j x ≤ 1}` of `ℝ³` meeting the cone
`{‖hor x‖ ≤ ε x₂}` only at height `1`, and `C ⊆ Σ` a PL circle avoiding the square
`{x₂ = 1, ‖hor x‖ ≤ ε}`.  Then `Σ` has a star chart carrying exactly `C` into `ℝ²`.

The pseudo-radial projection carries `Σ` onto the inverted pyramid with lid the square and apex
`(0, -1)`, keeping the cone over the lid, so `C` goes to the sides, a graph over the open square.
There the planar PL Schoenflies theorem (`PLHomeo.isPLStandard`) moves the projected circle onto
the frontier of a solid polytope by an ambient automorphism supported in the open square, and
`exists_lidMap` lifts it. -/
theorem exists_isStarChart_core {J : Type*} [Fintype J] {ℓ : J → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hb : Bornology.IsBounded {x : Fin 3 → ℝ | ∀ j, ℓ j x ≤ 1}) (hε : 0 < ε)
    (hlid : ∀ x ∈ frontier {x : Fin 3 → ℝ | ∀ j, ℓ j x ≤ 1}, 0 ≤ x (Fin.last 2) →
      ‖hor x‖ ≤ ε * x (Fin.last 2) → x (Fin.last 2) = 1)
    {C : Set (Fin 3 → ℝ)} (hC : C ⊆ frontier {x : Fin 3 → ℝ | ∀ j, ℓ j x ≤ 1})
    (hCF : ∀ x ∈ C, x (Fin.last 2) = 1 → ε < ‖hor x‖) (γ : PLHomeo C (diskBoundary 2)) :
    ∃ Λ, IsStarChart (frontier {x : Fin 3 → ℝ | ∀ j, ℓ j x ≤ 1}) Λ ∧
      ∀ x ∈ frontier {x : Fin 3 → ℝ | ∀ j, ℓ j x ≤ 1}, Λ x ∈ coordinatePlane 3 2 ↔ x ∈ C := by
  classical
  set S₁ := frontier {x : Fin 3 → ℝ | ∀ j, ℓ j x ≤ 1}
  have key : ∃ φ : PLHomeo S₁ (lidGraph (pyrHeight ε)), ∀ (x : S₁) k,
      (φ.homeo x : Fin 3 → ℝ) ∈ gaugeRegion (lidForms (pyrForm ε) (fun _ => (-1 : ℝ))) k ↔
        (x : Fin 3 → ℝ) ∈ gaugeRegion (lidForms (pyrForm ε) (fun _ => (-1 : ℝ))) k := by
    rw [← frontier_pyr hε]
    exact exists_plHomeo_frontier_setOf_forall_le_one hb (isBounded_pyr hε)
  obtain ⟨h, hreg⟩ := key
  obtain ⟨⟨fh, hfh, hfhe⟩, ⟨gh, hgh, hghe⟩⟩ := h.isPLEquiv
  obtain ⟨⟨fγ, hfγ, hfγe⟩, ⟨gγ, hgγ, hgγe⟩⟩ := γ.isPLEquiv
  -- the circle goes to the sides of the pyramid
  have hside (x : S₁) (hx : (x : Fin 3 → ℝ) ∈ C) :
      (h.homeo x : Fin 3 → ℝ) (Fin.last 2) = pyrHeight ε (hor (h.homeo x : Fin 3 → ℝ)) ∧
        ‖hor (h.homeo x : Fin 3 → ℝ)‖ < ε := by
    refine (lidGraph_pyr_cases hε (h.homeo x).2).resolve_left fun hl => ?_
    have h1 := (hreg x none).1 (mem_gaugeRegion_pyr_of_mem_pyrLid hε (h.homeo x).2 hl)
    obtain ⟨h2, h3⟩ := norm_hor_le_of_mem_gaugeRegion_pyr hε h1
    have h4 := hlid x x.2 h2 h3
    rw [h4, mul_one] at h3
    exact absurd h3 (not_le.2 (hCF x hx h4))
  let lift : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun u => Fin.snoc u (pyrHeight ε u)
  have hliftpl : TauCeti.IsPLOn lift univ := isPLOn_snoc (TauCeti.isPLOn_id _) (isPLOn_pyrHeight _)
  have hlift (x : S₁) (hx : (x : Fin 3 → ℝ) ∈ C) :
      lift (hor (h.homeo x : Fin 3 → ℝ)) = h.homeo x :=
    (eq_snoc_iff.2 ⟨rfl, (hside x hx).1⟩).symm
  -- the projected circle in the plane
  let C₃ : Set (Fin 2 → ℝ) :=
    {u | ∃ x : S₁, (x : Fin 3 → ℝ) ∈ C ∧ hor (h.homeo x : Fin 3 → ℝ) = u}
  have hgh' (x : S₁) : gh (h.homeo x) = x := by
    rw [hghe, Homeomorph.symm_apply_apply]
  have hfγ' (x : S₁) (hx : (x : Fin 3 → ℝ) ∈ C) : fγ x = γ.homeo ⟨x, hx⟩ := hfγe ⟨x, hx⟩
  have hgγC (y : diskBoundary 2) : gγ y ∈ C := by rw [hgγe]; exact (γ.homeo.symm y).2
  have hfh' (x : S₁) : fh x = h.homeo x := hfhe x
  let γ₃ : PLHomeo C₃ (diskBoundary 2) := PLHomeo.ofIsPLOn (fγ ∘ gh ∘ lift) (hor ∘ fh ∘ gγ)
    (hfγ.comp (hgh.comp (hliftpl.mono (subset_univ _)) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, hlift x hx]; exact (h.homeo x).2)) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, comp_apply, hlift x hx, hgh']; exact hx))
    ((TauCeti.isPLOn_continuousAffineMap hor.toContinuousAffineMap univ).comp
      (hfh.comp hgγ fun y hy => hC (hgγC ⟨y, hy⟩)) fun _ _ => mem_univ _)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [comp_apply, comp_apply, hlift x hx, hgh', hfγ' x hx]; exact (γ.homeo _).2)
    (fun y hy => ⟨⟨gγ y, hC (hgγC ⟨y, hy⟩)⟩, hgγC ⟨y, hy⟩, by
      simp only [comp_apply]; rw [hfh' ⟨gγ y, _⟩]⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      simp only [comp_apply]
      rw [hlift x hx, hgh', hfγ' x hx, hgγe, Homeomorph.symm_apply_apply, hfh' x])
    (fun y hy => by
      have hx : gγ y ∈ S₁ := hC (hgγC ⟨y, hy⟩)
      simp only [comp_apply]
      rw [hfh' ⟨gγ y, hx⟩, hlift ⟨gγ y, hx⟩ (hgγC ⟨y, hy⟩), hgh', hfγ' ⟨gγ y, hx⟩ (hgγC ⟨y, hy⟩)]
      have : (⟨gγ y, hgγC ⟨y, hy⟩⟩ : C) = γ.homeo.symm ⟨y, hy⟩ := Subtype.ext (hgγe ⟨y, hy⟩)
      rw [this, Homeomorph.apply_symm_apply])
  have hC₃W : C₃ ⊆ ball 0 ε := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 (hside x hx).2
  obtain ⟨H, hsupp, R, hR, hHR⟩ := γ₃.isPLStandard (ball 0 ε) isOpen_ball (convex_ball 0 ε) hC₃W
  have hRW : R ⊆ ball 0 ε := hR.subset_of_frontier_subset (convex_ball 0 ε)
    (hHR ▸ hsupp.image_eq ▸ image_mono hC₃W)
  obtain ⟨J', _, n, M, hnb, hMpl, hMinj, hMg, hMs, hMm⟩ := exists_lidMap hε H hsupp hR hRW
  have hfhm : ∀ x ∈ S₁, fh x ∈ lidGraph (pyrHeight ε) := fun x hx => by
    rw [hfh' ⟨x, hx⟩]; exact (h.homeo _).2
  refine ⟨M ∘ fh, IsStarChart.of_polyGauge hnb (hMpl.comp hfh hfhm)
    (fun x hx => hMg _ (hfhm x hx)) ?_ ?_, fun x hx => ?_⟩
  · intro x hx y hy e
    have := hMinj (hfhm x hx) (hfhm y hy) e
    rw [hfh' ⟨x, hx⟩, hfh' ⟨y, hy⟩] at this
    exact congrArg Subtype.val (h.homeo.injective (Subtype.ext this))
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := hMs w hw
    refine ⟨h.homeo.symm ⟨v, hv⟩, (h.homeo.symm ⟨v, hv⟩).2, ?_⟩
    rw [comp_apply, hfh', Homeomorph.apply_symm_apply]
  · rw [mem_coordinatePlane_three_two, comp_apply, hMm _ (hfhm x hx), hfh' ⟨x, hx⟩]
    constructor
    · rintro ⟨hlt, hfr⟩
      rw [← hHR] at hfr
      obtain ⟨_, ⟨x', hx', rfl⟩, e⟩ := hfr
      have e' := H.injective e
      have hl' := lidGraph_pyr_cases hε (h.homeo ⟨x, hx⟩).2
      have hl : (h.homeo ⟨x, hx⟩ : Fin 3 → ℝ) (Fin.last 2) =
          pyrHeight ε (hor (h.homeo ⟨x, hx⟩ : Fin 3 → ℝ)) := by
        rcases hl' with hl' | hl'
        · exact absurd hl'.1 hlt.ne
        · exact hl'.1
      have : (h.homeo x' : Fin 3 → ℝ) = h.homeo ⟨x, hx⟩ := by
        rw [← hlift x' hx', e']
        exact (eq_snoc_iff.2 ⟨rfl, hl⟩).symm
      have := h.homeo.injective (Subtype.ext this)
      have e2 : (x' : Fin 3 → ℝ) = x := congrArg Subtype.val this
      exact e2 ▸ hx'
    · intro hxC
      refine ⟨?_, ?_⟩
      · rw [(hside ⟨x, hx⟩ hxC).1]
        exact (pyrHeight_lt_one_iff hε _).2 (hside ⟨x, hx⟩ hxC).2
      · rw [← hHR]
        exact mem_image_of_mem H ⟨⟨x, hx⟩, hxC, rfl⟩

end Core

/-! ### From star charts of the cube boundary to standard sphere pairs -/

section Standard

variable {P : Type*} [PartialOrder P]

/-- **A star chart of the cube boundary gives a standard pair**: if `φ` is a PL chart of
`spanned T` onto the boundary of the `r`-cube and `Λ` is a star chart of the boundary, then
`spanned T` with the points `y` such that `Λ (φ y) ∈ ℝˢ` marked is a standard `(r, s)` pair. -/
theorem StandardSpherePair.of_isStarChart [Finite P] {T : Set P} {r s : ℕ}
    {φ : spanned T ≃ₜ diskBoundary r} (hφ : IsPLChart (spanned T) (diskBoundary r) φ)
    {Λ : (Fin r → ℝ) → (Fin r → ℝ)} (hΛ : IsStarChart (diskBoundary r) Λ)
    {B : Set (OrdReal P)}
    (hB : ∀ y : spanned T, (y : OrdReal P) ∈ B ↔ Λ (φ y) ∈ coordinatePlane r s) :
    StandardSpherePair (spanned T) B r s := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨⟨f, hf, hfφ⟩, -⟩ := hφ
  have hfy (y : OrdReal P) (hy : y ∈ spanned T) : f (coords y) = φ ⟨y, hy⟩ := hfφ ⟨y, hy⟩
  refine standardSpherePair_of_cone (Λ := Λ ∘ f) (hΛ.isPLOn.comp hf ?_) (fun y hy => ?_)
    (fun y hy y' hy' c hc h => ?_) (fun q hq => ?_) (fun y hy => ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, hfy y hy]
    exact (φ ⟨y, hy⟩).2
  · rw [comp_apply, hfy y hy]
    exact hΛ.ne_zero _ (φ _).2
  · rw [comp_apply, comp_apply, hfy y hy, hfy y' hy'] at h
    have := hΛ.inj _ (φ _).2 _ (φ _).2 c hc h
    exact congrArg Subtype.val (φ.injective (Subtype.ext this))
  · obtain ⟨x, hx, c, hc, e⟩ := hΛ.surj q hq
    refine ⟨φ.symm ⟨x, hx⟩, (φ.symm ⟨x, hx⟩).2, c, hc, ?_⟩
    rw [comp_apply, hfy _ (φ.symm ⟨x, hx⟩).2, Subtype.coe_eta, Homeomorph.apply_symm_apply]
    exact e
  · rw [hB ⟨y, hy⟩, comp_apply, hfy y hy]

/-- **A PL circle in the boundary of the `3`-cube is standard** (Euclidean form): for a subset `C`
of the boundary of the `3`-cube, bi-PL homeomorphic to the boundary of the square, the boundary
has a star chart carrying exactly `C` into the plane `ℝ²`. -/
theorem exists_isStarChart_of_plCircle {C : Set (Fin 3 → ℝ)} (hC : C ⊆ diskBoundary 3)
    (γ : PLHomeo C (diskBoundary 2)) :
    ∃ Λ, IsStarChart (diskBoundary 3) Λ ∧
      ∀ x ∈ diskBoundary 3, Λ x ∈ coordinatePlane 3 2 ↔ x ∈ C := by
  classical
  -- a point of the open top face off the circle, by Hausdorff dimension
  obtain ⟨p, ⟨hp1, hpc⟩, hpC⟩ : ∃ p, (p (Fin.last 2) = 1 ∧ ‖hor p‖ < 1) ∧ p ∉ C := by
    by_contra! hsub
    obtain ⟨gγ, hgγ, hgγe⟩ := γ.isPLEquiv.pl_symm
    have hC1 : dimH C ≤ 1 := by
      have hsub' : C ⊆ gγ '' diskBoundary 2 := fun x hx =>
        ⟨γ.homeo ⟨x, hx⟩, (γ.homeo _).2, by rw [hgγe, Homeomorph.symm_apply_apply]⟩
      refine (dimH_mono hsub').trans (hgγ.dimH_image_le.trans ?_)
      rw [← image_squareLoop]
      exact isPiecewiseAffineOn_squareLoop.isPLOn.dimH_image_le.trans
        ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
    have hT : ball (0 : Fin 2 → ℝ) 1 ⊆ hor '' C := fun u hu =>
      ⟨Fin.snoc u 1, hsub _ ⟨Fin.snoc_last _ _, by rw [hor_snoc]; exact mem_ball_zero_iff.1 hu⟩,
        hor_snoc _ _⟩
    have h2 : (2 : ENNReal) ≤ 1 := by
      have := (dimH_mono hT).trans ((hor.lipschitzWith.dimH_image_le C).trans hC1)
      rwa [Real.dimH_ball_pi_fin _ one_pos] at this
    norm_num at h2
  have hCc : IsClosed C := (γ.isCompact (isCompact_diskBoundary 2)).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl p hpC
  set c := hor p with hcdef
  set ε := min δ (1 - ‖c‖) / 2 with hεdef
  have hε : 0 < ε := by have := lt_min hδ (sub_pos.2 hpc); positivity
  have hεδ : ε < δ := by have := min_le_left δ (1 - ‖c‖); linarith
  have hεc : ε + ‖c‖ < 1 := by have := min_le_right δ (1 - ‖c‖); linarith
  -- the shear moving `p` to `(0, 1)`
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    joinL.comp ((ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (Fin.last 2)) c).prod 0)
  have hA (v : Fin 3 → ℝ) : A v = Fin.snoc (v (Fin.last 2) • c) 0 := by
    change joinL (v (Fin.last 2) • c, 0) = _
    rw [joinL_apply]
  have hAh (v : Fin 3 → ℝ) : hor (A v) = v (Fin.last 2) • c := by rw [hA, hor_snoc]
  have hAl (v : Fin 3 → ℝ) : A v (Fin.last 2) = 0 := by rw [hA, Fin.snoc_last]
  let L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap (ContinuousLinearMap.id ℝ _ - A)
      (ContinuousLinearMap.id ℝ _ + A)
      (ContinuousLinearMap.ext fun v => by
        change v + A v - A (v + A v) = v
        rw [map_add, ext_hor (v := A (A v)) (w := 0) (by rw [hAh, map_zero, hAl, zero_smul])
          (by rw [hAl]; rfl)]
        abel)
      (ContinuousLinearMap.ext fun v => by
        change v - A v + A (v - A v) = v
        rw [map_sub, ext_hor (v := A (A v)) (w := 0) (by rw [hAh, map_zero, hAl, zero_smul])
          (by rw [hAl]; rfl)]
        abel)
  have hLh (v : Fin 3 → ℝ) : hor (L v) = hor v - v (Fin.last 2) • c := by
    change hor (v - A v) = _; rw [map_sub, hAh]
  have hLl (v : Fin 3 → ℝ) : L v (Fin.last 2) = v (Fin.last 2) := by
    change (v - A v) (Fin.last 2) = _; rw [Pi.sub_apply, hAl, sub_zero]
  -- the sheared cube
  let ℓ : Fin 3 × Bool → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k =>
    (cubeForm 3 k).comp (L.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
  have hset : {x : Fin 3 → ℝ | ∀ k, ℓ k x ≤ 1} = L '' closedDisk 3 := by
    ext x
    rw [closedDisk_eq_setOf, L.image_eq_preimage_symm]
    rfl
  have hSig : frontier {x : Fin 3 → ℝ | ∀ k, ℓ k x ≤ 1} = L '' diskBoundary 3 := by
    rw [hset, ← frontier_closedDisk]
    exact (L.toHomeomorph.image_frontier _).symm
  have hb : Bornology.IsBounded {x : Fin 3 → ℝ | ∀ k, ℓ k x ≤ 1} := by
    rw [hset]; exact ((isCompact_closedBall _ _).image L.continuous).isBounded
  let γ₁ : PLHomeo (L.toContinuousAffineEquiv '' C) (diskBoundary 2) :=
    (PLHomeo.ofContinuousAffineEquiv L.toContinuousAffineEquiv C).symm.trans γ
  have hCL : L.toContinuousAffineEquiv '' C = L '' C := rfl
  have hlid : ∀ x ∈ frontier {x : Fin 3 → ℝ | ∀ k, ℓ k x ≤ 1}, 0 ≤ x (Fin.last 2) →
      ‖hor x‖ ≤ ε * x (Fin.last 2) → x (Fin.last 2) = 1 := by
    rw [hSig]
    rintro _ ⟨y, hy, rfl⟩ h0 hle
    rw [hLl] at h0 hle ⊢
    rw [hLh] at hle
    set t := y (Fin.last 2)
    have hn : ‖hor y‖ ≤ (ε + ‖c‖) * t := by
      calc ‖hor y‖ = ‖(hor y - t • c) + t • c‖ := by rw [sub_add_cancel]
        _ ≤ ‖hor y - t • c‖ + ‖t • c‖ := norm_add_le _ _
        _ = ‖hor y - t • c‖ + t * ‖c‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
        _ ≤ (ε + ‖c‖) * t := by nlinarith
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    rw [norm_eq_max_hor, abs_of_nonneg h0] at hy1
    rcases eq_or_lt_of_le h0 with ht | ht
    · rw [← ht, mul_zero] at hn
      rw [← ht, max_eq_left (norm_nonneg _)] at hy1
      linarith [norm_nonneg (hor y)]
    · have : ‖hor y‖ < t := hn.trans_lt (by nlinarith)
      rwa [max_eq_right this.le] at hy1
  have hCF : ∀ x ∈ L.toContinuousAffineEquiv '' C, x (Fin.last 2) = 1 → ε < ‖hor x‖ := by
    rw [hCL]
    rintro _ ⟨y, hy, rfl⟩ h1
    rw [hLl] at h1
    rw [hLh, h1, one_smul]
    by_contra hle
    push Not at hle
    refine hball (mem_ball.2 ?_) hy
    rw [dist_eq_norm, norm_eq_max_hor, map_sub, Pi.sub_apply, h1, hp1, sub_self, abs_zero,
      max_eq_left (norm_nonneg _)]
    exact hle.trans_lt hεδ
  have hCS : L.toContinuousAffineEquiv '' C ⊆ frontier {x : Fin 3 → ℝ | ∀ k, ℓ k x ≤ 1} := by
    rw [hCL, hSig]; exact image_mono hC
  obtain ⟨Λ₀, hΛ₀, hm⟩ := exists_isStarChart_core hb hε hlid hCS hCF γ₁
  rw [hSig] at hΛ₀ hm
  refine ⟨Λ₀ ∘ L, hΛ₀.comp_linearEquiv L, fun x hx => ?_⟩
  rw [comp_apply, hm _ (mem_image_of_mem L hx), hCL]
  exact L.injective.mem_set_image

/-- **A PL circle in a PL `2`-sphere is standard** (the planar PL Schoenflies case of the standard
PL pair hypothesis): if `spanned T` is a standard PL `2`-sphere and `spanned S`, `S ⊆ T`, is a
standard PL circle, then `(spanned T, spanned S)` is a standard `(3, 2)` sphere pair. -/
theorem StandardSpherePair.circle [Finite P] {T S : Set P} (hST : S ⊆ T)
    (hT : StandardSpherePair (spanned T) ∅ 3 0) (hS : StandardSpherePair (spanned S) ∅ 2 0) :
    StandardSpherePair (spanned T) (spanned S) 3 2 := by
  classical
  obtain ⟨φ, hφ, -⟩ := hT
  obtain ⟨ψ, hψ, -⟩ := hS
  obtain ⟨⟨fφ, hfφ, hfφe⟩, ⟨gφ, hgφ, hgφe⟩⟩ := id hφ
  obtain ⟨⟨fψ, hfψ, hfψe⟩, ⟨gψ, hgψ, hgψe⟩⟩ := hψ
  have hSTs : spanned S ⊆ spanned T := fun x hx => hx.trans hST
  let C : Set (Fin 3 → ℝ) := {v | ∃ y : spanned T, (y : OrdReal P) ∈ spanned S ∧ (φ y : _) = v}
  have hgφC (v) (hv : v ∈ C) : ∃ y : spanned T, (y : OrdReal P) ∈ spanned S ∧
      gφ v = coords (y : OrdReal P) ∧ (φ y : Fin 3 → ℝ) = v := by
    obtain ⟨y, hy, rfl⟩ := hv
    exact ⟨y, hy, by rw [hgφe (φ y)]; exact congrArg (fun z : spanned T => coords (z : OrdReal P)) (φ.symm_apply_apply y), rfl⟩
  have hgψT (w : Fin 2 → ℝ) (hw : w ∈ diskBoundary 2) :
      ((ψ.symm ⟨w, hw⟩ : spanned S) : OrdReal P) ∈ spanned T := hSTs (ψ.symm ⟨w, hw⟩).2
  let γ : PLHomeo C (diskBoundary 2) := PLHomeo.ofIsPLOn (fψ ∘ gφ) (fφ ∘ gψ)
    (hfψ.comp (hgφ.mono fun v ⟨y, _, e⟩ => e ▸ (φ y).2) fun v hv => by
      obtain ⟨y, hy, hgy, -⟩ := hgφC v hv
      rw [mem_preimage, hgy]; exact mem_image_of_mem _ hy)
    (hfφ.comp hgψ fun w hw => by
      rw [mem_preimage, hgψe ⟨w, hw⟩]; exact mem_image_of_mem _ (hgψT w hw))
    (fun v hv => by
      obtain ⟨y, hy, hgy, -⟩ := hgφC v hv
      rw [comp_apply, hgy, hfψe ⟨_, hy⟩]; exact (ψ _).2)
    (fun w hw => ⟨⟨_, hgψT w hw⟩, (ψ.symm ⟨w, hw⟩).2, by
      simp only [comp_apply, hgψe ⟨w, hw⟩]; exact (hfφe ⟨_, hgψT w hw⟩).symm⟩)
    (fun v hv => by
      obtain ⟨y, hy, hgy, rfl⟩ := hgφC v hv
      simp only [comp_apply, hgy, hfψe ⟨_, hy⟩, hgψe, Homeomorph.symm_apply_apply]
      exact hfφe y)
    (fun w hw => by
      have e1 : gψ w = coords ((ψ.symm ⟨w, hw⟩ : spanned S) : OrdReal P) := hgψe ⟨w, hw⟩
      have e2 := hfφe ⟨_, hgψT w hw⟩
      simp only at e2
      simp only [comp_apply, e1, e2]
      obtain ⟨y, hy, hgy, e⟩ := hgφC _ ⟨⟨_, hgψT w hw⟩, (ψ.symm ⟨w, hw⟩).2, rfl⟩
      rw [hgy]
      have hy' : (y : OrdReal P) = (ψ.symm ⟨w, hw⟩ : OrdReal P) :=
        congrArg Subtype.val (φ.injective (Subtype.ext e))
      have e3 := hfψe (ψ.symm ⟨w, hw⟩)
      simp only [Homeomorph.apply_symm_apply] at e3
      rw [hy', e3])
  obtain ⟨Λ, hΛ, hm⟩ := exists_isStarChart_of_plCircle (C := C) (fun v ⟨y, _, e⟩ => e ▸ (φ y).2) γ
  refine StandardSpherePair.of_isStarChart hφ hΛ fun y => ?_
  rw [hm _ (φ y).2]
  constructor
  · intro hy; exact ⟨y, hy, rfl⟩
  · rintro ⟨y', hy', e⟩
    rwa [← φ.injective (Subtype.ext e)]

/-- **The standard PL pair hypothesis for a circle in a PL `2`-sphere, from PL-ness of the
circle**: if `spanned T` is a standard PL `2`-sphere, `S ⊆ T`, and `spanned S` is a standard PL
circle whenever the poset `S` is a (topological) `1`-sphere, then `SpherePairStandard` holds for
`(spanned T, S)` in codimension one. -/
theorem spherePairStandard_circle [Finite P] {T S : Set P} (hST : S ⊆ T)
    (hT : StandardSpherePair (spanned T) ∅ 3 0)
    (hS : FCT.Truss.IsPosetSphere S 2 → StandardSpherePair (spanned S) ∅ 2 0) :
    SpherePairStandard (spanned T) S 3 2 := fun h =>
  StandardSpherePair.circle hST hT (hS h)

end Standard

end FCT.Geometry

namespace FCT.Truss.LSTower

open FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **The standard PL pair hypothesis at a circle-in-`2`-sphere cell**: for a fibrewise open
tower over a finite point, `StandardLinkPairAt A m x` holds at a cell `x` of total transverse
dimension `k` with `n - k = 3` and `m - k = 2`, as soon as the marked link is a standard PL circle
whenever it is a poset `1`-sphere. -/
theorem standardLinkPairAt_of_circle (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (x : A.top) (hn : n - totalDim (A.tdimSig x) = 3) (hm : m - totalDim (A.tdimSig x) = 2)
    (hS : IsPosetSphere (A.nfMarkedLink x) 2 →
      StandardSpherePair (spanned (A.nfMarkedLink x)) ∅ 2 0) :
    A.StandardLinkPairAt m x := by
  have := (A.localBraceOver x _ rfl).nf.tgt.tower.completion.tower.finite_top
  unfold StandardLinkPairAt
  rw [hn, hm]
  have hT := A.standardSpherePair_nfLink hA x
  rw [hn] at hT
  exact spherePairStandard_circle inter_subset_right hT hS

/-- **Wei `2`-tangles in `3` dimensions from MD tangle trusses, modulo PL-ness of the critical
links**: an MD `2`-tangle truss of dimension `3` over a finite point is a Wei `2`-tangle as soon as,
at each marked cell of total transverse dimension `0`, the marked link is a standard PL circle
whenever it is a poset `1`-sphere.  The planar PL Schoenflies step is `StandardSpherePair.circle`. -/
theorem IsTangleTruss.isTangle_of_plCircle {A : LSTower B 3 Bool} (h : A.IsTangleTruss 2)
    (hS : ∀ x, A.label.obj x = true → totalDim (A.tdimSig x) = 0 →
      IsPosetSphere (A.nfMarkedLink x) 2 →
        StandardSpherePair (spanned (A.nfMarkedLink x)) ∅ 2 0) : A.IsTangle 2 :=
  h.isTangle_of_critical fun x hx hk =>
    have hk0 : totalDim (A.tdimSig x) = 0 := by omega
    A.standardLinkPairAt_of_circle h.2.1 x (by omega) (by omega) (hS x hx hk0)

end FCT.Truss.LSTower
