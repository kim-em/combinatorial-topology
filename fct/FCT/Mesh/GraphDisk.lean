module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact

/-!
# The disk between two continuous graphs over a disk

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Lemma 4.45 (quotient-cylindrical
cells); `docs/ReferenceResults.md` row DD4.  Let `lo ≤ hi` be continuous functions on the closed
unit ball `D` of `ℝᵐ`, with `lo < hi` on the open ball.  Then the region
`{(x, y) | x ∈ D, lo x ≤ y ≤ hi x}` is a closed `(m+1)`-disk, and the homeomorphism can be chosen
to carry the open part `{‖x‖ < 1, lo x < y < hi x}` onto the open ball
(**`exists_homeomorph_between`**).  The degeneracy locus `Z = {x ∈ D | lo x = hi x}` is any closed
subset of the boundary sphere, including the empty set and the whole sphere.

The proof follows DD's proof: the region is fibrewise isomorphic to a compact convex set
with nonempty interior.  Here that convex set is explicit:
`W = {(x, t) | ‖x‖ ≤ 1, |t| ≤ h x}` with `h x = 1 - sup {⟪x, z⟫ | z ∈ insert 0 Z}`.  As a supremum
of linear functions `1 - h` is convex, so `W` is convex.  On `D`, `h` vanishes exactly on `Z`,
because `⟪x, z⟫ = 1` with `‖x‖, ‖z‖ ≤ 1` forces `x = z`.  So rescaling fibres
(`slabHomeomorph`) identifies the region with `W`.  Mathlib's
`exists_homeomorph_image_interior_closure_frontier_eq_unitBall` (gauge rescaling) then sends
`W`, transported to `ℝᵐ⁺¹`, onto the closed unit ball and its interior onto the open ball.

## Main declarations

* `FCT.Mesh.between D lo hi`, `FCT.Mesh.slab D u`: the region between two graphs, and the
  symmetric region `|t| ≤ u x`.
* `FCT.Mesh.homeomorphOfInvOn`: a homeomorphism of subsets from mutually inverse maps that are
  continuous on them.
* `FCT.Mesh.slabHomeomorph`: two slabs whose widths have the same zero set are homeomorphic by
  fibrewise scaling; `FCT.Mesh.betweenHomeomorph` recentres the region between two graphs.
* **`FCT.Mesh.exists_homeomorph_between`**: Lemma 4.45 with the open part.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace FCT.Mesh

/-- A homeomorphism of subsets from mutually inverse maps that are continuous on them. -/
def homeomorphOfInvOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {S : Set α}
    {T : Set β} (f : α → β) (g : β → α) (hf : ContinuousOn f S) (hg : ContinuousOn g T)
    (hfm : MapsTo f S T) (hgm : MapsTo g T S) (hgf : LeftInvOn g f S) (hfg : RightInvOn g f T) :
    S ≃ₜ T where
  toFun x := ⟨f x, hfm x.2⟩
  invFun y := ⟨g y, hgm y.2⟩
  left_inv x := Subtype.ext (hgf x.2)
  right_inv y := Subtype.ext (hfg y.2)
  continuous_toFun := hf.mapsToRestrict hfm
  continuous_invFun := hg.mapsToRestrict hgm

@[simp] lemma homeomorphOfInvOn_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {S : Set α} {T : Set β} (f : α → β) (g : β → α) (hf : ContinuousOn f S) (hg : ContinuousOn g T)
    (hfm : MapsTo f S T) (hgm : MapsTo g T S) (hgf : LeftInvOn g f S) (hfg : RightInvOn g f T)
    (x : S) : (homeomorphOfInvOn f g hf hg hfm hgm hgf hfg x : β) = f x := rfl

variable {V : Type*} [TopologicalSpace V]

/-! ### Slabs and fibrewise scaling -/

/-- The region between two graphs over `D`. -/
def between (D : Set V) (lo hi : V → ℝ) : Set (V × ℝ) :=
  {p | p.1 ∈ D ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}

/-- The symmetric slab `|t| ≤ u x` over `D`. -/
def slab (D : Set V) (u : V → ℝ) : Set (V × ℝ) := {p | p.1 ∈ D ∧ |p.2| ≤ u p.1}

/-- Fibrewise scaling by `v / u`. -/
def rescale (u v : V → ℝ) (p : V × ℝ) : V × ℝ := (p.1, p.2 * v p.1 / u p.1)

lemma continuousOn_rescale {D : Set V} {u v : V → ℝ} (hu : ContinuousOn u D)
    (hv : ContinuousOn v D) (hzero : ∀ x ∈ D, u x = 0 → v x = 0) :
    ContinuousOn (rescale u v) (slab D u) := by
  have hu' : ContinuousOn (u ∘ Prod.fst) (slab D u) := hu.comp continuousOn_fst fun p hp ↦ hp.1
  have hv' : ContinuousOn (v ∘ Prod.fst) (slab D u) := hv.comp continuousOn_fst fun p hp ↦ hp.1
  refine continuousOn_fst.prodMk fun p hp ↦ ?_
  by_cases h0 : u p.1 = 0
  · -- near a degenerate fibre the value is squeezed by `|v|`
    have hv0 : v p.1 = 0 := hzero _ hp.1 h0
    have hval : p.2 * v p.1 / u p.1 = 0 := by simp [hv0]
    rw [ContinuousWithinAt, hval]
    refine squeeze_zero_norm' (a := fun q ↦ ‖v q.1‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul]
      rcases (abs_nonneg q.2).trans hq.2 |>.lt_or_eq with hpos | hzero'
      · rw [abs_of_pos hpos, mul_div_right_comm]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hpos).2 hq.2)
      · simp [← hzero']
    · have := (hv' p hp).norm
      simpa [hv0, ContinuousWithinAt] using this
  · exact ((continuousOn_snd p hp).mul (hv' p hp)).div (hu' p hp) h0

omit [TopologicalSpace V] in
lemma mapsTo_rescale {D : Set V} {u v : V → ℝ} (hv : ∀ x ∈ D, 0 ≤ v x) :
    MapsTo (rescale u v) (slab D u) (slab D v) := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  simp only [rescale, abs_div, abs_mul, abs_of_nonneg (hv _ hp.1)]
  rcases (abs_nonneg p.2).trans hp.2 |>.lt_or_eq with hpos | hzero
  · rw [abs_of_pos hpos, mul_div_right_comm]
    exact mul_le_of_le_one_left (hv _ hp.1) ((div_le_one hpos).2 hp.2)
  · simp [← hzero, hv _ hp.1]

omit [TopologicalSpace V] in
lemma rescale_rescale {D : Set V} {u v : V → ℝ} (hzero : ∀ x ∈ D, u x = 0 ↔ v x = 0)
    {p : V × ℝ} (hp : p ∈ slab D u) : rescale v u (rescale u v p) = p := by
  obtain ⟨x, s⟩ := p
  simp only [rescale, Prod.mk.injEq, true_and]
  by_cases h0 : u x = 0
  · have : s = 0 := abs_nonpos_iff.1 (h0 ▸ hp.2)
    simp [this]
  · have h1 : v x ≠ 0 := fun h ↦ h0 ((hzero x hp.1).2 h)
    field_simp

/-- **Fibrewise scaling.**  Two slabs over `D` whose nonnegative continuous widths have the same
zero set are homeomorphic over `D`, by scaling each fibre. -/
def slabHomeomorph {D : Set V} {u v : V → ℝ} (hu : ContinuousOn u D) (hv : ContinuousOn v D)
    (hu0 : ∀ x ∈ D, 0 ≤ u x) (hv0 : ∀ x ∈ D, 0 ≤ v x) (hzero : ∀ x ∈ D, u x = 0 ↔ v x = 0) :
    slab D u ≃ₜ slab D v :=
  homeomorphOfInvOn (rescale u v) (rescale v u)
    (continuousOn_rescale hu hv fun x hx ↦ (hzero x hx).1)
    (continuousOn_rescale hv hu fun x hx ↦ (hzero x hx).2)
    (mapsTo_rescale hv0) (mapsTo_rescale hu0)
    (fun _ hp ↦ rescale_rescale hzero hp)
    (fun _ hp ↦ rescale_rescale (fun x hx ↦ (hzero x hx).symm) hp)

lemma slabHomeomorph_apply {D : Set V} {u v : V → ℝ} (hu : ContinuousOn u D)
    (hv : ContinuousOn v D) (hu0 : ∀ x ∈ D, 0 ≤ u x) (hv0 : ∀ x ∈ D, 0 ≤ v x)
    (hzero : ∀ x ∈ D, u x = 0 ↔ v x = 0) (p : slab D u) :
    (slabHomeomorph hu hv hu0 hv0 hzero p : V × ℝ) = rescale u v p := rfl

omit [TopologicalSpace V] in
/-- Scaling preserves the open part `|t| < width`. -/
lemma abs_lt_rescale_iff {D : Set V} {u v : V → ℝ} (hv0 : ∀ x ∈ D, 0 ≤ v x)
    (hzero : ∀ x ∈ D, u x = 0 ↔ v x = 0) {p : V × ℝ} (hp : p ∈ slab D u) :
    |(rescale u v p).2| < v p.1 ↔ |p.2| < u p.1 := by
  obtain ⟨x, s⟩ := p
  simp only [rescale]
  have hu0 : 0 ≤ u x := (abs_nonneg s).trans hp.2
  rcases hu0.lt_or_eq with hpos | h0
  · have hvpos : 0 < v x := (hv0 x hp.1).lt_of_ne fun h ↦ hpos.ne' ((hzero x hp.1).2 h.symm)
    rw [abs_div, abs_mul, abs_of_pos hpos, abs_of_pos hvpos, div_lt_iff₀ hpos, mul_comm]
    exact mul_lt_mul_iff_of_pos_left hvpos
  · have hv : v x = 0 := (hzero x hp.1).1 h0.symm
    simp [hv, ← h0]

/-- Recentring identifies the region between two graphs with a slab of half the width. -/
def betweenHomeomorph {D : Set V} {lo hi : V → ℝ} (hlo : ContinuousOn lo D)
    (hhi : ContinuousOn hi D) : between D lo hi ≃ₜ slab D (fun x ↦ (hi x - lo x) / 2) :=
  homeomorphOfInvOn (S := between D lo hi) (T := slab D (fun x ↦ (hi x - lo x) / 2))
    (fun p ↦ (p.1, p.2 - (lo p.1 + hi p.1) / 2))
    (fun p ↦ (p.1, p.2 + (lo p.1 + hi p.1) / 2))
    (continuousOn_fst.prodMk (continuousOn_snd.sub
      (((hlo.comp (continuousOn_fst (s := between D lo hi)) fun _ hp ↦ hp.1).add
        (hhi.comp continuousOn_fst fun _ hp ↦ hp.1)).div_const _)))
    (continuousOn_fst.prodMk (continuousOn_snd.add
      (((hlo.comp (continuousOn_fst (s := slab D (fun x ↦ (hi x - lo x) / 2))) fun _ hp ↦ hp.1).add
        (hhi.comp continuousOn_fst fun _ hp ↦ hp.1)).div_const _)))
    (fun p hp ↦ ⟨hp.1, by
      rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]⟩)
    (fun p hp ↦ ⟨hp.1, by
      have := abs_le.1 hp.2; constructor <;> simp only <;> linarith [this.1, this.2]⟩)
    (fun p _ ↦ by simp)
    (fun p _ ↦ by simp)

/-! ### The convex model -/

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ}

/-- The support function of `insert 0 Z`. -/
def supp0 (Z : Set (𝔼 m)) (x : 𝔼 m) : ℝ := sSup ((fun z ↦ inner ℝ x z) '' insert 0 Z)

section Model

variable {Z : Set (𝔼 m)} (hZc : IsCompact Z) (hZ : Z ⊆ closedBall 0 1)
include hZc

lemma bddAbove_supp0 (x : 𝔼 m) : BddAbove ((fun z ↦ inner ℝ x z) '' insert 0 Z) :=
  ((hZc.insert 0).image (continuous_const.inner continuous_id)).bddAbove

lemma le_supp0 {x z : 𝔼 m} (hz : z ∈ insert 0 Z) : inner ℝ x z ≤ supp0 Z x :=
  le_csSup (bddAbove_supp0 hZc x) (mem_image_of_mem _ hz)

lemma supp0_nonneg (x : 𝔼 m) : 0 ≤ supp0 Z x := by
  simpa using le_supp0 hZc (x := x) (mem_insert 0 Z)

lemma continuous_supp0 : Continuous (supp0 Z) :=
  (hZc.insert 0).continuous_sSup (f := fun x z ↦ inner ℝ x z) continuous_inner

omit hZc in
include hZ in
lemma supp0_le_norm (x : 𝔼 m) : supp0 Z x ≤ ‖x‖ := by
  refine csSup_le ((insert_nonempty 0 Z).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ ≤ 1 := by
    rcases hz with rfl | hz
    · simp
    · simpa using hZ hz
  exact (real_inner_le_norm x z).trans (mul_le_of_le_one_right (norm_nonneg _) hz1)

lemma supp0_convex {x y : 𝔼 m} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    supp0 Z (a • x + b • y) ≤ a * supp0 Z x + b * supp0 Z y := by
  refine csSup_le ((insert_nonempty 0 Z).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  simp only [inner_add_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_supp0 hZc hz) ha)
    (mul_le_mul_of_nonneg_left (le_supp0 hZc hz) hb)

include hZ in
/-- On the closed ball, `supp0 Z x = 1` exactly on `Z ∩ sphere 0 1`. -/
lemma supp0_eq_one_iff {x : 𝔼 m} (hx : ‖x‖ ≤ 1) (hZs : Z ⊆ sphere 0 1) :
    supp0 Z x = 1 ↔ x ∈ Z := by
  constructor
  · intro h
    obtain ⟨z, hz, hmax⟩ := ((hZc.insert 0).image
      (continuous_const.inner continuous_id (𝕜 := ℝ) (f := fun _ : 𝔼 m ↦ x))).sSup_mem
      ((insert_nonempty 0 Z).image (fun z ↦ inner ℝ x z))
    change inner ℝ x z = supp0 Z x at hmax
    rw [h] at hmax
    have hz1 : ‖z‖ ≤ 1 := by
      rcases hz with rfl | hz
      · simp
      · simpa using hZ hz
    have hxz : x = z := by
      have h2 := norm_sub_sq_real x z
      rw [hmax] at h2
      have : ‖x - z‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x, norm_nonneg z]
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm this (sq_nonneg _))))
    rcases hz with rfl | hz
    · simp at hmax
    · exact hxz ▸ hz
  · intro hxZ
    have hn : ‖x‖ = 1 := by simpa using hZs hxZ
    refine le_antisymm ((supp0_le_norm hZ x).trans hn.le) ?_
    have := le_supp0 hZc (x := x) (mem_insert_of_mem 0 hxZ)
    rwa [real_inner_self_eq_norm_sq, hn, one_pow] at this

end Model

/-- The width of the convex model. -/
def width (Z : Set (𝔼 m)) (x : 𝔼 m) : ℝ := 1 - supp0 Z x

/-- The convex model `W`. -/
def model (Z : Set (𝔼 m)) : Set ((𝔼 m) × ℝ) := slab (closedBall 0 1) (width Z)

section Model

variable {Z : Set (𝔼 m)} (hZc : IsCompact Z) (hZ : Z ⊆ closedBall 0 1)
include hZc

lemma continuous_width : Continuous (width Z) := continuous_const.sub (continuous_supp0 hZc)

lemma width_le_one (x : 𝔼 m) : width Z x ≤ 1 := by
  simp only [width]; linarith [supp0_nonneg hZc x]

omit hZc in
include hZ in
lemma one_sub_norm_le_width (x : 𝔼 m) : 1 - ‖x‖ ≤ width Z x := by
  simp only [width]; linarith [supp0_le_norm hZ x]

lemma convex_model : Convex ℝ (model Z) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩ a b ha hb hab
  refine ⟨convex_closedBall 0 1 hx hy ha hb hab, ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, width] at hs ht ⊢
  have := supp0_convex hZc (x := x) (y := y) ha hb
  calc |a * s + b * t| ≤ a * |s| + b * |t| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (1 - supp0 Z x) + b * (1 - supp0 Z y) :=
        add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)
    _ ≤ 1 - supp0 Z (a • x + b • y) := by nlinarith

lemma isClosed_model : IsClosed (model Z) :=
  (isClosed_closedBall.preimage continuous_fst).inter
    (isClosed_le continuous_snd.abs ((continuous_width hZc).comp continuous_fst))

omit hZc in
include hZ in
lemma model_mem_nhds : model Z ∈ 𝓝 (0 : (𝔼 m) × ℝ) := by
  refine mem_of_superset (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) ?_
  rintro ⟨x, t⟩ hp
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hp
  refine ⟨mem_closedBall_zero_iff.2 (by linarith [hp.1]), ?_⟩
  linarith [one_sub_norm_le_width hZ x, hp.1, hp.2]

lemma model_subset : model Z ⊆ closedBall 0 1 := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨mem_closedBall_zero_iff.1 hx, ht.trans (width_le_one hZc x)⟩

/-- The interior of the model is `‖x‖ < 1, |t| < width x`. -/
lemma interior_model : interior (model Z) = {p | ‖p.1‖ < 1 ∧ |p.2| < width Z p.1} := by
  apply Subset.antisymm
  · rintro ⟨x, t⟩ hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hp
    have hW : ∀ q, dist q (x, t) < ε → q ∈ model Z := fun q hq ↦
      interior_subset (hball (mem_ball.2 hq))
    have hxW := interior_subset hp
    refine ⟨?_, ?_⟩
    · by_contra hn
      have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hxW.1) (not_lt.1 hn)
      have hq := hW ((1 + ε / 2) • x, t) (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
          show (1 + ε / 2) • x - x = (ε / 2) • x by rw [add_smul, one_smul, add_sub_cancel_left],
          norm_smul, hx1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith)
      have := mem_closedBall_zero_iff.1 hq.1
      rw [norm_smul, hx1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
      linarith
    · by_contra hn
      have heq : |t| = width Z x := le_antisymm hxW.2 (not_lt.1 hn)
      rcases le_or_gt 0 t with ht | ht
      · have hq := hW (x, t + ε / 2) (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
        have := hq.2
        simp only at this
        rw [abs_of_nonneg (by linarith)] at this
        rw [abs_of_nonneg ht] at heq
        linarith
      · have hq := hW (x, t - ε / 2) (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          rw [show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
        have := hq.2
        simp only at this
        rw [abs_of_neg (by linarith)] at this
        rw [abs_of_neg ht] at heq
        linarith
  · refine interior_maximal (fun p hp ↦ ⟨mem_closedBall_zero_iff.2 hp.1.le, hp.2.le⟩) ?_
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_snd.abs ((continuous_width hZc).comp continuous_fst))

end Model

/-! ### The disk -/

/-- A linear identification `ℝᵐ × ℝ ≅ ℝᵐ⁺¹`. -/
def prodEquiv (m : ℕ) : ((𝔼 m) × ℝ) ≃L[ℝ] 𝔼 (m + 1) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

/-- **The disk between two continuous graphs over a disk** (DD Lemma 4.45).  If `lo ≤ hi` are
continuous on the closed unit ball of `ℝᵐ` with `lo < hi` on the open ball, then the region
between their graphs is homeomorphic to the closed unit ball of `ℝᵐ⁺¹`, by a homeomorphism that
carries the open part `‖x‖ < 1, lo x < y < hi x` exactly onto the open ball. -/
theorem exists_homeomorph_between {lo hi : (𝔼 m) → ℝ} (hlo : ContinuousOn lo (closedBall 0 1))
    (hhi : ContinuousOn hi (closedBall 0 1)) (hle : ∀ x, ‖x‖ ≤ 1 → lo x ≤ hi x)
    (hlt : ∀ x, ‖x‖ < 1 → lo x < hi x) :
    ∃ e : between (closedBall 0 1) lo hi ≃ₜ closedBall (0 : 𝔼 (m + 1)) 1,
      ∀ p, (e p : 𝔼 (m + 1)) ∈ ball 0 1 ↔ ‖(p : (𝔼 m) × ℝ).1‖ < 1 ∧
        lo (p : (𝔼 m) × ℝ).1 < (p : (𝔼 m) × ℝ).2 ∧ (p : (𝔼 m) × ℝ).2 < hi (p : (𝔼 m) × ℝ).1 := by
  -- the degeneracy locus
  set Z : Set (𝔼 m) := closedBall 0 1 ∩ (fun x ↦ hi x - lo x) ⁻¹' {0} with hZdef
  have hZcl : IsClosed Z := (hhi.sub hlo).preimage_isClosed_of_isClosed isClosed_closedBall
    isClosed_singleton
  have hZ : Z ⊆ closedBall 0 1 := inter_subset_left
  have hZc : IsCompact Z := (isCompact_closedBall 0 1).of_isClosed_subset hZcl hZ
  have hZs : Z ⊆ sphere 0 1 := by
    intro x ⟨hx, hx0⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 hx) (not_lt.1 fun h ↦ ?_)
    have := hlt x h
    simp only [mem_preimage, mem_singleton_iff] at hx0
    linarith
  -- the half-width and the model width have the same zero set
  set u : (𝔼 m) → ℝ := fun x ↦ (hi x - lo x) / 2
  have hu : ContinuousOn u (closedBall 0 1) := (hhi.sub hlo).div_const 2
  have hu0 : ∀ x ∈ closedBall (0 : 𝔼 m) 1, 0 ≤ u x := fun x hx ↦ by
    simp only [u]; linarith [hle x (mem_closedBall_zero_iff.1 hx)]
  have hw0 : ∀ x ∈ closedBall (0 : 𝔼 m) 1, 0 ≤ width Z x := fun x hx ↦
    (sub_nonneg.2 (mem_closedBall_zero_iff.1 hx)).trans (one_sub_norm_le_width hZ x)
  have hzero : ∀ x ∈ closedBall (0 : 𝔼 m) 1, u x = 0 ↔ width Z x = 0 := by
    intro x hx
    rw [width, sub_eq_zero, eq_comm (a := (1 : ℝ)),
      supp0_eq_one_iff hZc hZ (mem_closedBall_zero_iff.1 hx) hZs]
    simp only [u, Z, mem_inter_iff, mem_preimage, mem_singleton_iff, hx, true_and]
    constructor <;> intro h <;> linarith
  set e₁ := (betweenHomeomorph hlo hhi).trans
    (slabHomeomorph hu (continuous_width hZc).continuousOn hu0 hw0 hzero)
  -- transport the model to `ℝᵐ⁺¹` and rescale it onto the unit ball
  set L := prodEquiv m
  set W' := L '' model Z
  have hWc : Convex ℝ W' := (convex_model hZc).linear_image L.toLinearMap
  have hWint : interior W' = L '' interior (model Z) :=
    (L.toHomeomorph.image_interior (model Z)).symm
  have hWne : (interior W').Nonempty := by
    rw [hWint]
    exact ⟨L 0, mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 (model_mem_nhds hZ))⟩
  have hWb : Bornology.IsBounded W' :=
    (((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_model hZc)
      (model_subset hZc)).image L.continuous).isBounded
  have hWcl : closure W' = W' :=
    (L.toHomeomorph.isClosedMap _ (isClosed_model hZc)).closure_eq
  obtain ⟨g, hgint, hgcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hWc hWne hWb
  rw [hWcl] at hgcl
  have hGW : (L.toHomeomorph.trans g) '' model Z = closedBall 0 1 := by
    rw [← hgcl, ← image_comp]; rfl
  set e₂ := ((L.toHomeomorph.trans g).image (model Z)).trans (Homeomorph.setCongr hGW)
  refine ⟨e₁.trans e₂, fun p ↦ ?_⟩
  -- the open parts correspond
  have hq : (e₁ p : (𝔼 m) × ℝ) = rescale u (width Z) ((p : (𝔼 m) × ℝ).1,
      (p : (𝔼 m) × ℝ).2 - (lo (p : (𝔼 m) × ℝ).1 + hi (p : (𝔼 m) × ℝ).1) / 2) := rfl
  have hval : ((e₁.trans e₂) p : 𝔼 (m + 1)) = g (L (e₁ p)) := rfl
  have hslab : ((p : (𝔼 m) × ℝ).1, (p : (𝔼 m) × ℝ).2 -
      (lo (p : (𝔼 m) × ℝ).1 + hi (p : (𝔼 m) × ℝ).1) / 2) ∈ slab (closedBall 0 1) u :=
    ((betweenHomeomorph hlo hhi) p).2
  have hball : ((e₁.trans e₂) p : 𝔼 (m + 1)) ∈ ball 0 1 ↔
      (e₁ p : (𝔼 m) × ℝ) ∈ interior (model Z) := by
    rw [hval, ← hgint, hWint, image_image]
    constructor
    · rintro ⟨q, hq', hqe⟩
      rwa [← (L.toHomeomorph.trans g).injective hqe]
    · exact fun h ↦ ⟨_, h, rfl⟩
  rw [hball, interior_model hZc, mem_ofPred_eq, hq]
  rw [show ∀ q, (rescale u (width Z) q).1 = q.1 from fun _ ↦ rfl,
    abs_lt_rescale_iff hw0 hzero hslab, abs_lt]
  simp only [u]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩

end FCT.Mesh
