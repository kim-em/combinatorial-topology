module

public import FCT.Mesh.Compact
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Trivialization over base strata

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Notn 4.1.33 and Obs 4.1.34
(trivialization over base strata); `docs/ReferenceResults.md` row DD14.

Over a base stratum `s`, a family of 1-meshes is trivial: for any `b₀` in `s`, the part of the
total space over `s` is homeomorphic over `s` to `s × (fibre over b₀)`, by a homeomorphism that
preserves the total stratification (**`MeshFamily.trivialization`**, `trivialization_fst`,
**`height_trivialization`**).  No bundle condition is needed: in our encoding the end types and
the number of cuts are constant on `s`, and bounds and cuts are continuous there.

The fibre map from `b` to `b'` is piecewise affine between the *knots*: the bounds and the cuts,
which are the cuts of the compactification (`MeshFamily.knot`).  It is written as a sum of clamped
affine functions (`FCT.Mesh.pl`), one per gap between consecutive knots, so that it is visibly
jointly continuous.  Its inverse is the fibre map back (`pl_pl`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

/-! ### Piecewise-affine interpolation -/

/-- Clamping to the unit interval. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clamp01_of_nonpos {t : ℝ} (h : t ≤ 0) : clamp01 t = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

lemma clamp01_of_one_le {t : ℝ} (h : 1 ≤ t) : clamp01 t = 1 := by
  rw [clamp01, min_eq_right h, max_eq_right zero_le_one]

lemma clamp01_of_mem {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : clamp01 t = t := by
  rw [clamp01, min_eq_left h₁, max_eq_right h₀]

lemma monotone_clamp01 : Monotone clamp01 := fun _ _ h ↦ max_le_max le_rfl (min_le_min h le_rfl)

/-- The piecewise-affine map sending the knots `K 0 < ⋯ < K m` to the knots `L 0 < ⋯ < L m`. -/
def pl (K L : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  L 0 + ∑ k ∈ Finset.range m, (L (k + 1) - L k) * clamp01 ((y - K k) / (K (k + 1) - K k))

variable {K L : ℕ → ℝ} {m : ℕ}

lemma knot_le (hK : ∀ k < m, K k < K (k + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    K a ≤ K b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (hK n (by omega)).le

lemma pl_eq (hK : ∀ k < m, K k < K (k + 1)) {j : ℕ} (hj : j < m) {y : ℝ} (h₁ : K j ≤ y)
    (h₂ : y ≤ K (j + 1)) :
    pl K L m y = L j + (L (j + 1) - L j) * ((y - K j) / (K (j + 1) - K j)) := by
  unfold pl
  rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ m by omega), Finset.sum_range_succ]
  have hlow : ∀ k ∈ Finset.range j,
      (L (k + 1) - L k) * clamp01 ((y - K k) / (K (k + 1) - K k)) = L (k + 1) - L k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hpos : 0 < K (k + 1) - K k := sub_pos.2 (hK k (by omega))
    rw [clamp01_of_one_le, mul_one]
    rw [le_div_iff₀ hpos]
    linarith [knot_le hK (show k + 1 ≤ j by omega) (by omega)]
  have hhigh : ∀ k ∈ Finset.Ico (j + 1) m,
      (L (k + 1) - L k) * clamp01 ((y - K k) / (K (k + 1) - K k)) = 0 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hpos : 0 < K (k + 1) - K k := sub_pos.2 (hK k (by omega))
    rw [clamp01_of_nonpos, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [knot_le hK (show j + 1 ≤ k by omega) (by omega)]) hpos.le
  have hpos : 0 < K (j + 1) - K j := sub_pos.2 (hK j hj)
  rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_const_zero,
    Finset.sum_range_sub (fun k ↦ L k),
    clamp01_of_mem (div_nonneg (by linarith) hpos.le) ((div_le_one hpos).2 (by linarith))]
  ring

lemma exists_piece (hK : ∀ k < m, K k < K (k + 1)) (hm : 0 < m) {y : ℝ} (h₁ : K 0 ≤ y)
    (h₂ : y ≤ K m) : ∃ j < m, K j ≤ y ∧ y ≤ K (j + 1) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; exact ⟨0, one_pos, h₁, h₂⟩
    by_cases hy : y ≤ K n
    · obtain ⟨j, hj, h⟩ := ih (fun k hk ↦ hK k (by omega)) (by omega) hy
      exact ⟨j, by omega, h⟩
    · exact ⟨n, by omega, (not_le.1 hy).le, h₂⟩

lemma pl_mem_piece (hK : ∀ k < m, K k < K (k + 1)) (hL : ∀ k < m, L k < L (k + 1)) {j : ℕ}
    (hj : j < m) {y : ℝ} (h₁ : K j ≤ y) (h₂ : y ≤ K (j + 1)) :
    L j ≤ pl K L m y ∧ pl K L m y ≤ L (j + 1) := by
  rw [pl_eq hK hj h₁ h₂]
  have hpos : 0 < K (j + 1) - K j := sub_pos.2 (hK j hj)
  have hLpos : 0 < L (j + 1) - L j := sub_pos.2 (hL j hj)
  have ht₀ : 0 ≤ (y - K j) / (K (j + 1) - K j) := div_nonneg (by linarith) hpos.le
  have ht₁ : (y - K j) / (K (j + 1) - K j) ≤ 1 := (div_le_one hpos).2 (by linarith)
  constructor <;> nlinarith

lemma pl_knot (hK : ∀ k < m, K k < K (k + 1)) {j : ℕ} (hj : j ≤ m) : pl K L m (K j) = L j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : j = 0 := by omega
    simp [pl]
  rcases hj.lt_or_eq with hj | rfl
  · rw [pl_eq hK hj le_rfl (hK j hj).le]; simp
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [pl_eq hK (by omega) (hK n (by omega)).le le_rfl]
    have hpos : K (n + 1) - K n ≠ 0 := (sub_pos.2 (hK n (by omega))).ne'
    rw [div_self hpos]; ring

lemma pl_mem (hK : ∀ k < m, K k < K (k + 1)) (hL : ∀ k < m, L k < L (k + 1)) {y : ℝ}
    (h₁ : K 0 ≤ y) (h₂ : y ≤ K m) : L 0 ≤ pl K L m y ∧ pl K L m y ≤ L m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pl]
  obtain ⟨j, hj, hy₁, hy₂⟩ := exists_piece hK hm h₁ h₂
  obtain ⟨h₃, h₄⟩ := pl_mem_piece hK hL hj hy₁ hy₂
  exact ⟨(knot_le hL (Nat.zero_le j) hj.le).trans h₃, h₄.trans (knot_le hL (show j + 1 ≤ m by omega) le_rfl)⟩

/-- **The interpolation back is the inverse.** -/
lemma pl_pl (hK : ∀ k < m, K k < K (k + 1)) (hL : ∀ k < m, L k < L (k + 1)) {y : ℝ}
    (h₁ : K 0 ≤ y) (h₂ : y ≤ K m) : pl L K m (pl K L m y) = y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pl, Finset.range_zero, Finset.sum_empty, add_zero]
    exact le_antisymm h₁ h₂
  obtain ⟨j, hj, hy₁, hy₂⟩ := exists_piece hK hm h₁ h₂
  obtain ⟨h₃, h₄⟩ := pl_mem_piece hK hL hj hy₁ hy₂
  rw [pl_eq hL hj h₃ h₄, pl_eq hK hj hy₁ hy₂]
  have hpos : K (j + 1) - K j ≠ 0 := (sub_pos.2 (hK j hj)).ne'
  have hLpos : L (j + 1) - L j ≠ 0 := (sub_pos.2 (hL j hj)).ne'
  field_simp
  ring

lemma monotone_pl (hK : ∀ k < m, K k < K (k + 1)) (hL : ∀ k < m, L k < L (k + 1)) :
    Monotone (pl K L m) := by
  intro y y' h
  unfold pl
  refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
  rw [Finset.mem_range] at hk
  refine mul_le_mul_of_nonneg_left (monotone_clamp01 ?_) (sub_pos.2 (hL k hk)).le
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 (hK k hk)).le

lemma strictMonoOn_pl (hK : ∀ k < m, K k < K (k + 1)) (hL : ∀ k < m, L k < L (k + 1)) :
    StrictMonoOn (pl K L m) (Icc (K 0) (K m)) := by
  intro y hy y' hy' h
  refine (monotone_pl hK hL h.le).lt_of_ne fun he ↦ h.ne ?_
  rw [← pl_pl hK hL hy.1 hy.2, he, pl_pl hK hL hy'.1 hy'.2]

lemma continuous_pl {X : Type*} [TopologicalSpace X] {K L : X → ℕ → ℝ} {y : X → ℝ} {m : ℕ}
    (hK : ∀ k ≤ m, Continuous fun x ↦ K x k) (hL : ∀ k ≤ m, Continuous fun x ↦ L x k)
    (hy : Continuous y) (hne : ∀ x, ∀ k < m, K x k < K x (k + 1)) :
    Continuous fun x ↦ pl (K x) (L x) m (y x) := by
  unfold pl
  refine (hL 0 (Nat.zero_le _)).add (continuous_finsetSum _ fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  exact ((hL (k + 1) hk).sub (hL k hk.le)).mul (continuous_clamp01.comp ((hy.sub (hK k hk.le)).div
    ((hK (k + 1) hk).sub (hK k hk.le)) fun x ↦ (sub_pos.2 (hne x k hk)).ne'))

/-! ### Fibre maps over a stratum -/

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

namespace MeshFamily

variable (F : MeshFamily σ)

/-- The knots of the fibres over a stratum: the bounds and the cuts, in increasing order, without
repetition.  They are the cuts of the compactification. -/
def knot (s : S) (b : B) (k : ℕ) : ℝ := F.compact.cut s k b

/-- The index of the last knot. -/
def nknot (s : S) : ℕ := F.compact.ncut s - 1

variable {F}

lemma knot_lt {s : S} {b : B} (hb : σ b = s) {k : ℕ} (hk : k < F.nknot s) :
    F.knot s b k < F.knot s b (k + 1) := by
  subst hb
  exact F.compact.cut_lt b (Nat.lt_succ_self k) (by unfold nknot at hk; omega)

lemma knot_zero {s : S} {b : B} (hb : σ b = s) : F.knot s b 0 = F.lo b := by
  subst hb; exact (F.compact.lo_cut b trivial).2

lemma knot_last {s : S} {b : B} (hb : σ b = s) : F.knot s b (F.nknot s) = F.hi b := by
  subst hb; exact (F.compact.hi_cut b trivial).2

lemma knot_old {s : S} {b : B} {i : ℕ} (hi : i < F.ncut s) :
    F.knot s b (F.loNew s + i) = F.cut s i b := congrFun (F.compact_cut_old hi) b

lemma loNew_add_lt_nknot {s : S} {i : ℕ} (hi : i < F.ncut s) : F.loNew s + i ≤ F.nknot s := by
  unfold nknot; rw [compact_ncut]; omega

lemma mem_supp_iff' {b : B} {y : ℝ} : y ∈ F.supp b ↔ (F.lo b ≤ y ∧ y ≤ F.hi b) ∧
    (y = F.lo b → F.loClosed (σ b)) ∧ (y = F.hi b → F.hiClosed (σ b)) := by
  constructor
  · intro hy
    refine ⟨⟨F.lo_le_of_mem hy, F.le_hi_of_mem hy⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hy.1 with h' | ⟨h', -⟩
      exacts [absurd h h'.ne', h']
    · rcases hy.2 with h' | ⟨h', -⟩
      exacts [absurd h h'.ne, h']
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨h₁.lt_or_eq.imp_right fun h ↦ ⟨h₃ h.symm, h.symm⟩,
      h₂.lt_or_eq.imp_right fun h ↦ ⟨h₄ h, h⟩⟩

variable (F)

/-- The fibre map from the fibre over `b` to the fibre over `b'`, for `b, b'` in the stratum
`s`. -/
def fibreMap (s : S) (b b' : B) (y : ℝ) : ℝ := pl (F.knot s b) (F.knot s b') (F.nknot s) y

variable {F}

section FibreMap

variable {s : S} {b b' : B} (hb : σ b = s) (hb' : σ b' = s)
include hb hb'

lemma fibreMap_fibreMap {y : ℝ} (hy : y ∈ F.supp b) : F.fibreMap s b' b (F.fibreMap s b b' y) = y :=
  pl_pl (K := F.knot s b) (L := F.knot s b') (m := F.nknot s) (fun _ hk ↦ knot_lt hb hk)
    (fun _ hk ↦ knot_lt hb' hk)
    (by rw [knot_zero hb]; exact F.lo_le_of_mem hy) (by rw [knot_last hb]; exact F.le_hi_of_mem hy)

lemma fibreMap_mem {y : ℝ} (hy : y ∈ F.supp b) : F.fibreMap s b b' y ∈ F.supp b' := by
  have hK := fun k (hk : k < F.nknot s) ↦ knot_lt (F := F) hb hk
  have hL := fun k (hk : k < F.nknot s) ↦ knot_lt (F := F) hb' hk
  have hy₁ : F.knot s b 0 ≤ y := by rw [knot_zero hb]; exact F.lo_le_of_mem hy
  have hy₂ : y ≤ F.knot s b (F.nknot s) := by rw [knot_last hb]; exact F.le_hi_of_mem hy
  obtain ⟨h₁, h₂⟩ := pl_mem hK hL hy₁ hy₂
  rw [knot_zero hb'] at h₁
  rw [knot_last hb'] at h₂
  obtain ⟨-, h₃, h₄⟩ := mem_supp_iff'.1 hy
  have hinj : ∀ {j}, j ≤ F.nknot s → F.fibreMap s b b' y = F.knot s b' j → y = F.knot s b j := by
    intro j hj he
    rw [← fibreMap_fibreMap hb hb' hy, he]
    exact pl_knot hL hj
  refine mem_supp_iff'.2 ⟨⟨h₁, h₂⟩, fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [← knot_zero hb'] at he
    have := hinj (Nat.zero_le _) he
    rw [knot_zero hb] at this
    rw [hb'] ; rw [← hb]; exact h₃ this
  · rw [← knot_last hb'] at he
    have := hinj le_rfl he
    rw [knot_last hb] at this
    rw [hb']; rw [← hb]; exact h₄ this

/-- **Fibre maps preserve heights**, hence the strata. -/
lemma height_fibreMap {y : ℝ} (hy : y ∈ F.supp b) : F.height b' (F.fibreMap s b b' y) = F.height b y := by
  have hK := fun k (hk : k < F.nknot s) ↦ knot_lt (F := F) hb hk
  have hL := fun k (hk : k < F.nknot s) ↦ knot_lt (F := F) hb' hk
  have hy' : y ∈ Icc (F.knot s b 0) (F.knot s b (F.nknot s)) := by
    rw [knot_zero hb, knot_last hb]; exact ⟨F.lo_le_of_mem hy, F.le_hi_of_mem hy⟩
  -- the cuts over `b` go to the cuts over `b'`
  have hcut : ∀ i < F.ncut s, F.fibreMap s b b' (F.cut s i b) = F.cut s i b' := by
    intro i hi
    rw [← knot_old hi, ← knot_old hi]
    exact pl_knot hK (loNew_add_lt_nknot hi)
  have hcutmem : ∀ i < F.ncut s, F.cut s i b ∈ Icc (F.knot s b 0) (F.knot s b (F.nknot s)) := by
    intro i hi
    rw [← knot_old hi]
    exact ⟨knot_le hK (Nat.zero_le _) (loNew_add_lt_nknot hi),
      knot_le hK (loNew_add_lt_nknot hi) le_rfl⟩
  have hmono := strictMonoOn_pl hK hL
  have hbelow : F.below b' (F.fibreMap s b b' y) = F.below b y := by
    unfold below
    rw [hb, hb']
    congr 1
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← hcut i hi]
    exact hmono.lt_iff_lt (hcutmem i hi) hy'
  have hset : F.fibreMap s b b' y ∈ F.cutSet b' ↔ y ∈ F.cutSet b := by
    rw [F.mem_cutSet, F.mem_cutSet, hb, hb']
    refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
    rw [← hcut i hi]
    exact hmono.injOn.eq_iff (hcutmem i hi) hy'
  unfold height
  rw [hbelow]
  simp only [hset]

end FibreMap

/-! ### The trivialization -/

variable (F) in
/-- The part of the total space over the stratum `s`. -/
def totalOver (s : S) : Set (B × ℝ) := {p | p.2 ∈ F.supp p.1 ∧ σ p.1 = s}

lemma lt_ncut_of_le_nknot {s : S} {b : B} (hb : σ b = s) {k : ℕ} (hk : k ≤ F.nknot s) :
    k < F.compact.ncut s := by
  have := (F.compact.lo_cut b trivial).1
  rw [hb] at this
  unfold nknot at hk; omega

lemma continuous_knot {X : Type*} [TopologicalSpace X] {s : S} {f : X → B} (hf : Continuous f)
    (hfs : ∀ x, σ (f x) = s) {k : ℕ} (hk : k < F.compact.ncut s) :
    Continuous fun x ↦ F.knot s (f x) k :=
  (F.compact.continuousOn_cut s k hk).comp_continuous hf fun x ↦ hfs x

variable (F) in
/-- **Trivialization over a base stratum** (DD Obs 4.1.34): the part of the total space over the
stratum `s` is homeomorphic, over `s`, to `s` times the fibre over any `b₀` in `s`. -/
def trivialization (s : S) (b₀ : B) (hb₀ : σ b₀ = s) :
    F.totalOver s ≃ₜ (σ ⁻¹' {s}) × F.supp b₀ where
  toFun p := (⟨p.1.1, p.2.2⟩, ⟨F.fibreMap s p.1.1 b₀ p.1.2, fibreMap_mem p.2.2 hb₀ p.2.1⟩)
  invFun x := ⟨(x.1.1, F.fibreMap s b₀ x.1.1 x.2.1), fibreMap_mem hb₀ x.1.2 x.2.2, x.1.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (fibreMap_fibreMap p.2.2 hb₀ p.2.1))
  right_inv x := Prod.ext rfl (Subtype.ext (fibreMap_fibreMap hb₀ x.1.2 x.2.2))
  continuous_toFun := by
    have hf : Continuous fun p : F.totalOver s ↦ p.1.1 := continuous_fst.comp continuous_subtypeVal
    refine (hf.subtype_mk _).prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_pl
      (fun k hk ↦ continuous_knot hf (fun p ↦ p.2.2) (lt_ncut_of_le_nknot hb₀ hk))
      (fun k _ ↦ continuous_const) (continuous_snd.comp continuous_subtypeVal)
      (fun p k hk ↦ knot_lt p.2.2 hk)
  continuous_invFun := by
    have hf : Continuous fun x : (σ ⁻¹' {s}) × F.supp b₀ ↦ (x.1 : B) :=
      continuous_subtypeVal.comp continuous_fst
    refine Continuous.subtype_mk (hf.prodMk ?_) _
    exact continuous_pl (fun k _ ↦ continuous_const)
      (fun k hk ↦ continuous_knot hf (fun x ↦ x.1.2) (lt_ncut_of_le_nknot hb₀ hk))
      (continuous_subtypeVal.comp continuous_snd) (fun _ k hk ↦ knot_lt hb₀ hk)

@[simp] lemma trivialization_fst (s : S) (b₀ : B) (hb₀ : σ b₀ = s) (p : F.totalOver s) :
    ((F.trivialization s b₀ hb₀ p).1 : B) = p.1.1 := rfl

/-- **The trivialization preserves the total stratification**: a point over `s` at height `k` goes
to a point of the fibre over `b₀` at height `k`. -/
theorem height_trivialization (s : S) (b₀ : B) (hb₀ : σ b₀ = s) (p : F.totalOver s) :
    F.height b₀ (F.trivialization s b₀ hb₀ p).2 = F.height p.1.1 p.1.2 :=
  height_fibreMap p.2.2 hb₀ p.2.1

end MeshFamily

end FCT.Mesh
