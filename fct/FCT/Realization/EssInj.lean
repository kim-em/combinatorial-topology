module

public import FCT.Realization.MapReal

/-!
# Essential injectivity for closed 1-meshes

The case `n = 1` over the point of essential injectivity of the fundamental truss (Dorn–Douglas,
*Framed combinatorial topology*, Prop 4.2.22, AMS numbering).

* **`FCT.Mesh.PL.plMap`**: the piecewise linear map between two strictly increasing finite
  sequences, as a sum of clamped ramps (so continuous and monotone by construction), affine on
  each piece (`plMap_of_mem`), taking `c i` to `c' i` (`plMap_cut`), with the reverse map as a
  left inverse between the ends (`plMap_plMap`).
* **`FCT.Mesh.MeshFamily.Hom.ext`**: maps of 1-mesh families are determined by their maps and
  label maps.
* **`FCT.Mesh.MeshFamily.natCard_fpos`**: a closed 1-mesh with `k` cuts has `2 k - 1` strata, so
  isomorphic fundamental posets force equal numbers of cuts (`ncut_eq_of_orderIso`).
* **`FCT.Mesh.MeshFamily.plHom`**: the piecewise linear isomorphism taking cuts to cuts, which
  preserves heights (`height_plMap`), and **`FCT.Mesh.etrsEssInjClosed_one`**.
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Mesh

/-! ### Piecewise linear interpolation between two strictly increasing sequences -/

namespace PL

variable {k : ℕ} {c c' : ℕ → ℝ}

/-- The slope of the `i`-th piece. -/
def slope (c c' : ℕ → ℝ) (i : ℕ) : ℝ := (c' (i + 1) - c' i) / (c (i + 1) - c i)

/-- The clamped progress of `y` along the `i`-th piece. -/
def ramp (c : ℕ → ℝ) (i : ℕ) (y : ℝ) : ℝ := max 0 (min (y - c i) (c (i + 1) - c i))

/-- **The piecewise linear map** taking `c i` to `c' i` for `i < k`, linear in between. -/
def plMap (k : ℕ) (c c' : ℕ → ℝ) (y : ℝ) : ℝ :=
  c' 0 + ∑ i ∈ Finset.range (k - 1), slope c c' i * ramp c i y

/-- A sequence strictly increasing below `k`. -/
def IsIncr (k : ℕ) (c : ℕ → ℝ) : Prop := ∀ i, i + 1 < k → c i < c (i + 1)

lemma IsIncr.le (hc : IsIncr k c) {i j : ℕ} (hij : i ≤ j) (hj : j < k) : c i ≤ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hc j hj).le

lemma IsIncr.lt (hc : IsIncr k c) {i j : ℕ} (hij : i < j) (hj : j < k) : c i < c j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact (hc.le (by omega) (by omega)).trans_lt (hc j' hj)

lemma continuous_plMap : Continuous (plMap k c c') := by
  unfold plMap ramp
  fun_prop

lemma monotone_plMap (hc : IsIncr k c) (hc' : IsIncr k c') : Monotone (plMap k c c') := by
  intro y y' hy
  unfold plMap
  gcongr with i hi
  · have hi := Finset.mem_range.1 hi
    exact div_nonneg (sub_nonneg.2 (hc' i (by omega)).le) (sub_nonneg.2 (hc i (by omega)).le)
  · unfold ramp; gcongr

/-- On the `j`-th piece, the map is affine. -/
lemma plMap_of_mem (hc : IsIncr k c) {j : ℕ} (hj : j + 1 < k) {y : ℝ} (hy₁ : c j ≤ y)
    (hy₂ : y ≤ c (j + 1)) : plMap k c c' y = c' j + slope c c' j * (y - c j) := by
  set Φ : ℕ → ℝ := fun i ↦ if i ≤ j then c' i else c' j + slope c c' j * (y - c j)
  have hT : ∀ i ∈ Finset.range (k - 1), slope c c' i * ramp c i y = Φ (i + 1) - Φ i := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h1 : c (i + 1) ≤ c j := hc.le (by omega) (by omega)
      have hne : c (i + 1) - c i ≠ 0 := (sub_pos.2 (hc i (by omega))).ne'
      have : ramp c i y = c (i + 1) - c i := by
        unfold ramp
        rw [min_eq_right (by linarith), max_eq_right (sub_pos.2 (hc i (by omega))).le]
      have e1 : i + 1 ≤ j := by omega
      have e2 : i ≤ j := hij.le
      simp only [Φ, this, slope, e1, e2, ↓reduceIte]
      field_simp
    · have : ramp c i y = y - c i := by
        unfold ramp
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      have e1 : ¬ i + 1 ≤ i := by omega
      simp only [Φ, this, e1, le_refl, ↓reduceIte]
      ring
    · have h1 : c (j + 1) ≤ c i := hc.le (by omega) (by omega)
      have : ramp c i y = 0 := by
        unfold ramp
        rw [max_eq_left (min_le_left _ _ |>.trans (by linarith))]
      have e1 : ¬ i + 1 ≤ j := by omega
      have e2 : ¬ i ≤ j := by omega
      simp only [Φ, this, mul_zero, e1, e2, ↓reduceIte, sub_self]
  unfold plMap
  rw [Finset.sum_congr rfl hT, Finset.sum_range_sub]
  have e1 : ¬ k - 1 ≤ j := by omega
  simp only [Φ, e1, Nat.zero_le, ↓reduceIte]
  ring

/-- The map takes `c j` to `c' j`. -/
lemma plMap_cut (hc : IsIncr k c) {j : ℕ} (hj : j < k) : plMap k c c' (c j) = c' j := by
  by_cases hj' : j + 1 < k
  · rw [plMap_of_mem hc hj' le_rfl (hc j hj').le]; ring
  by_cases hk : k = 1
  · subst hk
    obtain rfl : j = 0 := by omega
    simp [plMap]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [plMap_of_mem hc (j := i) (by omega) (hc i (by omega)).le le_rfl, slope]
  have := (sub_pos.2 (hc i (by omega))).ne'
  field_simp
  ring

/-- Every point between the ends lies on a piece. -/
lemma exists_piece (hk : 2 ≤ k) {y : ℝ} (hy₁ : c 0 ≤ y) (hy₂ : y ≤ c (k - 1)) :
    ∃ j, j + 1 < k ∧ c j ≤ y ∧ y ≤ c (j + 1) := by
  classical
  have hex : ∃ i, y ≤ c (i + 1) := ⟨k - 2, by rwa [show k - 2 + 1 = k - 1 by omega]⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    have := Nat.find_min' hex (show y ≤ c (k - 2 + 1) by rwa [show k - 2 + 1 = k - 1 by omega])
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; exact hy₁
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h] at this
      exact (not_le.1 this).le

/-- **The interpolation back is a left inverse** between the ends. -/
lemma plMap_plMap (hc : IsIncr k c) (hc' : IsIncr k c') {y : ℝ} (hy₁ : c 0 ≤ y)
    (hy₂ : y ≤ c (k - 1)) : plMap k c' c (plMap k c c' y) = y := by
  by_cases hk1 : k ≤ 1
  · have : y = c 0 := le_antisymm (by rwa [show k - 1 = 0 by omega] at hy₂) hy₁
    simp [plMap, this, show k - 1 = 0 by omega]
  obtain ⟨j, hj, h1, h2⟩ := exists_piece (by omega) hy₁ hy₂
  have hpos := sub_pos.2 (hc j hj)
  have hpos' := sub_pos.2 (hc' j hj)
  rw [plMap_of_mem hc hj h1 h2]
  have hs : 0 ≤ slope c c' j * (y - c j) := mul_nonneg (div_pos hpos' hpos).le (by linarith)
  have hs' : slope c c' j * (y - c j) ≤ c' (j + 1) - c' j := by
    rw [slope, div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  rw [plMap_of_mem hc' hj (by linarith) (by linarith), slope, slope]
  field_simp
  ring

end PL

/-! ### Maps of 1-mesh families are determined by their maps and labels -/

namespace MeshFamily

universe u v

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f : StratMap σ σ'}

theorem Hom.ext {c d : Hom F F' f} (h₁ : ∀ z, c.toFun z = d.toFun z) (h₂ : c.lab = d.lab) :
    c = d := by
  obtain ⟨⟨c₁, _, c₂, _⟩, _, _⟩ := c
  obtain ⟨⟨d₁, _, d₂, _⟩, _, _⟩ := d
  obtain rfl : c₁ = d₁ := funext h₁
  obtain rfl : c₂ = d₂ := h₂
  rfl

end MeshFamily

/-! ### Closed 1-meshes -/

namespace MeshFamily

variable (F : MeshFamily pointStrat.{0, 0})

/-- The cuts of a 1-mesh, as a sequence. -/
def cutSeq (i : ℕ) : ℝ := F.cut PUnit.unit i PUnit.unit

lemma isIncr_cutSeq : PL.IsIncr (F.ncut PUnit.unit) F.cutSeq := fun i hi ↦
  F.cut_lt PUnit.unit (Nat.lt_succ_self i) hi

variable {F}

lemma supp_eq (hF : F.IsClosedBundle) (b : PUnit.{1}) :
    F.supp b = Icc (F.cutSeq 0) (F.cutSeq (F.ncut PUnit.unit - 1)) := by
  obtain ⟨hlo, hhi⟩ := hF.2 b
  cases b
  change F.supp PUnit.unit = Icc (F.cut PUnit.unit 0 PUnit.unit)
    (F.cut PUnit.unit (F.ncut PUnit.unit - 1) PUnit.unit)
  rw [(F.lo_cut PUnit.unit hlo).2, (F.hi_cut PUnit.unit hhi).2]
  ext y
  simp only [supp, mem_Icc]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.elim le_of_lt fun h ↦ h.2.ge, h₂.elim le_of_lt fun h ↦ h.2.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.lt_or_eq.imp id fun h ↦ ⟨hlo, h.symm⟩, h₂.lt_or_eq.imp id fun h ↦ ⟨hhi, h⟩⟩

lemma ncut_pos (hF : F.IsClosedBundle) : 0 < F.ncut PUnit.unit :=
  (F.lo_cut PUnit.unit (hF.2 PUnit.unit).1).1

variable {F' : MeshFamily pointStrat.{0, 0}}

/-- Heights agree where comparisons with the cuts agree. -/
lemma height_eq_of_cmp (hk : F.ncut PUnit.unit = F'.ncut PUnit.unit) {y y' : ℝ}
    (hlt : ∀ i < F.ncut PUnit.unit, F.cutSeq i < y ↔ F'.cutSeq i < y')
    (heq : ∀ i < F.ncut PUnit.unit, F.cutSeq i = y ↔ F'.cutSeq i = y') (b b' : PUnit.{1}) :
    F.height b y = F'.height b' y' := by
  have hb : F.below b y = F'.below b' y' := by
    unfold below
    change ((Finset.range (F.ncut PUnit.unit)).filter fun i ↦ F.cutSeq i < y).card =
      ((Finset.range (F'.ncut PUnit.unit)).filter fun i ↦ F'.cutSeq i < y').card
    rw [← hk]
    exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ hlt i (Finset.mem_range.1 hi))
  have hc : y ∈ F.cutSet b ↔ y' ∈ F'.cutSet b' := by
    rw [mem_cutSet, mem_cutSet]
    change (∃ i < F.ncut PUnit.unit, F.cutSeq i = y) ↔ ∃ i < F'.ncut PUnit.unit, F'.cutSeq i = y'
    rw [← hk]
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ heq i hi
  unfold height
  rw [hb]
  by_cases h : y ∈ F.cutSet b
  · simp [h, hc.1 h]
  · simp [h, mt hc.2 h]

variable (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
  (hk : F.ncut PUnit.unit = F'.ncut PUnit.unit)

include hF hk in
lemma plMap_mem {y : ℝ} (hy : y ∈ Icc (F.cutSeq 0) (F.cutSeq (F.ncut PUnit.unit - 1))) :
    PL.plMap (F.ncut PUnit.unit) F.cutSeq F'.cutSeq y ∈
      Icc (F'.cutSeq 0) (F'.cutSeq (F'.ncut PUnit.unit - 1)) := by
  have hpos := ncut_pos hF
  have hmono := PL.monotone_plMap (c' := F'.cutSeq) F.isIncr_cutSeq (hk ▸ F'.isIncr_cutSeq)
  have h0 := PL.plMap_cut (c' := F'.cutSeq) F.isIncr_cutSeq hpos
  have h1 := PL.plMap_cut (c' := F'.cutSeq) F.isIncr_cutSeq (j := F.ncut PUnit.unit - 1)
    (by omega)
  rw [← hk]
  exact ⟨h0 ▸ hmono hy.1, h1 ▸ hmono hy.2⟩

include hk in
lemma plMap_plMap_cutSeq {y : ℝ} (hy : y ∈ Icc (F.cutSeq 0) (F.cutSeq (F.ncut PUnit.unit - 1))) :
    PL.plMap (F.ncut PUnit.unit) F'.cutSeq F.cutSeq
      (PL.plMap (F.ncut PUnit.unit) F.cutSeq F'.cutSeq y) = y :=
  PL.plMap_plMap F.isIncr_cutSeq (hk ▸ F'.isIncr_cutSeq) hy.1 hy.2

include hF hk in
lemma height_plMap {y : ℝ} (hy : y ∈ Icc (F.cutSeq 0) (F.cutSeq (F.ncut PUnit.unit - 1)))
    (b b' : PUnit.{1}) :
    F'.height b' (PL.plMap (F.ncut PUnit.unit) F.cutSeq F'.cutSeq y) = F.height b y := by
  set g := PL.plMap (F.ncut PUnit.unit) F.cutSeq F'.cutSeq
  set g' := PL.plMap (F.ncut PUnit.unit) F'.cutSeq F.cutSeq
  have hpos := ncut_pos hF
  have hmono : Monotone g := PL.monotone_plMap F.isIncr_cutSeq (hk ▸ F'.isIncr_cutSeq)
  have hinv : ∀ z ∈ Icc (F.cutSeq 0) (F.cutSeq (F.ncut PUnit.unit - 1)), g' (g z) = z :=
    fun z hz ↦ plMap_plMap_cutSeq hk hz
  have hcut : ∀ i < F.ncut PUnit.unit, g (F.cutSeq i) = F'.cutSeq i :=
    fun i hi ↦ PL.plMap_cut F.isIncr_cutSeq hi
  have hmem : ∀ i < F.ncut PUnit.unit,
      F.cutSeq i ∈ Icc (F.cutSeq 0) (F.cutSeq (F.ncut PUnit.unit - 1)) := fun i hi ↦
    ⟨F.isIncr_cutSeq.le (Nat.zero_le _) hi, F.isIncr_cutSeq.le (by omega) (by omega)⟩
  refine (height_eq_of_cmp hk (fun i hi ↦ ?_) (fun i hi ↦ ?_) b b').symm
  · rw [← hcut i hi]
    constructor
    · intro h
      refine lt_of_le_of_ne (hmono h.le) fun he ↦ h.ne ?_
      rw [← hinv _ (hmem i hi), ← hinv _ hy, he]
    · intro h
      by_contra h'
      exact (hmono (not_lt.1 h')).not_gt h
  · rw [← hcut i hi]
    constructor
    · rintro rfl; rfl
    · intro he
      rw [← hinv _ (hmem i hi), ← hinv _ hy, he]

end MeshFamily

namespace MeshFamily

variable {F F' : MeshFamily pointStrat.{0, 0}}

lemma mem_Icc_of_total (hF : F.IsClosedBundle) (z : F.total) :
    z.1.2 ∈ Icc (F.cutSeq 0) (F.cutSeq (F.ncut PUnit.unit - 1)) := by
  have := z.2
  change z.1.2 ∈ F.supp z.1.1 at this
  rwa [supp_eq hF] at this

lemma plMap_mem_total (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
    (hk : F.ncut PUnit.unit = F'.ncut PUnit.unit) (z : F.total) :
    (z.1.1, PL.plMap (F.ncut PUnit.unit) F.cutSeq F'.cutSeq z.1.2) ∈ F'.total := by
  change _ ∈ F'.supp _
  rw [supp_eq hF']
  exact plMap_mem hF hk (mem_Icc_of_total hF z)

/-- **The piecewise linear isomorphism** of closed 1-meshes over the point with the same number of
cuts, taking cuts to cuts. -/
def plHom (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
    (hk : F.ncut PUnit.unit = F'.ncut PUnit.unit) :
    MeshFamily.Hom F F' (StratMap.id pointStrat) where
  toFun z := ⟨(z.1.1, PL.plMap (F.ncut PUnit.unit) F.cutSeq F'.cutSeq z.1.2),
    plMap_mem_total hF hF' hk z⟩
  continuous := Continuous.subtype_mk (continuous_subtypeVal.fst.prodMk
    (PL.continuous_plMap.comp continuous_subtypeVal.snd)) _
  lab := id
  comm z := Prod.ext rfl (height_plMap hF hk (mem_Icc_of_total hF z) _ _)
  fst _ := rfl
  mono _ _ _ h := PL.monotone_plMap F.isIncr_cutSeq (by rw [hk]; exact F'.isIncr_cutSeq) h

lemma plHom_comp (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
    (hk : F.ncut PUnit.unit = F'.ncut PUnit.unit) :
    (plHom hF hF' hk).comp (plHom hF' hF hk.symm) = Hom.id F := by
  refine Hom.ext (fun z ↦ Subtype.ext (Prod.ext rfl ?_)) rfl
  change PL.plMap (F'.ncut PUnit.unit) F'.cutSeq F.cutSeq
    (PL.plMap (F.ncut PUnit.unit) F.cutSeq F'.cutSeq z.1.2) = z.1.2
  rw [← hk]
  exact plMap_plMap_cutSeq hk (mem_Icc_of_total hF z)

/-- The point of the fundamental poset of the point. -/
def ptFPos : FPos pointStrat.{0, 0} := ⟨PUnit.unit, ⟨PUnit.unit, rfl⟩⟩

/-- A closed 1-mesh with `k` cuts has `2 k - 1` strata. -/
theorem natCard_fpos (hF : F.IsClosedBundle) :
    Nat.card (FPos F.tot) = 2 * F.ncut PUnit.unit - 1 := by
  have e₁ : FPos F.tot ≃ F.Fib ptFPos :=
    (Equiv.subtypeUnivEquiv fun _ ↦ Subtype.ext (Subsingleton.elim _ _)).symm
  have e₂ : F.Fib ptFPos ≃ {k : ℕ // F.minH ptFPos.1 ≤ k ∧ k ≤ F.maxH ptFPos.1} :=
    Equiv.ofBijective (fun e ↦ ⟨ht e, ht_mem e⟩)
      ⟨fun a b h ↦ ht_injective (congrArg Subtype.val h),
        fun k ↦ ⟨Fib.mk ptFPos k.2.1 k.2.2, rfl⟩⟩
  have e₃ : {k : ℕ // F.minH ptFPos.1 ≤ k ∧ k ≤ F.maxH ptFPos.1} ≃
      {k : ℕ // k ∈ Finset.Icc (F.minH ptFPos.1) (F.maxH ptFPos.1)} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc.symm
  rw [Nat.card_congr ((e₁.trans e₂).trans e₃), Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_Icc]
  have hpos := ncut_pos hF
  have h1 : F.minH ptFPos.1 = 1 := by simp [minH, (hF.2 PUnit.unit).1]
  have h2 : F.maxH ptFPos.1 = 2 * F.ncut PUnit.unit - 1 := by
    simp [maxH, (hF.2 PUnit.unit).2]
  omega

/-- Closed 1-meshes with isomorphic fundamental posets have the same number of cuts. -/
theorem ncut_eq_of_orderIso (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
    (e : FPos F.tot ≃o FPos F'.tot) : F.ncut PUnit.unit = F'.ncut PUnit.unit := by
  have h := Nat.card_congr e.toEquiv
  rw [natCard_fpos hF, natCard_fpos hF'] at h
  have := ncut_pos hF
  have := ncut_pos hF'
  omega

end MeshFamily

/-- **Essential injectivity for closed 1-meshes** (DD Prop 4.2.22, `n = 1` over the point):
closed 1-meshes with isomorphic fundamental trusses are isomorphic, by the piecewise linear map
taking cuts to cuts. -/
theorem etrsEssInjClosed_one : ETrsEssInjClosed 1 := by
  rintro ⟨F, ⟨⟩⟩ ⟨F', ⟨⟩⟩ ⟨hF, h₁⟩ ⟨hF', h₂⟩ ⟨I⟩
  obtain ⟨i, -⟩ := I
  have hk := MeshFamily.ncut_eq_of_orderIso hF hF' i.toOrderIso
  refine ⟨⟨MeshFamily.plHom hF hF' hk, PUnit.unit⟩, ⟨MeshFamily.plHom hF' hF hk.symm, PUnit.unit⟩,
    ?_, ?_⟩
  · exact ⟨fun z ↦ by rw [MeshFamily.plHom_comp hF hF' hk], trivial⟩
  · exact ⟨fun z ↦ by rw [MeshFamily.plHom_comp hF' hF hk.symm], trivial⟩

end FCT.Mesh
