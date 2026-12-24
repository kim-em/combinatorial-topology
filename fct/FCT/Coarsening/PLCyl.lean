module

public import FCT.Coarsening.PLTower
public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Analysis.Convex.SimplicialComplex.Union
public import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Topology.PL.Simplicial

/-!
# Cylindrical section towers

A building block for the flat framed Hauptvermutung (Dorn–Douglas, *Framed combinatorial
topology*, arXiv:2112.14700, Cor 5.6) in every dimension: the source side of
`PLTower.SectionBridge n`.

Let the stagewise supports `Z` be **cylindrical** (`PLCyl.IsCyl`): `Z 0` is the point and
`Z (k + 1)` is the region between two continuous functions `lo k ≤ hi k` over `Z k`.  If the top
stage is the polyhedron of a finite geometric simplicial complex `L`, there is a section tower
(`PLTower.SecTower`) on `Z` whose sections are, over any two points of the same position, in the
same order, and whose positions determine the closed simplices of `L` containing a point of the
top stage (**`PLCyl.exists_secTower`**).  In particular `Ties T T`.

* **`PLCyl.exists_level`** (one level): over a polyhedron `|K| ⊆ ℝᵏ`, let `|L| ⊆ ℝᵏ⁺¹` be the
  region between `lo ≤ hi`.  The sections are the order statistics (`PLCyl.ost`) of `lo`, `hi`
  and the zeros along the last coordinate of the affine inequalities cutting out the simplices of
  `L`, clamped to `[lo, hi]`.  The base is subdivided along the zero sets of the differences of
  these zeros and of the vertical inequalities.  The bounds are among the zeros at every point
  (`PLCyl.exists_tight`), and being continuous they agree with one of them on each simplex of the
  subdivision (`PLCyl.exists_eqOn_of_select`).  Over points in the same open simplex of the
  subdivision the zeros are in the same order, and the position of a point of `|L|` relative to
  the sections determines on which side of each inequality it lies.
* The levels are assembled by induction from the bottom (`PLCyl.exists_tower_aux`); the
  triangulation of each lower stage comes from projecting the one above
  (`PLCyl.exists_space_eq_image`), and is then subdivided by the level below.
* **`PLCyl.isCyl_of_mesh`**: compact supports of `n`-meshes are cylindrical, with the infimum and
  supremum of the fibres as bounds (the fibres of a mesh are intervals,
  `MeshTower.ordConnected_flatFib`).
* **`PLCyl.exists_secTower_of_isPLStrat`**: a piecewise linear stratification `f` of a compact
  support with a refining mesh carries a section tower with tied coincidences, sections in the
  same order over points of the same position, and positions determining the labels of `f`.
-/

@[expose] public section

noncomputable section

open Set Function Finset

namespace FCT.Mesh.PLCyl

open PLTower

/-! ### Order statistics -/

/-- The number of `f 0, …, f N` weakly below `t`. -/
def cle (f : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℕ := ((range (N + 1)).filter fun i ↦ f i ≤ t).card

/-- The number of `f 0, …, f N` strictly below `t`. -/
def clt (f : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℕ := ((range (N + 1)).filter fun i ↦ f i < t).card

lemma cnt_eq (f : ℕ → ℝ) (N : ℕ) (t : ℝ) : cnt f N t = (clt f N t, cle f N t) := rfl

/-- **The `j`-th smallest of `f 0, …, f N`**, counted with multiplicity. -/
def ost (f : ℕ → ℝ) (N j : ℕ) : ℝ :=
  sInf (((((range (N + 1)).image f).filter fun v ↦ j < cle f N v) : Finset ℝ) : Set ℝ)

variable {f g : ℕ → ℝ} {N j : ℕ}

lemma cle_mono {s t : ℝ} (h : s ≤ t) : cle f N s ≤ cle f N t :=
  card_le_card fun i hi ↦ by
    rw [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans h⟩

lemma cle_le {t : ℝ} : cle f N t ≤ N + 1 := (card_filter_le _ _).trans (card_range _).le

lemma clt_le {t : ℝ} : clt f N t ≤ N + 1 := (card_filter_le _ _).trans (card_range _).le

lemma mem_filter_range {P : ℕ → Prop} [DecidablePred P] {i : ℕ} :
    i ∈ (range (N + 1)).filter P ↔ i ≤ N ∧ P i := by
  rw [mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- The `j`-th smallest value is a value, the least one with more than `j` values weakly below. -/
lemma ost_spec (hj : j ≤ N) : ∃ i ≤ N, ost f N j = f i ∧ j < cle f N (f i) ∧
    ∀ i' ≤ N, j < cle f N (f i') → f i ≤ f i' := by
  classical
  set S := ((range (N + 1)).image f).filter fun v ↦ j < cle f N v
  obtain ⟨i₀, hi₀, hmax⟩ := (range (N + 1)).exists_max_image f ⟨0, by simp⟩
  have hS : S.Nonempty := by
    refine ⟨f i₀, mem_filter.2 ⟨mem_image_of_mem _ hi₀, ?_⟩⟩
    have : cle f N (f i₀) = N + 1 := by
      unfold cle
      rw [Finset.filter_true_of_mem fun i hi ↦ hmax i hi, card_range]
    omega
  have hmem := hS.csInf_mem
  obtain ⟨hv, hvj⟩ := mem_filter.1 hmem
  obtain ⟨i, hi, hfi⟩ := mem_image.1 hv
  refine ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), hfi.symm, hfi ▸ hvj, fun i' hi' hj' ↦ ?_⟩
  rw [hfi]
  exact csInf_le S.bddBelow (mem_filter.2 ⟨mem_image_of_mem _
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi')), hj'⟩)

/-- The values weakly below a level, if any, have a largest one. -/
lemma exists_max_le {p : ℝ → Prop} [DecidablePred p] (h : 0 < ((range (N + 1)).filter fun i ↦ p (f i)).card) :
    ∃ i ≤ N, p (f i) ∧ ∀ i' ≤ N, p (f i') → f i' ≤ f i := by
  obtain ⟨i, hi, hmax⟩ := ((range (N + 1)).filter fun i ↦ p (f i)).exists_max_image f
    (card_pos.1 h)
  rw [mem_filter_range] at hi
  exact ⟨i, hi.1, hi.2, fun i' hi' hp ↦ hmax i' (mem_filter_range.2 ⟨hi', hp⟩)⟩

lemma ost_le_iff (hj : j ≤ N) {t : ℝ} : ost f N j ≤ t ↔ j < cle f N t := by
  classical
  obtain ⟨i, hi, hfi, hji, hmin⟩ := ost_spec (f := f) hj
  constructor
  · intro h
    rw [hfi] at h
    exact hji.trans_le (cle_mono h)
  · intro h
    obtain ⟨i₁, hi₁, hle, hmax⟩ := exists_max_le (f := f) (p := (· ≤ t))
      ((Nat.zero_le j).trans_lt h)
    have : cle f N t ≤ cle f N (f i₁) := card_le_card fun i' hi' ↦ by
      rw [mem_filter_range] at hi' ⊢; exact ⟨hi'.1, hmax i' hi'.1 hi'.2⟩
    rw [hfi]
    exact (hmin i₁ hi₁ (h.trans_le this)).trans hle

lemma ost_lt_iff (hj : j ≤ N) {t : ℝ} : ost f N j < t ↔ j < clt f N t := by
  classical
  obtain ⟨i, hi, hfi, hji, hmin⟩ := ost_spec (f := f) hj
  constructor
  · intro h
    rw [hfi] at h
    refine hji.trans_le (card_le_card fun i' hi' ↦ ?_)
    rw [mem_filter_range] at hi' ⊢; exact ⟨hi'.1, hi'.2.trans_lt h⟩
  · intro h
    obtain ⟨i₁, hi₁, hlt, hmax⟩ := exists_max_le (f := f) (p := (· < t))
      ((Nat.zero_le j).trans_lt h)
    have : clt f N t ≤ cle f N (f i₁) := card_le_card fun i' hi' ↦ by
      rw [mem_filter_range] at hi' ⊢; exact ⟨hi'.1, hmax i' hi'.1 hi'.2⟩
    rw [hfi]
    exact (hmin i₁ hi₁ (h.trans_le this)).trans_lt hlt

lemma card_filter_lt_range {c : ℕ} (hc : c ≤ N + 1) :
    ((range (N + 1)).filter fun j ↦ j < c).card = c := by
  have : (range (N + 1)).filter (fun j ↦ j < c) = range c := by
    ext j; simp only [mem_filter, Finset.mem_range]; omega
  rw [this, card_range]

/-- **Positions relative to the order statistics** are the counts of the values below. -/
lemma cnt_ost (t : ℝ) : cnt (ost f N) N t = cnt f N t := by
  classical
  rw [cnt_eq, cnt_eq]
  have h1 : clt (ost f N) N t = clt f N t := by
    unfold clt
    rw [Finset.filter_congr fun j hj ↦ ost_lt_iff (f := f) (t := t)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    exact card_filter_lt_range clt_le
  have h2 : cle (ost f N) N t = cle f N t := by
    unfold cle
    rw [Finset.filter_congr fun j hj ↦ ost_le_iff (f := f) (t := t)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    exact card_filter_lt_range cle_le
  rw [h1, h2]

lemma ost_mono (hj : j < N) : ost f N j ≤ ost f N (j + 1) := by
  rw [ost_le_iff hj.le]
  have := (ost_le_iff (f := f) (t := ost f N (j + 1)) (Nat.succ_le_of_lt hj)).1 le_rfl
  omega

/-- **Order statistics along an order-preserving change of values**: if `g` preserves the weak
order of `f 0, …, f N`, the `j`-th smallest value of `g` sits at an index where the `j`-th
smallest value of `f` does. -/
lemma ost_eq_of_imp (hfg : ∀ a ≤ N, ∀ b ≤ N, f a ≤ f b → g a ≤ g b) {i : ℕ} (hi : i ≤ N)
    (hj : j ≤ N) (h : ost f N j = f i) : ost g N j = g i := by
  classical
  refine le_antisymm ((ost_le_iff hj).2 ?_) (not_lt.1 fun hlt ↦ ?_)
  · have h1 := (ost_le_iff (f := f) hj).1 h.le
    refine h1.trans_le (card_le_card fun a ha ↦ ?_)
    rw [mem_filter_range] at ha ⊢; exact ⟨ha.1, hfg a ha.1 i hi ha.2⟩
  · rw [ost_lt_iff hj] at hlt
    have h2 : ¬ j < clt f N (f i) := fun h' ↦ by
      have := (ost_lt_iff (f := f) (t := f i) hj).2 h'
      rw [h] at this
      exact lt_irrefl _ this
    refine h2 (hlt.trans_le (card_le_card fun a ha ↦ ?_))
    rw [mem_filter_range] at ha ⊢
    exact ⟨ha.1, lt_of_not_ge fun h' ↦ (not_le.2 ha.2) (hfg i hi a ha.1 h')⟩

/-- The `j`-th smallest values of two families with the same weak order sit at a common index. -/
lemma exists_ost_eq (hfg : ∀ a ≤ N, ∀ b ≤ N, (f a ≤ f b ↔ g a ≤ g b)) (hj : j ≤ N) :
    ∃ i ≤ N, ost f N j = f i ∧ ost g N j = g i := by
  obtain ⟨i, hi, hfi, -⟩ := ost_spec (f := f) hj
  exact ⟨i, hi, hfi, ost_eq_of_imp (fun a ha b hb ↦ (hfg a ha b hb).1) hi hj hfi⟩

/-- **The order of the order statistics** is determined by the weak order of the values. -/
lemma ost_le_ost_iff (hfg : ∀ a ≤ N, ∀ b ≤ N, (f a ≤ f b ↔ g a ≤ g b)) {i j : ℕ} (hi : i ≤ N)
    (hj : j ≤ N) : ost f N i ≤ ost f N j ↔ ost g N i ≤ ost g N j := by
  classical
  obtain ⟨b, hb, hfb, hgb⟩ := exists_ost_eq hfg hj
  rw [ost_le_iff hi, ost_le_iff hi, hfb, hgb]
  have : cle f N (f b) = cle g N (g b) := by
    unfold cle
    rw [Finset.filter_congr fun a ha ↦ hfg a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) b hb]
  rw [this]

/-- Two lower sets of a common total preorder on `0, …, N` with the same number of elements
coincide. -/
lemma filter_eq_of_card {p q : ℝ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∀ a b, a ≤ b → p b → p a) (hq : ∀ a b, a ≤ b → q b → q a)
    (hfg : ∀ a ≤ N, ∀ b ≤ N, (f a ≤ f b ↔ g a ≤ g b))
    (hc : ((range (N + 1)).filter fun i ↦ p (f i)).card =
      ((range (N + 1)).filter fun i ↦ q (g i)).card) :
    ∀ i ≤ N, (p (f i) ↔ q (g i)) := by
  classical
  -- if `p (f i)` and not `q (g i)`, the second set is strictly contained in the first
  have key : ∀ {f g : ℕ → ℝ} {p q : ℝ → Prop} [DecidablePred p] [DecidablePred q],
      (∀ a b, a ≤ b → p b → p a) → (∀ a b, a ≤ b → q b → q a) →
      (∀ a ≤ N, ∀ b ≤ N, (f a ≤ f b ↔ g a ≤ g b)) →
      ((range (N + 1)).filter fun i ↦ p (f i)).card =
        ((range (N + 1)).filter fun i ↦ q (g i)).card →
      ∀ i ≤ N, p (f i) → q (g i) := by
    intro f g p q _ _ hp hq hfg hc i hi hpi
    by_contra hqi
    have hsub : ((range (N + 1)).filter fun i ↦ q (g i)) ⊆
        ((range (N + 1)).filter fun i ↦ p (f i)) := fun b hb ↦ by
      rw [mem_filter_range] at hb ⊢
      refine ⟨hb.1, hp _ _ ?_ hpi⟩
      have hgb : ¬ g i ≤ g b := fun h' ↦ hqi (hq _ _ h' hb.2)
      exact (not_le.1 fun h' ↦ hgb ((hfg i hi b hb.1).1 h')).le
    have hss := (Finset.ssubset_iff_of_subset hsub).2 ⟨i, mem_filter_range.2 ⟨hi, hpi⟩,
      fun h' ↦ hqi (mem_filter_range.1 h').2⟩
    have := Finset.card_lt_card hss
    omega
  exact fun i hi ↦ ⟨key hp hq hfg hc i hi,
    key hq hp (fun a ha b hb ↦ (hfg a ha b hb).symm) hc.symm i hi⟩

/-! ### Affine functions on a simplex -/

section Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two functions are comparable throughout `C`. -/
def Cmp (C : Set E) (a b : E → ℝ) : Prop := (∀ z ∈ C, a z ≤ b z) ∨ ∀ z ∈ C, b z ≤ a z

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Cmp.symm {C : Set E} {a b : E → ℝ} (h : Cmp C a b) : Cmp C b a := Or.symm h

/-- Comparable affine functions that agree at an intrinsic interior point agree throughout. -/
lemma Cmp.eqOn {C : Set E} {a b : E →ᴬ[ℝ] ℝ} (h : Cmp C a b) {x : E}
    (hx : x ∈ intrinsicInterior ℝ C) (hxe : a x = b x) : EqOn a b C := by
  rcases h with h | h
  · intro z hz
    have := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := (b - a : E →ᴬ[ℝ] ℝ).toAffineMap) (fun y hy ↦ by simpa using h y hy) hx
      (by simp [hxe]) hz
    simp only [ContinuousAffineMap.coe_toAffineMap, ContinuousAffineMap.coe_sub, Pi.sub_apply,
      sub_eq_zero] at this
    exact this.symm
  · intro z hz
    have := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := (a - b : E →ᴬ[ℝ] ℝ).toAffineMap) (fun y hy ↦ by simpa using h y hy) hx
      (by simp [hxe]) hz
    simp only [ContinuousAffineMap.coe_toAffineMap, ContinuousAffineMap.coe_sub, Pi.sub_apply,
      sub_eq_zero] at this
    exact this

/-- **Comparisons of comparable affine functions** are the same at all intrinsic interior points. -/
lemma Cmp.le_iff {C : Set E} {a b : E →ᴬ[ℝ] ℝ} (h : Cmp C a b) {x y : E}
    (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ intrinsicInterior ℝ C) :
    a x ≤ b x ↔ a y ≤ b y := by
  rcases h with h' | h'
  · exact ⟨fun _ ↦ h' y (intrinsicInterior_subset hy), fun _ ↦ h' x (intrinsicInterior_subset hx)⟩
  · constructor
    · intro hab
      have := Cmp.eqOn (Or.inr h') hx (le_antisymm hab (h' x (intrinsicInterior_subset hx)))
      exact (this (intrinsicInterior_subset hy)).le
    · intro hab
      have := Cmp.eqOn (Or.inr h') hy (le_antisymm hab (h' y (intrinsicInterior_subset hy)))
      exact (this (intrinsicInterior_subset hx)).le

lemma Cmp.lt_iff {C : Set E} {a b : E →ᴬ[ℝ] ℝ} (h : Cmp C a b) {x y : E}
    (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ intrinsicInterior ℝ C) :
    a x < b x ↔ a y < b y := by
  rw [← not_le, ← not_le, h.symm.le_iff hx hy]

/-- **Comparable affine functions keep a weak order from an intrinsic interior point**. -/
lemma Cmp.le_of_le {C : Set E} {a b : E →ᴬ[ℝ] ℝ} (h : Cmp C a b) {x : E}
    (hx : x ∈ intrinsicInterior ℝ C) (hab : a x ≤ b x) {z : E} (hz : z ∈ C) : a z ≤ b z := by
  rcases h with h' | h'
  · exact h' z hz
  · exact (Cmp.eqOn (Or.inr h') hx (le_antisymm hab (h' x (intrinsicInterior_subset hx))) hz).le

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The intrinsic interior of a convex set is convex. -/
lemma convex_intrinsicInterior {C : Set E} (hC : Convex ℝ C) : Convex ℝ (intrinsicInterior ℝ C) :=
  convex_iff_openSegment_subset.2 fun _ hx _ hy ↦
    hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure (intrinsicInterior_subset hy))

/-- **A continuous selection of comparable affine functions on a simplex.** A function continuous
on the convex hull `C` of a finite set, equal at every point of `C` to one of finitely many affine
functions that are pairwise comparable throughout `C`, is one of them on all of `C`. -/
lemma exists_eqOn_of_select {ι : Type*} [Finite ι] {Δ : Finset E} (hΔ : Δ.Nonempty)
    {a : ι → E →ᴬ[ℝ] ℝ} (hcmp : ∀ i j, Cmp (convexHull ℝ (Δ : Set E)) (a i) (a j)) {u : E → ℝ}
    (hu : ContinuousOn u (convexHull ℝ (Δ : Set E)))
    (hsel : ∀ z ∈ convexHull ℝ (Δ : Set E), ∃ i, u z = a i z) :
    ∃ i, EqOn u (a i) (convexHull ℝ (Δ : Set E)) := by
  set C := convexHull ℝ (Δ : Set E)
  have hCc : IsClosed C := Δ.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
    ((hΔ.mono (subset_refl _)).to_set.mono (subset_convexHull ℝ _))
  obtain ⟨i₀, hi₀⟩ := hsel x₀ (intrinsicInterior_subset hx₀)
  have hcl : ∀ i, IsClosed (C ∩ (fun z ↦ u z - a i z) ⁻¹' {0}) := fun i ↦
    (hu.sub (a i).continuous.continuousOn).preimage_isClosed_of_isClosed hCc isClosed_singleton
  set U := C ∩ (fun z ↦ u z - a i₀ z) ⁻¹' {0}
  set V := ⋃ i ∈ {i | ¬ EqOn (a i) (a i₀) C}, C ∩ (fun z ↦ u z - a i z) ⁻¹' {0}
  have hV : IsClosed V := (Set.toFinite _).isClosed_biUnion fun i _ ↦ hcl i
  have hR := (convex_intrinsicInterior (convex_convexHull ℝ (Δ : Set E))).isPreconnected
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.1 hR U V (hcl i₀) hV
    (fun z hz ↦ by
      have hzC := intrinsicInterior_subset hz
      obtain ⟨i, hi⟩ := hsel z hzC
      by_cases he : EqOn (a i) (a i₀) C
      · exact Or.inl ⟨hzC, by simp [hi, he hzC]⟩
      · exact Or.inr (mem_biUnion he ⟨hzC, by simp [hi]⟩))
    (by
      ext z
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hz hzU hzV
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzV
      have h1 : u z = a i₀ z := sub_eq_zero.1 hzU.2
      have h2 : u z = a i z := sub_eq_zero.1 hzi.2
      exact hi ((hcmp i i₀).eqOn hz (h2.symm.trans h1)))
  have hRU : intrinsicInterior ℝ C ⊆ U := by
    rcases hsplit with h | h
    · exact h
    · exfalso
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h hx₀)
      exact hi ((hcmp i i₀).eqOn hx₀ ((sub_eq_zero.1 hzi.2).symm.trans hi₀))
  refine ⟨i₀, fun z hz ↦ ?_⟩
  have : z ∈ U := by
    have hseg : openSegment ℝ x₀ z ⊆ U := fun w hw ↦ hRU
      ((convex_convexHull ℝ (Δ : Set E)).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx₀ (subset_intrinsicClosure hz) hw)
    exact (closure_minimal hseg (hcl i₀)) (segment_subset_closure_openSegment
      (right_mem_segment ℝ x₀ z))
  exact sub_eq_zero.1 this.2

omit [FiniteDimensional ℝ E] in
/-- **Carriers from the closed simplices**: two points lying in the same closed simplices of a
complex lie in the same open simplices. -/
lemma mem_intrinsicInterior_of_forall {K : Geometry.SimplicialComplex ℝ E} {Δ : Finset E}
    (hΔ : Δ ∈ K.faces) {x y : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set E)))
    (hxy : ∀ s ∈ K.faces, (x ∈ convexHull ℝ (s : Set E) ↔ y ∈ convexHull ℝ (s : Set E))) :
    y ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set E)) := by
  obtain ⟨t, ht, htΔ, hyt⟩ := Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior
    hΔ ((hxy Δ hΔ).1 (intrinsicInterior_subset hx))
  have hΔt := Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull hΔ ht hx
    ((hxy t ht).2 (intrinsicInterior_subset hyt))
  rwa [htΔ.antisymm hΔt] at hyt

end Simplex

/-! ### Images of polyhedra -/

section Image

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A finite union of convex polytopes is the polyhedron of a finite simplicial complex. -/
lemma exists_space_eq_biUnion (S : Finset (Finset W)) :
    ∃ K : Geometry.SimplicialComplex ℝ W, K.faces.Finite ∧
      K.space = ⋃ s ∈ S, convexHull ℝ (s : Set W) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥, by simp [Geometry.SimplicialComplex.faces_bot], by simp [Geometry.SimplicialComplex.space_bot]⟩
  | insert s S _ ih =>
    obtain ⟨K, hK, hKs⟩ := ih
    obtain ⟨P, hP, -, hPs, -⟩ := Set.Finite.exists_isRegular_vertices_eq ℝ s.finite_toSet
    obtain ⟨-, -, M, -, -, -, hMs, -, hMf⟩ := Geometry.SimplicialComplex.exists_space_eq_union hP hK
    exact ⟨M, hMf, by rw [hMs, hPs, hKs, Finset.set_biUnion_insert]⟩

/-- **The image of a polyhedron under a linear map is a polyhedron.** -/
lemma exists_space_eq_image {L : Geometry.SimplicialComplex ℝ V} (hL : L.faces.Finite) (A : V →ₗ[ℝ] W) :
    ∃ K : Geometry.SimplicialComplex ℝ W, K.faces.Finite ∧ K.space = A '' L.space := by
  classical
  obtain ⟨K, hK, hKs⟩ := exists_space_eq_biUnion (hL.toFinset.image fun s ↦ s.image A)
  refine ⟨K, hK, ?_⟩
  rw [hKs, Geometry.SimplicialComplex.space, Set.image_iUnion₂]
  ext y
  simp only [mem_iUnion, Finset.mem_image, Set.Finite.mem_toFinset, exists_prop]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    refine ⟨s, hs, ?_⟩
    rwa [LinearMap.image_convexHull, ← Finset.coe_image]
  · rintro ⟨s, hs, hy⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    rwa [LinearMap.image_convexHull, ← Finset.coe_image] at hy

end Image

/-! ### Affine functions on `ℝᵏ⁺¹` along the last coordinate -/

section Last

variable {k : ℕ}

/-- The linear map `x ↦ (x, 0)`. -/
def snocL (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- The linear map `v ↦ init v`. -/
def initL (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun v := Fin.init v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma initL_apply (v : Fin (k + 1) → ℝ) : initL k v = Fin.init v := rfl

/-- The restriction of an affine function to the slice of last coordinate `0`. -/
def base (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) : (Fin k → ℝ) →ᴬ[ℝ] ℝ :=
  g.comp (LinearMap.toContinuousLinearMap (snocL k)).toContinuousAffineMap

/-- The slope of an affine function along the last coordinate. -/
def slope (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) : ℝ := g (Pi.single (Fin.last k) 1) - g 0

/-- The zero of an affine function along the last coordinate, as a function of the base. -/
def root (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) : (Fin k → ℝ) →ᴬ[ℝ] ℝ := (-(slope g)⁻¹) • base g

lemma base_apply (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) (x : Fin k → ℝ) :
    base g x = g (Fin.snoc x 0) := rfl

lemma root_apply (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) (x : Fin k → ℝ) :
    root g x = -(slope g)⁻¹ * base g x := rfl

/-- **Decomposition along the last coordinate.** -/
lemma apply_snoc (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) (x : Fin k → ℝ) (t : ℝ) :
    g (Fin.snoc x t) = base g x + slope g * t := by
  have hs : (Fin.snoc x t : Fin (k + 1) → ℝ) = Fin.snoc x 0 + t • Pi.single (Fin.last k) 1 := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]
  have hd : ∀ v, g v = g.toAffineMap.linear v + g 0 := fun v ↦ by
    have := congrFun g.toAffineMap.decomp v
    simpa using this
  rw [hs, base_apply, slope]
  conv_lhs => rw [hd]
  rw [map_add, map_smul, smul_eq_mul, hd (Fin.snoc x 0), hd (Pi.single (Fin.last k) 1)]
  ring

lemma apply_snoc_root (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) (hg : slope g ≠ 0) (x : Fin k → ℝ) :
    g (Fin.snoc x (root g x)) = 0 := by
  rw [apply_snoc, root_apply]
  field_simp
  ring

lemma apply_snoc_le_zero_iff_of_pos (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) (hg : 0 < slope g)
    (x : Fin k → ℝ) (t : ℝ) : g (Fin.snoc x t) ≤ 0 ↔ t ≤ root g x := by
  have he : -(slope g)⁻¹ * base g x = -base g x / slope g := by ring
  rw [apply_snoc, root_apply, he, le_div_iff₀ hg]
  constructor <;> intro h <;> linarith

lemma apply_snoc_le_zero_iff_of_neg (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) (hg : slope g < 0)
    (x : Fin k → ℝ) (t : ℝ) : g (Fin.snoc x t) ≤ 0 ↔ root g x ≤ t := by
  have he : -(slope g)⁻¹ * base g x = -base g x / slope g := by ring
  rw [apply_snoc, root_apply, he, div_le_iff_of_neg hg]
  constructor <;> intro h <;> linarith

lemma eq_root_of_apply_snoc (g : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) (hg : slope g ≠ 0) {x : Fin k → ℝ}
    {t : ℝ} (h : g (Fin.snoc x t) = 0) : t = root g x := by
  rw [apply_snoc] at h
  rw [root_apply]
  field_simp
  linarith

/-- **A tight constraint at an end of a fibre.** If `(x, t)` satisfies finitely many affine
inequalities `g m ≤ 0`, and every move `t + d ε` (`ε > 0`) violates one of them, one of them is
tight at `(x, t)` with slope of the sign of `d`. -/
lemma exists_tight {ι : Type*} [Finite ι] (g : ι → (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) {x : Fin k → ℝ}
    {t d : ℝ} (hle : ∀ m, g m (Fin.snoc x t) ≤ 0)
    (hout : ∀ ε > 0, ∃ m, 0 < g m (Fin.snoc x (t + d * ε))) :
    ∃ m, g m (Fin.snoc x t) = 0 ∧ 0 < slope (g m) * d := by
  by_contra hno
  push Not at hno
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ m, g m (Fin.snoc x (t + d * ε)) ≤ 0 := by
    rw [Filter.eventually_all]
    intro m
    simp only [apply_snoc]
    rcases (hle m).lt_or_eq with hlt | heq
    · rw [apply_snoc] at hlt
      have hc : Continuous fun ε : ℝ ↦ base (g m) x + slope (g m) * (t + d * ε) := by fun_prop
      have := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hlt))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε hε ↦ hε.le
    · have h0 := hno m heq
      rw [apply_snoc] at heq
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      nlinarith
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨m, hm⟩ := hout ε hε0
  exact (not_lt.2 (hε m)) hm

end Last

/-! ### Clamping -/

lemma le_iff_clamp {lo hi a t : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    t ≤ a ↔ ¬ a < lo ∧ t ≤ max lo (min hi a) := by
  rcases lt_or_ge a lo with ha | ha
  · simp only [ha, not_true_eq_false, false_and, iff_false, not_le]; linarith
  · rcases le_or_gt a hi with hb | hb
    · rw [min_eq_right hb, max_eq_right ha]; simp [not_lt.2 ha]
    · rw [min_eq_left hb.le, max_eq_right (h1.trans h2)]
      exact ⟨fun _ ↦ ⟨not_lt.2 ha, h2⟩, fun _ ↦ by linarith⟩

lemma lt_iff_clamp {lo hi a t : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    t < a ↔ hi < a ∨ (¬ a < lo ∧ t < max lo (min hi a)) := by
  rcases lt_or_ge a lo with ha | ha
  · simp only [ha, not_true_eq_false, false_and, or_false]
    constructor <;> intro h <;> linarith
  · rcases le_or_gt a hi with hb | hb
    · rw [min_eq_right hb, max_eq_right ha]; simp [not_lt.2 ha, not_lt.2 hb]
    · exact ⟨fun _ ↦ Or.inl hb, fun _ ↦ by linarith⟩

lemma max_min_le {lo hi a : ℝ} (h : lo ≤ hi) : max lo (min hi a) ≤ hi :=
  max_le h (min_le_left _ _)

/-! ### One level of a cylindrical tower -/

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two points lie in the same closed simplices of a complex. -/
def SamePat (K : Geometry.SimplicialComplex ℝ E) (x y : E) : Prop :=
  ∀ s ∈ K.faces, (x ∈ convexHull ℝ (s : Set E) ↔ y ∈ convexHull ℝ (s : Set E))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Cmp.eqOn_max_or {C : Set E} {u v : E → ℝ} (h : Cmp C u v) :
    EqOn (fun z ↦ max (u z) (v z)) u C ∨ EqOn (fun z ↦ max (u z) (v z)) v C := by
  rcases h with h | h
  · exact Or.inr fun z hz ↦ max_eq_right (h z hz)
  · exact Or.inl fun z hz ↦ max_eq_left (h z hz)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Cmp.eqOn_min_or {C : Set E} {u v : E → ℝ} (h : Cmp C u v) :
    EqOn (fun z ↦ min (u z) (v z)) u C ∨ EqOn (fun z ↦ min (u z) (v z)) v C := by
  rcases h with h | h
  · exact Or.inl fun z hz ↦ min_eq_left (h z hz)
  · exact Or.inr fun z hz ↦ min_eq_right (h z hz)

variable {k : ℕ}

/-- **One level of a cylindrical tower.** Let the polyhedron `|L| ⊆ ℝᵏ⁺¹` be the region between
two continuous functions `lo ≤ hi` over the polyhedron `|K| ⊆ ℝᵏ`.  Then there are a finite
subdivision `K'` of `K` and finitely many sections `σ 0 ≤ ⋯ ≤ σ N`, piecewise linear on `|K|`, with
`σ 0 = lo` and `σ N = hi`, such that over points in the same closed simplices of `K'`
* the sections are in the same order, and
* points of `|L|` in the same position relative to the sections lie in the same closed simplices of
  `L`.

The sections are the order statistics of `lo`, `hi` and the clamped zeros along the last coordinate
of the affine inequalities cutting out the simplices of `L`; `K'` subdivides `K` along the zero sets
of their differences and of the vertical inequalities.  The bounds `lo` and `hi` are among these
zeros at every point, and since they are continuous, they agree with one of them on each simplex
of `K'` (`exists_eqOn_of_select`). -/
theorem exists_level {L : Geometry.SimplicialComplex ℝ (Fin (k + 1) → ℝ)} (hL : L.faces.Finite)
    {K : Geometry.SimplicialComplex ℝ (Fin k → ℝ)} (hK : K.faces.Finite)
    {lo hi : (Fin k → ℝ) → ℝ} (hlo : ContinuousOn lo K.space) (hhi : ContinuousOn hi K.space)
    (hle : ∀ x ∈ K.space, lo x ≤ hi x)
    (hLs : ∀ v, v ∈ L.space ↔ Fin.init v ∈ K.space ∧ lo (Fin.init v) ≤ v (Fin.last k) ∧
      v (Fin.last k) ≤ hi (Fin.init v)) :
    ∃ (K' : Geometry.SimplicialComplex ℝ (Fin k → ℝ)) (N : ℕ) (σ : ℕ → (Fin k → ℝ) → ℝ),
      K'.faces.Finite ∧ K'.space = K.space ∧
      (∀ j ≤ N, TauCeti.IsPLOn (σ j) K.space) ∧
      (∀ j < N, ∀ x ∈ K.space, σ j x ≤ σ (j + 1) x) ∧
      (∀ x ∈ K.space, σ 0 x = lo x ∧ σ N x = hi x) ∧
      (∀ x ∈ K.space, ∀ y, SamePat K' x y →
        ∀ i ≤ N, ∀ j ≤ N, (σ i x ≤ σ j x ↔ σ i y ≤ σ j y)) ∧
      (∀ x ∈ K.space, ∀ y, SamePat K' x y → ∀ t t', Fin.snoc x t ∈ L.space →
        Fin.snoc y t' ∈ L.space → cnt (fun j ↦ σ j x) N t = cnt (fun j ↦ σ j y) N t' →
        SamePat L (Fin.snoc x t) (Fin.snoc y t')) := by
  classical
  -- the affine inequalities cutting out the closed simplices of `L`
  choose nn gg hgg using fun s : L.faces ↦
    TauCeti.isConvexPolyhedron_iff.1 (L.indep s.2).isConvexPolyhedron_convexHull
  have : Finite L.faces := hL.to_subtype
  let G : (Σ s : L.faces, Fin (nn s)) → (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ := fun i ↦ gg i.1 i.2
  have hG : ∀ (s : L.faces) (v : Fin (k + 1) → ℝ),
      v ∈ convexHull ℝ (s.1 : Set (Fin (k + 1) → ℝ)) ↔ ∀ m, G ⟨s, m⟩ v ≤ 0 := fun s v ↦ by
    rw [hgg s]; rfl
  -- subdivide along the vertical inequalities and the differences of the zeros
  obtain ⟨K₁, hK₁K, hK₁f, hsign⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_forall_nonneg_or_forall_nonpos hK
      (Sum.elim (fun i ↦ base (G i)) (fun p ↦ root (G p.1) - root (G p.2)) :
        (Σ s : L.faces, Fin (nn s)) ⊕ ((Σ s : L.faces, Fin (nn s)) × (Σ s : L.faces, Fin (nn s))) →
          (Fin k → ℝ) →ᴬ[ℝ] ℝ)
  have hsub : ∀ Δ ∈ K₁.faces, convexHull ℝ (Δ : Set (Fin k → ℝ)) ⊆ K.space := fun Δ hΔ ↦
    hK₁K.space_eq ▸ Geometry.SimplicialComplex.convexHull_subset_space hΔ
  have hcmp : ∀ Δ ∈ K₁.faces, ∀ i j,
      Cmp (convexHull ℝ (Δ : Set (Fin k → ℝ))) (root (G i)) (root (G j)) := by
    intro Δ hΔ i j
    rcases hsign Δ hΔ (Sum.inr (i, j)) with h | h
    · exact Or.inr fun z hz ↦ by
        have := h z hz
        simp only [Sum.elim_inr, ContinuousAffineMap.coe_sub, Pi.sub_apply] at this
        linarith
    · exact Or.inl fun z hz ↦ by
        have := h z hz
        simp only [Sum.elim_inr, ContinuousAffineMap.coe_sub, Pi.sub_apply] at this
        linarith
  have hcmp0 : ∀ Δ ∈ K₁.faces, ∀ i,
      Cmp (convexHull ℝ (Δ : Set (Fin k → ℝ))) (base (G i)) (0 : (Fin k → ℝ) →ᴬ[ℝ] ℝ) := by
    intro Δ hΔ i
    rcases hsign Δ hΔ (Sum.inl i) with h | h
    · exact Or.inr fun z hz ↦ by simpa using h z hz
    · exact Or.inl fun z hz ↦ by simpa using h z hz
  -- the bounds are among the zeros
  have hsel : ∀ (d : ℝ) (b : (Fin k → ℝ) → ℝ), (d = -1 ∧ b = lo) ∨ (d = 1 ∧ b = hi) →
      ∀ x ∈ K.space, ∃ i, b x = root (G i) x := by
    intro d b hdb x hx
    have hb : lo x ≤ b x ∧ b x ≤ hi x := by
      rcases hdb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨le_rfl, hle x hx⟩
      · exact ⟨hle x hx, le_rfl⟩
    have hv : (Fin.snoc x (b x) : Fin (k + 1) → ℝ) ∈ L.space :=
      (hLs _).2 (by simpa only [Fin.init_snoc, Fin.snoc_last] using ⟨hx, hb⟩)
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hv
    obtain ⟨m, hm0, hmc⟩ := exists_tight (fun m ↦ G ⟨⟨s, hs⟩, m⟩) (d := d)
      ((hG ⟨s, hs⟩ _).1 hxs) (fun ε hε ↦ by
        by_contra hno
        push Not at hno
        have hin := (hLs _).1 (Geometry.SimplicialComplex.mem_space_iff.2
          ⟨s, hs, (hG ⟨s, hs⟩ _).2 hno⟩)
        simp only [Fin.init_snoc, Fin.snoc_last] at hin
        rcases hdb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith [hin.2.1]
        · linarith [hin.2.2])
    exact ⟨⟨⟨s, hs⟩, m⟩, eq_root_of_apply_snoc _ (fun h ↦ by simp [h] at hmc) hm0⟩
  have hbΔ : ∀ (d : ℝ) (b : (Fin k → ℝ) → ℝ), (d = -1 ∧ b = lo) ∨ (d = 1 ∧ b = hi) →
      ∀ Δ ∈ K₁.faces, ∃ p, EqOn b (root (G p)) (convexHull ℝ (Δ : Set (Fin k → ℝ))) := by
    intro d b hdb Δ hΔ
    have hbc : ContinuousOn b K.space := by
      rcases hdb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hlo
      · exact hhi
    exact exists_eqOn_of_select (K₁.nonempty_of_mem_faces hΔ) (hcmp Δ hΔ)
      (hbc.mono (hsub Δ hΔ)) fun z hz ↦ hsel d b hdb z (hsub Δ hΔ hz)
  have hloΔ := hbΔ (-1) lo (Or.inl ⟨rfl, rfl⟩)
  have hhiΔ := hbΔ 1 hi (Or.inr ⟨rfl, rfl⟩)
  -- the family: `lo`, the clamped zeros, `hi`
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ s : L.faces, Fin (nn s))
  let fam : ℕ → (Fin k → ℝ) → ℝ := fun l x ↦
    if l = 0 then lo x else
      if h : l - 1 < m then max (lo x) (min (hi x) (root (G (e.symm ⟨l - 1, h⟩)) x)) else hi x
  have fam0 : ∀ x, fam 0 x = lo x := fun x ↦ by simp [fam]
  have famN : ∀ x, fam (m + 1) x = hi x := fun x ↦ by simp [fam]
  have famb : ∀ i x, fam ((e i : ℕ) + 1) x = max (lo x) (min (hi x) (root (G i) x)) := by
    intro i x
    simp only [fam, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, (e i).isLt, ↓reduceDIte,
      Fin.eta, Equiv.symm_apply_apply]
  have fam_ge : ∀ x ∈ K.space, ∀ l, lo x ≤ fam l x := by
    intro x hx l
    simp only [fam]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
    · exact hle x hx
  have fam_le : ∀ x ∈ K.space, ∀ l, fam l x ≤ hi x := by
    intro x hx l
    simp only [fam]
    split_ifs
    · exact hle x hx
    · exact max_min_le (hle x hx)
    · exact le_rfl
  have famΔ : ∀ Δ ∈ K₁.faces, ∀ l, ∃ i,
      EqOn (fam l) (root (G i)) (convexHull ℝ (Δ : Set (Fin k → ℝ))) := by
    intro Δ hΔ l
    obtain ⟨p, hp⟩ := hloΔ Δ hΔ
    obtain ⟨q, hq⟩ := hhiΔ Δ hΔ
    by_cases hl0 : l = 0
    · exact ⟨p, fun z hz ↦ by simp only [fam, hl0, ↓reduceIte]; exact hp hz⟩
    by_cases hl : l - 1 < m
    · set i := e.symm ⟨l - 1, hl⟩
      have hfam : EqOn (fam l) (fun z ↦ max (root (G p) z) (min (root (G q) z) (root (G i) z)))
          (convexHull ℝ (Δ : Set (Fin k → ℝ))) := fun z hz ↦ by
        simp only [fam, hl0, hl, ↓reduceIte, ↓reduceDIte, hp hz, hq hz, i]
      have hmax : ∀ r, EqOn (fun z ↦ min (root (G q) z) (root (G i) z)) (root (G r))
          (convexHull ℝ (Δ : Set (Fin k → ℝ))) → ∃ i', EqOn (fam l) (root (G i'))
            (convexHull ℝ (Δ : Set (Fin k → ℝ))) := by
        intro r hr
        rcases (hcmp Δ hΔ p r).eqOn_max_or with h | h
        · refine ⟨p, fun z hz ↦ ?_⟩
          have h1 := hfam hz; have h2 := h hz; have h3 := hr hz
          simp only at h1 h2 h3
          rw [h1, h3, h2]
        · refine ⟨r, fun z hz ↦ ?_⟩
          have h1 := hfam hz; have h2 := h hz; have h3 := hr hz
          simp only at h1 h2 h3
          rw [h1, h3, h2]
      rcases (hcmp Δ hΔ q i).eqOn_min_or with h | h
      · exact hmax q h
      · exact hmax i h
    · exact ⟨q, fun z hz ↦ by simp only [fam, hl0, hl, ↓reduceIte, ↓reduceDIte]; exact hq hz⟩
  -- on the open simplices the family is in a fixed order
  have famPat : ∀ Δ ∈ K₁.faces, ∀ x y, x ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set _)) →
      y ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set _)) →
      ∀ l l', (fam l x ≤ fam l' x ↔ fam l y ≤ fam l' y) := by
    intro Δ hΔ x y hx hy l l'
    obtain ⟨u, hu⟩ := famΔ Δ hΔ l
    obtain ⟨u', hu'⟩ := famΔ Δ hΔ l'
    rw [hu (intrinsicInterior_subset hx), hu' (intrinsicInterior_subset hx),
      hu (intrinsicInterior_subset hy), hu' (intrinsicInterior_subset hy)]
    exact (hcmp Δ hΔ u u').le_iff hx hy
  have carrier : ∀ x ∈ K.space, ∃ Δ ∈ K₁.faces,
      x ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) := fun x hx ↦ by
    obtain ⟨Δ, ⟨hΔ, hxΔ⟩, -⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior (hK₁K.space_eq ▸ hx)
    exact ⟨Δ, hΔ, hxΔ⟩
  refine ⟨K₁, m + 1, fun j x ↦ ost (fun l ↦ fam l x) (m + 1) j, hK₁f, hK₁K.space_eq,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- piecewise linear
    intro j hj
    refine (Geometry.SimplicialComplex.isPLOn_space_iff_exists_isSubdivision hK).2
      ⟨K₁, hK₁K, hK₁f, fun Δ hΔ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ((K₁.nonempty_of_mem_faces hΔ).to_set.mono (subset_convexHull ℝ _))
    obtain ⟨i, hi, hfi, -⟩ := ost_spec (f := fun l ↦ fam l x₀) hj
    obtain ⟨r, hr⟩ := famΔ Δ hΔ i
    refine ⟨root (G r), fun z hz ↦ ?_⟩
    have himp : ∀ l ≤ m + 1, ∀ l' ≤ m + 1, fam l x₀ ≤ fam l' x₀ → fam l z ≤ fam l' z := by
      intro l _ l' _ h
      obtain ⟨u, hu⟩ := famΔ Δ hΔ l
      obtain ⟨u', hu'⟩ := famΔ Δ hΔ l'
      rw [hu hz, hu' hz]
      rw [hu (intrinsicInterior_subset hx₀), hu' (intrinsicInterior_subset hx₀)] at h
      exact (hcmp Δ hΔ u u').le_of_le hx₀ h hz
    show ost (fun l ↦ fam l z) (m + 1) j = root (G r) z
    rw [ost_eq_of_imp (g := fun l ↦ fam l z) himp hi hj hfi, hr hz]
  · -- monotone
    intro j hj x _
    exact ost_mono hj
  · -- the ends
    intro x hx
    constructor
    · obtain ⟨i, -, hfi, -⟩ := ost_spec (f := fun l ↦ fam l x) (N := m + 1) (Nat.zero_le _)
      show ost (fun l ↦ fam l x) (m + 1) 0 = lo x
      refine le_antisymm ((ost_le_iff (Nat.zero_le _)).2 ?_) (by rw [hfi]; exact fam_ge x hx i)
      exact card_pos.2 ⟨0, mem_filter_range.2 ⟨Nat.zero_le _, (fam0 x).le⟩⟩
    · obtain ⟨i, -, hfi, -⟩ := ost_spec (f := fun l ↦ fam l x) (N := m + 1) le_rfl
      show ost (fun l ↦ fam l x) (m + 1) (m + 1) = hi x
      refine le_antisymm (by rw [hfi]; exact fam_le x hx i) (not_lt.1 fun h ↦ ?_)
      rw [ost_lt_iff le_rfl] at h
      have : clt (fun l ↦ fam l x) (m + 1) (hi x) ≤ m + 1 := by
        unfold clt
        calc _ ≤ ((range (m + 1 + 1)).erase (m + 1)).card := card_le_card fun l hl ↦ by
                rw [mem_filter_range] at hl
                refine mem_erase.2 ⟨fun h' ↦ ?_, Finset.mem_range.2 (Nat.lt_succ_of_le hl.1)⟩
                subst h'
                exact lt_irrefl _ (famN x ▸ hl.2)
          _ = m + 1 := by rw [card_erase_of_mem (Finset.mem_range.2 (Nat.lt_succ_self _)),
                card_range]; rfl
      omega
  · -- the order of the sections over points in the same open simplex
    intro x hx y hxy i hi j hj
    obtain ⟨Δ, hΔ, hxΔ⟩ := carrier x hx
    have hyΔ := mem_intrinsicInterior_of_forall hΔ hxΔ hxy
    exact ost_le_ost_iff (fun l _ l' _ ↦ famPat Δ hΔ x y hxΔ hyΔ l l') hi hj
  · -- the simplices of `L` over points in the same open simplex
    intro x hx y hxy t t' hxt hyt hc s hs
    obtain ⟨Δ, hΔ, hxΔ⟩ := carrier x hx
    have hyΔ := mem_intrinsicInterior_of_forall hΔ hxΔ hxy
    have hxt' := (hLs _).1 hxt
    have hyt' := (hLs _).1 hyt
    simp only [Fin.init_snoc, Fin.snoc_last] at hxt' hyt'
    have hcf : cnt (fun l ↦ fam l x) (m + 1) t = cnt (fun l ↦ fam l y) (m + 1) t' :=
      (cnt_ost (f := fun l ↦ fam l x) t).symm.trans (hc.trans (cnt_ost t'))
    rw [cnt_eq, cnt_eq, Prod.mk.injEq] at hcf
    have hpat : ∀ a ≤ m + 1, ∀ b ≤ m + 1, (fam a x ≤ fam b x ↔ fam a y ≤ fam b y) :=
      fun a _ b _ ↦ famPat Δ hΔ x y hxΔ hyΔ a b
    have hlt := filter_eq_of_card (f := fun l ↦ fam l x) (g := fun l ↦ fam l y)
      (p := (· < t)) (q := (· < t')) (fun _ _ h h' ↦ h.trans_lt h') (fun _ _ h h' ↦ h.trans_lt h')
      hpat hcf.1
    have hle' := filter_eq_of_card (f := fun l ↦ fam l x) (g := fun l ↦ fam l y)
      (p := (· ≤ t)) (q := (· ≤ t')) (fun _ _ h h' ↦ h.trans h') (fun _ _ h h' ↦ h.trans h')
      hpat hcf.2
    have hb : ∀ i, (fam ((e i : ℕ) + 1) x < t ↔ fam ((e i : ℕ) + 1) y < t') ∧
        (fam ((e i : ℕ) + 1) x ≤ t ↔ fam ((e i : ℕ) + 1) y ≤ t') := fun i ↦
      ⟨hlt _ (by omega), hle' _ (by omega)⟩
    obtain ⟨p, hp⟩ := hloΔ Δ hΔ
    obtain ⟨q, hq⟩ := hhiΔ Δ hΔ
    have hxC := intrinsicInterior_subset hxΔ
    have hyC := intrinsicInterior_subset hyΔ
    rw [hG ⟨s, hs⟩, hG ⟨s, hs⟩]
    refine forall_congr' fun mm ↦ ?_
    set i : Σ s : L.faces, Fin (nn s) := ⟨⟨s, hs⟩, mm⟩
    have hlo' : root (G i) x < lo x ↔ root (G i) y < lo y := by
      rw [hp hxC, hp hyC]; exact (hcmp Δ hΔ i p).lt_iff hxΔ hyΔ
    have hhi' : hi x < root (G i) x ↔ hi y < root (G i) y := by
      rw [hq hxC, hq hyC]; exact (hcmp Δ hΔ q i).lt_iff hxΔ hyΔ
    rcases lt_trichotomy (slope (G i)) 0 with hneg | hzero | hpos
    · rw [apply_snoc_le_zero_iff_of_neg _ hneg, apply_snoc_le_zero_iff_of_neg _ hneg]
      have hx' := lt_iff_clamp (a := root (G i) x) hxt'.2.1 hxt'.2.2
      have hy' := lt_iff_clamp (a := root (G i) y) hyt'.2.1 hyt'.2.2
      rw [← famb] at hx' hy'
      have hbt : t < fam ((e i : ℕ) + 1) x ↔ t' < fam ((e i : ℕ) + 1) y := by
        rw [← not_le, ← not_le, (hb i).2]
      rw [← not_lt, ← not_lt, hx', hy', hhi', hlo', hbt]
    · simp only [apply_snoc, hzero, zero_mul, add_zero]
      exact (hcmp0 Δ hΔ i).le_iff hxΔ hyΔ
    · rw [apply_snoc_le_zero_iff_of_pos _ hpos, apply_snoc_le_zero_iff_of_pos _ hpos,
        le_iff_clamp hxt'.2.1 hxt'.2.2, le_iff_clamp hyt'.2.1 hyt'.2.2, ← famb, ← famb, hlo']
      have hbt : t ≤ fam ((e i : ℕ) + 1) x ↔ t' ≤ fam ((e i : ℕ) + 1) y := by
        rw [← not_lt, ← not_lt, (hb i).1]
      rw [hbt]

end Level

/-! ### Cylindrical section towers -/

section Tower

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {lo hi : (k : ℕ) → (Fin k → ℝ) → ℝ}

lemma pc_congr {σ σ' : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ} {M M' : ℕ → ℕ} :
    ∀ k, (∀ j < k, M j = M' j ∧ σ j = σ' j) → pc σ M k = pc σ' M' k
  | 0, _ => rfl
  | k + 1, h => by
    funext v
    rw [pc_succ, pc_succ, (h k (by omega)).1, (h k (by omega)).2,
      pc_congr k fun j hj ↦ h j (by omega)]

/-- **Cylindrical supports**: `Z 0` is the point, and `Z (k + 1)` is the region between two
continuous functions `lo k ≤ hi k` over `Z k`. -/
structure IsCyl (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (lo hi : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    Prop where
  zero : ∀ x, x ∈ Z ⟨0, Nat.zero_lt_succ n⟩
  supp : ∀ k (hk : k < n) (v : Fin (k + 1) → ℝ), v ∈ Z ⟨k + 1, by omega⟩ ↔
    Fin.init v ∈ Z ⟨k, by omega⟩ ∧ lo k (Fin.init v) ≤ v (Fin.last k) ∧
      v (Fin.last k) ≤ hi k (Fin.init v)
  le : ∀ k (hk : k < n) (x : Fin k → ℝ), x ∈ Z ⟨k, by omega⟩ → lo k x ≤ hi k x
  contLo : ∀ k (hk : k < n), ContinuousOn (lo k) (Z ⟨k, by omega⟩)
  contHi : ∀ k (hk : k < n), ContinuousOn (hi k) (Z ⟨k, by omega⟩)

/-- The properties of the sections at the level `j`. -/
def Lev (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (lo hi : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (σ : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ) (M : ℕ → ℕ) (j : ℕ) : Prop :=
  (∀ i ≤ M j, TauCeti.IsPLOn (σ j i) (St Z j)) ∧
  (∀ i < M j, ∀ x ∈ St Z j, σ j i x ≤ σ j (i + 1) x) ∧
  (∀ x ∈ St Z j, σ j 0 x = lo j x ∧ σ j (M j) x = hi j x) ∧
  (∃ K : Geometry.SimplicialComplex ℝ (Fin j → ℝ), K.faces.Finite ∧ K.space = St Z j) ∧
  (∀ x ∈ St Z j, ∀ y ∈ St Z j, pc σ M j x = pc σ M j y →
    ∀ i ≤ M j, ∀ i' ≤ M j, (σ j i x ≤ σ j i' x ↔ σ j i y ≤ σ j i' y))

lemma Lev.congr {σ σ' : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ} {M M' : ℕ → ℕ} {j : ℕ}
    (h : ∀ i ≤ j, M i = M' i ∧ σ i = σ' i) (hL : Lev Z lo hi σ M j) : Lev Z lo hi σ' M' j := by
  have hpc := pc_congr (σ := σ) (σ' := σ') (M := M) (M' := M') j fun i hi ↦ h i hi.le
  obtain ⟨hM, hs⟩ := h j le_rfl
  rw [Lev, ← hM, ← hs, ← hpc]
  exact hL

lemma St_zero (hZ : IsCyl Z lo hi) (x : Fin 0 → ℝ) : x ∈ St Z 0 :=
  (mem_St (Nat.zero_lt_succ n)).2 (hZ.zero x)

lemma mem_St_succ (hZ : IsCyl Z lo hi) {k : ℕ} (hk : k < n) (v : Fin (k + 1) → ℝ) :
    v ∈ St Z (k + 1) ↔ Fin.init v ∈ St Z k ∧ lo k (Fin.init v) ≤ v (Fin.last k) ∧
      v (Fin.last k) ≤ hi k (Fin.init v) := by
  rw [mem_St (by omega), mem_St (by omega)]
  exact hZ.supp k hk v

lemma St_eq_image (hZ : IsCyl Z lo hi) {k : ℕ} (hk : k < n) :
    St Z k = initL k '' St Z (k + 1) := by
  ext x
  constructor
  · intro hx
    have hle := hZ.le k hk x ((mem_St (by omega)).1 hx)
    exact ⟨Fin.snoc x (lo k x), (mem_St_succ hZ hk _).2 (by simpa using ⟨hx, hle⟩),
      by simp [initL_apply]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ((mem_St_succ hZ hk v).1 hv).1

/-- The cylindrical tower up to the level `k`, refining a given triangulation of `Z k`. -/
lemma exists_tower_aux (hZ : IsCyl Z lo hi) : ∀ k ≤ n,
    ∀ L : Geometry.SimplicialComplex ℝ (Fin k → ℝ), L.faces.Finite → L.space = St Z k →
      ∃ (M : ℕ → ℕ) (σ : (j : ℕ) → ℕ → (Fin j → ℝ) → ℝ), (∀ j < k, Lev Z lo hi σ M j) ∧
        ∀ x ∈ St Z k, ∀ y ∈ St Z k, pc σ M k x = pc σ M k y → SamePat L x y
  | 0, _, L, _, _ => ⟨fun _ ↦ 0, fun _ _ _ ↦ 0, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun x _ y _ _ ↦ by
        have : x = y := funext fun i ↦ Fin.elim0 i
        subst this
        exact fun _ _ ↦ Iff.rfl⟩
  | k + 1, hk, L, hL, hLs => by
    have hkn : k < n := by omega
    obtain ⟨K₀, hK₀, hK₀s⟩ := exists_space_eq_image hL (initL k)
    rw [hLs, ← St_eq_image hZ hkn] at hK₀s
    have hSt : St Z k = Z ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
    obtain ⟨K', N, τ, hK'f, hK's, hpl, hmono, hends, hord, hcar⟩ := exists_level hL hK₀
      (lo := lo k) (hi := hi k) (by rw [hK₀s, hSt]; exact hZ.contLo k hkn)
      (by rw [hK₀s, hSt]; exact hZ.contHi k hkn)
      (fun x hx ↦ hZ.le k hkn x (by rw [hK₀s, hSt] at hx; exact hx))
      (fun v ↦ by rw [hLs, hK₀s]; exact mem_St_succ hZ hkn v)
    obtain ⟨M, σ, hlev, htop⟩ := exists_tower_aux hZ k (by omega) K' hK'f (hK's.trans hK₀s)
    refine ⟨Function.update M k N, Function.update σ k τ, fun j hj ↦ ?_, ?_⟩
    · have hpc : pc (Function.update σ k τ) (Function.update M k N) k = pc σ M k :=
        pc_congr k fun i hi ↦ ⟨Function.update_of_ne hi.ne _ _, Function.update_of_ne hi.ne _ _⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (hlev j hj).congr fun i hi ↦
          ⟨(Function.update_of_ne (by omega) _ _).symm, (Function.update_of_ne (by omega) _ _).symm⟩
      · refine ⟨?_, ?_, ?_, ⟨K', hK'f, hK's.trans hK₀s⟩, ?_⟩ <;>
          simp only [Function.update_self, hpc] <;> rw [← hK₀s]
        · exact hpl
        · exact hmono
        · exact hends
        · intro x hx y hy hxy
          exact hord x hx y (htop x (hK₀s ▸ hx) y (hK₀s ▸ hy) hxy)
    · intro x hx y hy hxy
      rw [pc_succ, pc_succ, List.cons.injEq] at hxy
      have hpc : pc (Function.update σ k τ) (Function.update M k N) k = pc σ M k :=
        pc_congr k fun i hi ↦ ⟨Function.update_of_ne hi.ne _ _, Function.update_of_ne hi.ne _ _⟩
      rw [hpc, Function.update_self, Function.update_self] at hxy
      have hx' := ((mem_St_succ hZ hkn x).1 hx).1
      have hy' := ((mem_St_succ hZ hkn y).1 hy).1
      have h := hcar _ (hK₀s ▸ hx') _ (htop _ hx' _ hy' hxy.2) (x (Fin.last k)) (y (Fin.last k))
        (by rw [Fin.snoc_init_self, hLs]; exact hx) (by rw [Fin.snoc_init_self, hLs]; exact hy)
        hxy.1
      rwa [Fin.snoc_init_self, Fin.snoc_init_self] at h

/-- **A cylindrical section tower refining a triangulation** (a building block for
DD arXiv:2112.14700, Cor 5.6, every `n`).  On cylindrical supports `Z` whose top stage is the
polyhedron of a finite geometric simplicial complex `L`, there is a section tower whose sections
are, over points of the same position, in the same order (so `Ties T T`), and whose positions
determine the closed simplices of `L` containing a point of the top stage. -/
theorem exists_secTower (hZ : IsCyl Z lo hi) {L : Geometry.SimplicialComplex ℝ (Fin n → ℝ)}
    (hL : L.faces.Finite) (hLZ : L.space = Z (Fin.last n)) :
    ∃ (M : ℕ → ℕ) (T : SecTower n Z M), Ties T T ∧
      (∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
        y ∈ Z ⟨k, by omega⟩ → pc T.σ M k x = pc T.σ M k y →
          ∀ i ≤ M k, ∀ j ≤ M k, (T.σ k i x ≤ T.σ k j x ↔ T.σ k i y ≤ T.σ k j y)) ∧
      ∀ z w : Fin n → ℝ, z ∈ Z (Fin.last n) → w ∈ Z (Fin.last n) → pc T.σ M n z = pc T.σ M n w →
        SamePat L z w := by
  have hSt : ∀ k (hk : k < n + 1), St Z k = Z ⟨k, hk⟩ := fun k hk ↦ Set.ext fun _ ↦ mem_St hk
  obtain ⟨M, σ, hlev, htop⟩ := exists_tower_aux hZ n le_rfl L hL (hLZ.trans (St_eq _).symm)
  let T : SecTower n Z M :=
    { σ := σ
      zero := hZ.zero
      pl := fun k hk j hj ↦ by rw [← hSt k (by omega)]; exact (hlev k hk).1 j hj
      mono := fun k hk j hj x hx ↦ (hlev k hk).2.1 j hj x ((hSt k (by omega)).symm ▸ hx)
      supp := fun k hk v ↦ by
        rw [hZ.supp k hk v]
        constructor
        · rintro ⟨hx, h1, h2⟩
          obtain ⟨e0, eM⟩ := (hlev k hk).2.2.1 _ ((hSt k (by omega)).symm ▸ hx)
          exact ⟨hx, e0 ▸ h1, eM ▸ h2⟩
        · rintro ⟨hx, h1, h2⟩
          obtain ⟨e0, eM⟩ := (hlev k hk).2.2.1 _ ((hSt k (by omega)).symm ▸ hx)
          exact ⟨hx, e0 ▸ h1, eM ▸ h2⟩
      poly := fun k hk ↦ by
        obtain ⟨K, hK, hKs⟩ := (hlev k hk).2.2.2.1
        exact ⟨K, hK, hKs.trans (hSt k (by omega))⟩ }
  have hord : ∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
      y ∈ Z ⟨k, by omega⟩ → pc T.σ M k x = pc T.σ M k y →
        ∀ i ≤ M k, ∀ j ≤ M k, (T.σ k i x ≤ T.σ k j x ↔ T.σ k i y ≤ T.σ k j y) :=
    fun k hk x hx y hy ↦ (hlev k hk).2.2.2.2 x ((hSt k (by omega)).symm ▸ hx) y
      ((hSt k (by omega)).symm ▸ hy)
  refine ⟨M, T, fun k hk x hx y hy hxy j hj ↦ ?_, hord, fun z w hz hw ↦
    htop z ((mem_St (Nat.lt_succ_self n)).2 hz) w ((mem_St (Nat.lt_succ_self n)).2 hw)⟩
  rw [le_antisymm_iff, le_antisymm_iff, hord k hk x hx y hy hxy j hj.le (j + 1) hj,
    hord k hk x hx y hy hxy (j + 1) hj j hj.le]

end Tower

/-! ### Supports of meshes and piecewise linear stratifications -/

section Mesh

universe u v

lemma _root_.FCT.Mesh.MeshFamily.ordConnected_supp {B : Type*} [TopologicalSpace B] {S : Type*}
    {σ : B → S} (F : MeshFamily σ) (b : B) : (F.supp b).OrdConnected := by
  refine ⟨fun y hy z hz w hw ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le hw.1 with h | h
    · exact h ▸ hy.1
    · left
      rcases hy.1 with h' | ⟨-, h'⟩
      · exact h'.trans h
      · exact h' ▸ h
  · rcases eq_or_lt_of_le hw.2 with h | h
    · exact h.symm ▸ hz.2
    · left
      rcases hz.2 with h' | ⟨-, h'⟩
      · exact h.trans h'
      · exact h' ▸ h

/-- The fibres of the stages of a mesh tower are intervals. -/
theorem _root_.FCT.Mesh.MeshTower.ordConnected_flatFib : {n : ℕ} → {B : Type u} →
    [TopologicalSpace B] → {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) →
    (x : B × (Fin k → ℝ)) → (M.flatFib k x).OrdConnected
  | 0, _, _, _, _, M, k, x => by
    have : M.flatFib k x = ∅ := eq_empty_of_forall_notMem fun _ h ↦ h
    rw [this]; exact ordConnected_empty
  | _ + 1, _, _, _, _, ⟨F, T⟩, 0, x => by
    rw [MeshTower.flatFib_cons_zero]; exact F.ordConnected_supp x.1
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, x => by
    obtain ⟨b, y, w, rfl⟩ := MeshTower.exists_cons x
    by_cases h : (b, y) ∈ F.total
    · rw [show ((b, Fin.cons y w) : _ × (Fin (k + 1) → ℝ)) =
        ((⟨(b, y), h⟩ : F.total).1.1, Fin.cons (⟨(b, y), h⟩ : F.total).1.2 w) from rfl,
        MeshTower.flatFib_cons_succ]
      exact MeshTower.ordConnected_flatFib T k _
    · rw [MeshTower.flatFib_cons_succ_of_not F T k b y w h]; exact ordConnected_empty

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- The lower bound of the fibres of `Z`. -/
def loZ (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  if hk : k < n then sInf (NMesh.wfib Z k hk x) else 0

/-- The upper bound of the fibres of `Z`. -/
def hiZ (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  if hk : k < n then sSup (NMesh.wfib Z k hk x) else 0

/-- **Compact supports of meshes are cylindrical**: each fibre is the closed interval between its
infimum and its supremum, which are continuous. -/
theorem isCyl_of_mesh {M : NMesh n} (hM : M.IsBundleTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hc : ∀ k, IsCompact (Z k)) : IsCyl Z (loZ Z) (hiZ Z) := by
  have hb := NMesh.fibBdd_of_mem hM hMZ
  have hfib : ∀ k (hk : k < n) (x : Fin k → ℝ), x ∈ Z ⟨k, by omega⟩ →
      (NMesh.wfib Z k hk x).OrdConnected ∧ (NMesh.wfib Z k hk x).Nonempty ∧
        sInf (NMesh.wfib Z k hk x) ∈ NMesh.wfib Z k hk x ∧
        sSup (NMesh.wfib Z k hk x) ∈ NMesh.wfib Z k hk x := by
    intro k hk x hx
    have hset : NMesh.wfib Z k hk x = M.flatFib k ((), x) := by
      ext a; exact (hMZ ⟨k + 1, by omega⟩ _).symm
    have hne : (NMesh.wfib Z k hk x).Nonempty := by
      obtain ⟨a, ha⟩ := (M.mem_iff_exists_snoc hk () x).1 ((hMZ ⟨k, by omega⟩ x).2 hx)
      exact ⟨a, hset ▸ ha⟩
    have hcl : IsClosed (NMesh.wfib Z k hk x) :=
      (hc ⟨k + 1, by omega⟩).isClosed.preimage (continuous_const.finSnoc continuous_id)
    obtain ⟨hbb, hba⟩ := (hb k hk).1 x hx
    exact ⟨hset ▸ M.ordConnected_flatFib k _, hne, hcl.csInf_mem hne hbb,
      hcl.csSup_mem hne hba⟩
  refine ⟨fun x ↦ (hMZ _ x).1 (M.mem_zero _), fun k hk v ↦ ?_, fun k hk x hx ↦ ?_,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [loZ, hiZ, hk, ↓reduceDIte]
    constructor
    · intro hv
      have hi := NMesh.projClosed_of_mem hMZ k hk v hv
      have hl : v (Fin.last k) ∈ NMesh.wfib Z k hk (Fin.init v) := by
        show (Fin.snoc (Fin.init v) (v (Fin.last k)) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩
        rw [Fin.snoc_init_self]; exact hv
      obtain ⟨hbb, hba⟩ := (hb k hk).1 _ hi
      exact ⟨hi, csInf_le hbb hl, le_csSup hba hl⟩
    · rintro ⟨hi, h1, h2⟩
      obtain ⟨hoc, -, hlo, hhi⟩ := hfib k hk _ hi
      have := hoc.out hlo hhi ⟨h1, h2⟩
      have h' : Fin.snoc (Fin.init v) (v (Fin.last k)) ∈ Z ⟨k + 1, by omega⟩ := this
      rwa [Fin.snoc_init_self] at h'
  · simp only [loZ, hiZ, hk, ↓reduceDIte]
    obtain ⟨hbb, hba⟩ := (hb k hk).1 x hx
    obtain ⟨a, ha⟩ := (hfib k hk x hx).2.1
    exact (csInf_le hbb ha).trans (le_csSup hba ha)
  · have : loZ Z k = fun x ↦ sInf (NMesh.wfib Z k hk x) := funext fun x ↦ by simp [loZ, hk]
    rw [this]; exact (hb k hk).2.1
  · have : hiZ Z k = fun x ↦ sSup (NMesh.wfib Z k hk x) := funext fun x ↦ by simp [hiZ, hk]
    rw [this]; exact (hb k hk).2.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma convexHull_subset_closure_intrinsicInterior {Δ : Finset E} (hΔ : Δ.Nonempty) :
    convexHull ℝ (Δ : Set E) ⊆ closure (intrinsicInterior ℝ (convexHull ℝ (Δ : Set E))) := by
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
    (hΔ.to_set.mono (subset_convexHull ℝ _))
  intro z hz
  exact closure_mono ((convex_convexHull ℝ (Δ : Set E)).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hx₀ (subset_intrinsicClosure hz)) (segment_subset_closure_openSegment (right_mem_segment ℝ x₀ z))

/-- **A cylindrical section tower for a piecewise linear stratification** (a building block for
DD arXiv:2112.14700, Cor 5.6, every `n`): a piecewise linear stratification `f` of a compact
support with a refining mesh carries a section tower whose sections are, over points of the same
position, in the same order (so `Ties T T`), and whose positions determine the labels of `f`. -/
theorem exists_secTower_of_isPLStrat {I : Type*} {f : Z (Fin.last n) → I} (hf : IsPLStrat f)
    {M : NMesh n} (hM : M.IsBundleTower) (hR : M.Refines Z f) (hc : ∀ k, IsCompact (Z k)) :
    ∃ (N : ℕ → ℕ) (T : SecTower n Z N), Ties T T ∧
      (∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
        y ∈ Z ⟨k, by omega⟩ → pc T.σ N k x = pc T.σ N k y →
          ∀ i ≤ N k, ∀ j ≤ N k, (T.σ k i x ≤ T.σ k j x ↔ T.σ k i y ≤ T.σ k j y)) ∧
      ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w := by
  obtain ⟨K, hK, hKf⟩ := hf
  set L := K.restrictConvexHull (Z (Fin.last n))
  have hZc : IsClosed (Z (Fin.last n)) := (hc _).isClosed
  -- the simplex carrying a point of the support lies in the support
  have hcar : ∀ z : Z (Fin.last n), ∃ s ∈ L.faces,
      z.1 ∈ intrinsicInterior ℝ (convexHull ℝ (↑s)) ∧
      ∀ v ∈ intrinsicInterior ℝ (convexHull ℝ (↑s)),
        ∃ hv : v ∈ Z (Fin.last n), f ⟨v, hv⟩ = f z := by
    intro z
    obtain ⟨s, hs, hzs, hv⟩ := hKf z
    refine ⟨s, Geometry.SimplicialComplex.mem_restrictConvexHull_faces.2 ⟨hs, ?_⟩, hzs, hv⟩
    exact (convexHull_subset_closure_intrinsicInterior (K.nonempty_of_mem_faces hs)).trans
      (closure_minimal (fun v hv' ↦ (hv v hv').1) hZc)
  have hL : L.faces.Finite := hK.subset fun _ hs ↦
    (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hs).1
  have hLZ : L.space = Z (Fin.last n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
      exact (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hs).2 hzs
    · intro hz
      obtain ⟨s, hs, hzs, -⟩ := hcar ⟨z, hz⟩
      exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, intrinsicInterior_subset hzs⟩
  obtain ⟨N, T, hT, hord, htop⟩ := exists_secTower (isCyl_of_mesh hM hR.supp hc) hL hLZ
  refine ⟨N, T, hT, hord, fun z w hzw ↦ ?_⟩
  obtain ⟨s, hs, hzs, hv⟩ := hcar z
  have hws := mem_intrinsicInterior_of_forall hs hzs (htop z.1 w.1 z.2 w.2 hzw)
  obtain ⟨hw, hfw⟩ := hv w.1 hws
  exact hfw.symm

end Mesh

end FCT.Mesh.PLCyl
