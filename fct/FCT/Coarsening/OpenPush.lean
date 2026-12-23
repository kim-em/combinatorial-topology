module

public import FCT.Coarsening.TowerPush

/-!
# Pushing mesh towers along framed homeomorphisms

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700): the transport of meshes along
framed homeomorphisms used in the proof of Lemma 5.29, for all meshes (open, closed and mixed);
`docs/ReferenceResults.md` row DD10.

`FCT.Coarsening.TowerPush` pushes closed towers, where the bounds of the pushed fibres are the
images of the bounds and compactness inverts the map of total spaces.  For open ends neither
works.  Here the pushed bounds are the infimum and supremum of the image fibre, which must be
finite and continuous, and the inverse of the map of total spaces is continuous because the
fibre maps are increasing and the bounds of the family are continuous.

## Main declarations

* `MeshFamily.BddFibPush`, `MeshFamily.pushFam`, **`MeshFamily.mem_supp_pushFam_iff`**: the
  pushed fibres are the images of the fibres.
* **`MeshFamily.pushFamHomeo`** (no compactness) and **`MeshFamily.isBundle_pushFam`**.
* `MeshTower.IsBddFramed`, `MeshTower.pushTower`, **`MeshTower.isBundleTower_pushTower`**,
  `MeshTower.isOpenTower_pushTower`, **`MeshTower.rel_pushTower`**.
* `NMesh.FibBdd W`: the fibres of each stage over the previous one are bounded, with continuous
  infimum and supremum.  **`NMesh.fibBdd_of_mem`**: supports of meshes have this property.
* **`NMesh.exists_pushTower`**: an `n`-mesh with support `Z` pushes forward along a framed
  homeomorphism `Z ≅ W` onto the support of a mesh to an `n`-mesh with support `W` whose stage
  strata are the images of the stage strata; open meshes push to open meshes.
* **`NMesh.coarsest_mesh_transport_framed`** and `NMesh.coarsest_openMesh_transport_framed`
  (DD arXiv Lemma 5.29): framed homeomorphisms carrying the strata of `f` to those of `g` carry
  the coarsest refining mesh (open mesh) of `f` to that of `g`.

## The hypothesis on the target

Some hypothesis on `W` beyond being homeomorphic to `Z` is needed.  For `Z = (0, 1)²` and the
framed homeomorphism `(x, t) ↦ (x, t / 2 + t / (2 max t |x - 1/2|))`, the image fibre over `x` is
`(0, 1)` for `x ≠ 1/2` and `(1/2, 1)` for `x = 1/2`.  Its lower bound is not continuous, so `W` is
the support of no mesh.  An increasing homeomorphism `(0, 1) ≅ ℝ` gives an unbounded `W`.
-/

@[expose] public section

noncomputable section

open Set Topology Function Filter

namespace FCT.Mesh

universe u v

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} (F : MeshFamily σ)

lemma lo_lt_of_not_loClosed {b : B} {y : ℝ} (hy : y ∈ F.supp b) (h : ¬ F.loClosed (σ b)) :
    F.lo b < y := hy.1.resolve_right fun h' ↦ h h'.1

lemma lt_hi_of_not_hiClosed {b : B} {y : ℝ} (hy : y ∈ F.supp b) (h : ¬ F.hiClosed (σ b)) :
    y < F.hi b := hy.2.resolve_right fun h' ↦ h h'.1

lemma lo_mem_supp_of_loClosed {b : B} (h : F.loClosed (σ b)) : F.lo b ∈ F.supp b := by
  refine ⟨Or.inr ⟨h, rfl⟩, ?_⟩
  rcases (F.lo_le_hi b).lt_or_eq with h' | h'
  exacts [Or.inl h', Or.inr ⟨(F.closed_of_eq b h').2, h'⟩]

lemma hi_mem_supp_of_hiClosed {b : B} (h : F.hiClosed (σ b)) : F.hi b ∈ F.supp b := by
  refine ⟨?_, Or.inr ⟨h, rfl⟩⟩
  rcases (F.lo_le_hi b).lt_or_eq with h' | h'
  exacts [Or.inl h', Or.inr ⟨(F.closed_of_eq b h').1, h'.symm⟩]

/-- A point of the fibre that is not the lower bound has a smaller point of the fibre. -/
lemma exists_lt_of_lo_lt {b : B} {y : ℝ} (hy : y ∈ F.supp b) (h : F.lo b < y) :
    ∃ y' ∈ F.supp b, y' < y :=
  ⟨(F.lo b + y) / 2, ⟨Or.inl (by linarith), Or.inl (by linarith [F.le_hi_of_mem hy])⟩,
    by linarith⟩

lemma exists_gt_of_lt_hi {b : B} {y : ℝ} (hy : y ∈ F.supp b) (h : y < F.hi b) :
    ∃ y' ∈ F.supp b, y < y' :=
  ⟨(y + F.hi b) / 2, ⟨Or.inl (by linarith [F.lo_le_of_mem hy]), Or.inl (by linarith)⟩,
    by linarith⟩

lemma csInf_supp (b : B) : sInf (F.supp b) = F.lo b := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (F.fib b).nonempty
    (fun _ ↦ F.lo_le_of_mem) fun w hw ↦ ?_
  obtain ⟨y, hy⟩ := (F.fib b).nonempty
  by_cases hyw : y < w
  · exact ⟨y, hy, hyw⟩
  · replace hyw := not_lt.1 hyw
    exact ⟨(F.lo b + w) / 2, ⟨Or.inl (by linarith),
      Or.inl (by linarith [F.le_hi_of_mem hy])⟩, by linarith⟩

lemma csSup_supp (b : B) : sSup (F.supp b) = F.hi b := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (F.fib b).nonempty
    (fun _ ↦ F.le_hi_of_mem) fun w hw ↦ ?_
  obtain ⟨y, hy⟩ := (F.fib b).nonempty
  by_cases hyw : w < y
  · exact ⟨y, hy, hyw⟩
  · replace hyw := not_lt.1 hyw
    exact ⟨(w + F.hi b) / 2, ⟨Or.inl (by linarith [F.lo_le_of_mem hy]),
      Or.inl (by linarith)⟩, by linarith⟩

/-! ### Pushing a family along fibrewise increasing maps -/

section PushFam

/-- The image of the fibre over `b`. -/
def imFib (φ : B → ℝ → ℝ) (b : B) : Set ℝ := φ b '' F.supp b

/-- The lower bound of the image fibre. -/
def pushLo (φ : B → ℝ → ℝ) (b : B) : ℝ := sInf (F.imFib φ b)

/-- The upper bound of the image fibre. -/
def pushHi (φ : B → ℝ → ℝ) (b : B) : ℝ := sSup (F.imFib φ b)

/-- Fibrewise maps that can push a family with arbitrary end types: increasing on the fibres,
jointly continuous on the total space, with bounded image fibres whose bounds are continuous. -/
structure BddFibPush (φ : B → ℝ → ℝ) : Prop extends F.FibPush φ where
  bddBelow : ∀ b, BddBelow (F.imFib φ b)
  bddAbove : ∀ b, BddAbove (F.imFib φ b)
  continuous_lo : Continuous (F.pushLo φ)
  continuous_hi : Continuous (F.pushHi φ)

variable {F} {φ : B → ℝ → ℝ}

lemma FibPush.continuousOn (hφ : F.FibPush φ) (b : B) : ContinuousOn (φ b) (F.supp b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Continuous fun y : F.supp b ↦ (⟨(b, y.1), y.2⟩ : F.total) :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  exact hφ.cont.comp this

lemma imFib_nonempty (b : B) : (F.imFib φ b).Nonempty := (F.fib b).nonempty.image _

lemma FibPush.ordConnected_imFib (hφ : F.FibPush φ) (b : B) : (F.imFib φ b).OrdConnected :=
  isPreconnected_iff_ordConnected.1
    ((F.fib b).ordConnected.isPreconnected.image _ (hφ.continuousOn b))

variable (hφ : F.BddFibPush φ)
include hφ

lemma pushLo_eq_of_loClosed {b : B} (h : F.loClosed (σ b)) : F.pushLo φ b = φ b (F.lo b) :=
  IsLeast.csInf_eq ⟨mem_image_of_mem _ (F.lo_mem_supp_of_loClosed h), by
    rintro _ ⟨y, hy, rfl⟩
    exact (hφ.mono b).monotoneOn (F.lo_mem_supp_of_loClosed h) hy (F.lo_le_of_mem hy)⟩

lemma pushHi_eq_of_hiClosed {b : B} (h : F.hiClosed (σ b)) : F.pushHi φ b = φ b (F.hi b) :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem _ (F.hi_mem_supp_of_hiClosed h), by
    rintro _ ⟨y, hy, rfl⟩
    exact (hφ.mono b).monotoneOn hy (F.hi_mem_supp_of_hiClosed h) (F.le_hi_of_mem hy)⟩

lemma pushLo_lt {b : B} {y : ℝ} (h : ¬ F.loClosed (σ b)) (hy : y ∈ F.supp b) :
    F.pushLo φ b < φ b y := by
  obtain ⟨y', hy', hlt⟩ := F.exists_lt_of_lo_lt hy (F.lo_lt_of_not_loClosed hy h)
  exact (csInf_le (hφ.bddBelow b) (mem_image_of_mem _ hy')).trans_lt (hφ.mono b hy' hy hlt)

lemma lt_pushHi {b : B} {y : ℝ} (h : ¬ F.hiClosed (σ b)) (hy : y ∈ F.supp b) :
    φ b y < F.pushHi φ b := by
  obtain ⟨y', hy', hlt⟩ := F.exists_gt_of_lt_hi hy (F.lt_hi_of_not_hiClosed hy h)
  exact (hφ.mono b hy hy' hlt).trans_le (le_csSup (hφ.bddAbove b) (mem_image_of_mem _ hy'))

lemma pushLo_le {b : B} {y : ℝ} (hy : y ∈ F.supp b) : F.pushLo φ b ≤ φ b y :=
  csInf_le (hφ.bddBelow b) (mem_image_of_mem _ hy)

lemma le_pushHi {b : B} {y : ℝ} (hy : y ∈ F.supp b) : φ b y ≤ F.pushHi φ b :=
  le_csSup (hφ.bddAbove b) (mem_image_of_mem _ hy)

lemma pushFam_mem_aux {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (F.pushLo φ b < φ b y ∨ (F.loClosed (σ b) ∧ φ b y = F.pushLo φ b)) ∧
      (φ b y < F.pushHi φ b ∨ (F.hiClosed (σ b) ∧ φ b y = F.pushHi φ b)) := by
  constructor
  · by_cases h : F.loClosed (σ b)
    · rw [pushLo_eq_of_loClosed hφ h]
      rcases (F.lo_le_of_mem hy).lt_or_eq with h' | h'
      · exact Or.inl (hφ.mono b (F.lo_mem_supp_of_loClosed h) hy h')
      · exact Or.inr ⟨h, by rw [h']⟩
    · exact Or.inl (pushLo_lt hφ h hy)
  · by_cases h : F.hiClosed (σ b)
    · rw [pushHi_eq_of_hiClosed hφ h]
      rcases (F.le_hi_of_mem hy).lt_or_eq with h' | h'
      · exact Or.inl (hφ.mono b hy (F.hi_mem_supp_of_hiClosed h) h')
      · exact Or.inr ⟨h, by rw [h']⟩
    · exact Or.inl (lt_pushHi hφ h hy)

lemma mem_imFib_of {b : B} {y : ℝ}
    (h : (F.pushLo φ b < y ∨ (F.loClosed (σ b) ∧ y = F.pushLo φ b)) ∧
      (y < F.pushHi φ b ∨ (F.hiClosed (σ b) ∧ y = F.pushHi φ b))) : y ∈ F.imFib φ b := by
  rcases h with ⟨h₁ | ⟨hc, rfl⟩, h₂⟩
  · rcases h₂ with h₂ | ⟨hc, rfl⟩
    · obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt (imFib_nonempty b) h₁
      obtain ⟨c, hc, hyc⟩ := exists_lt_of_lt_csSup (imFib_nonempty b) h₂
      exact (hφ.ordConnected_imFib b).out ha hc ⟨hay.le, hyc.le⟩
    · rw [pushHi_eq_of_hiClosed hφ hc]
      exact mem_image_of_mem _ (F.hi_mem_supp_of_hiClosed hc)
  · rw [pushLo_eq_of_loClosed hφ hc]
    exact mem_image_of_mem _ (F.lo_mem_supp_of_loClosed hc)

variable (F φ) in
/-- **The pushforward of a family** along fibrewise increasing maps `φ b`: the bounds are the
bounds of the image fibres, the end types are kept and the cuts are the images of the cuts. -/
def pushFam : MeshFamily σ where
  lo := F.pushLo φ
  hi := F.pushHi φ
  loClosed := F.loClosed
  hiClosed := F.hiClosed
  ncut := F.ncut
  cut s i b := φ b (F.cut s i b)
  lo_le_hi b := by
    obtain ⟨y, hy⟩ := (F.fib b).nonempty
    exact (pushLo_le hφ hy).trans (le_pushHi hφ hy)
  closed_of_eq b h := by
    obtain ⟨y, hy⟩ := (F.fib b).nonempty
    refine ⟨by_contra fun hc ↦ ?_, by_contra fun hc ↦ ?_⟩
    · exact absurd ((le_pushHi hφ hy).trans_eq h.symm) (not_le.2 (pushLo_lt hφ hc hy))
    · exact absurd (h.symm.trans_le (pushLo_le hφ hy)) (not_le.2 (lt_pushHi hφ hc hy))
  cut_lt b _ _ hij hj :=
    hφ.mono b (F.cut_mem b (hij.trans hj)) (F.cut_mem b hj) (F.cut_lt b hij hj)
  cut_mem b _ hi := pushFam_mem_aux hφ (F.cut_mem b hi)
  lo_cut b hc := ⟨(F.lo_cut b hc).1, by rw [(F.lo_cut b hc).2, pushLo_eq_of_loClosed hφ hc]⟩
  hi_cut b hc := ⟨(F.hi_cut b hc).1, by rw [(F.hi_cut b hc).2, pushHi_eq_of_hiClosed hφ hc]⟩
  continuousOn_lo _ := hφ.continuous_lo.continuousOn
  continuousOn_hi _ := hφ.continuous_hi.continuousOn
  continuousOn_cut s i hi := continuousOn_push_aux hφ.toFibPush (F.continuousOn_cut s i hi)
    fun b hb ↦ by
      rw [mem_preimage, mem_singleton_iff] at hb
      subst hb
      exact F.cut_mem b hi

/-- **The pushed fibres are the image fibres.** -/
theorem mem_supp_pushFam_iff {b : B} {y : ℝ} :
    y ∈ (F.pushFam φ hφ).supp b ↔ y ∈ F.imFib φ b :=
  ⟨fun h ↦ mem_imFib_of hφ h, by
    rintro ⟨y, hy, rfl⟩
    exact pushFam_mem_aux hφ hy⟩

lemma mem_supp_pushFam {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    φ b y ∈ (F.pushFam φ hφ).supp b :=
  pushFam_mem_aux hφ hy

lemma below_pushFam {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (F.pushFam φ hφ).below b (φ b y) = F.below b y := by
  unfold below
  congr 1
  exact Finset.filter_congr fun i hi ↦
    (hφ.mono b).lt_iff_lt (F.cut_mem b (Finset.mem_range.1 hi)) hy

lemma mem_cutSet_pushFam {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    φ b y ∈ (F.pushFam φ hφ).cutSet b ↔ y ∈ F.cutSet b := by
  rw [mem_cutSet, mem_cutSet]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  exact (hφ.mono b).injOn.eq_iff (F.cut_mem b hi) hy

lemma height_pushFam {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (F.pushFam φ hφ).height b (φ b y) = F.height b y := by
  simp only [height, below_pushFam hφ hy, mem_cutSet_pushFam hφ hy]

/-- The map of total spaces. -/
def pushFamMap (p : F.total) : (F.pushFam φ hφ).total :=
  ⟨(p.1.1, φ p.1.1 p.1.2), mem_supp_pushFam hφ p.2⟩

/-- **The pushforward keeps strata.** -/
theorem tot_pushFamMap (p : F.total) :
    (F.pushFam φ hφ).tot (F.pushFamMap hφ p) = F.tot p :=
  Prod.ext rfl (height_pushFam hφ p.2)

lemma continuous_pushFamMap : Continuous (F.pushFamMap hφ) :=
  ((continuous_subtypeVal.fst).prodMk hφ.cont).subtype_mk _

lemma bijective_pushFamMap : Bijective (F.pushFamMap hφ) := by
  constructor
  · intro p q h
    have h₁ : p.1.1 = q.1.1 := congrArg (fun r : (F.pushFam φ hφ).total ↦ r.1.1) h
    have h₂ : φ p.1.1 p.1.2 = φ q.1.1 q.1.2 :=
      congrArg (fun r : (F.pushFam φ hφ).total ↦ r.1.2) h
    rw [← h₁] at h₂
    have hq : q.1.2 ∈ F.supp p.1.1 := h₁ ▸ q.2
    exact Subtype.ext (Prod.ext h₁ ((hφ.mono _).injOn p.2 hq h₂))
  · rintro ⟨⟨b, y'⟩, hy'⟩
    obtain ⟨y, hy, hyy⟩ := (mem_supp_pushFam_iff hφ).1 hy'
    exact ⟨⟨(b, y), hy⟩, Subtype.ext (Prod.ext rfl hyy)⟩

/-- The bijection of total spaces. -/
def pushFamEquiv : F.total ≃ (F.pushFam φ hφ).total :=
  Equiv.ofBijective _ (bijective_pushFamMap hφ)

lemma pushFamEquiv_symm_fst (q : (F.pushFam φ hφ).total) :
    ((pushFamEquiv hφ).symm q).1.1 = q.1.1 :=
  congrArg (fun r : (F.pushFam φ hφ).total ↦ r.1.1) ((pushFamEquiv hφ).apply_symm_apply q)

lemma pushFamEquiv_symm_snd (q : (F.pushFam φ hφ).total) :
    φ q.1.1 ((pushFamEquiv hφ).symm q).1.2 = q.1.2 := by
  have := congrArg (fun r : (F.pushFam φ hφ).total ↦ r.1.2) ((pushFamEquiv hφ).apply_symm_apply q)
  rw [← pushFamEquiv_symm_fst hφ q]
  exact this

/-- `b ↦ φ b c` is continuous where `c` lies strictly inside the fibres. -/
lemma continuousAt_const_aux (hlo : Continuous F.lo) (hhi : Continuous F.hi) {b₀ : B} {c : ℝ}
    (h₁ : F.lo b₀ < c) (h₂ : c < F.hi b₀) : ContinuousAt (fun b ↦ φ b c) b₀ := by
  have hU : IsOpen {b | F.lo b < c ∧ c < F.hi b} :=
    (isOpen_lt hlo continuous_const).inter (isOpen_lt continuous_const hhi)
  exact (continuousOn_push_aux hφ.toFibPush continuousOn_const
    fun b (hb : F.lo b < c ∧ c < F.hi b) ↦ ⟨Or.inl hb.1, Or.inl hb.2⟩).continuousAt (hU.mem_nhds ⟨h₁, h₂⟩)

/-- **The inverse of the map of total spaces is continuous**, when the bounds of the family are
continuous: the fibre maps are increasing, so nearby points of the image have preimages trapped
between the preimages of nearby fixed heights. -/
theorem continuous_pushFamEquiv_symm (hlo : Continuous F.lo) (hhi : Continuous F.hi) :
    Continuous (pushFamEquiv hφ).symm := by
  set e := pushFamEquiv hφ
  rw [continuous_iff_continuousAt]
  intro q'
  set b₀ := q'.1.1
  set t₀ := (e.symm q').1.2
  have hb : ∀ q, (e.symm q).1.1 = q.1.1 := pushFamEquiv_symm_fst hφ
  have hy : ∀ q, φ q.1.1 (e.symm q).1.2 = q.1.2 := pushFamEquiv_symm_snd hφ
  have hmem : ∀ q, (e.symm q).1.2 ∈ F.supp q.1.1 := fun q ↦ hb q ▸ (e.symm q).2
  have hbase : Tendsto (fun q : (F.pushFam φ hφ).total ↦ q.1.1) (𝓝 q') (𝓝 b₀) :=
    (continuous_subtypeVal.fst).tendsto q'
  have hfib : Tendsto (fun q : (F.pushFam φ hφ).total ↦ q.1.2) (𝓝 q') (𝓝 q'.1.2) :=
    (continuous_subtypeVal.snd).tendsto q'
  have ht₀ : t₀ ∈ F.supp b₀ := hmem q'
  have hy₀ : φ b₀ t₀ = q'.1.2 := hy q'
  have hT : Tendsto (fun q ↦ (e.symm q).1.2) (𝓝 q') (𝓝 t₀) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rcases (F.lo_le_of_mem ht₀).lt_or_eq with hlt | heq
      · set c := max a ((F.lo b₀ + t₀) / 2)
        have hc₁ : F.lo b₀ < c := lt_max_of_lt_right (by linarith)
        have hc₂ : c < t₀ := max_lt ha (by linarith)
        have hc₃ : c < F.hi b₀ := hc₂.trans_le (F.le_hi_of_mem ht₀)
        have hcont := (continuousAt_const_aux hφ hlo hhi hc₁ hc₃).tendsto.comp hbase
        have hlt' : φ b₀ c < q'.1.2 :=
          hy₀ ▸ hφ.mono b₀ ⟨Or.inl hc₁, Or.inl hc₃⟩ ht₀ hc₂
        filter_upwards [hcont.eventually_lt hfib hlt',
          ((hlo.tendsto b₀).comp hbase).eventually (eventually_lt_nhds hc₁),
          ((hhi.tendsto b₀).comp hbase).eventually (eventually_gt_nhds hc₃)] with q h₁ h₂ h₃
        refine lt_of_le_of_lt (le_max_left _ _ : a ≤ c) ?_
        by_contra hle
        replace hle := not_lt.1 hle
        have := (hφ.mono q.1.1).monotoneOn (hmem q) ⟨Or.inl h₂, Or.inl h₃⟩ hle
        rw [hy q] at this
        exact absurd h₁ (not_lt.2 this)
      · filter_upwards [((hlo.tendsto b₀).comp hbase).eventually (eventually_gt_nhds (heq ▸ ha))]
          with q hq
        exact hq.trans_le (F.lo_le_of_mem (hmem q))
    · rcases (F.le_hi_of_mem ht₀).lt_or_eq with hlt | heq
      · set c := min a ((t₀ + F.hi b₀) / 2)
        have hc₁ : c < F.hi b₀ := min_lt_of_right_lt (by linarith)
        have hc₂ : t₀ < c := lt_min ha (by linarith)
        have hc₃ : F.lo b₀ < c := (F.lo_le_of_mem ht₀).trans_lt hc₂
        have hcont := (continuousAt_const_aux hφ hlo hhi hc₃ hc₁).tendsto.comp hbase
        have hlt' : q'.1.2 < φ b₀ c :=
          hy₀ ▸ hφ.mono b₀ ht₀ ⟨Or.inl hc₃, Or.inl hc₁⟩ hc₂
        filter_upwards [hfib.eventually_lt hcont hlt',
          ((hlo.tendsto b₀).comp hbase).eventually (eventually_lt_nhds hc₃),
          ((hhi.tendsto b₀).comp hbase).eventually (eventually_gt_nhds hc₁)] with q h₁ h₂ h₃
        refine lt_of_lt_of_le ?_ (min_le_left _ _ : c ≤ a)
        by_contra hle
        replace hle := not_lt.1 hle
        have := (hφ.mono q.1.1).monotoneOn ⟨Or.inl h₂, Or.inl h₃⟩ (hmem q) hle
        rw [hy q] at this
        exact absurd h₁ (not_lt.2 this)
      · filter_upwards [((hhi.tendsto b₀).comp hbase).eventually (eventually_lt_nhds (heq ▸ ha))]
          with q hq
        exact (F.le_hi_of_mem (hmem q)).trans_lt hq
  have h₁ : Tendsto (fun q ↦ (e.symm q).1.1) (𝓝 q') (𝓝 (e.symm q').1.1) := by
    simp only [hb]
    exact hbase
  exact tendsto_subtype_rng.2 (h₁.prodMk_nhds hT)

/-- **The homeomorphism of total spaces**, for a family with continuous bounds. -/
def pushFamHomeo (hlo : Continuous F.lo) (hhi : Continuous F.hi) :
    F.total ≃ₜ (F.pushFam φ hφ).total where
  toEquiv := pushFamEquiv hφ
  continuous_toFun := continuous_pushFamMap hφ
  continuous_invFun := continuous_pushFamEquiv_symm hφ hlo hhi

lemma pushFamHomeo_apply (hlo : Continuous F.lo) (hhi : Continuous F.hi) (p : F.total) :
    pushFamHomeo hφ hlo hhi p = F.pushFamMap hφ p := rfl

lemma tot_pushFamHomeo_symm (hlo : Continuous F.lo) (hhi : Continuous F.hi)
    (q : (F.pushFam φ hφ).total) :
    F.tot ((pushFamHomeo hφ hlo hhi).symm q) = (F.pushFam φ hφ).tot q := by
  conv_rhs => rw [← (pushFamHomeo hφ hlo hhi).apply_symm_apply q]
  rw [pushFamHomeo_apply, tot_pushFamMap]

lemma pushFamHomeo_symm_pushFamMap (hlo : Continuous F.lo) (hhi : Continuous F.hi)
    (p : F.total) : (pushFamHomeo hφ hlo hhi).symm (F.pushFamMap hφ p) = p := by
  rw [Homeomorph.symm_apply_eq]; rfl

/-- **Pushforwards of 1-mesh bundles are 1-mesh bundles**, with the same end types. -/
theorem isBundle_pushFam (hF : F.IsBundle) : (F.pushFam φ hφ).IsBundle := by
  set e := pushFamHomeo hφ hF.continuous_lo hF.continuous_hi
  have htot : (F.pushFam φ hφ).tot = F.tot ∘ e.symm :=
    funext fun q ↦ (tot_pushFamHomeo_symm hφ _ _ q).symm
  have hentr : Entr (F.pushFam φ hφ).tot = Entr F.tot := by
    rw [htot]
    funext a c
    exact propext (entr_comp_homeomorph e.symm)
  refine ⟨hφ.continuous_lo, hφ.continuous_hi, ?_⟩
  intro r s hrs q hr hq
  have hq' : F.tot (e.symm q) = (F.pushFam φ hφ).tot q := tot_pushFamHomeo_symm hφ _ _ q
  have hr' : σ (e.symm q).1.1 = r := by
    show σ ((pushFamEquiv hφ).symm q).1.1 = r
    rw [pushFamEquiv_symm_fst]; exact hr
  obtain ⟨w, ⟨hw₁, hw₂, hw₃⟩, hw⟩ := hF.constructible r s hrs (e.symm q) hr' (hq' ▸ hq)
  refine ⟨w, ⟨hw₁, ?_, hw₃⟩, fun w' hw'₁ hw'₂ ↦ hw w' hw'₁ ?_⟩
  · rw [hentr, ← hq']; exact hw₂
  · rw [hentr, ← hq'] at hw'₂; exact hw'₂

lemma isOpenBundle_pushFam (hF : F.IsOpenBundle) : (F.pushFam φ hφ).IsOpenBundle :=
  ⟨isBundle_pushFam hφ hF.1, hF.2⟩

end PushFam

/-! ### Pulling back along homeomorphisms -/

section Homeo

variable {B' : Type*} [TopologicalSpace B'] {σ' : B' → S} (e : B' ≃ₜ B)
  (hσ : ∀ b', σ (e b') = id (σ' b'))

/-- The map of total spaces of the pullback along a homeomorphism, as a homeomorphism. -/
def pullbackHomeo : (F.pullback e.continuous hσ).total ≃ₜ F.total where
  toFun := pullbackMap
  invFun q := ⟨(e.symm q.1.1, q.1.2), (mem_supp_pullback (F := F) (hG := e.continuous)
    (hσ := hσ)).2 (by rw [e.apply_symm_apply]; exact q.2)⟩
  left_inv p := Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
  right_inv q := Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)
  continuous_toFun := continuous_pullbackMap
  continuous_invFun := (((e.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

lemma tot_pullbackHomeo (p : (F.pullback e.continuous hσ).total) :
    F.tot (pullbackHomeo F e hσ p) = (F.pullback e.continuous hσ).tot p :=
  tot_pullbackMap p

/-- **1-mesh bundles pull back along stratified homeomorphisms.** -/
theorem IsBundle.pullback_homeo {F : MeshFamily σ} (hF : F.IsBundle) :
    (F.pullback e.continuous hσ).IsBundle := by
  set h := pullbackHomeo F e hσ
  have htot : (F.pullback e.continuous hσ).tot = F.tot ∘ h :=
    funext fun q ↦ (tot_pullbackHomeo F e hσ q).symm
  have hentr : Entr (F.pullback e.continuous hσ).tot = Entr F.tot := by
    rw [htot]
    funext a c
    exact propext (entr_comp_homeomorph h)
  refine ⟨hF.continuous_lo.comp e.continuous, hF.continuous_hi.comp e.continuous, ?_⟩
  intro r s hrs q hr hq
  have hq' : F.tot (h q) = (F.pullback e.continuous hσ).tot q := tot_pullbackHomeo F e hσ q
  have hr' : σ (h q).1.1 = r := (hσ q.1.1).trans hr
  have hrs' : Entr σ r s := Entr.map (ψ := id) e.continuous hσ hrs
  obtain ⟨w, ⟨hw₁, hw₂, hw₃⟩, hw⟩ := hF.constructible r s hrs' (h q) hr' (hq' ▸ hq)
  refine ⟨w, ⟨hw₁, ?_, hw₃⟩, fun w' hw'₁ hw'₂ ↦ hw w' hw'₁ ?_⟩
  · rw [hentr, ← hq']; exact hw₂
  · rw [hentr, ← hq'] at hw'₂; exact hw'₂

theorem IsOpenBundle.pullback_homeo {F : MeshFamily σ} (hF : F.IsOpenBundle) :
    (F.pullback e.continuous hσ).IsOpenBundle :=
  ⟨hF.1.pullback_homeo e hσ, fun b' ↦ by simpa [MeshFamily.pullback, hσ] using hF.2 (e b')⟩

end Homeo

end MeshFamily

/-! ### Pushing towers -/

namespace MeshTower

/-- Pullbacks of bundle towers along stratified homeomorphisms are bundle towers. -/
theorem IsBundleTower.comap_homeo : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {σ' : B' → S} →
    {M : MeshTower n σ} → M.IsBundleTower → (e : B' ≃ₜ B) →
    (hσ : ∀ b', σ (e b') = id (σ' b')) → (M.comap e e.continuous id hσ).IsBundleTower
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, ⟨F, _⟩, ⟨hF, hT⟩, e, hσ =>
    ⟨hF.pullback_homeo e hσ, IsBundleTower.comap_homeo hT (F.pullbackHomeo e hσ)
      (F.tot_pullbackHomeo e hσ)⟩

theorem IsOpenTower.comap_homeo : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {σ' : B' → S} →
    {M : MeshTower n σ} → M.IsOpenTower → (e : B' ≃ₜ B) →
    (hσ : ∀ b', σ (e b') = id (σ' b')) → (M.comap e e.continuous id hσ).IsOpenTower
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, ⟨F, _⟩, ⟨hF, hT⟩, e, hσ =>
    ⟨hF.pullback_homeo e hσ, IsOpenTower.comap_homeo hT (F.pullbackHomeo e hσ)
      (F.tot_pullbackHomeo e hσ)⟩

/-- **Framed fibre maps with bounded images** for a tower: at every stage the fibre maps push
the family (`MeshFamily.BddFibPush`). -/
def IsBddFramed : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → (∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩, ψ =>
    F.BddFibPush (fun b ↦ ψ 0 (b, Fin.elim0)) ∧ IsBddFramed T (shiftψ F ψ)

/-- **The pushforward of a bundle tower** along framed fibre maps with bounded images: push the
first family, push the rest over the identity, and move it along the homeomorphism of the first
total spaces. -/
def pushTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (M : MeshTower n σ) → M.IsBundleTower → (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) →
    M.IsBddFramed ψ → MeshTower n σ
  | 0, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, ⟨F, T⟩, hM, ψ, hψ =>
    ⟨F.pushFam _ hψ.1, comap (pushTower T hM.2 (shiftψ F ψ) hψ.2)
      (MeshFamily.pushFamHomeo hψ.1 hM.1.continuous_lo hM.1.continuous_hi).symm
      (MeshFamily.pushFamHomeo hψ.1 hM.1.continuous_lo hM.1.continuous_hi).symm.continuous id
      fun q ↦ MeshFamily.tot_pushFamHomeo_symm hψ.1 _ _ q⟩

/-- **Pushforwards of bundle towers are bundle towers.** -/
theorem isBundleTower_pushTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsBundleTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsBddFramed ψ) →
    (pushTower M hM ψ hψ).IsBundleTower
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, T⟩, hM, _, hψ =>
    ⟨MeshFamily.isBundle_pushFam hψ.1 hM.1,
      IsBundleTower.comap_homeo (isBundleTower_pushTower T hM.2 _ hψ.2) _ _⟩

/-- **Pushforwards of open towers are open towers.** -/
theorem isOpenTower_pushTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsBundleTower) →
    M.IsOpenTower → (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsBddFramed ψ) →
    (pushTower M hM ψ hψ).IsOpenTower
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, T⟩, hM, hO, _, hψ =>
    ⟨MeshFamily.isOpenBundle_pushFam hψ.1 hO.1,
      IsOpenTower.comap_homeo (isOpenTower_pushTower T hM.2 hO.2 _ hψ.2) _ _⟩

/-- The pushforward contains the images of the stages. -/
theorem mem_pushTower_of_mem : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsBundleTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsBddFramed ψ) → (k : ℕ) →
    (x : B × (Fin k → ℝ)) → M.Mem k x → (pushTower M hM ψ hψ).Mem k (frameMap ψ k x)
  | _, _, _, _, _, _, _, _, _, 0, _, _ => mem_zero _ _
  | 0, _, _, _, _, _, _, _, _, _ + 1, _, h => h.elim
  | _ + 1, B, _, _, _, ⟨F, T⟩, hM, ψ, hψ, k + 1, x, hx => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨h, hT⟩ := (mem_cons F T k b y w).1 hx
    set q : F.total := ⟨(b, y), h⟩
    rw [show ((b, Fin.cons y w) : B × (Fin (k + 1) → ℝ)) = (q.1.1, Fin.cons q.1.2 w) from rfl,
      frameMap_cons]
    refine ⟨(F.pushFamMap hψ.1 q).2, ?_⟩
    rw [mem_comap]
    change (pushTower T hM.2 _ hψ.2).Mem k
      ((MeshFamily.pushFamHomeo hψ.1 hM.1.continuous_lo hM.1.continuous_hi).symm
        (F.pushFamMap hψ.1 q), _)
    rw [MeshFamily.pushFamHomeo_symm_pushFamMap]
    exact mem_pushTower_of_mem T hM.2 _ hψ.2 k (q, w) hT

/-- Every point of the pushforward is the image of a point of the stage. -/
theorem exists_of_mem_pushTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsBundleTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsBddFramed ψ) → (k : ℕ) →
    (x : B × (Fin k → ℝ)) → (pushTower M hM ψ hψ).Mem k x → ∃ z, M.Mem k z ∧ frameMap ψ k z = x
  | _, _, _, _, _, M, _, _, _, 0, x, _ =>
    ⟨x, M.mem_zero _, Prod.ext rfl (funext fun i ↦ i.elim0)⟩
  | 0, _, _, _, _, _, _, _, _, _ + 1, _, h => h.elim
  | _ + 1, B, _, _, _, ⟨F, T⟩, hM, ψ, hψ, k + 1, x, hx => by
    obtain ⟨b, y', w', rfl⟩ := exists_cons x
    obtain ⟨h', hT⟩ := hx
    set e := MeshFamily.pushFamHomeo hψ.1 hM.1.continuous_lo hM.1.continuous_hi
    have hT' := (mem_comap _ _ _ _ _ k _).1 hT
    obtain ⟨⟨q, w⟩, hq, hfx⟩ := exists_of_mem_pushTower T hM.2 _ hψ.2 k _ hT'
    have hq₁ : q = e.symm ⟨(b, y'), h'⟩ := congrArg Prod.fst hfx
    have heq : F.pushFamMap hψ.1 q = ⟨(b, y'), h'⟩ := by
      rw [hq₁]; exact e.apply_symm_apply _
    refine ⟨(q.1.1, Fin.cons q.1.2 w), (mem_cons F T k _ _ w).2 ⟨q.2, hq⟩, ?_⟩
    rw [frameMap_cons]
    have hb : q.1.1 = b := congrArg (fun r : (F.pushFam _ hψ.1).total ↦ r.1.1) heq
    have hy : ψ 0 (q.1.1, Fin.elim0) q.1.2 = y' :=
      congrArg (fun r : (F.pushFam _ hψ.1).total ↦ r.1.2) heq
    have hw : (frameMap (shiftψ F ψ) k (q, w)).2 = w' := congrArg Prod.snd hfx
    rw [hy, hw, hb]

/-- **The strata of the pushforward are the images of the strata.** -/
theorem rel_pushTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsBundleTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsBddFramed ψ) → (k : ℕ) →
    (x z : B × (Fin k → ℝ)) → M.Mem k x → M.Mem k z →
    ((pushTower M hM ψ hψ).Rel k (frameMap ψ k x) (frameMap ψ k z) ↔ M.Rel k x z)
  | _, _, _, _, _, M, hM, ψ, hψ, 0, x, z, _, _ => by
    rw [rel_zero, rel_zero]; rfl
  | 0, _, _, _, _, _, _, _, _, _ + 1, _, _, h, _ => h.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, hM, ψ, hψ, k + 1, x, z, hx, hz => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    obtain ⟨h, hT⟩ := (mem_cons F T k b y w).1 hx
    obtain ⟨h', hT'⟩ := (mem_cons F T k b' y' w').1 hz
    set q : F.total := ⟨(b, y), h⟩
    set q' : F.total := ⟨(b', y'), h'⟩
    set e := MeshFamily.pushFamHomeo hψ.1 hM.1.continuous_lo hM.1.continuous_hi
    have hk : ∀ a a' : (F.pushFam _ hψ.1).total, F.tot (e.symm a) = F.tot (e.symm a') →
        (F.pushFam _ hψ.1).tot a = (F.pushFam _ hψ.1).tot a' := by
      intro a a' ha
      rwa [MeshFamily.tot_pushFamHomeo_symm, MeshFamily.tot_pushFamHomeo_symm] at ha
    rw [show ((b, Fin.cons y w) : B × (Fin (k + 1) → ℝ)) = (q.1.1, Fin.cons q.1.2 w) from rfl,
      show ((b', Fin.cons y' w') : B × (Fin (k + 1) → ℝ)) = (q'.1.1, Fin.cons q'.1.2 w') from rfl,
      frameMap_cons, frameMap_cons, rel_cons F T k]
    have key := rel_pushTower T hM.2 _ hψ.2 k (q, w) (q', w') hT hT'
    constructor
    · rintro ⟨_, _, hr⟩
      refine ⟨q.2, q'.2, key.1 ?_⟩
      have := (rel_comap _ _ _ _ _ hk k _ _).1 hr
      change (pushTower T hM.2 _ hψ.2).Rel k (e.symm (F.pushFamMap hψ.1 q), _)
        (e.symm (F.pushFamMap hψ.1 q'), _) at this
      rwa [MeshFamily.pushFamHomeo_symm_pushFamMap,
        MeshFamily.pushFamHomeo_symm_pushFamMap] at this
    · rintro ⟨_, _, hr⟩
      refine ⟨(F.pushFamMap hψ.1 q).2, (F.pushFamMap hψ.1 q').2, ?_⟩
      refine (rel_comap _ _ _ _ _ hk k _ _).2 ?_
      change (pushTower T hM.2 _ hψ.2).Rel k (e.symm (F.pushFamMap hψ.1 q), _)
        (e.symm (F.pushFamMap hψ.1 q'), _)
      rw [MeshFamily.pushFamHomeo_symm_pushFamMap, MeshFamily.pushFamHomeo_symm_pushFamMap]
      exact key.2 hr

/-! ### Bounded images in flattened coordinates -/

/-- The fibre of the `(k+1)`-st stage over a point of the `k`-th. -/
def flatFib {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (M : MeshTower n σ) (k : ℕ) (x : B × (Fin k → ℝ)) : Set ℝ :=
  {a | M.Mem (k + 1) (x.1, Fin.snoc x.2 a)}

/-- **Bounded images in flattened coordinates**: the images of the fibres under the fibre maps
are bounded, with infimum and supremum continuous on the stage. -/
def IsFlatBdd {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (M : MeshTower n σ) (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) : Prop :=
  ∀ k, (∀ x, BddBelow (ψ k x '' M.flatFib k x) ∧ BddAbove (ψ k x '' M.flatFib k x)) ∧
    Continuous (fun x : {x : B × (Fin k → ℝ) // M.Mem k x} ↦ sInf (ψ k x.1 '' M.flatFib k x.1)) ∧
    Continuous (fun x : {x : B × (Fin k → ℝ) // M.Mem k x} ↦ sSup (ψ k x.1 '' M.flatFib k x.1))

lemma flatFib_cons_zero {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (F : MeshFamily σ) (T : MeshTower n F.tot) (x : B × (Fin 0 → ℝ)) :
    flatFib (n := n + 1) (σ := σ) ⟨F, T⟩ 0 x = F.supp x.1 := by
  ext a
  change (∃ h : (x.1, Fin.snoc (α := fun _ ↦ ℝ) x.2 a 0) ∈ F.total, _) ↔ _
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, mem_zero _ _⟩⟩

lemma flatFib_cons_succ {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (F : MeshFamily σ) (T : MeshTower n F.tot) (k : ℕ) (q : F.total) (u : Fin k → ℝ) :
    flatFib (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (q.1.1, Fin.cons q.1.2 u) =
      T.flatFib k (q, u) := by
  ext a
  simp only [flatFib, mem_ofPred_eq]
  rw [← Fin.cons_snoc_eq_snoc_cons, mem_cons]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨q.2, h⟩⟩

theorem isFlatBdd_shift {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (F : MeshFamily σ) (T : MeshTower n F.tot) (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ)
    (h : IsFlatBdd (n := n + 1) (σ := σ) ⟨F, T⟩ ψ) : T.IsFlatBdd (shiftψ F ψ) := by
  intro k
  have hset : ∀ x : F.total × (Fin k → ℝ), shiftψ F ψ k x '' T.flatFib k x =
      ψ (k + 1) (x.1.1.1, Fin.cons x.1.1.2 x.2) ''
        flatFib (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (x.1.1.1, Fin.cons x.1.1.2 x.2) := by
    intro x
    rw [flatFib_cons_succ]
    rfl
  have c₁ : Continuous fun x : {x : F.total × (Fin k → ℝ) // T.Mem k x} ↦ x.1.1.1 :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  have hι : Continuous fun x : {x : F.total × (Fin k → ℝ) // T.Mem k x} ↦
      (⟨(x.1.1.1.1, Fin.cons x.1.1.1.2 x.1.2), (mem_cons F T k _ _ _).2 ⟨x.1.1.2, x.2⟩⟩ :
        {x : B × (Fin (k + 1) → ℝ) // Mem (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) x}) :=
    (c₁.fst.prodMk (Continuous.finCons c₁.snd
      (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [hset]; exact (h (k + 1)).1 _
  · refine ((h (k + 1)).2.1.comp hι).congr fun x ↦ ?_
    simp only [comp_apply]
    rw [hset]
  · refine ((h (k + 1)).2.2.comp hι).congr fun x ↦ ?_
    simp only [comp_apply]
    rw [hset]

theorem isBddFramed_of_isFlatBdd : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) →
    M.IsFramed ψ → M.IsFlatBdd ψ → M.IsBddFramed ψ
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, B, _, _, _, ⟨F, T⟩, ψ, hfr, h => by
    have hset : ∀ b : B, (fun b ↦ ψ 0 (b, Fin.elim0)) b '' F.supp b =
        ψ 0 (b, Fin.elim0) '' flatFib (n := _ + 1) (σ := _) ⟨F, T⟩ 0 (b, Fin.elim0) := by
      intro b
      rw [flatFib_cons_zero]
    have hι : Continuous fun b : B ↦
        (⟨(b, Fin.elim0), mem_zero _ _⟩ :
          {x : B × (Fin 0 → ℝ) // Mem (n := _ + 1) (σ := _) ⟨F, T⟩ 0 x}) :=
      (continuous_id.prodMk continuous_const).subtype_mk _
    refine ⟨⟨hfr.1, fun b ↦ ?_, fun b ↦ ?_, ?_, ?_⟩, isBddFramed_of_isFlatBdd T _ hfr.2
      (isFlatBdd_shift F T ψ h)⟩
    · rw [MeshFamily.imFib, hset]; exact ((h 0).1 _).1
    · rw [MeshFamily.imFib, hset]; exact ((h 0).1 _).2
    · refine ((h 0).2.1.comp hι).congr fun b ↦ ?_
      simp only [comp_apply, MeshFamily.pushLo, MeshFamily.imFib]
      rw [hset]
    · refine ((h 0).2.2.comp hι).congr fun b ↦ ?_
      simp only [comp_apply, MeshFamily.pushHi, MeshFamily.imFib]
      rw [hset]

/-! ### The bounds of the stages of a tower -/

open Classical in
/-- The lower bound of the fibre of the `(k+1)`-st stage over a point of the `k`-th. -/
def loAt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → (k : ℕ) → B × (Fin k → ℝ) → ℝ
  | 0, _, _, _, _, _, _, _ => 0
  | _ + 1, _, _, _, _, ⟨F, _⟩, 0, x => F.lo x.1
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, x =>
    if h : (x.1, x.2 0) ∈ F.total then loAt T k (⟨(x.1, x.2 0), h⟩, Fin.tail x.2) else 0

open Classical in
/-- The upper bound of the fibre of the `(k+1)`-st stage over a point of the `k`-th. -/
def hiAt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → (k : ℕ) → B × (Fin k → ℝ) → ℝ
  | 0, _, _, _, _, _, _, _ => 0
  | _ + 1, _, _, _, _, ⟨F, _⟩, 0, x => F.hi x.1
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, x =>
    if h : (x.1, x.2 0) ∈ F.total then hiAt T k (⟨(x.1, x.2 0), h⟩, Fin.tail x.2) else 0

lemma flatFib_cons_succ_of_not {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} (F : MeshFamily σ) (T : MeshTower n F.tot) (k : ℕ) (b : B) (y : ℝ)
    (u : Fin k → ℝ) (h : (b, y) ∉ F.total) :
    flatFib (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (b, Fin.cons y u) = ∅ := by
  ext a
  simp only [flatFib, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rw [← Fin.cons_snoc_eq_snoc_cons, mem_cons]
  exact fun ⟨h', _⟩ ↦ h h'

/-- The fibres of the stages are bounded. -/
theorem bdd_flatFib : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x : B × (Fin k → ℝ)) →
    BddBelow (M.flatFib k x) ∧ BddAbove (M.flatFib k x)
  | 0, _, _, _, _, M, k, x => by
    have : M.flatFib k x = ∅ := eq_empty_of_forall_notMem fun _ h ↦ h
    rw [this]; exact ⟨bddBelow_empty, bddAbove_empty⟩
  | _ + 1, _, _, _, _, ⟨F, T⟩, 0, x => by
    rw [flatFib_cons_zero]; exact ⟨(F.fib x.1).bddBelow, (F.fib x.1).bddAbove⟩
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, x => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    by_cases h : (b, y) ∈ F.total
    · rw [show ((b, Fin.cons y w) : _ × (Fin (k + 1) → ℝ)) =
        ((⟨(b, y), h⟩ : F.total).1.1, Fin.cons (⟨(b, y), h⟩ : F.total).1.2 w) from rfl,
        flatFib_cons_succ]
      exact bdd_flatFib T k _
    · rw [flatFib_cons_succ_of_not F T k b y w h]; exact ⟨bddBelow_empty, bddAbove_empty⟩

/-- Below the top, the fibres of the stages have infimum `loAt` and supremum `hiAt`. -/
theorem csInf_flatFib : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → k < n → (x : B × (Fin k → ℝ)) → M.Mem k x →
    sInf (M.flatFib k x) = M.loAt k x ∧ sSup (M.flatFib k x) = M.hiAt k x
  | 0, _, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, _, ⟨F, T⟩, 0, _, x, _ => by
    rw [flatFib_cons_zero]; exact ⟨F.csInf_supp x.1, F.csSup_supp x.1⟩
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, hk, x, hx => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨h, hT⟩ := (mem_cons F T k b y w).1 hx
    rw [show ((b, Fin.cons y w) : _ × (Fin (k + 1) → ℝ)) =
      ((⟨(b, y), h⟩ : F.total).1.1, Fin.cons (⟨(b, y), h⟩ : F.total).1.2 w) from rfl,
      flatFib_cons_succ]
    have e₁ : loAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) =
        T.loAt k (⟨(b, y), h⟩, w) := by
      simp only [loAt, Fin.cons_zero, Fin.tail_cons, h, ↓reduceDIte]
    have e₂ : hiAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) =
        T.hiAt k (⟨(b, y), h⟩, w) := by
      simp only [hiAt, Fin.cons_zero, Fin.tail_cons, h, ↓reduceDIte]
    change _ = loAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) ∧
      _ = hiAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w)
    rw [e₁, e₂]
    exact csInf_flatFib T k (by omega) _ hT

/-- On a bundle tower, the bounds of the stages are continuous. -/
theorem continuous_loAt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → M.IsBundleTower → (k : ℕ) →
    Continuous (fun x : {x : B × (Fin k → ℝ) // M.Mem k x} ↦ M.loAt k x.1) ∧
      Continuous (fun x : {x : B × (Fin k → ℝ) // M.Mem k x} ↦ M.hiAt k x.1)
  | 0, _, _, _, _, _, _, _ => ⟨continuous_const, continuous_const⟩
  | _ + 1, _, _, _, _, ⟨F, T⟩, hM, 0 =>
    ⟨hM.1.continuous_lo.comp (continuous_fst.comp continuous_subtypeVal),
      hM.1.continuous_hi.comp (continuous_fst.comp continuous_subtypeVal)⟩
  | _ + 1, B, _, _, _, ⟨F, T⟩, hM, k + 1 => by
    have c₁ : Continuous fun x : {x : B × (Fin (k + 1) → ℝ) //
        Mem (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) x} ↦ x.1 := continuous_subtypeVal
    have hι : Continuous fun x : {x : B × (Fin (k + 1) → ℝ) //
        Mem (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) x} ↦
        (⟨(⟨(x.1.1, x.1.2 0), x.2.1⟩, Fin.tail x.1.2), x.2.2⟩ :
          {y : F.total × (Fin k → ℝ) // T.Mem k y}) :=
      (((c₁.fst.prodMk ((continuous_apply 0).comp c₁.snd)).subtype_mk _).prodMk
        ((continuous_pi fun i ↦ continuous_apply _).comp c₁.snd)).subtype_mk _
    obtain ⟨h₁, h₂⟩ := continuous_loAt T hM.2 k
    refine ⟨(h₁.comp hι).congr fun x ↦ ?_, (h₂.comp hι).congr fun x ↦ ?_⟩
    · simp only [comp_apply, loAt, x.2.1, ↓reduceDIte]
    · simp only [comp_apply, hiAt, x.2.1, ↓reduceDIte]

end MeshTower


/-! ### Transport of `n`-meshes -/

namespace NMesh

open MeshTower

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- The fibre of the `(k+1)`-st stage support over a point of the `k`-th. -/
def wfib (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (k : ℕ) (hk : k < n) (v : Fin k → ℝ) :
    Set ℝ :=
  {a | Fin.snoc v a ∈ W ⟨k + 1, by omega⟩}

/-- **Bounded fibres with continuous bounds**: the fibres of each stage support over the previous
one are bounded, with infimum and supremum continuous on the previous stage. -/
def FibBdd (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) : Prop :=
  ∀ (k : ℕ) (hk : k < n),
    (∀ v : Fin k → ℝ, v ∈ W ⟨k, by omega⟩ → BddBelow (wfib W k hk v) ∧ BddAbove (wfib W k hk v)) ∧
      ContinuousOn (fun v ↦ sInf (wfib W k hk v)) (W ⟨k, by omega⟩) ∧
      ContinuousOn (fun v ↦ sSup (wfib W k hk v)) (W ⟨k, by omega⟩)

/-- **Supports of meshes have bounded fibres with continuous bounds.** -/
theorem fibBdd_of_mem {N : NMesh n} (hN : N.IsBundleTower)
    (hNW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k) : FibBdd W := by
  intro k hk
  have hset : ∀ v, wfib W k hk v = N.flatFib k ((), v) := fun v ↦ by
    ext a
    exact (hNW ⟨k + 1, by omega⟩ _).symm
  have hι : Continuous fun v : W ⟨k, by omega⟩ ↦
      (⟨((), v.1), (hNW ⟨k, by omega⟩ v.1).2 v.2⟩ : {x : PUnit.{1} × (Fin k → ℝ) // N.Mem k x}) :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  obtain ⟨h₁, h₂⟩ := continuous_loAt N hN k
  refine ⟨fun v _ ↦ by rw [hset]; exact bdd_flatFib N k _, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (h₁.comp hι).congr fun v ↦ ?_
    simp only [comp_apply, domRestrict_apply, hset]
    exact ((csInf_flatFib N k hk _ ((hNW ⟨k, by omega⟩ v.1).2 v.2)).1).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (h₂.comp hι).congr fun v ↦ ?_
    simp only [comp_apply, domRestrict_apply, hset]
    exact ((csInf_flatFib N k hk _ ((hNW ⟨k, by omega⟩ v.1).2 v.2)).2).symm

/-- The image of a fibre under a framed homeomorphism is the fibre over the image. -/
lemma image_flatFib {M : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (E : FramedHomeo Z W) (k : ℕ) (hk : k < n) (u : Z ⟨k, by omega⟩) :
    E.ψ k ((), u.1) '' M.flatFib k ((), u.1) = wfib W k hk (E.e ⟨k, by omega⟩ u).1 := by
  have hZ := projClosed_of_mem hMZ
  ext a'
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hz : Fin.snoc u.1 a ∈ Z ⟨k + 1, by omega⟩ := (hMZ ⟨k + 1, by omega⟩ _).1 ha
    have e₁ := E.ψ_apply hk _ hz
    simp only [Fin.init_snoc, Fin.snoc_last] at e₁
    have hi : Fin.init (Fin.snoc u.1 a : Fin (k + 1) → ℝ) ∈ Z ⟨k, by omega⟩ := by
      rw [Fin.init_snoc]; exact u.2
    have e₂ := E.framed k hk ⟨_, hz⟩ hi
    have hu : (⟨Fin.init (Fin.snoc u.1 a : Fin (k + 1) → ℝ), hi⟩ : Z ⟨k, by omega⟩) = u :=
      Subtype.ext (by simp only [Fin.init_snoc])
    rw [hu] at e₂
    change Fin.snoc (E.e ⟨k, by omega⟩ u).1 (E.ψ k ((), u.1) a) ∈ W ⟨k + 1, by omega⟩
    rw [e₁, ← e₂, Fin.snoc_init_self]
    exact (E.e ⟨k + 1, by omega⟩ ⟨_, hz⟩).2
  · intro ha'
    set w : W ⟨k + 1, by omega⟩ := ⟨_, ha'⟩
    set z := (E.e ⟨k + 1, by omega⟩).symm w
    have hi : Fin.init z.1 ∈ Z ⟨k, by omega⟩ := hZ k hk z.1 z.2
    have e₂ := E.framed k hk z hi
    simp only [z, Homeomorph.apply_symm_apply, w, Fin.init_snoc] at e₂
    have hu : (⟨Fin.init z.1, hi⟩ : Z ⟨k, by omega⟩) = u :=
      (E.e ⟨k, by omega⟩).injective (Subtype.ext e₂.symm)
    have hzu : z.1 = Fin.snoc u.1 (z.1 (Fin.last k)) := by
      rw [← congrArg Subtype.val hu, Fin.snoc_init_self]
    refine ⟨z.1 (Fin.last k), ?_, ?_⟩
    · change M.Mem (k + 1) ((), Fin.snoc u.1 (z.1 (Fin.last k)))
      rw [← hzu]
      exact (hMZ ⟨k + 1, by omega⟩ _).2 z.2
    · have e₁ := E.ψ_apply hk z.1 z.2
      have : u.1 = Fin.init z.1 := (congrArg Subtype.val hu).symm
      rw [this, e₁]
      simp only [Subtype.coe_eta, z, Homeomorph.apply_symm_apply, w, Fin.snoc_last]

lemma flatFib_eq_empty {M : NMesh n} {k : ℕ} (x : PUnit.{1} × (Fin k → ℝ)) (h : ¬ M.Mem k x) :
    M.flatFib k x = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha ↦ h ?_
  exact (M.mem_iff_exists_snoc (Nat.lt_of_succ_le (Mem.le ha)) x.1 x.2).2 ⟨a, ha⟩

lemma isFlatBdd_ψ {M : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (E : FramedHomeo Z W) (hW : FibBdd W) : M.IsFlatBdd E.ψ := by
  intro k
  by_cases hk : k < n
  · have hm : ∀ x : PUnit.{1} × (Fin k → ℝ), M.Mem k x ↔ x.2 ∈ Z ⟨k, by omega⟩ :=
      fun x ↦ hMZ ⟨k, by omega⟩ x.2
    have hset : ∀ x : {x : PUnit.{1} × (Fin k → ℝ) // M.Mem k x},
        E.ψ k x.1 '' M.flatFib k x.1 =
          wfib W k hk (E.e ⟨k, by omega⟩ ⟨x.1.2, (hm _).1 x.2⟩).1 :=
      fun x ↦ image_flatFib hMZ E k hk ⟨x.1.2, (hm _).1 x.2⟩
    have hc : Continuous fun x : {x : PUnit.{1} × (Fin k → ℝ) // M.Mem k x} ↦
        (E.e ⟨k, by omega⟩ ⟨x.1.2, (hm _).1 x.2⟩).1 :=
      continuous_subtypeVal.comp ((E.e _).continuous.comp
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))
    refine ⟨fun x ↦ ?_, ?_, ?_⟩
    · by_cases hx : M.Mem k x
      · rw [hset ⟨x, hx⟩]; exact (hW k hk).1 _ (E.e _ _).2
      · rw [flatFib_eq_empty x hx, image_empty]; exact ⟨bddBelow_empty, bddAbove_empty⟩
    · refine ((hW k hk).2.1.comp_continuous hc fun x ↦ (E.e _ _).2).congr fun x ↦ ?_
      simp only [comp_apply, hset]
    · refine ((hW k hk).2.2.comp_continuous hc fun x ↦ (E.e _ _).2).congr fun x ↦ ?_
      simp only [comp_apply, hset]
  · have hemp : ∀ x : PUnit.{1} × (Fin k → ℝ), M.flatFib k x = ∅ := fun x ↦
      eq_empty_of_forall_notMem fun a ha ↦ hk (Nat.lt_of_succ_le (Mem.le ha))
    refine ⟨fun x ↦ ?_, ?_, ?_⟩
    · rw [hemp, image_empty]; exact ⟨bddBelow_empty, bddAbove_empty⟩
    · exact continuous_const.congr fun x ↦ by rw [hemp, image_empty]
    · exact continuous_const.congr fun x ↦ by rw [hemp, image_empty]

/-- **Pushforward of `n`-meshes along framed homeomorphisms** (the transport of meshes in the
proof of DD arXiv Lemma 5.29): an `n`-mesh with stagewise support `Z` pushes forward along a
framed homeomorphism `Z ≅ W`, onto supports with bounded fibres and continuous fibre bounds, to an
`n`-mesh with support `W` whose strata in every stage are the images of the strata.  Open meshes
push forward to open meshes. -/
theorem exists_pushTower {M : NMesh n} (hM : M.IsBundleTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (E : FramedHomeo Z W) (hW : FibBdd W) :
    ∃ N : NMesh n, N.IsBundleTower ∧ (M.IsOpenTower → N.IsOpenTower) ∧
      (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k) ∧
      ∀ k : Fin (n + 1),
        N.stageSetoid k (W k) = Setoid.congrEquiv (E.e k).toEquiv (M.stageSetoid k (Z k)) := by
  have hZ := projClosed_of_mem hMZ
  have hψ := isBddFramed_of_isFlatBdd M E.ψ (isFramed_of_isFlatFramed M E.ψ (isFlatFramed_ψ hMZ E))
    (isFlatBdd_ψ hMZ E hW)
  have hfr : ∀ (k : Fin (n + 1)) (v : Z k), frameMap E.ψ k ((), v.1) = ((), (E.e k v).1) :=
    fun k v ↦ FramedHomeo.frameMap_ψ hZ k (Nat.lt_succ_iff.1 k.2) v.1 v.2
  set N := pushTower M hM E.ψ hψ
  have hNW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k := by
    intro k w
    constructor
    · intro h
      obtain ⟨⟨_, v⟩, hv, he⟩ := exists_of_mem_pushTower M hM E.ψ hψ k _ h
      have hv' := (hMZ k v).1 hv
      rw [hfr k ⟨v, hv'⟩] at he
      obtain rfl : (E.e k ⟨v, hv'⟩).1 = w := congrArg Prod.snd he
      exact (E.e k ⟨v, hv'⟩).2
    · intro hw
      set v := (E.e k).symm ⟨w, hw⟩
      have := mem_pushTower_of_mem M hM E.ψ hψ k ((), v.1) ((hMZ k v.1).2 v.2)
      rwa [hfr k v, Homeomorph.apply_symm_apply] at this
  refine ⟨N, isBundleTower_pushTower M hM E.ψ hψ, fun hO ↦ isOpenTower_pushTower M hM hO E.ψ hψ,
    hNW, fun k ↦ Setoid.ext fun a c ↦ ?_⟩
  change NMesh.stageSetoid N k (W k) a c ↔
    M.stageSetoid k (Z k) ((E.e k).symm a) ((E.e k).symm c)
  rw [stageSetoid_iff (fun v hv ↦ (hNW k v).2 hv), stageSetoid_iff (fun v hv ↦ (hMZ k v).2 hv)]
  have ha := hfr k ((E.e k).symm a)
  have hc := hfr k ((E.e k).symm c)
  rw [Homeomorph.apply_symm_apply] at ha hc
  rw [← ha, ← hc]
  exact rel_pushTower M hM E.ψ hψ k _ _ ((hMZ k _).2 ((E.e k).symm a).2)
    ((hMZ k _).2 ((E.e k).symm c).2)

/-- Open towers are bundle towers. -/
theorem _root_.FCT.Mesh.MeshTower.IsOpenTower.isBundleTower : {n : ℕ} → {B : Type u} →
    [TopologicalSpace B] → {S : Type v} → {σ : B → S} → {M : MeshTower n σ} → M.IsOpenTower →
    M.IsBundleTower
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, _⟩, ⟨hF, hT⟩ => ⟨hF.1, hT.isBundleTower⟩

/-- The towers of partitions of the stages `Z` given by the `n`-meshes with support `Z` refining
`f`, which are open when `o` holds (DD arXiv Def 5.26). -/
def refiningMeshesIf (o : Prop) (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) : Set (∀ k : Fin (n + 1), Setoid (Z k)) :=
  {r | ∃ M : NMesh n, M.IsBundleTower ∧ (o → M.IsOpenTower) ∧
    (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) ∧
    (∀ k, r k = M.stageSetoid k (Z k)) ∧ r (Fin.last n) ≤ Setoid.ker f}

/-- The partitions given by the refining `n`-meshes. -/
abbrev refiningNMeshes (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) : Set (∀ k : Fin (n + 1), Setoid (Z k)) :=
  refiningMeshesIf False Z f

/-- The partitions given by the refining open `n`-meshes. -/
abbrev refiningOpenMeshes (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) : Set (∀ k : Fin (n + 1), Setoid (Z k)) :=
  refiningMeshesIf True Z f

lemma fibBdd_of_mem_refiningMeshesIf {o : Prop} {I : Type*} {f : Z (Fin.last n) → I}
    {r : ∀ k, Setoid (Z k)} (hr : r ∈ refiningMeshesIf o Z f) : FibBdd Z := by
  obtain ⟨M, hM, -, hMZ, -⟩ := hr
  exact fibBdd_of_mem hM hMZ

/-- **Framed homeomorphisms carry refining meshes to refining meshes**, between supports of
meshes. -/
theorem image_refiningMeshesIf (o : Prop) {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hZb : FibBdd Z) (hWb : FibBdd W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) :
    piSetoidCongr (fun k ↦ (E.e k).toEquiv) '' refiningMeshesIf o Z f =
      refiningMeshesIf o W g := by
  have hgf : ∀ w w', g w = g w' ↔ f ((E.e _).symm w) = f ((E.e _).symm w') := fun w w' ↦ by
    rw [hfg]; simp
  ext s
  constructor
  · rintro ⟨r, ⟨M, hM, hMo, hMZ, hr, hrf⟩, rfl⟩
    obtain ⟨N, hN, hNo, hNW, hNs⟩ := exists_pushTower hM hMZ E hWb
    refine ⟨N, hN, fun ho ↦ hNo (hMo ho), hNW, fun k ↦ ?_, ?_⟩
    · change Setoid.congrEquiv _ (r k) = _
      rw [hr, hNs]
    · change Setoid.congrEquiv _ (r (Fin.last n)) ≤ _
      rw [← congrEquiv_ker_of_iff (E.e _).toEquiv hfg]
      exact (Setoid.congrEquiv _).monotone hrf
  · rintro ⟨N, hN, hNo, hNW, hs, hsg⟩
    obtain ⟨M, hM, hMo, hMZ, hMs⟩ := exists_pushTower hN hNW (E.symm hZ) hZb
    refine ⟨fun k ↦ M.stageSetoid k (Z k), ⟨M, hM, fun ho ↦ hMo (hNo ho), hMZ, fun _ ↦ rfl, ?_⟩,
      ?_⟩
    · change M.stageSetoid _ (Z (Fin.last n)) ≤ _
      rw [hMs, ← congrEquiv_ker_of_iff ((E.symm hZ).e _).toEquiv hgf]
      exact (Setoid.congrEquiv _).monotone (hs _ ▸ hsg)
    · funext k
      change Setoid.congrEquiv _ (M.stageSetoid k (Z k)) = s k
      rw [hMs, hs]
      ext a c
      change (N.stageSetoid k (W k)) ((E.e k) ((E.e k).symm a)) ((E.e k) ((E.e k).symm c)) ↔ _
      simp

/-- **Framed homeomorphisms preserve coarsest refining meshes** (DD arXiv Lemma 5.29): a framed
homeomorphism of stagewise supports carrying the strata of `f` to the strata of `g` carries the
coarsest refining `n`-mesh of `f` to that of `g`.  With `o` true, this is the statement for open
meshes; with `o` false, for all meshes. -/
theorem coarsest_meshIf_transport_framed (o : Prop) {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) {m : ∀ k, Setoid (Z k)}
    {m' : ∀ k, Setoid (W k)} (hm : IsCoarsest (refiningMeshesIf o Z f) m)
    (hm' : IsCoarsest (refiningMeshesIf o W g) m') :
    piSetoidCongr (fun k ↦ (E.e k).toEquiv) m = m' := by
  obtain ⟨M, -, -, hMZ, -⟩ := hm.mem
  exact hm.map_eq hm' _ (image_refiningMeshesIf o E (projClosed_of_mem hMZ)
    (fibBdd_of_mem_refiningMeshesIf hm.mem) (fibBdd_of_mem_refiningMeshesIf hm'.mem) hfg)

/-- **Framed homeomorphisms preserve coarsest refining open meshes** (DD arXiv Lemma 5.29, open
meshes). -/
theorem coarsest_openMesh_transport_framed {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) {m : ∀ k, Setoid (Z k)}
    {m' : ∀ k, Setoid (W k)} (hm : IsCoarsest (refiningOpenMeshes Z f) m)
    (hm' : IsCoarsest (refiningOpenMeshes W g) m') :
    piSetoidCongr (fun k ↦ (E.e k).toEquiv) m = m' :=
  coarsest_meshIf_transport_framed True E hfg hm hm'

/-- **Framed homeomorphisms preserve coarsest refining meshes** (DD arXiv Lemma 5.29). -/
theorem coarsest_mesh_transport_framed {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) {m : ∀ k, Setoid (Z k)}
    {m' : ∀ k, Setoid (W k)} (hm : IsCoarsest (refiningNMeshes Z f) m)
    (hm' : IsCoarsest (refiningNMeshes W g) m') :
    piSetoidCongr (fun k ↦ (E.e k).toEquiv) m = m' :=
  coarsest_meshIf_transport_framed False E hfg hm hm'

end NMesh

end FCT.Mesh
