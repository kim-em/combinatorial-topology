module

public import FCT.Coarsening.PLCyl
public import FCT.Coarsening.JoinMesh
public import FCT.Coarsening.UnibranchStages

/-!
# Section towers are meshes

A building block for the flat framed Hauptvermutung (Dorn–Douglas, *Framed combinatorial
topology*, arXiv:2112.14700, Cor 5.6) in every dimension: the positions relative to a section
tower (`PLTower.SecTower`) whose sections are in the same order over points of the same position
are the strata of an `n`-mesh.  So, if positions determine the labels of `f`, they refine the
coarsest refining mesh of `f` (DD arXiv Def 5.26, Thm 5.27).

* `PLSecMesh.vals`, `PLSecMesh.hgt`: the values of finitely many functions at a point, and the
  height of a real number relative to them (as for the fibre of a 1-mesh with these cuts).
  **`PLSecMesh.cnt_eq_iff_hgt_eq`**: for two families in the same weak order, equal counts
  (`PLTower.cnt`) are equal heights.
* `PLSecMesh.SecGood`, **`PLSecMesh.secFam`**: finitely many continuous functions
  `g 0 ≤ g j ≤ g N` on a stratified space, in the same order over each stratum, are the cuts of a
  closed family of 1-meshes between `g 0` and `g N`.  **`PLSecMesh.isBundle_secFam`**: it is a
  1-mesh bundle.  A cut sheet lies on the graph of a fixed `g j`, whose closure is the graph over
  the closure, so entrance paths out of it stay on that graph.
* `PLSecMesh.secTower`: the tower of such families, from flat data at each level;
  **`PLSecMesh.isBundleTower_secTower`**, `PLSecMesh.mem_snoc_secTower`,
  `PLSecMesh.rel_snoc_secTower`.
* **`PLSecMesh.mem_refiningNMeshes`**: for a section tower with the sections in the same order
  over points of the same position and positions determining the labels of `f`, the partitions
  into positions are the stage partitions of a refining `n`-mesh.
  **`PLSecMesh.rel_of_pc_eq`**: points of the same position lie in the same stratum of the
  coarsest refining mesh.  **`PLSecMesh.exists_secTower_coarsest`** combines this with
  `PLCyl.exists_secTower_of_isPLStrat`.
* `PLSecMesh.IsFibPt m k hk x t`: `t` is the only point of the fibre over `x` in its part of
  `m` (the 0-dimensional fibre cells).  **`PLSecMesh.exists_eq_of_isFibPt`**: the fibre points of
  the coarsest refining mesh are section values (an open gap between section values has a single
  position).
* `MeshFamily.forall_height_eq_iff`, `PLSecMesh.IsoPt`, **`PLSecMesh.isoPt_congr`**: in any mesh
  tower, being isolated in the fibre within the stratum is constant on strata.  Hence
  **`PLSecMesh.isFibPt_iff_of_pc_eq`**: whether a section value is a fibre point of the coarsest
  refining mesh depends only on the position of the base point.
-/

@[expose] public section

noncomputable section

open Set Function

namespace FCT.Mesh.PLSecMesh

open PLTower MeshTower

/-! ### Heights relative to finitely many values -/

/-- The values `h 0, …, h N`. -/
def vals (h : ℕ → ℝ) (N : ℕ) : Finset ℝ := (Finset.range (N + 1)).image h

open Classical in
/-- The height of `t` relative to the values `h 0, …, h N`: twice the number of values below,
plus one if `t` is a value (the height of `t` in a 1-mesh with these cuts). -/
def hgt (h : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℕ := 2 * rk (vals h N) t + if t ∈ vals h N then 1 else 0

/-- Two families are in the same weak order at the indices `0, …, N`. -/
def Pat (h h' : ℕ → ℝ) (N : ℕ) : Prop := ∀ i ≤ N, ∀ j ≤ N, (h i ≤ h j ↔ h' i ≤ h' j)

variable {h h' : ℕ → ℝ} {N : ℕ}

lemma mem_vals {t : ℝ} : t ∈ vals h N ↔ ∃ i ≤ N, h i = t := by
  simp [vals]

lemma val_mem_vals {i : ℕ} (hi : i ≤ N) : h i ∈ vals h N := mem_vals.2 ⟨i, hi, rfl⟩

lemma Pat.eq_iff (hp : Pat h h' N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    h i = h j ↔ h' i = h' j := by
  rw [le_antisymm_iff, le_antisymm_iff, hp i hi j hj, hp j hj i hi]

lemma Pat.lt_iff (hp : Pat h h' N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    h i < h j ↔ h' i < h' j := by
  rw [← not_le, ← not_le, hp j hj i hi]

lemma Pat.symm (hp : Pat h h' N) : Pat h' h N := fun i hi j hj ↦ (hp i hi j hj).symm

lemma card_image_eq (hp : Pat h h' N) :
    ∀ A : Finset ℕ, A ⊆ Finset.range (N + 1) → (A.image h).card = (A.image h').card := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    intro hA
    have haN : a ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hA (Finset.mem_insert_self _ _)))
    have hA' : A ⊆ Finset.range (N + 1) := (Finset.subset_insert _ _).trans hA
    have hmem : h a ∈ A.image h ↔ h' a ∈ A.image h' := by
      simp only [Finset.mem_image]
      refine ⟨fun ⟨i, hi, e⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, e⟩ ↦ ⟨i, hi, ?_⟩⟩
      · have hiN := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hA' hi))
        exact (hp.eq_iff hiN haN).1 e
      · have hiN := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hA' hi))
        exact (hp.eq_iff hiN haN).2 e
    rw [Finset.image_insert, Finset.image_insert]
    by_cases h₁ : h a ∈ A.image h
    · rw [Finset.insert_eq_of_mem h₁, Finset.insert_eq_of_mem (hmem.1 h₁), ih hA']
    · rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem (mt hmem.2 h₁), ih hA']

lemma card_vals_eq (hp : Pat h h' N) : (vals h N).card = (vals h' N).card :=
  card_image_eq hp _ subset_rfl

lemma rk_vals (t : ℝ) :
    rk (vals h N) t = (((Finset.range (N + 1)).filter fun i ↦ h i < t).image h).card := by
  unfold rk vals
  rw [Finset.filter_image]

lemma rk_eq (hp : Pat h h' N) {i : ℕ} (hi : i ≤ N) :
    rk (vals h N) (h i) = rk (vals h' N) (h' i) := by
  rw [rk_vals, rk_vals]
  have : ((Finset.range (N + 1)).filter fun j ↦ h j < h i) =
      ((Finset.range (N + 1)).filter fun j ↦ h' j < h' i) :=
    Finset.filter_congr fun j hj ↦ hp.lt_iff (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hi
  rw [this]
  exact card_image_eq hp _ (Finset.filter_subset _ _)

lemma hgt_val {i : ℕ} (hi : i ≤ N) : hgt h N (h i) = 2 * rk (vals h N) (h i) + 1 := by
  simp [hgt, val_mem_vals hi]

lemma hgt_val_eq (hp : Pat h h' N) {i : ℕ} (hi : i ≤ N) : hgt h N (h i) = hgt h' N (h' i) := by
  rw [hgt_val hi, hgt_val hi, rk_eq hp hi]

/-- A real number with the height of a value is that value. -/
lemma eq_of_hgt_eq {t c : ℝ} (hc : c ∈ vals h N) (he : hgt h N t = hgt h N c) : t = c := by
  have ht : t ∈ vals h N := by
    by_contra ht
    simp only [hgt, ht, hc, ite_false, ite_true] at he
    omega
  simp only [hgt, ht, hc, ite_true] at he
  exact eq_of_rk_eq ht hc (by omega)

lemma lt_iff_rk {s : Finset ℝ} {c t : ℝ} (hc : c ∈ s) : c < t ↔ rk s c < rk s t :=
  ⟨rk_lt_rk hc, fun h ↦ by
    by_contra h'
    exact (rk_mono (not_lt.1 h')).not_gt h⟩

lemma le_iff_rk {s : Finset ℝ} {c t : ℝ} (hc : c ∈ s) :
    c ≤ t ↔ rk s c < rk s t ∨ (t ∈ s ∧ rk s c = rk s t) := by
  constructor
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact Or.inl ((lt_iff_rk hc).1 h)
    · exact Or.inr ⟨hc, rfl⟩
  · rintro (h | ⟨ht, h⟩)
    · exact ((lt_iff_rk hc).2 h).le
    · exact (eq_of_rk_eq hc ht h).le

/-- **Counts and heights**: for two families in the same weak order, two reals have the same
counts of values below them exactly when they have the same height. -/
theorem cnt_eq_iff_hgt_eq (hp : Pat h h' N) {t t' : ℝ} :
    cnt h N t = cnt h' N t' ↔ hgt h N t = hgt h' N t' := by
  classical
  have hrk : ∀ i ≤ N, rk (vals h N) (h i) = rk (vals h' N) (h' i) := fun i hi ↦ rk_eq hp hi
  constructor
  · intro hc
    simp only [cnt, Prod.mk.injEq] at hc
    have hlt := PLCyl.filter_eq_of_card (p := (· < t)) (q := (· < t'))
      (fun a b hab hb ↦ hab.trans_lt hb) (fun a b hab hb ↦ hab.trans_lt hb) hp hc.1
    have hle := PLCyl.filter_eq_of_card (p := (· ≤ t)) (q := (· ≤ t'))
      (fun a b hab hb ↦ hab.trans hb) (fun a b hab hb ↦ hab.trans hb) hp hc.2
    have hr : rk (vals h N) t = rk (vals h' N) t' := by
      rw [rk_vals, rk_vals]
      have : ((Finset.range (N + 1)).filter fun i ↦ h i < t) =
          ((Finset.range (N + 1)).filter fun i ↦ h' i < t') :=
        Finset.filter_congr fun j hj ↦ hlt j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      rw [this]
      exact card_image_eq hp _ (Finset.filter_subset _ _)
    have hm : t ∈ vals h N ↔ t' ∈ vals h' N := by
      rw [mem_vals, mem_vals]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i, hi, le_antisymm ((hle i hi).1 le_rfl) (not_lt.1 fun h' ↦ ?_)⟩
        exact lt_irrefl _ ((hlt i hi).2 h')
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i, hi, le_antisymm ((hle i hi).2 le_rfl) (not_lt.1 fun h' ↦ ?_)⟩
        exact lt_irrefl _ ((hlt i hi).1 h')
    unfold hgt
    rw [hr]
    by_cases ht : t ∈ vals h N
    · simp [ht, hm.1 ht]
    · simp [ht, mt hm.2 ht]
  · intro he
    have hr : rk (vals h N) t = rk (vals h' N) t' ∧ (t ∈ vals h N ↔ t' ∈ vals h' N) := by
      unfold hgt at he
      by_cases ht : t ∈ vals h N <;> by_cases ht' : t' ∈ vals h' N <;>
        simp only [ht, ht', ite_true, ite_false] at he <;>
        first
        | exact ⟨by omega, iff_of_true ht ht'⟩
        | exact ⟨by omega, iff_of_false ht ht'⟩
        | omega
    have hlt : ∀ i ≤ N, (h i < t ↔ h' i < t') := fun i hi ↦ by
      rw [lt_iff_rk (val_mem_vals hi), lt_iff_rk (val_mem_vals hi), hrk i hi, hr.1]
    have hle : ∀ i ≤ N, (h i ≤ t ↔ h' i ≤ t') := fun i hi ↦ by
      rw [le_iff_rk (val_mem_vals hi), le_iff_rk (val_mem_vals hi), hrk i hi, hr.1, hr.2]
    unfold cnt
    rw [Finset.filter_congr fun j hj ↦ hlt j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
      Finset.filter_congr fun j hj ↦ hle j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

/-! ### The family of 1-meshes cut out by finitely many sections -/

section Fam

variable {B : Type*} [TopologicalSpace B] {S : Type*} (σ : B → S) (g : ℕ → B → ℝ) (N : ℕ)

/-- Finitely many continuous sections `g 0 ≤ g j ≤ g N`, in the same weak order over each
stratum of the base. -/
structure SecGood : Prop where
  le0 : ∀ b, ∀ j ≤ N, g 0 b ≤ g j b
  leN : ∀ b, ∀ j ≤ N, g j b ≤ g N b
  pat : ∀ b b', σ b = σ b' → Pat (fun j ↦ g j b) (fun j ↦ g j b') N
  cont : ∀ j ≤ N, Continuous (g j)

/-- The values of the sections over `b`. -/
abbrev valsAt (b : B) : Finset ℝ := vals (fun j ↦ g j b) N

open Classical in
/-- The number of distinct section values over a stratum. -/
def ncutOf (s : S) : ℕ := if hs : ∃ b, σ b = s then (valsAt g N hs.choose).card else 0

variable {σ g N}

lemma ncutOf_eq (hg : SecGood σ g N) (b : B) : ncutOf σ g N (σ b) = (valsAt g N b).card := by
  have hs : ∃ b', σ b' = σ b := ⟨b, rfl⟩
  rw [ncutOf, dite_eq_left_of_eq_true (eq_true hs)]
  exact card_vals_eq (hg.pat _ _ hs.choose_spec)

lemma rk_valsAt_zero (hg : SecGood σ g N) (b : B) : rk (valsAt g N b) (g 0 b) = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc ↦ not_lt.2 ?_)
  obtain ⟨j, hj, rfl⟩ := mem_vals.1 hc
  exact hg.le0 b j hj

lemma rk_valsAt_N (hg : SecGood σ g N) (b : B) :
    rk (valsAt g N b) (g N b) = (valsAt g N b).card - 1 := by
  classical
  have : (valsAt g N b).filter (· < g N b) = (valsAt g N b).erase (g N b) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hc, hlt⟩; exact ⟨hlt.ne, hc⟩
    · rintro ⟨hne, hc⟩
      obtain ⟨j, hj, rfl⟩ := mem_vals.1 hc
      exact ⟨hc, (hg.leN b j hj).lt_of_ne hne⟩
  unfold rk
  rw [this, Finset.card_erase_of_mem (val_mem_vals le_rfl)]

variable (σ g N) in
/-- **The family cut out by finitely many sections**: closed fibres `[g 0 b, g N b]`, with the
distinct values of the sections as cuts. -/
def secFam (hg : SecGood σ g N) : MeshFamily σ where
  lo := g 0
  hi := g N
  loClosed _ := True
  hiClosed _ := True
  ncut := ncutOf σ g N
  cut _ i b := nth (valsAt g N b) i
  lo_le_hi b := hg.le0 b N le_rfl
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt b _ _ hij hj := nth_lt hij (by rwa [ncutOf_eq hg] at hj)
  cut_mem b i hi := by
    rw [ncutOf_eq hg] at hi
    obtain ⟨j, hj, he⟩ := mem_vals.1 (nth_spec hi).1
    rw [← he]
    exact ⟨(hg.le0 b j hj).lt_or_eq.imp_right fun e ↦ ⟨trivial, e.symm⟩,
      (hg.leN b j hj).lt_or_eq.imp_right fun e ↦ ⟨trivial, e⟩⟩
  lo_cut b _ := by
    rw [ncutOf_eq hg]
    refine ⟨Finset.card_pos.2 ⟨_, val_mem_vals (Nat.zero_le N)⟩, ?_⟩
    show nth (valsAt g N b) 0 = g 0 b
    have := nth_eq (val_mem_vals (h := fun j ↦ g j b) (Nat.zero_le N))
    rwa [rk_valsAt_zero hg b] at this
  hi_cut b _ := by
    rw [ncutOf_eq hg]
    refine ⟨Finset.card_pos.2 ⟨_, val_mem_vals (Nat.zero_le N)⟩, ?_⟩
    show nth (valsAt g N b) _ = g N b
    have := nth_eq (val_mem_vals (h := fun j ↦ g j b) (le_refl N))
    rwa [rk_valsAt_N hg b] at this
  continuousOn_lo _ := (hg.cont 0 (Nat.zero_le N)).continuousOn
  continuousOn_hi _ := (hg.cont N le_rfl).continuousOn
  continuousOn_cut s i hi := by
    by_cases hs : ∃ b, σ b = s
    · obtain ⟨b₀, rfl⟩ := hs
      rw [ncutOf_eq hg] at hi
      obtain ⟨j, hj, he⟩ := mem_vals.1 (nth_spec hi).1
      have hrk : rk (valsAt g N b₀) (g j b₀) = i := by rw [he]; exact (nth_spec hi).2
      refine (hg.cont j hj).continuousOn.congr fun b hb ↦ ?_
      have hp := hg.pat b₀ b hb.symm
      show nth (valsAt g N b) i = g j b
      rw [← hrk, rk_eq hp hj]
      exact nth_eq (val_mem_vals hj)
    · intro b hb
      exact absurd ⟨b, hb⟩ hs

variable (hg : SecGood σ g N)

lemma mem_total_secFam {p : B × ℝ} :
    p ∈ (secFam σ g N hg).total ↔ g 0 p.1 ≤ p.2 ∧ p.2 ≤ g N p.1 := by
  change ((g 0 p.1 < p.2 ∨ (True ∧ p.2 = g 0 p.1)) ∧ (p.2 < g N p.1 ∨ (True ∧ p.2 = g N p.1))) ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.elim le_of_lt fun h ↦ h.2.ge, h₂.elim le_of_lt fun h ↦ h.2.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.lt_or_eq.imp_right fun e ↦ ⟨trivial, e.symm⟩,
      h₂.lt_or_eq.imp_right fun e ↦ ⟨trivial, e⟩⟩

lemma cutSet_secFam (b : B) : (secFam σ g N hg).cutSet b = valsAt g N b := by
  ext c
  rw [MeshFamily.mem_cutSet, mem_iff_exists_nth]
  change (∃ i < ncutOf σ g N (σ b), _) ↔ _
  rw [ncutOf_eq hg]
  exact Iff.rfl

lemma height_secFam (b : B) (y : ℝ) :
    (secFam σ g N hg).height b y = hgt (fun j ↦ g j b) N y := by
  unfold MeshFamily.height hgt
  rw [cutSet_secFam]
  congr 2
  change ((Finset.range (ncutOf σ g N (σ b))).filter fun i ↦ nth (valsAt g N b) i < y).card = _
  rw [ncutOf_eq hg]
  exact card_nth_lt _ y

lemma tot_secFam (p : (secFam σ g N hg).total) :
    (secFam σ g N hg).tot p = (σ p.1.1, hgt (fun j ↦ g j p.1.1) N p.1.2) :=
  Prod.ext rfl (height_secFam hg _ _)

/-- **Families cut out by sections are 1-mesh bundles.** -/
theorem isBundle_secFam : (secFam σ g N hg).IsBundle := by
  set F := secFam σ g N hg
  -- the graph of a section, in the total space
  have hmem : ∀ j ≤ N, ∀ b, (b, g j b) ∈ F.total := fun j hj b ↦
    (mem_total_secFam hg).2 ⟨hg.le0 b j hj, hg.leN b j hj⟩
  let gr : ∀ j ≤ N, B → F.total := fun j hj b ↦ ⟨(b, g j b), hmem j hj b⟩
  have hgr : ∀ j (hj : j ≤ N), Continuous (gr j hj) := fun j hj ↦
    (continuous_id.prodMk (hg.cont j hj)).subtype_mk _
  have htot : ∀ j (hj : j ≤ N) b, F.tot (gr j hj b) = (σ b, hgt (fun i ↦ g i b) N (g j b)) :=
    fun j hj b ↦ tot_secFam hg _
  -- the sheet of a section depends only on the stratum
  have hsheet : ∀ j (hj : j ≤ N) b b', σ b = σ b' → F.tot (gr j hj b) = F.tot (gr j hj b') := by
    intro j hj b b' hbb'
    rw [htot j hj, htot j hj, hbb', hgt_val_eq (hg.pat b b' hbb') hj]
  -- the sheet of a section lies on its graph
  have hon : ∀ j (hj : j ≤ N) b (q : F.total), F.tot q = F.tot (gr j hj b) →
      q.1.2 = g j q.1.1 := by
    intro j hj b q hq
    rw [tot_secFam, htot j hj, Prod.mk.injEq] at hq
    have hq' := hsheet j hj _ _ hq.1
    rw [htot j hj, htot j hj, Prod.mk.injEq] at hq'
    exact eq_of_hgt_eq (val_mem_vals hj) (hq.2.trans hq'.2.symm)
  have hsing : ∀ j (hj : j ≤ N) b, F.IsSing (F.tot (gr j hj b)) := by
    intro j hj b
    refine ⟨rk (valsAt g N b) (g j b), ?_, ?_⟩
    · rw [htot j hj]
      change _ < ncutOf σ g N (σ b)
      rw [ncutOf_eq hg]
      exact rk_lt_card (val_mem_vals hj)
    · rw [htot j hj]
      exact hgt_val hj
  refine ⟨hg.cont 0 (Nat.zero_le N), hg.cont N le_rfl, ?_⟩
  intro r s hrs p hp hps
  -- `p` lies on the graph of some section
  have hpc : p.1.2 ∈ valsAt g N p.1.1 := by
    rw [← cutSet_secFam hg]; exact (F.isSing_tot_iff p).1 hps
  obtain ⟨j, hj, hpj⟩ := mem_vals.1 hpc
  have hpgr : p = gr j hj p.1.1 := Subtype.ext (Prod.ext rfl hpj.symm)
  -- existence: lift the entrance path along the graph
  have hex : ∀ s', Entr σ r s' → ∃ b, σ b = s' ∧ Entr F.tot (F.tot p) (F.tot (gr j hj b)) := by
    intro s' h
    induction h with
    | refl => exact ⟨p.1.1, hp, by rw [← hpgr]; exact .refl⟩
    | tail _ hac ih =>
      obtain ⟨b, hb, he⟩ := ih
      obtain ⟨b', hb'cl, hb'⟩ := hac
      refine ⟨b', hb', he.tail ⟨gr j hj b', ?_, rfl⟩⟩
      refine map_mem_closure (hgr j hj) hb'cl fun b'' hb'' ↦ ?_
      exact hsheet j hj b'' b (hb''.trans hb.symm)
  obtain ⟨b, hb, hentr⟩ := hex s hrs
  refine ⟨F.tot (gr j hj b), ⟨by rw [htot j hj]; exact hb, hentr, hsing j hj b⟩, fun v hv hpv ↦ ?_⟩
  -- uniqueness: entrance paths out of the sheet stay on the graph
  have hstay : ∀ w, Entr F.tot (F.tot p) w → ∃ b', w = F.tot (gr j hj b') := by
    intro w h
    induction h with
    | refl => exact ⟨p.1.1, by rw [← hpgr]⟩
    | tail _ hac ih =>
      obtain ⟨b', rfl⟩ := ih
      obtain ⟨q, hqcl, rfl⟩ := hac
      refine ⟨q.1.1, congrArg F.tot (Subtype.ext (Prod.ext rfl ?_))⟩
      have hcl : IsClosed {q : F.total | q.1.2 = g j q.1.1} :=
        isClosed_eq (continuous_snd.comp continuous_subtypeVal)
          ((hg.cont j hj).comp (continuous_fst.comp continuous_subtypeVal))
      exact closure_minimal (fun q' hq' ↦ hon j hj b' q' hq') hcl hqcl
  obtain ⟨b', rfl⟩ := hstay v hpv
  refine hsheet j hj b' b ?_
  have := hv
  rw [htot j hj] at this
  exact this.trans hb.symm

open Classical in
/-- The family of the sections when they are good, and a constant family otherwise. -/
def famOf (σ : B → S) (g : ℕ → B → ℝ) (N : ℕ) : MeshFamily σ :=
  if hg : SecGood σ g N then secFam σ g N hg
  else secFam σ (fun _ _ ↦ 0) 0
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ ↦ Iff.rfl,
      fun _ _ ↦ continuous_const⟩

lemma famOf_eq : famOf σ g N = secFam σ g N hg := by
  unfold famOf
  exact dite_eq_left_of_eq_true (eq_true hg)

include hg in
lemma mem_total_famOf {p : B × ℝ} :
    p ∈ (famOf σ g N).total ↔ g 0 p.1 ≤ p.2 ∧ p.2 ≤ g N p.1 := by
  rw [famOf_eq hg]; exact mem_total_secFam hg

include hg in
lemma tot_famOf (p : (famOf σ g N).total) :
    (famOf σ g N).tot p = (σ p.1.1, hgt (fun j ↦ g j p.1.1) N p.1.2) := by
  have : ∀ (F : MeshFamily σ), F = secFam σ g N hg → ∀ p : F.total,
      F.tot p = (σ p.1.1, hgt (fun j ↦ g j p.1.1) N p.1.2) := by
    rintro _ rfl p; exact tot_secFam hg p
  exact this _ (famOf_eq hg) p

end Fam

/-! ### Towers of section families -/

section Tower

universe u v

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- The sections of the first level, as functions on the base. -/
def baseG (g : (k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ) : ℕ → B → ℝ := fun j b ↦ g 0 j (b, Fin.elim0)

/-- The sections of the higher levels, over the total space of the first family. -/
def shiftG (F : MeshFamily σ) (g : (k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ) :
    (k : ℕ) → ℕ → F.total × (Fin k → ℝ) → ℝ :=
  fun k j x ↦ g (k + 1) j (x.1.1.1, Fin.cons x.1.1.2 x.2)

/-- **The tower of section families**: at the level `k`, the family cut out by the sections
`g k 0, …, g k (N k)` over the `k`-th stage (when they are good). -/
def secTower : (m : ℕ) → {B : Type u} → [TopologicalSpace B] → {S : Type v} → (σ : B → S) →
    ((k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ) → (ℕ → ℕ) → MeshTower m σ
  | 0, _, _, _, _, _, _ => PUnit.unit
  | m + 1, _, _, _, σ, g, N =>
    ⟨famOf σ (baseG g) (N 0), secTower m (famOf σ (baseG g) (N 0)).tot
      (shiftG (famOf σ (baseG g) (N 0)) g) (fun k ↦ N (k + 1))⟩

/-- The sections at the level `k` are good over the `k`-th stage of `T`: between the lowest and
the highest, in the same weak order over each stratum, and continuous. -/
def GoodAt {m : ℕ} (T : MeshTower m σ) (g : (k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ) (N : ℕ → ℕ)
    (k : ℕ) : Prop :=
  (∀ x, T.Mem k x → ∀ j ≤ N k, g k 0 x ≤ g k j x ∧ g k j x ≤ g k (N k) x) ∧
  (∀ x y, T.Rel k x y → Pat (fun j ↦ g k j x) (fun j ↦ g k j y) (N k)) ∧
  (∀ j ≤ N k, Continuous fun x : {x // T.Mem k x} ↦ g k j x.1)

variable {g : (k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ} {N : ℕ → ℕ}

lemma GoodAt.secGood {m : ℕ} {T : MeshTower m σ} (h : GoodAt T g N 0) :
    SecGood σ (baseG g) (N 0) where
  le0 b j hj := (h.1 (b, Fin.elim0) (mem_zero _ _) j hj).1
  leN b j hj := (h.1 (b, Fin.elim0) (mem_zero _ _) j hj).2
  pat b b' hbb' := h.2.1 (b, Fin.elim0) (b', Fin.elim0) ((rel_zero _ _ _).2 hbb')
  cont j hj := (h.2.2 j hj).comp ((continuous_id.prodMk continuous_const).subtype_mk
    fun b ↦ mem_zero T (b, Fin.elim0))

lemma GoodAt.succ {m k : ℕ} {F : MeshFamily σ} {T : MeshTower m F.tot}
    (h : GoodAt (m := m + 1) (σ := σ) ⟨F, T⟩ g N (k + 1)) :
    GoodAt T (shiftG F g) (fun k ↦ N (k + 1)) k := by
  have c₁ : Continuous fun x : {x : F.total × (Fin k → ℝ) // T.Mem k x} ↦ x.1.1.1 :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  have hι : Continuous fun x : {x : F.total × (Fin k → ℝ) // T.Mem k x} ↦
      (⟨(x.1.1.1.1, Fin.cons x.1.1.1.2 x.1.2), (mem_cons F T k _ _ _).2 ⟨x.1.1.2, x.2⟩⟩ :
        {x : B × (Fin (k + 1) → ℝ) // Mem (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) x}) :=
    (c₁.fst.prodMk (Continuous.finCons c₁.snd
      (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
  refine ⟨fun x hx j hj ↦ h.1 _ ((mem_cons F T k _ _ _).2 ⟨x.1.2, hx⟩) j hj,
    fun x y hxy ↦ h.2.1 _ _ ((rel_cons F T k _ _ _ _ _ _).2 ⟨x.1.2, y.1.2, hxy⟩),
    fun j hj ↦ (h.2.2 j hj).comp hι⟩

/-- **Towers of good section families are bundle towers.** -/
theorem isBundleTower_secTower : (m : ℕ) → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    (σ : B → S) → (g : (k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ) → (N : ℕ → ℕ) →
    (∀ k < m, GoodAt (secTower m σ g N) g N k) → (secTower m σ g N).IsBundleTower
  | 0, _, _, _, _, _, _, _ => trivial
  | m + 1, _, _, _, σ, g, N, h => by
    have hg := GoodAt.secGood (h 0 (Nat.succ_pos m))
    refine ⟨?_, isBundleTower_secTower m _ _ _ fun k hk ↦ GoodAt.succ (h (k + 1) (by omega))⟩
    show (famOf σ (baseG g) (N 0)).IsBundle
    rw [famOf_eq hg]
    exact isBundle_secFam hg

lemma snoc_elim0 (t : ℝ) :
    (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) t : Fin 1 → ℝ) = Fin.cons t Fin.elim0 :=
  funext fun i ↦ by
    rw [Fin.fin_one_eq_zero i]
    rfl

/-- **The stages of a tower of section families**: the `(k+1)`-st stage is the region between the
lowest and the highest section over the `k`-th. -/
theorem mem_snoc_secTower : (m : ℕ) → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    (σ : B → S) → (g : (k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ) → (N : ℕ → ℕ) → (k : ℕ) → k < m →
    (∀ j ≤ k, GoodAt (secTower m σ g N) g N j) → ∀ (b : B) (v : Fin k → ℝ) (t : ℝ),
    ((secTower m σ g N).Mem (k + 1) (b, Fin.snoc v t) ↔
      (secTower m σ g N).Mem k (b, v) ∧ g k 0 (b, v) ≤ t ∧ t ≤ g k (N k) (b, v))
  | 0, _, _, _, _, _, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | m + 1, _, _, _, σ, g, N, 0, _, h, b, v, t => by
    have hg := GoodAt.secGood (h 0 le_rfl)
    obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
    rw [snoc_elim0]
    constructor
    · rintro ⟨h₁, -⟩
      exact ⟨mem_zero _ _, (mem_total_famOf hg).1 h₁⟩
    · rintro ⟨-, h₁⟩
      exact ⟨(mem_total_famOf hg).2 h₁, mem_zero _ _⟩
  | m + 1, _, _, _, σ, g, N, k + 1, hk, h, b, v, t => by
    obtain ⟨y, w, rfl⟩ : ∃ y w, v = Fin.cons y w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    rw [← Fin.cons_snoc_eq_snoc_cons]
    have IH := fun q ↦ mem_snoc_secTower m (famOf σ (baseG g) (N 0)).tot
      (shiftG (famOf σ (baseG g) (N 0)) g) (fun k ↦ N (k + 1)) k (by omega)
      (fun j hj ↦ GoodAt.succ (h (j + 1) (by omega))) q w t
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁, ((IH _).1 h₂).1⟩, ((IH _).1 h₂).2⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨h₁, (IH _).2 ⟨h₂, h₃⟩⟩

/-- **The strata of a tower of section families**: two points of the `(k+1)`-st stage are in the
same stratum exactly when their projections are, and they have the same height relative to the
sections. -/
theorem rel_snoc_secTower : (m : ℕ) → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    (σ : B → S) → (g : (k : ℕ) → ℕ → B × (Fin k → ℝ) → ℝ) → (N : ℕ → ℕ) → (k : ℕ) → k < m →
    (∀ j ≤ k, GoodAt (secTower m σ g N) g N j) → ∀ (b b' : B) (v v' : Fin k → ℝ) (t t' : ℝ),
    (secTower m σ g N).Mem (k + 1) (b, Fin.snoc v t) →
    (secTower m σ g N).Mem (k + 1) (b', Fin.snoc v' t') →
    ((secTower m σ g N).Rel (k + 1) (b, Fin.snoc v t) (b', Fin.snoc v' t') ↔
      (secTower m σ g N).Rel k (b, v) (b', v') ∧
        hgt (fun j ↦ g k j (b, v)) (N k) t = hgt (fun j ↦ g k j (b', v')) (N k) t')
  | 0, _, _, _, _, _, _, _, hk, _, _, _, _, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | m + 1, _, _, _, σ, g, N, 0, _, h, b, b', v, v', t, t', hx, hy => by
    have hg := GoodAt.secGood (h 0 le_rfl)
    obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : v' = Fin.elim0 := Subsingleton.elim _ _
    rw [snoc_elim0] at hx hy ⊢
    obtain ⟨h₁, -⟩ := hx
    obtain ⟨h₁', -⟩ := hy
    rw [rel_zero]
    constructor
    · rintro ⟨_, _, hr⟩
      rw [rel_zero, tot_famOf hg, tot_famOf hg, Prod.mk.injEq] at hr
      exact hr
    · rintro ⟨e₁, e₂⟩
      refine ⟨h₁, h₁', (rel_zero _ _ _).2 ?_⟩
      rw [tot_famOf hg, tot_famOf hg]
      exact Prod.ext e₁ e₂
  | m + 1, _, _, _, σ, g, N, k + 1, hk, h, b, b', v, v', t, t', hx, hy => by
    obtain ⟨y, w, rfl⟩ : ∃ y w, v = Fin.cons y w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    obtain ⟨y', w', rfl⟩ : ∃ y w, v' = Fin.cons y w :=
      ⟨v' 0, Fin.tail v', (Fin.cons_self_tail v').symm⟩
    rw [← Fin.cons_snoc_eq_snoc_cons y w t] at hx ⊢
    rw [← Fin.cons_snoc_eq_snoc_cons y' w' t'] at hy ⊢
    obtain ⟨h₁, h₂⟩ := hx
    obtain ⟨h₁', h₂'⟩ := hy
    have IH := rel_snoc_secTower m (famOf σ (baseG g) (N 0)).tot
      (shiftG (famOf σ (baseG g) (N 0)) g) (fun k ↦ N (k + 1)) k (by omega)
      (fun j hj ↦ GoodAt.succ (h (j + 1) (by omega))) ⟨(b, y), h₁⟩ ⟨(b', y'), h₁'⟩ w w' t t' h₂ h₂'
    constructor
    · rintro ⟨_, _, hr⟩
      obtain ⟨hr, he⟩ := IH.1 hr
      exact ⟨⟨h₁, h₁', hr⟩, he⟩
    · rintro ⟨⟨_, _, hr⟩, he⟩
      exact ⟨h₁, h₁', IH.2 ⟨hr, he⟩⟩

end Tower

/-! ### Isolated fibre points of meshes -/

section Iso

universe u v

/-- In the fibre of a family of 1-meshes, a point is the only point of its height exactly when it
is a cut. -/
lemma _root_.FCT.Mesh.MeshFamily.forall_height_eq_iff {B : Type*} [TopologicalSpace B]
    {S : Type*} {σ : B → S} (F : MeshFamily σ) {b : B} {t : ℝ} (ht : t ∈ F.supp b) :
    (∀ s ∈ F.supp b, F.height b s = F.height b t → s = t) ↔ t ∈ F.cutSet b := by
  classical
  constructor
  · intro hiso
    by_contra hc
    have hth : t < F.hi b := by
      rcases ht.2 with h | ⟨hcl, rfl⟩
      · exact h
      · obtain ⟨hpos, hcut⟩ := F.hi_cut b hcl
        exact absurd (F.mem_cutSet.2 ⟨_, Nat.sub_lt hpos one_pos, hcut⟩) hc
    set C := insert (F.hi b) ((F.cutSet b).filter (t < ·))
    have hC : C.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
    have htm : t < C.min' hC := by
      rcases Finset.mem_insert.1 (C.min'_mem hC) with h | h
      · rw [h]; exact hth
      · exact (Finset.mem_filter.1 h).2
    have hmc : ∀ c ∈ F.cutSet b, t < c → C.min' hC ≤ c := fun c hc htc ↦
      C.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, htc⟩))
    have hmh : C.min' hC ≤ F.hi b := C.min'_le _ (Finset.mem_insert_self _ _)
    set s := (t + C.min' hC) / 2
    have hts : t < s := by simp only [s]; linarith
    have hsm : s < C.min' hC := by simp only [s]; linarith
    have hss : s ∈ F.supp b := ⟨Or.inl ((F.lo_le_of_mem ht).trans_lt hts), Or.inl (by linarith)⟩
    have hsc : s ∉ F.cutSet b := fun h ↦ (hmc s h hts).not_gt hsm
    have hbelow : F.below b s = F.below b t := by
      unfold MeshFamily.below
      congr 1
      refine Finset.filter_congr fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦ h.trans hts⟩
      by_contra h'
      have hcm : F.cut (σ b) i b ∈ F.cutSet b := F.mem_cutSet.2 ⟨i, Finset.mem_range.1 hi, rfl⟩
      have hne : F.cut (σ b) i b ≠ t := fun e ↦ hc (e ▸ hcm)
      exact (hmc _ hcm ((not_lt.1 h').lt_of_ne hne.symm)).not_gt (h.trans hsm)
    have := hiso s hss (by rw [F.height_even_of_notMem hsc, F.height_even_of_notMem hc, hbelow])
    exact hts.ne' this
  · intro hc s _ hs
    obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 hc
    exact (F.height_eq_odd_iff.1 (hs.trans (F.height_eq_odd_iff.2 ⟨hi, rfl⟩))).2

/-- `t` is an isolated point of the fibre over `x` within its stratum of the `(k+1)`-st stage. -/
def IsoPt {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (M : MeshTower n σ) (k : ℕ) (x : B × (Fin k → ℝ)) (t : ℝ) : Prop :=
  ∀ s, M.Rel (k + 1) (x.1, Fin.snoc x.2 s) (x.1, Fin.snoc x.2 t) → s = t

/-- **Isolated fibre points are constant on strata**: of two points in the same stratum of a
stage, one is isolated in its fibre within the stratum exactly when the other is (the singular
strata of a 1-mesh fibre are its points, the regular ones open intervals). -/
theorem isoPt_congr : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x z : B × (Fin k → ℝ)) → (t t' : ℝ) →
    M.Rel (k + 1) (x.1, Fin.snoc x.2 t) (z.1, Fin.snoc z.2 t') →
    (IsoPt M k x t ↔ IsoPt M k z t')
  | 0, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, 0, x, z, t, t', h => by
    obtain ⟨b, e⟩ := x
    obtain ⟨b', e'⟩ := z
    obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : e' = Fin.elim0 := Subsingleton.elim _ _
    simp only [IsoPt, snoc_elim0] at h ⊢
    obtain ⟨hx, hz, h⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 h
    rw [rel_zero] at h
    -- isolation over a base point is being a cut
    have key : ∀ (c : B) (a : ℝ) (ha : (c, a) ∈ F.total),
        (∀ s, Rel (n := _ + 1) (σ := σ) ⟨F, T⟩ 1 (c, Fin.cons s Fin.elim0)
          (c, Fin.cons a Fin.elim0) → s = a) ↔ a ∈ F.cutSet c := by
      intro c a ha
      rw [← F.forall_height_eq_iff ha]
      refine ⟨fun H s hs hsa ↦ H s ((rel_cons F T 0 _ _ _ _ _ _).2 ⟨hs, ha, ?_⟩), fun H s hs ↦ ?_⟩
      · rw [rel_zero]; exact Prod.ext rfl hsa
      · obtain ⟨hs', _, hr⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 hs
        rw [rel_zero] at hr
        exact H s hs' (congrArg Prod.snd hr)
    rw [key b t hx, key b' t' hz]
    have hh := congrArg Prod.snd h
    change F.height b t = F.height b' t' at hh
    unfold MeshFamily.height at hh
    by_cases h₁ : t ∈ F.cutSet b <;> by_cases h₂ : t' ∈ F.cutSet b' <;>
      simp only [h₁, h₂, ite_true, ite_false] at hh <;>
      first | exact iff_of_true h₁ h₂ | exact iff_of_false h₁ h₂ | omega
  | _ + 1, B, _, _, σ, ⟨F, T⟩, k + 1, x, z, t, t', h => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    simp only [IsoPt] at h ⊢
    rw [← Fin.cons_snoc_eq_snoc_cons y w t, ← Fin.cons_snoc_eq_snoc_cons y' w' t'] at h
    obtain ⟨hx, hz, h⟩ := (rel_cons F T (k + 1) _ _ _ _ _ _).1 h
    have e : ∀ (c : B) (a : ℝ) (u : Fin k → ℝ) (r : ℝ) (ha : (c, a) ∈ F.total),
        (∀ s, Rel (n := _ + 1) (σ := σ) ⟨F, T⟩ (k + 2) (c, Fin.snoc (Fin.cons a u) s)
          (c, Fin.snoc (Fin.cons a u) r) → s = r) ↔
        IsoPt T k (⟨(c, a), ha⟩, u) r := by
      intro c a u r ha
      refine forall_congr' fun s ↦ ?_
      rw [← Fin.cons_snoc_eq_snoc_cons a u s, ← Fin.cons_snoc_eq_snoc_cons a u r]
      exact imp_congr_left ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨ha, ha, hr⟩⟩
    rw [e b y w t hx, e b' y' w' t' hz]
    exact isoPt_congr T k _ _ t t' h

end Iso

/-! ### Section towers are meshes -/

section Sec

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {N : ℕ → ℕ} (T : SecTower n Z N)

/-- The sections of a section tower, as flat data over the point. -/
def flatG : (k : ℕ) → ℕ → PUnit.{1} × (Fin k → ℝ) → ℝ := fun k j x ↦ T.σ k j x.2

/-- **The mesh of a section tower**: at each level the family cut out by the sections. -/
abbrev mesh : NMesh n := secTower n pointStrat.{0, 0} (flatG T) N

/-- The sections are in the same order over points of the same position. -/
def SameOrder : Prop :=
  ∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
    y ∈ Z ⟨k, by omega⟩ → pc T.σ N k x = pc T.σ N k y →
      ∀ i ≤ N k, ∀ j ≤ N k, (T.σ k i x ≤ T.σ k j x ↔ T.σ k i y ≤ T.σ k j y)

variable {T}

lemma sec_le {k : ℕ} (hk : k < n) {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N k) : T.σ k i x ≤ T.σ k j x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (T.mono k hk j (by omega) x hx)

lemma goodAt_mesh (hT : SameOrder T) {k : ℕ} (hk : k < n)
    (hmem : ∀ v, (mesh T).Mem k ((), v) ↔ v ∈ Z ⟨k, by omega⟩)
    (hrel : ∀ v w : Fin k → ℝ, v ∈ Z ⟨k, by omega⟩ → w ∈ Z ⟨k, by omega⟩ →
      ((mesh T).Rel k ((), v) ((), w) ↔ pc T.σ N k v = pc T.σ N k w)) :
    GoodAt (mesh T) (flatG T) N k := by
  refine ⟨fun x hx j hj ↦ ?_, fun x y hxy ↦ ?_, fun j hj ↦ ?_⟩
  · have hx' := (hmem x.2).1 hx
    exact ⟨sec_le hk hx' (Nat.zero_le j) hj, sec_le hk hx' hj le_rfl⟩
  · have hx' := (hmem x.2).1 hxy.mem.1
    have hy' := (hmem y.2).1 hxy.mem.2
    exact hT k hk x.2 hx' y.2 hy' ((hrel x.2 y.2 hx' hy').1 hxy)
  · exact (T.pl k hk j hj).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtypeVal) fun x ↦ (hmem x.1.2).1 x.2

/-- **The stages and strata of the mesh of a section tower**: its `k`-th stage is `Z k`, and two
points of `Z k` are in the same stratum exactly when they have the same position. -/
theorem mesh_stage (hT : SameOrder T) : ∀ k, (hk : k ≤ n) → ∀ j, (hj : j ≤ k) →
    (∀ v, (mesh T).Mem j ((), v) ↔ v ∈ Z ⟨j, by omega⟩) ∧
    ∀ v w : Fin j → ℝ, v ∈ Z ⟨j, by omega⟩ → w ∈ Z ⟨j, by omega⟩ →
      ((mesh T).Rel j ((), v) ((), w) ↔ pc T.σ N j v = pc T.σ N j w)
  | 0, _, j, hj => by
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact ⟨fun v ↦ iff_of_true (mem_zero _ _) (T.zero v),
      fun v w _ _ ↦ iff_of_true ((rel_zero _ _ _).2 rfl) rfl⟩
  | k + 1, hk, j, hj => by
    have IH := mesh_stage hT k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_iff.2 hj) with hj | rfl
    · exact IH j (by omega)
    have hgood : ∀ i ≤ k, GoodAt (mesh T) (flatG T) N i := fun i hi ↦
      goodAt_mesh hT (by omega) (IH i hi).1 (IH i hi).2
    have hmem : ∀ v : Fin (k + 1) → ℝ, (mesh T).Mem (k + 1) ((), v) ↔ v ∈ Z ⟨k + 1, by omega⟩ := by
      intro v
      rw [T.supp k (by omega) v, ← (IH k le_rfl).1]
      conv_lhs => rw [← Fin.snoc_init_self v]
      exact mem_snoc_secTower n _ _ _ k (by omega) hgood () _ _
    refine ⟨hmem, fun v w hv hw ↦ ?_⟩
    have hv' := (T.supp k (by omega) v).1 hv
    have hw' := (T.supp k (by omega) w).1 hw
    have hvm := (hmem v).2 hv
    have hwm := (hmem w).2 hw
    rw [← Fin.snoc_init_self v] at hvm ⊢
    rw [← Fin.snoc_init_self w] at hwm ⊢
    rw [rel_snoc_secTower n _ _ _ k (by omega) hgood () () _ _ _ _ hvm hwm,
      (IH k le_rfl).2 _ _ hv'.1 hw'.1, pc_succ, pc_succ, Fin.init_snoc, Fin.init_snoc,
      Fin.snoc_last, Fin.snoc_last, List.cons.injEq]
    constructor
    · rintro ⟨hp, he⟩
      exact ⟨(cnt_eq_iff_hgt_eq (hT k (by omega) _ hv'.1 _ hw'.1 hp)).2 he, hp⟩
    · rintro ⟨hc, hp⟩
      exact ⟨hp, (cnt_eq_iff_hgt_eq (hT k (by omega) _ hv'.1 _ hw'.1 hp)).1 hc⟩

/-- **Positions are the strata of a refining mesh**: for a section tower whose sections are in
the same order over points of the same position, and whose positions determine the labels of
`f`, the partitions of the stages into positions are the stage partitions of an `n`-mesh with
support `Z` refining `f` (DD arXiv:2112.14700, Def 5.26). -/
theorem mem_refiningNMeshes (hT : SameOrder T) {I : Type*} {f : Z (Fin.last n) → I}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w) :
    (fun k ↦ Setoid.ker fun x : Z k ↦ pc T.σ N k x.1) ∈ NMesh.refiningNMeshes Z f := by
  have hs := fun (k : Fin (n + 1)) ↦ mesh_stage hT k (Nat.lt_succ_iff.1 k.2) k le_rfl
  refine ⟨mesh T, isBundleTower_secTower _ _ _ _ fun k hk ↦
      goodAt_mesh hT hk (hs ⟨k, by omega⟩).1 (hs ⟨k, by omega⟩).2,
    fun h ↦ h.elim, fun k v ↦ (hs k).1 v, fun k ↦ Setoid.ext fun x y ↦ ?_, fun x y h ↦ hlab x y h⟩
  change pc T.σ N k x.1 = pc T.σ N k y.1 ↔ (x = y ∨ _)
  constructor
  · exact fun h ↦ Or.inr (((hs k).2 x.1 y.1 x.2 y.2).2 h)
  · rintro (rfl | h)
    · rfl
    · exact ((hs k).2 x.1 y.1 x.2 y.2).1 h

/-- **Positions refine the coarsest refining mesh**: under the hypotheses of
`mem_refiningNMeshes`, points of a stage with the same position lie in the same stratum of the
coarsest refining mesh of `f` (DD arXiv:2112.14700, Def 5.26, Thm 5.27). -/
theorem rel_of_pc_eq (hT : SameOrder T) {I : Type*} {f : Z (Fin.last n) → I}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (NMesh.refiningNMeshes Z f) m)
    (k : Fin (n + 1)) {x y : Z k} (h : pc T.σ N k x.1 = pc T.σ N k y.1) : m k x y :=
  hm.le _ (mem_refiningNMeshes hT hlab) k h

/-- `t` is a **fibre point** of the tower of partitions `m` over `x`: the point `(x, t)` of the
`(k+1)`-st stage is the only point of its fibre in its part (the 0-dimensional fibre cells of a
mesh, DD arXiv:2112.14700, Term 4.29). -/
def IsFibPt (m : ∀ k : Fin (n + 1), Setoid (Z k)) (k : ℕ) (hk : k < n) (x : Fin k → ℝ)
    (t : ℝ) : Prop :=
  ∃ h : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩,
    ∀ (t' : ℝ) (h' : (Fin.snoc x t' : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩),
      m ⟨k + 1, by omega⟩ ⟨_, h'⟩ ⟨_, h⟩ → t' = t

/-- **The fibre points of the coarsest refining mesh are section values**: under the hypotheses of
`mem_refiningNMeshes`, a fibre point over `x` of the coarsest refining mesh of `f` is the value at
`x` of one of the sections.  Otherwise it lies in an open gap between section values, where all
points have the same position. -/
theorem exists_eq_of_isFibPt (hT : SameOrder T) {I : Type*} {f : Z (Fin.last n) → I}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (NMesh.refiningNMeshes Z f) m)
    {k : ℕ} (hk : k < n) {x : Fin k → ℝ} {t : ℝ} (ht : IsFibPt m k hk x t) :
    ∃ j ≤ N k, T.σ k j x = t := by
  classical
  obtain ⟨h, hiso⟩ := ht
  have hs := (T.supp k hk _).1 h
  rw [Fin.init_snoc, Fin.snoc_last] at hs
  by_contra hne
  simp only [not_exists, not_and] at hne
  have htN : t < T.σ k (N k) x := lt_of_le_of_ne hs.2.2 fun e ↦ hne _ le_rfl e.symm
  set A := ((Finset.range (N k + 1)).filter fun j ↦ t < T.σ k j x).image fun j ↦ T.σ k j x
  have hA : A.Nonempty := ⟨_, Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), htN⟩)⟩
  have htb : t < A.min' hA := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.1 (A.min'_mem hA)
    rw [← he]; exact (Finset.mem_filter.1 hj).2
  have hb : ∀ j ≤ N k, t < T.σ k j x → A.min' hA ≤ T.σ k j x := fun j hj htj ↦
    A.min'_le _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), htj⟩))
  set t' := (t + A.min' hA) / 2
  have htt' : t < t' := by simp only [t']; linarith
  have ht'b : t' < A.min' hA := by simp only [t']; linarith
  have h' : (Fin.snoc x t' : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := by
    rw [T.supp k hk, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hs.1, hs.2.1.trans htt'.le, ht'b.le.trans (hb _ le_rfl htN)⟩
  have hpc : pc T.σ N (k + 1) (Fin.snoc x t') = pc T.σ N (k + 1) (Fin.snoc x t) := by
    simp only [pc_succ, Fin.init_snoc, Fin.snoc_last]
    congr 1
    refine cnt_congr fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (hne j hj) with hlt | hgt
    · exact ⟨iff_of_true (hlt.trans htt') hlt, iff_of_true (hlt.trans htt').le hlt.le⟩
    · have := hb j hj hgt
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
  have := hiso t' h' (rel_of_pc_eq hT hlab hm ⟨k + 1, by omega⟩ (x := ⟨_, h'⟩) (y := ⟨_, h⟩) hpc)
  linarith

/-- Fibre points of the stage partitions of a mesh are its isolated fibre points. -/
lemma isFibPt_iff_isoPt {M : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} {t : ℝ} :
    IsFibPt (fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k)) k hk x t ↔
      (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ ∧ IsoPt M k ((), x) t := by
  constructor
  · rintro ⟨h, hiso⟩
    refine ⟨h, fun s hs ↦ hiso s ((hMZ ⟨k + 1, by omega⟩ _).1 hs.mem.1) (Or.inr hs)⟩
  · rintro ⟨h, hiso⟩
    refine ⟨h, fun s hs hr ↦ ?_⟩
    rcases hr with e | hr
    · have := congrFun (congrArg Subtype.val e) (Fin.last k)
      simpa only [Fin.snoc_last] using this
    · exact hiso s hr

/-- **Being a fibre point of the coarsest refining mesh is determined by position**: under the
hypotheses of `mem_refiningNMeshes`, over two points of the same position the value of a section is
a fibre point of the coarsest refining mesh of `f` either at both or at neither. -/
theorem isFibPt_iff_of_pc_eq (hT : SameOrder T) {I : Type*} {f : Z (Fin.last n) → I}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (NMesh.refiningNMeshes Z f) m)
    {k : ℕ} (hk : k < n) {x y : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) (hy : y ∈ Z ⟨k, by omega⟩)
    (hxy : pc T.σ N k x = pc T.σ N k y) {j : ℕ} (hj : j ≤ N k) :
    IsFibPt m k hk x (T.σ k j x) ↔ IsFibPt m k hk y (T.σ k j y) := by
  obtain ⟨M, -, -, hMZ, hmM, -⟩ := hm.mem
  obtain rfl : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k) := funext hmM
  have hp := hT k hk x hx y hy hxy
  have hmem : ∀ v : Fin k → ℝ, v ∈ Z ⟨k, by omega⟩ →
      (Fin.snoc v (T.σ k j v) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := fun v hv ↦ by
    rw [T.supp k hk, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hv, sec_le hk hv (Nat.zero_le j) hj, sec_le hk hv hj le_rfl⟩
  have hpc : pc T.σ N (k + 1) (Fin.snoc x (T.σ k j x)) =
      pc T.σ N (k + 1) (Fin.snoc y (T.σ k j y)) := by
    simp only [pc_succ, Fin.init_snoc, Fin.snoc_last, hxy]
    congr 1
    exact cnt_congr fun i hi ↦ ⟨(Pat.lt_iff (h := fun i ↦ T.σ k i x)
      (h' := fun i ↦ T.σ k i y) hp hi hj), hp i hi j hj⟩
  have hr := rel_of_pc_eq hT hlab hm ⟨k + 1, by omega⟩ (x := ⟨_, hmem x hx⟩)
    (y := ⟨_, hmem y hy⟩) hpc
  rw [isFibPt_iff_isoPt hMZ, isFibPt_iff_isoPt hMZ]
  rcases hr with e | hr
  · have e₁ := congrArg Fin.init (congrArg Subtype.val e)
    simp only [Fin.init_snoc] at e₁
    subst e₁
    exact Iff.rfl
  · exact and_congr (iff_of_true (hmem x hx) (hmem y hy)) (isoPt_congr M k _ _ _ _ hr)

end Sec

/-- **A cylindrical section tower refining the coarsest refining mesh** (a building block for
DD arXiv:2112.14700, Cor 5.6, every `n`): a piecewise linear stratification `f` of a compact
support with a refining mesh carries a section tower with tied coincidences, sections in the same
order over points of the same position, and positions determining the labels of `f` and refining
the strata of the coarsest refining mesh of `f` at every stage. -/
theorem exists_secTower_coarsest {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
    {f : Z (Fin.last n) → I} (hf : IsPLStrat f) {M : NMesh n} (hM : M.IsBundleTower)
    (hR : M.Refines Z f) (hc : ∀ k, IsCompact (Z k)) :
    ∃ (N : ℕ → ℕ) (T : SecTower n Z N), Ties T T ∧ SameOrder T ∧
      (∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w) ∧
      ∀ m : ∀ k : Fin (n + 1), Setoid (Z k), IsCoarsest (NMesh.refiningNMeshes Z f) m →
        ∀ (k : Fin (n + 1)) (x y : Z k), pc T.σ N k x.1 = pc T.σ N k y.1 → m k x y := by
  obtain ⟨N, T, hT, hord, hlab⟩ := PLCyl.exists_secTower_of_isPLStrat hf hM hR hc
  exact ⟨N, T, hT, hord, hlab, fun m hm k x y h ↦ rel_of_pc_eq hord hlab hm k h⟩

end FCT.Mesh.PLSecMesh
