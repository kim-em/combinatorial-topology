module

public import FCT.Coarsening.RelJoin

/-!
# Minimal coarsest refining 1-meshes of stratified subsets of `ℝ`

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), canonical meshes: minimal
coarsest refining meshes of embedded stratifications, for `n = 1` over the point;
`docs/ReferenceResults.md` row DD10.

A stratified subset `(W, g)` of `ℝ` is a subset `W ⊆ ℝ` with a stratification `g : W → I`.  An
open 1-mesh `F` *refines* it (`RefinesEmb`) when its support contains `W` and every stratum of
`g` is a union of strata of `F`.  It is *minimal coarsest* (`IsMinCoarsest`) when it refines
`(W, g)`, cannot be strictly coarsened to another refining 1-mesh on the same support, and has no
proper union of strata that is itself a refining open 1-mesh with the same strata.

## Main declarations

* `LocConst g c`: near `c`, the set `W` contains an interval on which `g` is constant.
* `essSet g`: the points of the closure of `W`, between two points of `W`, at which `g` is not
  locally constant.  It depends only on `(W, g)`.
* **`cutSet_eq_essSet`**: the cuts of a minimal coarsest refining 1-mesh are exactly `essSet g`.
* **`IsMinCoarsest.cutSet_eq`**: two minimal coarsest refining 1-meshes have the same cuts, so
  they are isomorphic (both are open with the same number of cuts); only their supports differ.
* **`exists_isMinCoarsest`**: a stratified subset with a refining open 1-mesh has a minimal
  coarsest one, namely any refining open 1-mesh with fewest cuts.
* Checks: `Tests.essSet_Ico` and `Tests.cutSet_of_isMinCoarsest_Ico` (the single stratum `[0, 1)`
  has minimal coarsest refining 1-meshes cut exactly at `0`), and `Tests.refinesEmb_Ico`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace FCT.Mesh

namespace MinCoarsest

/-! ### Open 1-meshes over the point -/

variable {F : MeshFamily pointStrat.{0, 0}}

/-- The fibre of a family over the point is open. -/
def IsOpenFib (F : MeshFamily pointStrat.{0, 0}) : Prop :=
  ¬ F.loClosed (pointStrat.{0, 0} PUnit.unit) ∧ ¬ F.hiClosed (pointStrat.{0, 0} PUnit.unit)

lemma IsOpenFib.supp_eq (hO : IsOpenFib F) : F.supp PUnit.unit = Ioo (F.lo PUnit.unit) (F.hi PUnit.unit) := by
  ext y
  simp only [MeshFamily.supp, mem_ofPred_eq, mem_Ioo]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.resolve_right fun h ↦ hO.1 h.1, h₂.resolve_right fun h ↦ hO.2 h.1⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨Or.inl h₁, Or.inl h₂⟩⟩

lemma IsOpenFib.lo_lt_hi (hO : IsOpenFib F) : F.lo PUnit.unit < F.hi PUnit.unit :=
  (F.lo_le_hi PUnit.unit).lt_of_ne fun h ↦ hO.1 (F.closed_of_eq PUnit.unit h).1

lemma cut_mem_supp {c : ℝ} (hc : c ∈ F.cutSet PUnit.unit) : c ∈ F.supp PUnit.unit :=
  (F.fib PUnit.unit).cut_subset hc

/-- Two points lie in the same stratum. -/
abbrev R (F : MeshFamily pointStrat.{0, 0}) (y y' : ℝ) : Prop := F.height PUnit.unit y = F.height PUnit.unit y'

lemma rel_of_le {y y' : ℝ} (hle : y ≤ y') (hy : y ∉ F.cutSet PUnit.unit) (hy' : y' ∉ F.cutSet PUnit.unit)
    (h : ∀ c ∈ F.cutSet PUnit.unit, c < y ∨ y' < c) : R F y y' :=
  (F.height_eq_height_iff_of_le PUnit.unit hle).2 (Or.inr ⟨hy, hy', h⟩)

lemma not_rel_of_mem {y y' : ℝ} (hy : y ∈ F.cutSet PUnit.unit) (hne : y ≠ y') : ¬ R F y y' := by
  rw [R, F.height_eq_height_iff]
  rintro (h | ⟨h, -⟩)
  exacts [hne h, h hy]

/-- Related distinct points are not cuts, and no cut lies between them. -/
lemma of_rel_le {y y' : ℝ} (hle : y ≤ y') (hne : y ≠ y') (h : R F y y') :
    y ∉ F.cutSet PUnit.unit ∧ y' ∉ F.cutSet PUnit.unit ∧ ∀ c ∈ F.cutSet PUnit.unit, c < y ∨ y' < c :=
  ((F.height_eq_height_iff_of_le PUnit.unit hle).1 h).resolve_left hne

/-- **Windows**: around a point of the support there is an interval in the support containing
no cut other than possibly the point. -/
lemma exists_window (hO : IsOpenFib F) {y : ℝ} (hy : y ∈ F.supp PUnit.unit) :
    ∃ η > 0, Ioo (y - η) (y + η) ⊆ F.supp PUnit.unit ∧
      ∀ c ∈ F.cutSet PUnit.unit, c ∈ Ioo (y - η) (y + η) → c = y := by
  have h₁ : ∀ᶠ z in 𝓝 y, z ∈ F.supp PUnit.unit := by
    rw [hO.supp_eq] at hy ⊢; exact isOpen_Ioo.mem_nhds hy
  have h₂ : ∀ᶠ z in 𝓝 y, ∀ c ∈ (F.cutSet PUnit.unit).erase y, z ≠ c :=
    (Finset.eventually_all _).2 fun c hc ↦ eventually_ne_nhds (Finset.ne_of_mem_erase hc).symm
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and h₂)
  refine ⟨η, hη, fun z hz ↦ (hball z (by rwa [Real.ball_eq_Ioo])).1, fun c hc hcw ↦ ?_⟩
  by_contra hne
  exact (hball c (by rwa [Real.ball_eq_Ioo])).2 c (Finset.mem_erase.2 ⟨hne, hc⟩) rfl

/-- In a window around `y`, points on one side of `y` (or all points, if `y` is not a cut) lie in
one stratum. -/
lemma rel_in_window {y η : ℝ} (hcut : ∀ c ∈ F.cutSet PUnit.unit, c ∈ Ioo (y - η) (y + η) → c = y)
    {p q : ℝ} (hp : p ∈ Ioo (y - η) (y + η)) (hq : q ∈ Ioo (y - η) (y + η)) (hpq : p ≤ q)
    (hy : y < p ∨ q < y ∨ y ∉ F.cutSet PUnit.unit) : R F p q := by
  have hnc : ∀ z ∈ Ioo (y - η) (y + η), z ≠ y ∨ y ∉ F.cutSet PUnit.unit → z ∉ F.cutSet PUnit.unit :=
    fun z hz h hc ↦ by
      have := hcut z hc hz
      subst this
      rcases h with h | h
      exacts [h rfl, h hc]
  refine rel_of_le hpq (hnc p hp ?_) (hnc q hq ?_) fun c hc ↦ ?_
  · rcases hy with h | h | h
    exacts [Or.inl h.ne', Or.inl (by linarith), Or.inr h]
  · rcases hy with h | h | h
    exacts [Or.inl (by linarith), Or.inl h.ne, Or.inr h]
  · by_contra hn
    push Not at hn
    have hcw : c ∈ Ioo (y - η) (y + η) := ⟨by linarith [hp.1], by linarith [hq.2]⟩
    have := hcut c hc hcw
    subst this
    rcases hy with h | h | h
    · linarith
    · linarith
    · exact h hc

/-! ### Open 1-meshes with given cuts -/

/-- The open 1-mesh on `(a, b)` with cuts `C`. -/
def openMesh (a b : ℝ) (hab : a < b) (C : Finset ℝ) (hC : ∀ c ∈ C, c ∈ Ioo a b) : Mesh1 where
  supp := Ioo a b
  cut := C
  ordConnected := ordConnected_Ioo
  nonempty := nonempty_Ioo.2 hab
  bddBelow := bddBelow_Ioo
  bddAbove := bddAbove_Ioo
  cut_subset c hc := hC c hc
  isLeast_mem x hx := by
    have := hx.2 (show (a + x) / 2 ∈ Ioo a b from ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
    linarith [hx.1.1]
  isGreatest_mem x hx := by
    have := hx.2 (show (x + b) / 2 ∈ Ioo a b from ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
    linarith [hx.1.2]

/-- The family over the point. -/
abbrev openFam (a b : ℝ) (hab : a < b) (C : Finset ℝ) (hC : ∀ c ∈ C, c ∈ Ioo a b) :
    MeshFamily pointStrat.{0, 0} :=
  MeshFamily.const pointStrat (openMesh a b hab C hC)

lemma supp_openFam {a b : ℝ} {hab : a < b} {C : Finset ℝ} {hC : ∀ c ∈ C, c ∈ Ioo a b} :
    (openFam a b hab C hC).supp PUnit.unit = Ioo a b :=
  MeshFamily.supp_const _ _

lemma cutSet_openFam {a b : ℝ} {hab : a < b} {C : Finset ℝ} {hC : ∀ c ∈ C, c ∈ Ioo a b} :
    (openFam a b hab C hC).cutSet PUnit.unit = C :=
  MeshFamily.cutSet_const _ _

lemma isOpenFib_openFam {a b : ℝ} {hab : a < b} {C : Finset ℝ} {hC : ∀ c ∈ C, c ∈ Ioo a b} :
    IsOpenFib (openFam a b hab C hC) := by
  have hlo : (openMesh a b hab C hC).lo = a := csInf_Ioo hab
  have hhi : (openMesh a b hab C hC).hi = b := csSup_Ioo hab
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change (openMesh a b hab C hC).lo ∈ Ioo a b at h
    rw [hlo] at h; exact lt_irrefl _ h.1
  · change (openMesh a b hab C hC).hi ∈ Ioo a b at h
    rw [hhi] at h; exact lt_irrefl _ h.2

/-! ### Refining stratified subsets of `ℝ` -/

variable {W : Set ℝ} {I : Type*} (g : W → I)

/-- **An open 1-mesh refines the stratified subset `(W, g)`**: its support contains `W`, and each
stratum of `g` is a union of strata of the mesh. -/
def RefinesEmb (F : MeshFamily pointStrat.{0, 0}) : Prop :=
  IsOpenFib F ∧ W ⊆ F.supp PUnit.unit ∧
    ∀ w : W, ∀ y ∈ F.supp PUnit.unit, R F y w → ∃ h : y ∈ W, g ⟨y, h⟩ = g w

/-- **Minimal coarsest refining 1-meshes**: refining open 1-meshes that cannot be strictly
coarsened to another refining open 1-mesh on the same support, and that have no proper union of
strata which is itself a refining open 1-mesh with the same strata. -/
def IsMinCoarsest (F : MeshFamily pointStrat.{0, 0}) : Prop :=
  RefinesEmb g F ∧
    (∀ F' : MeshFamily pointStrat.{0, 0}, F'.supp PUnit.unit = F.supp PUnit.unit →
      RefinesEmb g F' →
      (∀ y ∈ F.supp PUnit.unit, ∀ y' ∈ F.supp PUnit.unit, R F y y' → R F' y y') →
      ∀ y ∈ F.supp PUnit.unit, ∀ y' ∈ F.supp PUnit.unit, R F' y y' → R F y y') ∧
    (∀ F' : MeshFamily pointStrat.{0, 0}, RefinesEmb g F' →
      F'.supp PUnit.unit ⊆ F.supp PUnit.unit →
      (∀ y ∈ F'.supp PUnit.unit, ∀ y' ∈ F.supp PUnit.unit, R F y y' → y' ∈ F'.supp PUnit.unit) →
      (∀ y ∈ F'.supp PUnit.unit, ∀ y' ∈ F'.supp PUnit.unit, R F' y y' ↔ R F y y') →
      F'.supp PUnit.unit = F.supp PUnit.unit)

/-- Near `c`, the set `W` contains an interval on which `g` is constant. -/
def LocConst (c : ℝ) : Prop :=
  ∃ ε > 0, ∃ i : I, ∀ y ∈ Ioo (c - ε) (c + ε), ∃ h : y ∈ W, g ⟨y, h⟩ = i

/-- **The essential points of `(W, g)`**: points of the closure of `W`, between two points of `W`,
at which `g` is not locally constant. -/
def essSet : Set ℝ :=
  {c | c ∈ closure W ∧ ¬ LocConst g c ∧ ∃ a ∈ W, ∃ b ∈ W, a ≤ c ∧ c ≤ b}

variable {g}

/-- **Essential points are cuts** of every refining open 1-mesh. -/
theorem essSet_subset_cutSet (hF : RefinesEmb g F) : essSet g ⊆ F.cutSet PUnit.unit := by
  rintro c ⟨hcl, hloc, a, ha, b, hb, hac, hcb⟩
  have hcs : c ∈ F.supp PUnit.unit := by
    have hs := hF.1.supp_eq
    have ha' := hF.2.1 ha
    have hb' := hF.2.1 hb
    rw [hs] at ha' hb' ⊢
    exact ⟨ha'.1.trans_le hac, hcb.trans_lt hb'.2⟩
  by_contra hc
  obtain ⟨η, hη, hwin, hcut⟩ := exists_window hF.1 hcs
  obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.1 hcl η hη
  have hww : w ∈ Ioo (c - η) (c + η) := by
    rw [← Real.ball_eq_Ioo, mem_ball, dist_comm]; exact hdw
  refine hloc ⟨η, hη, g ⟨w, hw⟩, fun y hy ↦ hF.2.2 ⟨w, hw⟩ y (hwin hy) ?_⟩
  rcases le_total y w with h | h
  · exact rel_in_window hcut hy hww h (Or.inr (Or.inr hc))
  · exact (rel_in_window hcut hww hy h (Or.inr (Or.inr hc))).symm

/-! ### Removing a cut -/

section Erase

variable {c η : ℝ} (hO : IsOpenFib F) (hc : c ∈ F.cutSet PUnit.unit)

include hO in
lemma erase_mem_Ioo :
    ∀ c' ∈ (F.cutSet PUnit.unit).erase c, c' ∈ Ioo (F.lo PUnit.unit) (F.hi PUnit.unit) :=
  fun _ hc' ↦ hO.supp_eq ▸ cut_mem_supp (Finset.mem_of_mem_erase hc')

/-- The 1-mesh with the cut `c` removed. -/
abbrev eraseFam (hO : IsOpenFib F) (c : ℝ) : MeshFamily pointStrat.{0, 0} :=
  openFam _ _ hO.lo_lt_hi ((F.cutSet PUnit.unit).erase c) (erase_mem_Ioo hO)

include hO in
lemma supp_eraseFam : (eraseFam hO c).supp PUnit.unit = F.supp PUnit.unit := by
  rw [supp_openFam, hO.supp_eq]

include hO in
/-- Removing a cut coarsens. -/
lemma rel_eraseFam {y y' : ℝ} (h : R F y y') : R (eraseFam hO c) y y' := by
  rw [R, MeshFamily.height_eq_height_iff, cutSet_openFam]
  rw [R, MeshFamily.height_eq_height_iff] at h
  rcases h with h | ⟨h₁, h₂, h₃⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun h ↦ h₁ (Finset.mem_of_mem_erase h), fun h ↦ h₂ (Finset.mem_of_mem_erase h),
      fun c' hc' ↦ h₃ c' (Finset.mem_of_mem_erase hc')⟩

include hO hc in
/-- Removing a cut coarsens strictly. -/
lemma exists_not_rel_eraseFam : ∃ y ∈ F.supp PUnit.unit,
    R (eraseFam hO c) c y ∧ ¬ R F c y := by
  obtain ⟨η, hη, hwin, hcut⟩ := exists_window hO (cut_mem_supp hc)
  refine ⟨c + η / 2, hwin ⟨by linarith, by linarith⟩, ?_, not_rel_of_mem hc (by linarith)⟩
  refine rel_of_le (by linarith) (by rw [cutSet_openFam]; exact Finset.notMem_erase _ _)
    (fun h ↦ ?_) fun c' hc' ↦ ?_
  · rw [cutSet_openFam] at h
    have := hcut _ (Finset.mem_of_mem_erase h) ⟨by linarith, by linarith⟩
    linarith
  · rw [cutSet_openFam] at hc'
    by_contra hn
    push Not at hn
    have := hcut c' (Finset.mem_of_mem_erase hc') ⟨by linarith, by linarith⟩
    exact Finset.ne_of_mem_erase hc' this

omit hO hc in
/-- **Removing a cut keeps a refinement** when, near the cut, points of `W` and their strata do
not change. -/
lemma refinesEmb_eraseFam (hF : RefinesEmb g F) (hc : c ∈ F.cutSet PUnit.unit) (hη : 0 < η)
    (hwin : Ioo (c - η) (c + η) ⊆ F.supp PUnit.unit)
    (hcut : ∀ c' ∈ F.cutSet PUnit.unit, c' ∈ Ioo (c - η) (c + η) → c' = c)
    (hP : ∀ p ∈ Ioo (c - η) (c + η), ∀ q ∈ Ioo (c - η) (c + η), ∀ hp : p ∈ W,
      ∃ hq : q ∈ W, g ⟨q, hq⟩ = g ⟨p, hp⟩) :
    RefinesEmb g (eraseFam hF.1 c) := by
  set C := F.cutSet PUnit.unit
  have hnc : ∀ z ∈ Ioo (c - η) (c + η), z ≠ c → z ∉ C := fun z hz hne hzc ↦ hne (hcut z hzc hz)
  -- every point between `c` and a point `p` with no other cut has a representative near `c`
  have rep : ∀ p ∈ F.supp PUnit.unit, p ∉ C.erase c → ∀ m M : ℝ, m ≤ p → p ≤ M → m ≤ c →
      c ≤ M → (∀ c' ∈ C.erase c, c' < m ∨ M < c') →
      ∃ p' ∈ Ioo (c - η) (c + η), R F p p' := by
    intro p hp hpc m M hmp hpM hmc hcM hC
    by_cases hin : p ∈ Ioo (c - η) (c + η)
    · exact ⟨p, hin, rfl⟩
    · rcases not_and_or.1 hin with h | h
      · replace h := not_lt.1 h
        have hp' : c - η / 2 ∈ Ioo (c - η) (c + η) := ⟨by linarith, by linarith⟩
        refine ⟨c - η / 2, hp', rel_of_le (by linarith) (fun h' ↦ hpc (Finset.mem_erase.2
          ⟨by linarith, h'⟩)) (hnc _ hp' (by linarith)) fun c' hc' ↦ ?_⟩
        by_cases hcc : c' = c
        · exact Or.inr (by linarith)
        · rcases hC c' (Finset.mem_erase.2 ⟨hcc, hc'⟩) with h' | h'
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
      · replace h := not_lt.1 h
        have hp' : c + η / 2 ∈ Ioo (c - η) (c + η) := ⟨by linarith, by linarith⟩
        refine ⟨c + η / 2, hp', (rel_of_le (by linarith) (hnc _ hp' (by linarith))
          (fun h' ↦ hpc (Finset.mem_erase.2 ⟨by linarith, h'⟩)) fun c' hc' ↦ ?_).symm⟩
        by_cases hcc : c' = c
        · exact Or.inl (by linarith)
        · rcases hC c' (Finset.mem_erase.2 ⟨hcc, hc'⟩) with h' | h'
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
  refine ⟨isOpenFib_openFam, (supp_eraseFam hF.1).symm ▸ hF.2.1, fun w y hy hR ↦ ?_⟩
  rw [supp_eraseFam hF.1] at hy
  rw [R, MeshFamily.height_eq_height_iff, cutSet_openFam] at hR
  rcases hR with h | ⟨hy', hw', hC⟩
  · subst h; exact ⟨w.2, rfl⟩
  by_cases hmid : min y w ≤ c ∧ c ≤ max y w
  · obtain ⟨w', hw'win, hRw⟩ := rep w (hF.2.1 w.2) hw' _ _ (min_le_right _ _)
      (le_max_right _ _) hmid.1 hmid.2 hC
    obtain ⟨y', hy'win, hRy⟩ := rep y hy hy' _ _ (min_le_left _ _) (le_max_left _ _) hmid.1
      hmid.2 hC
    obtain ⟨hw'W, hgw⟩ := hF.2.2 w w' (hwin hw'win) hRw.symm
    obtain ⟨hy'W, hgy⟩ := hP w' hw'win y' hy'win hw'W
    obtain ⟨hyW, hgy₂⟩ := hF.2.2 ⟨y', hy'W⟩ y hy hRy
    exact ⟨hyW, hgy₂.trans (hgy.trans hgw)⟩
  · have hyc : y ≠ c := fun h ↦ hmid ⟨h ▸ min_le_left _ _, h ▸ le_max_left _ _⟩
    have hwc : (w : ℝ) ≠ c := fun h ↦ hmid ⟨h ▸ min_le_right _ _, h ▸ le_max_right _ _⟩
    refine hF.2.2 w y hy ((F.height_eq_height_iff _ _ _).2 (Or.inr ⟨fun h ↦ hy'
      (Finset.mem_erase.2 ⟨hyc, h⟩), fun h ↦ hw' (Finset.mem_erase.2 ⟨hwc, h⟩),
      fun c' hc' ↦ ?_⟩))
    by_cases hcc : c' = c
    · subst hcc
      by_contra hn
      push Not at hn
      exact hmid ⟨le_of_not_gt fun h ↦ (not_lt.2 hn.1) h, le_of_not_gt fun h ↦ (not_lt.2 hn.2) h⟩
    · exact hC c' (Finset.mem_erase.2 ⟨hcc, hc'⟩)

end Erase

/-! ### Cuts of minimal coarsest refining 1-meshes -/

section Min

variable {c : ℝ} (hM : IsMinCoarsest g F)
include hM

lemma IsMinCoarsest.false_of_window (hc : c ∈ F.cutSet PUnit.unit) {η : ℝ} (hη : 0 < η)
    (hwin : Ioo (c - η) (c + η) ⊆ F.supp PUnit.unit)
    (hcut : ∀ c' ∈ F.cutSet PUnit.unit, c' ∈ Ioo (c - η) (c + η) → c' = c)
    (hP : ∀ p ∈ Ioo (c - η) (c + η), ∀ q ∈ Ioo (c - η) (c + η), ∀ hp : p ∈ W,
      ∃ hq : q ∈ W, g ⟨q, hq⟩ = g ⟨p, hp⟩) : False := by
  have hF' := refinesEmb_eraseFam hM.1 hc hη hwin hcut hP
  obtain ⟨y, hy, h₁, h₂⟩ := exists_not_rel_eraseFam hM.1.1 hc
  exact h₂ (hM.2.1 _ (supp_eraseFam hM.1.1) hF' (fun _ _ _ _ h ↦ rel_eraseFam hM.1.1 h) c
    (cut_mem_supp hc) y hy h₁)

omit hM in
/-- Shrinking a window. -/
lemma window_mono {η η' : ℝ} (h : η' ≤ η) : Ioo (c - η') (c + η') ⊆ Ioo (c - η) (c + η) :=
  Ioo_subset_Ioo (by linarith) (by linarith)

/-- Cuts of minimal coarsest meshes lie in the closure of `W`. -/
lemma IsMinCoarsest.mem_closure (hc : c ∈ F.cutSet PUnit.unit) : c ∈ closure W := by
  by_contra hcl
  obtain ⟨δ, hδ, hfar⟩ : ∃ δ > 0, ∀ w ∈ W, δ ≤ dist c w := by
    have := (Metric.mem_closure_iff (s := W) (a := c)).not.1 hcl
    push Not at this
    exact this
  obtain ⟨η, hη, hwin, hcut⟩ := exists_window hM.1.1 (cut_mem_supp hc)
  have hm := min_le_left η δ
  refine hM.false_of_window hc (lt_min hη hδ) ((window_mono hm).trans hwin)
    (fun c' hc' h ↦ hcut c' hc' (window_mono hm h)) fun p hp _ _ hpW ↦ ?_
  have := hfar p hpW
  rw [Real.dist_eq, abs_sub_comm] at this
  have h₂ : |p - c| < min η δ := abs_sub_lt_iff.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩
  linarith [min_le_right η δ]

/-- At cuts of minimal coarsest meshes, `g` is not locally constant. -/
lemma IsMinCoarsest.not_locConst (hc : c ∈ F.cutSet PUnit.unit) : ¬ LocConst g c := by
  rintro ⟨ε, hε, i, hi⟩
  obtain ⟨η, hη, hwin, hcut⟩ := exists_window hM.1.1 (cut_mem_supp hc)
  have hm := min_le_left η ε
  refine hM.false_of_window hc (lt_min hη hε) ((window_mono hm).trans hwin)
    (fun c' hc' h ↦ hcut c' hc' (window_mono hm h)) fun p hp q hq hpW ↦ ?_
  obtain ⟨hqW, hgq⟩ := hi q (window_mono (min_le_right η ε) hq)
  obtain ⟨_, hgp⟩ := hi p (window_mono (min_le_right η ε) hp)
  exact ⟨hqW, hgq.trans hgp.symm⟩

omit hM in
/-- Two open 1-meshes whose cuts agree on a support have the same strata there. -/
lemma rel_filter_iff {F' : MeshFamily pointStrat.{0, 0}} {Z : Set ℝ} (hZ : Z.OrdConnected)
    (hC : ∀ x ∈ Z, x ∈ F'.cutSet PUnit.unit ↔ x ∈ F.cutSet PUnit.unit)
    (hC' : ∀ x ∈ F'.cutSet PUnit.unit, x ∈ Z) {y y' : ℝ} (hy : y ∈ Z) (hy' : y' ∈ Z) :
    R F' y y' ↔ R F y y' := by
  rw [R, R, MeshFamily.height_eq_height_iff, MeshFamily.height_eq_height_iff, hC y hy,
    hC y' hy']
  refine or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_,
    fun h x hx ↦ h x ((hC x (hC' x hx)).1 hx)⟩)
  by_contra hn
  push Not at hn
  have hxZ : x ∈ Z := by
    rcases le_total y y' with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hn; exact hZ.out hy hy' hn
    · rw [min_eq_right hle, max_eq_left hle] at hn; exact hZ.out hy' hy hn
  rcases h x ((hC x hxZ).2 hx) with h | h
  · exact absurd hn.1 (not_le.2 h)
  · exact absurd hn.2 (not_le.2 h)

omit hM in
/-- A union of strata of an open 1-mesh: the part above a cut. -/
lemma refinesEmb_above (hF : RefinesEmb g F) (hc : c ∈ F.cutSet PUnit.unit)
    (hW : ∀ a ∈ W, c < a) :
    ∃ F' : MeshFamily pointStrat.{0, 0}, RefinesEmb g F' ∧ F'.supp PUnit.unit = Ioo c (F.hi PUnit.unit) ∧
      (∀ y ∈ F'.supp PUnit.unit, ∀ y' ∈ F.supp PUnit.unit, R F y y' → y' ∈ F'.supp PUnit.unit) ∧
      (∀ y ∈ F'.supp PUnit.unit, ∀ y' ∈ F'.supp PUnit.unit, R F' y y' ↔ R F y y') := by
  have hs := hF.1.supp_eq
  have hcs := cut_mem_supp hc
  rw [hs] at hcs
  have hD : ∀ x ∈ (F.cutSet PUnit.unit).filter (c < ·), x ∈ Ioo c (F.hi PUnit.unit) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have := cut_mem_supp hx.1
    rw [hs] at this
    exact ⟨hx.2, this.2⟩
  set F' := openFam c (F.hi PUnit.unit) hcs.2 _ hD
  have hsub : Ioo c (F.hi PUnit.unit) ⊆ F.supp PUnit.unit := by
    rw [hs]; exact Ioo_subset_Ioo hcs.1.le le_rfl
  have hiff : ∀ y ∈ Ioo c (F.hi PUnit.unit), ∀ y' ∈ Ioo c (F.hi PUnit.unit),
      R F' y y' ↔ R F y y' := fun y hy y' hy' ↦
    rel_filter_iff ordConnected_Ioo (fun x hx ↦ by
      rw [cutSet_openFam, Finset.mem_filter]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.1⟩⟩)
      (fun x hx ↦ by rw [cutSet_openFam] at hx; exact hD x hx) hy hy'
  refine ⟨F', ⟨isOpenFib_openFam, fun w hw ↦ ?_, fun w y hy hR ↦ ?_⟩, supp_openFam,
    fun y hy y' hy' hR ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · rw [supp_openFam]
    have := hF.2.1 hw
    rw [hs] at this
    exact ⟨hW w hw, this.2⟩
  · rw [supp_openFam] at hy
    have hw : (w : ℝ) ∈ Ioo c (F.hi PUnit.unit) := by
      have := hF.2.1 w.2
      rw [hs] at this
      exact ⟨hW w w.2, this.2⟩
    exact hF.2.2 w y (hsub hy) ((hiff y hy w hw).1 hR)
  · rw [supp_openFam] at hy ⊢
    rw [hs] at hy'
    refine ⟨?_, hy'.2⟩
    by_contra hle
    replace hle := not_lt.1 hle
    have hne : y' ≠ y := by intro h; rw [h] at hle; linarith [hy.1]
    have := (of_rel_le (hle.trans hy.1.le) hne hR.symm).2.2 c hc
    rcases this with h | h
    · linarith
    · linarith [hy.1]
  · rw [supp_openFam] at hy hy'
    exact hiff y hy y' hy'

omit hM in
/-- A union of strata of an open 1-mesh: the part below a cut. -/
lemma refinesEmb_below (hF : RefinesEmb g F) (hc : c ∈ F.cutSet PUnit.unit)
    (hW : ∀ b ∈ W, b < c) :
    ∃ F' : MeshFamily pointStrat.{0, 0}, RefinesEmb g F' ∧ F'.supp PUnit.unit = Ioo (F.lo PUnit.unit) c ∧
      (∀ y ∈ F'.supp PUnit.unit, ∀ y' ∈ F.supp PUnit.unit, R F y y' → y' ∈ F'.supp PUnit.unit) ∧
      (∀ y ∈ F'.supp PUnit.unit, ∀ y' ∈ F'.supp PUnit.unit, R F' y y' ↔ R F y y') := by
  have hs := hF.1.supp_eq
  have hcs := cut_mem_supp hc
  rw [hs] at hcs
  have hD : ∀ x ∈ (F.cutSet PUnit.unit).filter (· < c), x ∈ Ioo (F.lo PUnit.unit) c := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have := cut_mem_supp hx.1
    rw [hs] at this
    exact ⟨this.1, hx.2⟩
  set F' := openFam (F.lo PUnit.unit) c hcs.1 _ hD
  have hsub : Ioo (F.lo PUnit.unit) c ⊆ F.supp PUnit.unit := by
    rw [hs]; exact Ioo_subset_Ioo le_rfl hcs.2.le
  have hiff : ∀ y ∈ Ioo (F.lo PUnit.unit) c, ∀ y' ∈ Ioo (F.lo PUnit.unit) c,
      R F' y y' ↔ R F y y' := fun y hy y' hy' ↦
    rel_filter_iff ordConnected_Ioo (fun x hx ↦ by
      rw [cutSet_openFam, Finset.mem_filter]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.2⟩⟩)
      (fun x hx ↦ by rw [cutSet_openFam] at hx; exact hD x hx) hy hy'
  refine ⟨F', ⟨isOpenFib_openFam, fun w hw ↦ ?_, fun w y hy hR ↦ ?_⟩, supp_openFam,
    fun y hy y' hy' hR ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · rw [supp_openFam]
    have := hF.2.1 hw
    rw [hs] at this
    exact ⟨this.1, hW w hw⟩
  · rw [supp_openFam] at hy
    have hw : (w : ℝ) ∈ Ioo (F.lo PUnit.unit) c := by
      have := hF.2.1 w.2
      rw [hs] at this
      exact ⟨this.1, hW w w.2⟩
    exact hF.2.2 w y (hsub hy) ((hiff y hy w hw).1 hR)
  · rw [supp_openFam] at hy ⊢
    rw [hs] at hy'
    refine ⟨hy'.1, ?_⟩
    by_contra hle
    replace hle := not_lt.1 hle
    have hne : y ≠ y' := by intro h; rw [← h] at hle; linarith [hy.2]
    have := (of_rel_le (hy.2.le.trans hle) hne hR).2.2 c hc
    rcases this with h | h
    · linarith [hy.2]
    · linarith
  · rw [supp_openFam] at hy hy'
    exact hiff y hy y' hy'

/-- Cuts of minimal coarsest meshes lie between two points of `W`. -/
lemma IsMinCoarsest.mem_hull (hc : c ∈ F.cutSet PUnit.unit) :
    ∃ a ∈ W, ∃ b ∈ W, a ≤ c ∧ c ≤ b := by
  have hcs := cut_mem_supp hc
  rw [hM.1.1.supp_eq] at hcs
  by_contra h
  by_cases ha : ∃ a ∈ W, a ≤ c
  · obtain ⟨a, ha, hac⟩ := ha
    have hW : ∀ b ∈ W, b < c := fun b hb ↦ not_le.1 fun hcb ↦ h ⟨a, ha, b, hb, hac, hcb⟩
    obtain ⟨F', hF', hs', hsat, hiff⟩ := refinesEmb_below hM.1 hc hW
    have := hM.2.2 F' hF' (by rw [hs', hM.1.1.supp_eq]; exact Ioo_subset_Ioo le_rfl hcs.2.le)
      hsat hiff
    rw [hs', hM.1.1.supp_eq] at this
    exact absurd (this ▸ hcs).2 (lt_irrefl c)
  · push Not at ha
    obtain ⟨F', hF', hs', hsat, hiff⟩ := refinesEmb_above hM.1 hc ha
    have := hM.2.2 F' hF' (by rw [hs', hM.1.1.supp_eq]; exact Ioo_subset_Ioo hcs.1.le le_rfl)
      hsat hiff
    rw [hs', hM.1.1.supp_eq] at this
    exact absurd (this ▸ hcs).1 (lt_irrefl c)

omit hM in
/-- **The cuts of a minimal coarsest refining 1-mesh are the essential points.** -/
theorem cutSet_eq_essSet (hM : IsMinCoarsest g F) : (F.cutSet PUnit.unit : Set ℝ) = essSet g :=
  Subset.antisymm (fun _ hc ↦ ⟨hM.mem_closure hc, hM.not_locConst hc, hM.mem_hull hc⟩)
    (essSet_subset_cutSet hM.1)

omit hM in
/-- **Minimal coarsest refining 1-meshes have the same cuts**, hence are isomorphic. -/
theorem IsMinCoarsest.cutSet_eq {F' : MeshFamily pointStrat.{0, 0}} (hM : IsMinCoarsest g F)
    (hM' : IsMinCoarsest g F') : F.cutSet PUnit.unit = F'.cutSet PUnit.unit :=
  Finset.coe_injective ((cutSet_eq_essSet hM).trans (cutSet_eq_essSet hM').symm)

end Min

/-! ### Existence -/

/-- A cut of `F'` in the support of `F`, near which the strata of `F` lie in strata of `F'`, is a
cut of `F`. -/
lemma mem_cutSet_of {F' : MeshFamily pointStrat.{0, 0}} (hO : IsOpenFib F) (hO' : IsOpenFib F')
    {c : ℝ} (hc : c ∈ F'.cutSet PUnit.unit) (hs : c ∈ F.supp PUnit.unit)
    (h : ∀ y ∈ F.supp PUnit.unit, y ∈ F'.supp PUnit.unit → R F c y → R F' c y) :
    c ∈ F.cutSet PUnit.unit := by
  by_contra hn
  obtain ⟨η, hη, hwin, hcut⟩ := exists_window hO hs
  obtain ⟨η', hη', hwin', -⟩ := exists_window hO' (cut_mem_supp hc)
  set δ := min η η'
  have hδ : 0 < δ := lt_min hη hη'
  have hy : c + δ / 2 ∈ Ioo (c - η) (c + η) :=
    ⟨by linarith, by linarith [min_le_left η η']⟩
  have hy' : c + δ / 2 ∈ Ioo (c - η') (c + η') :=
    ⟨by linarith, by linarith [min_le_right η η']⟩
  have hc' : c ∈ Ioo (c - η) (c + η) := ⟨by linarith, by linarith⟩
  have hR := rel_in_window hcut hc' hy (by linarith) (Or.inr (Or.inr hn))
  exact not_rel_of_mem hc (by linarith) (h _ (hwin hy) (hwin' hy') hR)

/-- **Minimal coarsest refining 1-meshes exist**: a refining open 1-mesh with fewest cuts is
minimal coarsest. -/
theorem exists_isMinCoarsest (hne : ∃ F : MeshFamily pointStrat.{0, 0}, RefinesEmb g F) :
    ∃ F : MeshFamily pointStrat.{0, 0}, IsMinCoarsest g F := by
  classical
  have hex : ∃ k, ∃ F : MeshFamily pointStrat.{0, 0}, RefinesEmb g F ∧
      (F.cutSet PUnit.unit).card = k := by
    obtain ⟨F, hF⟩ := hne
    exact ⟨_, F, hF, rfl⟩
  obtain ⟨F, hF, hk⟩ := Nat.find_spec hex
  have hmin : ∀ F' : MeshFamily pointStrat.{0, 0}, RefinesEmb g F' →
      (F.cutSet PUnit.unit).card ≤ (F'.cutSet PUnit.unit).card :=
    fun F' hF' ↦ hk ▸ Nat.find_min' hex ⟨F', hF', rfl⟩
  refine ⟨F, hF, ?_, ?_⟩
  · intro F' hs hF' hcoarse y _ y' _ hR
    have hsub : F'.cutSet PUnit.unit ⊆ F.cutSet PUnit.unit := fun c hc ↦
      mem_cutSet_of hF.1 hF'.1 hc (hs ▸ cut_mem_supp hc)
        fun z hz _ h ↦ hcoarse c (hs ▸ cut_mem_supp hc) z hz h
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin F' hF')
    rw [R, F.height_eq_height_iff, ← heq, ← F'.height_eq_height_iff]
    exact hR
  · intro F' hF' hsub hsat hiff
    have hC : F'.cutSet PUnit.unit ⊆ F.cutSet PUnit.unit := fun c hc ↦
      mem_cutSet_of hF.1 hF'.1 hc (hsub (cut_mem_supp hc))
        fun z _ hz h ↦ (hiff c (cut_mem_supp hc) z hz).2 h
    have heq := Finset.eq_of_subset_of_card_le hC (hmin F' hF')
    have hs := hF.1.supp_eq
    have hs' := hF'.1.supp_eq
    have hlt' := hF'.1.lo_lt_hi
    rw [hs, hs'] at hsub
    obtain ⟨hlo, hhi⟩ := (Ioo_subset_Ioo_iff hlt').1 hsub
    rw [hs, hs']
    -- an end of the smaller support inside the larger one would be a cut, or in a stratum
    -- meeting the smaller support
    have hend : ∀ x ∈ F.supp PUnit.unit, x ∉ F'.supp PUnit.unit →
        (∃ y ∈ F'.supp PUnit.unit, ∀ η > 0, ∃ z ∈ F'.supp PUnit.unit, z ∈ Ioo (x - η) (x + η) ∧
          (x < z ∧ z ≤ y ∨ y ≤ z ∧ z < x)) → False := by
      intro x hx hx' ⟨y, hy, hz⟩
      by_cases hxc : x ∈ F.cutSet PUnit.unit
      · exact hx' (cut_mem_supp (heq.symm ▸ hxc : x ∈ F'.cutSet PUnit.unit))
      · obtain ⟨η, hη, hwin, hcut⟩ := exists_window hF.1 hx
        obtain ⟨z, hz', hzw, -⟩ := hz η hη
        have hxw : x ∈ Ioo (x - η) (x + η) := ⟨by linarith, by linarith⟩
        rcases le_total z x with h | h
        · exact hx' (hsat z hz' x hx (rel_in_window hcut hzw hxw h (Or.inr (Or.inr hxc))))
        · exact hx' (hsat z hz' x hx (rel_in_window hcut hxw hzw h (Or.inr (Or.inr hxc))).symm)
    have hmid : (F'.lo PUnit.unit + F'.hi PUnit.unit) / 2 ∈ F'.supp PUnit.unit := by
      rw [hs']; exact ⟨by linarith, by linarith⟩
    congr 1
    · by_contra hne
      have hlt : F.lo PUnit.unit < F'.lo PUnit.unit := lt_of_le_of_ne hlo (Ne.symm hne)
      refine hend (F'.lo PUnit.unit) (by rw [hs]; exact ⟨hlt, hlt'.trans_le hhi⟩)
        (by rw [hs']; exact fun h ↦ lt_irrefl _ h.1) ⟨_, hmid, fun η hη ↦ ?_⟩
      set t := min (η / 2) ((F'.hi PUnit.unit - F'.lo PUnit.unit) / 2)
      have ht : 0 < t := lt_min (by linarith) (by linarith)
      have h₁ : t ≤ η / 2 := min_le_left _ _
      have h₂ : t ≤ (F'.hi PUnit.unit - F'.lo PUnit.unit) / 2 := min_le_right _ _
      refine ⟨F'.lo PUnit.unit + t, by rw [hs']; exact ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · by_contra hne
      have hlt : F'.hi PUnit.unit < F.hi PUnit.unit := lt_of_le_of_ne hhi hne
      refine hend (F'.hi PUnit.unit) (by rw [hs]; exact ⟨hlo.trans_lt hlt', hlt⟩)
        (by rw [hs']; exact fun h ↦ lt_irrefl _ h.2) ⟨_, hmid, fun η hη ↦ ?_⟩
      set t := min (η / 2) ((F'.hi PUnit.unit - F'.lo PUnit.unit) / 2)
      have ht : 0 < t := lt_min (by linarith) (by linarith)
      have h₁ : t ≤ η / 2 := min_le_left _ _
      have h₂ : t ≤ (F'.hi PUnit.unit - F'.lo PUnit.unit) / 2 := min_le_right _ _
      refine ⟨F'.hi PUnit.unit - t, by rw [hs']; exact ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩

/-! ### Checks -/

/-- The half-open interval `[0, 1)` as a single stratum has the single essential point `0`, so its
minimal coarsest refining 1-meshes are cut exactly at `0`. -/
theorem Tests.essSet_Ico : essSet (fun _ : Ico (0 : ℝ) 1 ↦ ()) = {0} := by
  ext c
  simp only [essSet, closure_Ico zero_ne_one, mem_ofPred_eq, mem_Icc, mem_Ico,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hloc, a, ha, b, hb, hac, hcb⟩
    by_contra hne
    have hc₀ : 0 < c := lt_of_le_of_ne h₀ (Ne.symm hne)
    have hc₁ : c < 1 := hcb.trans_lt hb.2
    refine hloc ⟨min c (1 - c), lt_min hc₀ (by linarith), (), fun y hy ↦ ⟨?_, rfl⟩⟩
    have := min_le_left c (1 - c)
    have := min_le_right c (1 - c)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rintro rfl
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_, 0, ⟨le_rfl, one_pos⟩, 0, ⟨le_rfl, one_pos⟩, le_rfl, le_rfl⟩
    rintro ⟨ε, hε, _, hi⟩
    obtain ⟨h, -⟩ := hi (-(ε / 2)) ⟨by linarith, by linarith⟩
    linarith [h.1]

theorem Tests.cutSet_of_isMinCoarsest_Ico (hM : IsMinCoarsest (fun _ : Ico (0 : ℝ) 1 ↦ ()) F) :
    (F.cutSet PUnit.unit : Set ℝ) = {0} :=
  (cutSet_eq_essSet hM).trans Tests.essSet_Ico

/-- `[0, 1)` has a refining open 1-mesh, cut at `0`. -/
theorem Tests.refinesEmb_Ico : RefinesEmb (fun _ : Ico (0 : ℝ) 1 ↦ ())
    (openFam (-1) 1 (by norm_num) {0} (by simp)) := by
  refine ⟨isOpenFib_openFam, fun w hw ↦ ?_, fun w y hy hR ↦ ⟨?_, rfl⟩⟩
  · rw [supp_openFam]; exact ⟨by linarith [hw.1], hw.2⟩
  · rw [supp_openFam] at hy
    rw [R, MeshFamily.height_eq_height_iff, cutSet_openFam] at hR
    rcases hR with h | ⟨h₁, -, h₃⟩
    · exact h ▸ w.2
    · have hy0 : y ≠ 0 := fun h ↦ h₁ (by simp [h])
      rcases h₃ 0 (by simp) with h | h
      · exact ⟨(lt_min_iff.1 h).1.le, hy.2⟩
      · exfalso
        have := (max_lt_iff.1 h).2
        linarith [w.2.1]

end MinCoarsest

end FCT.Mesh
