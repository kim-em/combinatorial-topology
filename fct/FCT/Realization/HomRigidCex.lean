module

public import FCT.Realization.HomRigidMixed
public import FCT.Realization.Interval

/-!
# Tests: `ETrs` is not locally constant on all maps, or on maps of mixed meshes

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Thm 4.69 and Prop 4.81. DD
Prop 4.81 makes `ETrs` locally constant on singular maps of closed meshes and on regular maps of
open meshes. The three counterexamples of `FCT/Realization/HomRigidMixed.lean`, formalized: each is
a path in a hom space of 1-meshes along which `ETrs` takes two different values, so `ETrs` is not
locally constant there.

**The meshes.**
* `Tests.RigidCex.closedI : NMesh 1`: the closed interval `[0, 1]` with cuts at `0` and `1`
  (strata of heights `1`, `2`, `3`). It is a closed tower (`Tests.RigidCex.isClosedTower_closedI`).
* `Tests.RigidCex.halfI : NMesh 1`: the half-open interval `[0, 1)` with a cut at `0` (strata of
  heights `1`, `2`): closed at `0`, open at `1`.

**The paths**, over `s ∈ [0, 1]`.
* `Tests.RigidCex.scaleC s`: `y ↦ s * y` on `[0, 1]`. At `s = 0` the stratum `{1}` goes to `{0}`;
  at `s = 1` (the identity) it goes to `{1}`.
* `Tests.RigidCex.shiftH s`: `y ↦ s / 2 + (1 - s / 2) * y` on `[0, 1)`, regular. At `s = 0` the
  closed end `{0}` goes to `{0}`; at `s = 1` it goes to `(0, 1)`.
* `Tests.RigidCex.scaleH s`: `y ↦ (s / 2) * y` on `[0, 1)`, singular. At `s = 0` the open stratum
  `(0, 1)` goes to `{0}`; at `s = 1` it goes to `(0, 1)`.

**The results.**
* **`Tests.RigidCex.not_isLocallyConstant_etrsSp_closedI`**: on all maps `[0, 1] → [0, 1]`.
* **`Tests.RigidCex.not_isLocallyConstant_etrsReg_halfI`**: on regular maps `[0, 1) → [0, 1)`.
* **`Tests.RigidCex.not_isLocallyConstant_etrsSing_halfI`**: on singular maps `[0, 1) → [0, 1)`.

Each holds for every proof of `HasEntrBundles` (one exists: `Tests.RigidCex.hasEntrBundles_closedI`,
`Tests.RigidCex.hasEntrBundles_halfI`). The general tool is `Tests.RigidCex.lab_eq_of_etrsSp_eq`:
on 1-meshes, equal `ETrs` values force equal stratum labels on nonempty strata.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Mesh.Tests.RigidCex

open MeshFamily MeshTower

/-! ### `ETrs` determines stratum labels -/

/-- On 1-meshes, maps with the same `ETrs` have the same label on every nonempty stratum. -/
theorem lab_eq_of_etrsSp_eq {M M' : NMesh 1} (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles)
    (h k : M.Hom M' (StratMap.id pointStrat))
    (e : etrsSp hM hM' ⟨h.data, h, rfl⟩ = etrsSp hM hM' ⟨k.data, k, rfl⟩) (t : FPos M.1.tot) :
    h.1.lab t.1 = k.1.lab t.1 := by
  rw [etrsSp_data, etrsSp_data] at e
  obtain ⟨F, ⟨⟩⟩ := M
  obtain ⟨F', ⟨⟩⟩ := M'
  obtain ⟨c, ⟨⟩⟩ := h
  obtain ⟨d, ⟨⟩⟩ := k
  obtain ⟨hF, ⟨⟩⟩ := hM
  obtain ⟨hF', ⟨⟩⟩ := hM'
  have e1 := congrArg Sigma.fst e
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Bundle.HomOver.toFun e1) t)

/-- A function that differs at two points of a path is not locally constant. -/
theorem not_isLocallyConstant_of_path {X Y : Type*} [TopologicalSpace X] {g : X → Y}
    {γ : unitInterval → X} (hγ : Continuous γ) {a b : unitInterval} (h : g (γ a) ≠ g (γ b)) :
    ¬ IsLocallyConstant g :=
  fun hg ↦ h ((hg.comp_continuous hγ).apply_eq_of_preconnectedSpace a b)

/-! ### The meshes -/

/-- The closed interval `[0, 1]` with cuts at `0` and `1`. -/
def closedF : MeshFamily pointStrat.{0, 0} where
  lo _ := 0
  hi _ := 1
  loClosed _ := True
  hiClosed _ := True
  ncut _ := 2
  cut _ i _ := i
  lo_le_hi _ := zero_le_one
  closed_of_eq _ h := absurd h zero_ne_one
  cut_lt _ {i j} hij _ := by exact_mod_cast hij
  cut_mem _ {i} hi := by
    change i < 2 at hi
    interval_cases i <;> norm_num
  lo_cut _ _ := ⟨two_pos, by norm_num⟩
  hi_cut _ _ := ⟨two_pos, by norm_num⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

/-- The half-open interval `[0, 1)` with a cut at `0`. -/
def halfF : MeshFamily pointStrat.{0, 0} where
  lo _ := 0
  hi _ := 1
  loClosed _ := True
  hiClosed _ := False
  ncut _ := 1
  cut _ _ _ := 0
  lo_le_hi _ := zero_le_one
  closed_of_eq _ h := absurd h zero_ne_one
  cut_lt _ {i j} hij hj := by
    change j < 1 at hj
    omega
  cut_mem _ {_} _ := ⟨Or.inr ⟨trivial, rfl⟩, Or.inl zero_lt_one⟩
  lo_cut _ _ := ⟨one_pos, rfl⟩
  hi_cut _ h := h.elim
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

/-- The 1-mesh with one stage `F`. -/
abbrev mk1 (F : MeshFamily pointStrat.{0, 0}) : NMesh 1 := ⟨F, PUnit.unit⟩

/-- The closed 1-mesh `[0, 1]`. -/
abbrev closedI : NMesh 1 := mk1 closedF

/-- The mixed 1-mesh `[0, 1)`. -/
abbrev halfI : NMesh 1 := mk1 halfF

theorem isClosedTower_closedI : closedI.IsClosedTower :=
  ⟨⟨isBundle_pointStrat _, fun _ ↦ ⟨trivial, trivial⟩⟩, trivial⟩

theorem hasEntrBundles_closedI : closedI.HasEntrBundles :=
  hasEntrBundles_of_isBundleTower _ ⟨isBundle_pointStrat _, trivial⟩
    ⟨hasSingularLimits_point _, trivial⟩

theorem hasEntrBundles_halfI : halfI.HasEntrBundles :=
  hasEntrBundles_of_isBundleTower _ ⟨isBundle_pointStrat _, trivial⟩
    ⟨hasSingularLimits_point _, trivial⟩

lemma mem_closedF {b : PUnit} {y : ℝ} : (b, y) ∈ closedF.total ↔ 0 ≤ y ∧ y ≤ 1 := by
  change (0 < y ∨ (True ∧ y = 0)) ∧ (y < 1 ∨ (True ∧ y = 1)) ↔ _
  constructor
  · rintro ⟨h0 | ⟨-, h0⟩, h1 | ⟨-, h1⟩⟩ <;> constructor <;> linarith
  · rintro ⟨h0, h1⟩
    exact ⟨h0.lt_or_eq.imp id fun h ↦ ⟨trivial, h.symm⟩, h1.lt_or_eq.imp id fun h ↦ ⟨trivial, h⟩⟩

lemma mem_halfF {b : PUnit} {y : ℝ} : (b, y) ∈ halfF.total ↔ 0 ≤ y ∧ y < 1 := by
  change (0 < y ∨ (True ∧ y = 0)) ∧ (y < 1 ∨ (False ∧ y = 1)) ↔ _
  constructor
  · rintro ⟨h0 | ⟨-, rfl⟩, h1 | ⟨h, -⟩⟩
    exacts [⟨h0.le, h1⟩, h.elim, ⟨le_rfl, h1⟩, h.elim]
  · rintro ⟨h0, h1⟩
    exact ⟨h0.lt_or_eq.imp id fun h ↦ ⟨trivial, h.symm⟩, Or.inl h1⟩

/-- Heights in `[0, 1]`: `1` at `0`, `2` on `(0, 1)`, `3` at `1`. -/
lemma height_closedF (b : PUnit) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    closedF.height b y = if y = 0 then 1 else if y < 1 then 2 else 3 := by
  have hc : y ∈ closedF.cutSet b ↔ y = 0 ∨ y = 1 := by
    rw [mem_cutSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      change i < 2 at hi
      interval_cases i <;> simp [closedF]
    · rintro (rfl | rfl)
      exacts [⟨0, show 0 < 2 by norm_num, by simp [closedF]⟩,
        ⟨1, show 1 < 2 by norm_num, by simp [closedF]⟩]
  have hb : closedF.below b y = (if (0 : ℝ) < y then 1 else 0) + if (1 : ℝ) < y then 1 else 0 := by
    rw [below, Finset.card_filter]
    change (∑ i ∈ Finset.range 2, _) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [closedF]
  simp only [height, hb]
  by_cases hy0 : y = 0
  · subst hy0; simp [hc]
  by_cases hy1 : y < 1
  · have : 0 < y := lt_of_le_of_ne h0 (Ne.symm hy0)
    simp [hc, hy0, hy1, this, hy1.ne, not_lt.2 hy1.le]
  · have : y = 1 := le_antisymm h1 (not_lt.1 hy1)
    subst this; norm_num [hc]

/-- Heights in `[0, 1)`: `1` at `0`, `2` on `(0, 1)`. -/
lemma height_halfF (b : PUnit) {y : ℝ} (h0 : 0 ≤ y) :
    halfF.height b y = if y = 0 then 1 else 2 := by
  have hc : y ∈ halfF.cutSet b ↔ y = 0 := by
    rw [mem_cutSet]
    constructor
    · rintro ⟨i, -, rfl⟩; rfl
    · rintro rfl; exact ⟨0, show 0 < 1 by norm_num, rfl⟩
  have hb : halfF.below b y = if (0 : ℝ) < y then 1 else 0 := by
    rw [below, Finset.card_filter]
    change (∑ i ∈ Finset.range 1, _) = _
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    by_cases h : (0 : ℝ) < y <;> simp [halfF, h]
  simp only [height, hb]
  by_cases hy0 : y = 0
  · subst hy0; simp [hc]
  · have : 0 < y := lt_of_le_of_ne h0 (Ne.symm hy0)
    simp [hc, hy0, this]

lemma isSing_halfF {t : PUnit × ℕ} : halfF.IsSing t ↔ t.2 = 1 :=
  ⟨fun ⟨i, hi, h⟩ ↦ by change i < 1 at hi; omega, fun h ↦ ⟨0, show 0 < 1 by norm_num, by omega⟩⟩

/-! ### Paths of maps -/

section Path

variable (F F' : MeshFamily pointStrat.{0, 0}) (φ : unitInterval → ℝ → ℝ)
  (hφ : Continuous fun q : unitInterval × ℝ ↦ φ q.1 q.2) (hm : ∀ s, Monotone (φ s))
  (hmem : ∀ s, ∀ p ∈ F.total, ((p : PUnit × ℝ).1, φ s p.2) ∈ F'.total)
  (lab : unitInterval → PUnit × ℕ → PUnit × ℕ)
  (hlab : ∀ s (p : F.total), F'.tot ⟨(p.1.1, φ s p.1.2), hmem s _ p.2⟩ = lab s (F.tot p))

/-- The map of 1-meshes over the point given by `φ s` on the coordinate. -/
def famHom (s : unitInterval) : (mk1 F).Hom (mk1 F') (StratMap.id pointStrat) :=
  ⟨{ toFun := fun p ↦ ⟨(p.1.1, φ s p.1.2), hmem s _ p.2⟩
     continuous := by
       have : Continuous fun y : ℝ ↦ φ s y :=
         hφ.comp (continuous_const.prodMk continuous_id)
       exact ((continuous_fst.comp continuous_subtypeVal).prodMk
         (this.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
     lab := lab s
     comm := hlab s
     fst := fun _ ↦ rfl
     mono := fun _ _ _ h ↦ hm s h }, PUnit.unit⟩

lemma famHom_lab (s : unitInterval) (t : PUnit × ℕ) :
    (famHom F F' φ hφ hm hmem lab hlab s).1.lab t = lab s t := rfl

/-- The maps `famHom` form a path in the space of maps of stages. -/
theorem continuous_famHom_data :
    Continuous fun s ↦ (famHom F F' φ hφ hm hmem lab hlab s).data := by
  let G : C(unitInterval × F.total, F'.total) :=
    ⟨fun q ↦ ⟨(q.2.1.1, φ q.1 q.2.1.2), hmem q.1 _ q.2.2⟩,
      ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
        (hφ.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))))).subtype_mk _⟩
  have h : (fun s ↦ (famHom F F' φ hφ hm hmem lab hlab s).data) = fun s ↦ (G.curry s, PUnit.unit) :=
    rfl
  rw [h]
  exact G.curry.continuous.prodMk continuous_const

end Path

/-! ### All maps of the closed 1-mesh `[0, 1]` -/

/-- The labels of `y ↦ s * y` on `[0, 1]`. -/
def labC (s : unitInterval) (t : PUnit × ℕ) : PUnit × ℕ :=
  (t.1, if (s : ℝ) = 0 then 1 else if (s : ℝ) < 1 then min t.2 2 else t.2)

lemma memC (s : unitInterval) :
    ∀ p ∈ closedF.total, ((p : PUnit × ℝ).1, (s : ℝ) * p.2) ∈ closedF.total := by
  rintro ⟨b, y⟩ hp
  obtain ⟨h0, h1⟩ := mem_closedF.1 hp
  obtain ⟨s0, s1⟩ := s.2
  exact mem_closedF.2 ⟨mul_nonneg s0 h0, by nlinarith⟩

lemma labC_comm (s : unitInterval) (p : closedF.total) :
    closedF.tot ⟨(p.1.1, (s : ℝ) * p.1.2), memC s _ p.2⟩ = labC s (closedF.tot p) := by
  obtain ⟨⟨b, y⟩, hp⟩ := p
  obtain ⟨h0, h1⟩ := mem_closedF.1 hp
  obtain ⟨s0, s1⟩ := s.2
  have hs0 : 0 ≤ (s : ℝ) * y := mul_nonneg s0 h0
  have hs1 : (s : ℝ) * y ≤ 1 := by nlinarith
  refine Prod.ext rfl ?_
  change closedF.height b ((s : ℝ) * y) = (labC s (_, closedF.height b y)).2
  simp only [labC, height_closedF b hs0 hs1, height_closedF b h0 h1]
  rcases s0.lt_or_eq with s0 | s0
  · rcases s1.lt_or_eq with s1 | s1
    · rcases h0.lt_or_eq with h0 | h0
      · have : (s : ℝ) * y < 1 := by nlinarith
        rcases h1.lt_or_eq with h1 | h1
        · simp [s0.ne', s1, h0.ne', h1, (mul_pos s0 h0).ne', this]
        · simp [s0.ne', s1, h1]
      · simp [s0.ne', s1, ← h0]
    · simp [s1]
  · simp [← s0]

/-- The path `y ↦ s * y` of maps `[0, 1] → [0, 1]`, from the constant map at `0` to the
identity. -/
def scaleC (s : unitInterval) : closedI.Hom closedI (StratMap.id pointStrat) :=
  famHom closedF closedF (fun s y ↦ (s : ℝ) * y)
    ((continuous_subtypeVal.comp continuous_fst).mul continuous_snd)
    (fun s _ _ h ↦ mul_le_mul_of_nonneg_left h s.2.1) memC labC labC_comm s

/-- **`ETrs` is not locally constant on all maps of the closed 1-mesh `[0, 1]`**: along the path
`y ↦ s * y`, the stratum `{1}` goes to `{0}` at `s = 0` and to `{1}` at `s = 1`. -/
theorem not_isLocallyConstant_etrsSp_closedI (hM hM' : closedI.HasEntrBundles) :
    ¬ IsLocallyConstant (etrsSp (f := StratMap.id pointStrat) hM hM') := by
  refine not_isLocallyConstant_of_path (γ := fun s ↦ ⟨(scaleC s).data, scaleC s, rfl⟩)
    ((continuous_famHom_data ..).subtype_mk _) (a := 0) (b := 1) fun e ↦ ?_
  have hp : ((PUnit.unit, 1) : PUnit × ℝ) ∈ closedF.total := mem_closedF.2 ⟨zero_le_one, le_rfl⟩
  have ht : closedF.tot ⟨_, hp⟩ = (PUnit.unit, 3) := by
    simp [tot, height_closedF PUnit.unit zero_le_one le_rfl]
  have := lab_eq_of_etrsSp_eq hM hM' _ _ e ⟨(PUnit.unit, 3), ⟨_, hp⟩, ht⟩
  change labC 0 (PUnit.unit, 3) = labC 1 (PUnit.unit, 3) at this
  simp [labC] at this

/-! ### Regular maps of the mixed 1-mesh `[0, 1)` -/

/-- The labels of `y ↦ s / 2 + (1 - s / 2) * y` on `[0, 1)`. -/
def labR (s : unitInterval) (t : PUnit × ℕ) : PUnit × ℕ := (t.1, if (s : ℝ) = 0 then t.2 else 2)

lemma memR (s : unitInterval) : ∀ p ∈ halfF.total,
    ((p : PUnit × ℝ).1, (s : ℝ) / 2 + (1 - (s : ℝ) / 2) * p.2) ∈ halfF.total := by
  rintro ⟨b, y⟩ hp
  obtain ⟨h0, h1⟩ := mem_halfF.1 hp
  obtain ⟨s0, s1⟩ := s.2
  exact mem_halfF.2 ⟨by nlinarith, by nlinarith⟩

lemma labR_comm (s : unitInterval) (p : halfF.total) :
    halfF.tot ⟨(p.1.1, (s : ℝ) / 2 + (1 - (s : ℝ) / 2) * p.1.2), memR s _ p.2⟩ =
      labR s (halfF.tot p) := by
  obtain ⟨⟨b, y⟩, hp⟩ := p
  obtain ⟨h0, h1⟩ := mem_halfF.1 hp
  obtain ⟨s0, s1⟩ := s.2
  refine Prod.ext rfl ?_
  change halfF.height b ((s : ℝ) / 2 + (1 - (s : ℝ) / 2) * y) = (labR s (_, halfF.height b y)).2
  rw [height_halfF b (by nlinarith), height_halfF b h0]
  rcases s0.lt_or_eq with s0 | s0
  · have : 0 < (s : ℝ) / 2 + (1 - (s : ℝ) / 2) * y := by nlinarith
    simp [labR, s0.ne', this.ne']
  · simp [labR, ← s0]

/-- The path `y ↦ s / 2 + (1 - s / 2) * y` of regular maps `[0, 1) → [0, 1)`, from the identity. -/
def shiftH (s : unitInterval) : halfI.Hom halfI (StratMap.id pointStrat) :=
  famHom halfF halfF (fun s y ↦ (s : ℝ) / 2 + (1 - (s : ℝ) / 2) * y)
    (((continuous_subtypeVal.comp continuous_fst).div_const 2).add
      ((continuous_const.sub ((continuous_subtypeVal.comp continuous_fst).div_const 2)).mul
        continuous_snd))
    (fun s a b h ↦ by
      have := s.2.2
      change _ + _ * a ≤ _ + _ * b
      nlinarith)
    memR labR labR_comm s

theorem continuous_shiftH : Continuous fun s ↦ (shiftH s).data :=
  continuous_famHom_data _ _ _ _ _ _ _ _

theorem isRegular_shiftH (s : unitInterval) : (shiftH s).IsRegular := by
  refine ⟨fun z hz ↦ ?_, trivial⟩
  rw [isSing_halfF] at hz ⊢
  change halfF.height _ _ ≠ 1
  obtain ⟨⟨b, y⟩, hp⟩ := z
  obtain ⟨h0, h1⟩ := mem_halfF.1 hp
  obtain ⟨s0, s1⟩ := s.2
  change halfF.height b y ≠ 1 at hz
  rw [height_halfF b h0] at hz
  have hy : y ≠ 0 := fun h ↦ hz (by simp [h])
  have : 0 < (s : ℝ) / 2 + (1 - (s : ℝ) / 2) * y := by
    have := lt_of_le_of_ne h0 (Ne.symm hy); nlinarith
  rw [height_halfF b this.le]
  simp [this.ne']

/-- **`ETrs` is not locally constant on regular maps of the mixed 1-mesh `[0, 1)`**: along the
path `y ↦ s / 2 + (1 - s / 2) * y`, the closed end `{0}` goes to `{0}` at `s = 0` and to `(0, 1)`
at `s = 1`. -/
theorem not_isLocallyConstant_etrsReg_halfI (hM hM' : halfI.HasEntrBundles) :
    ¬ IsLocallyConstant (etrsReg (f := StratMap.id pointStrat) hM hM') := by
  refine not_isLocallyConstant_of_path
    (γ := fun s ↦ ⟨(shiftH s).data, shiftH s, isRegular_shiftH s, rfl⟩)
    (continuous_shiftH.subtype_mk _) (a := 0) (b := 1) fun e ↦ ?_
  change etrsSp hM hM' ⟨(shiftH 0).data, shiftH 0, rfl⟩ =
    etrsSp hM hM' ⟨(shiftH 1).data, shiftH 1, rfl⟩ at e
  have hp : ((PUnit.unit, 0) : PUnit × ℝ) ∈ halfF.total := mem_halfF.2 ⟨le_rfl, zero_lt_one⟩
  have ht : halfF.tot ⟨_, hp⟩ = (PUnit.unit, 1) := by
    simp [tot, height_halfF PUnit.unit le_rfl]
  have := lab_eq_of_etrsSp_eq hM hM' _ _ e ⟨(PUnit.unit, 1), ⟨_, hp⟩, ht⟩
  change labR 0 (PUnit.unit, 1) = labR 1 (PUnit.unit, 1) at this
  simp [labR] at this

/-! ### Singular maps of the mixed 1-mesh `[0, 1)` -/

/-- The labels of `y ↦ (s / 2) * y` on `[0, 1)`. -/
def labS (s : unitInterval) (t : PUnit × ℕ) : PUnit × ℕ := (t.1, if (s : ℝ) = 0 then 1 else t.2)

lemma memS (s : unitInterval) : ∀ p ∈ halfF.total,
    ((p : PUnit × ℝ).1, (s : ℝ) / 2 * p.2) ∈ halfF.total := by
  rintro ⟨b, y⟩ hp
  obtain ⟨h0, h1⟩ := mem_halfF.1 hp
  obtain ⟨s0, s1⟩ := s.2
  exact mem_halfF.2 ⟨by positivity, by nlinarith⟩

lemma labS_comm (s : unitInterval) (p : halfF.total) :
    halfF.tot ⟨(p.1.1, (s : ℝ) / 2 * p.1.2), memS s _ p.2⟩ = labS s (halfF.tot p) := by
  obtain ⟨⟨b, y⟩, hp⟩ := p
  obtain ⟨h0, h1⟩ := mem_halfF.1 hp
  obtain ⟨s0, s1⟩ := s.2
  refine Prod.ext rfl ?_
  change halfF.height b ((s : ℝ) / 2 * y) = (labS s (_, halfF.height b y)).2
  rw [height_halfF b (by positivity), height_halfF b h0]
  rcases s0.lt_or_eq with s0 | s0
  · rcases h0.lt_or_eq with h0 | h0
    · simp [labS, s0.ne', h0.ne', (mul_pos (half_pos s0) h0).ne']
    · simp [labS, s0.ne', ← h0]
  · simp [labS, ← s0]

/-- The path `y ↦ (s / 2) * y` of singular maps `[0, 1) → [0, 1)`, from the constant map at `0`. -/
def scaleH (s : unitInterval) : halfI.Hom halfI (StratMap.id pointStrat) :=
  famHom halfF halfF (fun s y ↦ (s : ℝ) / 2 * y)
    (((continuous_subtypeVal.comp continuous_fst).div_const 2).mul continuous_snd)
    (fun s _ _ h ↦ mul_le_mul_of_nonneg_left h (by linarith [s.2.1]))
    memS labS labS_comm s

theorem continuous_scaleH : Continuous fun s ↦ (scaleH s).data :=
  continuous_famHom_data _ _ _ _ _ _ _ _

theorem isSingular_scaleH (s : unitInterval) : (scaleH s).IsSingular := by
  refine ⟨fun z hz ↦ ?_, trivial⟩
  rw [isSing_halfF] at hz ⊢
  change (halfF.tot ⟨_, memS s _ z.2⟩).2 = 1
  rw [labS_comm s z]
  simp only [labS]
  split_ifs
  · rfl
  · exact hz

/-- **`ETrs` is not locally constant on singular maps of the mixed 1-mesh `[0, 1)`**: along the
path `y ↦ (s / 2) * y`, the open stratum `(0, 1)` goes to `{0}` at `s = 0` and to `(0, 1)` at
`s = 1`. -/
theorem not_isLocallyConstant_etrsSing_halfI (hM hM' : halfI.HasEntrBundles) :
    ¬ IsLocallyConstant (etrsSing (f := StratMap.id pointStrat) hM hM') := by
  refine not_isLocallyConstant_of_path
    (γ := fun s ↦ ⟨(scaleH s).data, scaleH s, isSingular_scaleH s, rfl⟩)
    (continuous_scaleH.subtype_mk _) (a := 0) (b := 1) fun e ↦ ?_
  change etrsSp hM hM' ⟨(scaleH 0).data, scaleH 0, rfl⟩ =
    etrsSp hM hM' ⟨(scaleH 1).data, scaleH 1, rfl⟩ at e
  have hp : ((PUnit.unit, 1 / 2) : PUnit × ℝ) ∈ halfF.total :=
    mem_halfF.2 ⟨by norm_num, by norm_num⟩
  have ht : halfF.tot ⟨_, hp⟩ = (PUnit.unit, 2) := by
    change (PUnit.unit, halfF.height PUnit.unit (1 / 2)) = _
    rw [height_halfF _ (by norm_num)]
    norm_num
  have := lab_eq_of_etrsSp_eq hM hM' _ _ e ⟨(PUnit.unit, 2), ⟨_, hp⟩, ht⟩
  change labS 0 (PUnit.unit, 2) = labS 1 (PUnit.unit, 2) at this
  simp [labS] at this

end FCT.Mesh.Tests.RigidCex
