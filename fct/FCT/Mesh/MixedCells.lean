module

public import FCT.Mesh.Lifts
public import FCT.Realization.Tower
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Strata of mixed meshes are open cells; closed meshes are regular cell complexes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Lemma 4.1.64 and Obs 4.1.75
(`n`-meshes are cellular); `docs/ReferenceResults.md` row DD5.

**The local lemma.**  The arXiv version of the join-stability argument (proof of the lemma that
joined strata are bounded by continuous sections, AMS Lemma 5.2.18) used the cellularity of
general meshes only to know that each stratum of the lower mesh is an open disk of some
dimension.  That holds for every family of 1-meshes, with no bundle condition: over a base stratum
the family is trivial (`MeshFamily.trivialization`, Obs 4.1.34), and a fibre stratum is a point
or a bounded open interval (`MeshFamily.fibreStratum_eq`).  So:

* **`MeshFamily.isEuclideanStrat_tot`**: if every nonempty base stratum is homeomorphic to some
  `Fin d → ℝ`, so is every nonempty total stratum.
* **`MeshTower.forall_isEuclideanStrat`**: in every mesh tower over such a base (in particular in
  every `n`-mesh, open, closed or mixed: `NMesh.forall_isEuclideanStrat`) every stratum of every
  stage is homeomorphic to a Euclidean space.

**Uniform closed case.**  A closed 1-mesh bundle over a regular-cell stratification has a
regular-cell total stratification (**`MeshFamily.IsClosedBundle.isRegularCellStrat`**, from F2's
`IsClosedBundle.isRegularCell` and frontier-constructibility).  So every stage of a closed mesh
tower over a regular-cell base is a regular-cell stratification, and in particular cellular
(**`MeshTower.forall_isRegularCellStrat`**, **`NMesh.forall_isCellular_of_isClosedTower`**).

`MeshTower.Forall P T` says that the total stratification of every stage of `T` has property `P`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace FCT.Mesh

universe u v

/-! ### Euclidean strata -/

section Euclid

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- Every nonempty stratum is homeomorphic to a Euclidean space `Fin d → ℝ`. -/
def IsEuclideanStrat (τ : X → I) : Prop :=
  ∀ i, (τ ⁻¹' {i}).Nonempty → ∃ d : ℕ, Nonempty (τ ⁻¹' {i} ≃ₜ (Fin d → ℝ))

/-- A bounded open interval is homeomorphic to the line. -/
def iooHomeo {a c : ℝ} (h : a < c) : Ioo a c ≃ₜ (Fin 1 → ℝ) := by
  have hca : 0 < c - a := sub_pos.2 h
  let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-((a + c) / 2))).trans
    (Homeomorph.mulRight₀ (2 / (c - a)) (by positivity))
  have he : e '' Ioo a c = Ioo (-1) 1 := by
    ext z
    simp only [e, mem_image, mem_Ioo, Homeomorph.trans_apply, Homeomorph.coe_addRight,
      Homeomorph.coe_mulRight₀]
    constructor
    · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
      have hx : (x + -((a + c) / 2)) * (2 / (c - a)) = (2 * x - a - c) / (c - a) := by
        field_simp; ring
      rw [hx, lt_div_iff₀ hca, div_lt_iff₀ hca]
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      refine ⟨z * (c - a) / 2 + (a + c) / 2, ⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · nlinarith
      · field_simp; ring
  exact ((e.image (Ioo a c)).trans (Homeomorph.setCongr he)).trans
    ((orderIsoIooNegOneOne ℝ).toHomeomorph.symm.trans (Homeomorph.funUnique (Fin 1) ℝ).symm)

/-- A singleton is homeomorphic to `Fin 0 → ℝ`. -/
def singletonHomeo (c : ℝ) : ({c} : Set ℝ) ≃ₜ (Fin 0 → ℝ) :=
  Homeomorph.homeomorphOfUnique _ _

end Euclid

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}

/-! ### Fibre strata -/

lemma lo_le_cut (b : B) {i : ℕ} (hi : i < F.ncut (σ b)) : F.lo b ≤ F.cut (σ b) i b := by
  rcases (F.cut_mem b hi).1 with h | ⟨-, h⟩
  exacts [h.le, h.ge]

lemma cut_le_hi (b : B) {i : ℕ} (hi : i < F.ncut (σ b)) : F.cut (σ b) i b ≤ F.hi b := by
  rcases (F.cut_mem b hi).2 with h | ⟨-, h⟩
  exacts [h.le, h.le]

variable (F) in
/-- The points of the fibre over `b` at height `h`: one stratum of the fibre. -/
def fibreStratum (b : B) (h : ℕ) : Set ℝ := {y | y ∈ F.supp b ∧ F.height b y = h}

/-- **Fibre strata are points or bounded open intervals.** -/
theorem fibreStratum_eq {b : B} {h : ℕ} {y₀ : ℝ} (hy₀ : y₀ ∈ F.fibreStratum b h) :
    F.fibreStratum b h = {y₀} ∨ ∃ a c, a < c ∧ F.fibreStratum b h = Ioo a c := by
  obtain ⟨hs₀, hh₀⟩ := hy₀
  by_cases hc₀ : y₀ ∈ F.cutSet b
  · left
    obtain ⟨j, hj, hjy⟩ := F.mem_cutSet.1 hc₀
    have hh : h = 2 * j + 1 := by rw [← hh₀]; exact F.height_eq_odd_iff.2 ⟨hj, hjy.symm⟩
    ext y
    simp only [fibreStratum, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨-, hy⟩
      rw [hh] at hy
      rw [(F.height_eq_odd_iff.1 hy).2, hjy]
    · rintro rfl; exact ⟨hs₀, hh₀⟩
  · right
    set G := F.compact
    have hG : G.loClosed (σ b) ∧ G.hiClosed (σ b) := F.compact_closed b
    have hs₀' : y₀ ∈ G.supp b := total_subset_compact (F := F) (a := (b, y₀)) hs₀
    have hc₀' : y₀ ∉ G.cutSet b := fun h' ↦ hc₀ ((mem_compact_cutSet hs₀).1 h')
    obtain ⟨hk₁, hk₂⟩ := below_bounds_of_closed hG hs₀' hc₀'
    set k := G.below b y₀
    refine ⟨G.cut (σ b) (k - 1) b, G.cut (σ b) k b, G.cut_lt b (by omega) hk₂, ?_⟩
    have hh : h = 2 * F.below b y₀ := by rw [← hh₀]; exact F.height_even_of_notMem hc₀
    have hk : k = F.below b y₀ + F.loNew (σ b) := compact_below hs₀
    ext y
    simp only [fibreStratum, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨hs, hy⟩
      have hc : y ∉ F.cutSet b := by
        intro hc
        obtain ⟨j, hj, hjy⟩ := F.mem_cutSet.1 hc
        rw [F.height_eq_odd_iff.2 ⟨hj, hjy.symm⟩] at hy
        omega
      have hc' : y ∉ G.cutSet b := fun h' ↦ hc ((mem_compact_cutSet hs).1 h')
      rw [F.height_even_of_notMem hc] at hy
      have : G.below b y = k := by rw [compact_below hs, hk]; omega
      exact (below_eq_iff_of_notMem hc' hk₁ hk₂).1 this
    · rintro ⟨h₁, h₂⟩
      have hc' : y ∉ G.cutSet b := by
        intro hc
        obtain ⟨j, hj, hjy⟩ := G.mem_cutSet.1 hc
        rw [← hjy] at h₁ h₂
        have h₃ : k ≤ j := by
          by_contra h'
          exact h₁.not_ge (G.cut_le (j := k - 1) (by omega) (by omega))
        exact h₂.not_ge (G.cut_le h₃ hj)
      have hs : y ∈ F.supp b := by
        have hlo : F.lo b < y := (G.lo_le_cut b (i := k - 1) (by omega)).trans_lt h₁
        have hhi : y < F.hi b := h₂.trans_le (G.cut_le_hi b hk₂)
        exact ⟨Or.inl hlo, Or.inl hhi⟩
      have hc : y ∉ F.cutSet b := fun h' ↦ hc' ((mem_compact_cutSet hs).2 h')
      have hb := (below_eq_iff_of_notMem hc' hk₁ hk₂).2 ⟨h₁, h₂⟩
      rw [compact_below hs, hk] at hb
      refine ⟨hs, ?_⟩
      rw [F.height_even_of_notMem hc, hh]
      omega

/-- A nonempty fibre stratum is homeomorphic to `Fin 0 → ℝ` or `Fin 1 → ℝ`. -/
theorem exists_homeomorph_fibreStratum {b : B} {h : ℕ} (hne : (F.fibreStratum b h).Nonempty) :
    ∃ e : ℕ, Nonempty (F.fibreStratum b h ≃ₜ (Fin e → ℝ)) := by
  obtain ⟨y₀, hy₀⟩ := hne
  rcases fibreStratum_eq hy₀ with he | ⟨a, c, hac, he⟩
  · exact ⟨0, ⟨(Homeomorph.setCongr he).trans (singletonHomeo y₀)⟩⟩
  · exact ⟨1, ⟨(Homeomorph.setCongr he).trans (iooHomeo hac)⟩⟩

/-! ### Total strata over a base stratum -/

lemma fst_of_mem_stratum {s : S} {h : ℕ} (q : F.tot ⁻¹' {(s, h)}) : σ q.1.1.1 = s :=
  congrArg Prod.fst q.2

lemma height_of_mem_stratum {s : S} {h : ℕ} (q : F.tot ⁻¹' {(s, h)}) :
    F.height q.1.1.1 q.1.1.2 = h :=
  congrArg Prod.snd q.2

variable (F) in
/-- **A total stratum is a product** of its base stratum and a fibre stratum over any point `b₀`
of that base stratum, through the fibre maps of the trivialization (Obs 4.1.34). -/
def stratumHomeo (s : S) (h : ℕ) (b₀ : B) (hb₀ : σ b₀ = s) :
    F.tot ⁻¹' {(s, h)} ≃ₜ (σ ⁻¹' {s}) × F.fibreStratum b₀ h where
  toFun q := by
    refine (⟨q.1.1.1, fst_of_mem_stratum q⟩, ⟨F.fibreMap s q.1.1.1 b₀ q.1.1.2, ?_, ?_⟩)
    · exact fibreMap_mem (fst_of_mem_stratum q) hb₀ q.1.2
    · rw [height_fibreMap (fst_of_mem_stratum q) hb₀ q.1.2]; exact height_of_mem_stratum q
  invFun x := by
    refine ⟨⟨(x.1.1, F.fibreMap s b₀ x.1.1 x.2.1), fibreMap_mem hb₀ x.1.2 x.2.2.1⟩, ?_⟩
    show (σ x.1.1, F.height x.1.1 (F.fibreMap s b₀ x.1.1 x.2.1)) = (s, h)
    rw [height_fibreMap hb₀ x.1.2 x.2.2.1, x.2.2.2]
    exact Prod.ext x.1.2 rfl
  left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl
    (fibreMap_fibreMap (fst_of_mem_stratum q) hb₀ q.1.2)))
  right_inv x := Prod.ext rfl (Subtype.ext (fibreMap_fibreMap hb₀ x.1.2 x.2.2.1))
  continuous_toFun := by
    have hf : Continuous fun q : F.tot ⁻¹' {(s, h)} ↦ q.1.1.1 :=
      continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    refine (hf.subtype_mk _).prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_pl
      (fun k hk ↦ continuous_knot hf fst_of_mem_stratum (lt_ncut_of_le_nknot hb₀ hk))
      (fun k _ ↦ continuous_const)
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))
      (fun q k hk ↦ knot_lt (fst_of_mem_stratum q) hk)
  continuous_invFun := by
    have hf : Continuous fun x : (σ ⁻¹' {s}) × F.fibreStratum b₀ h ↦ (x.1 : B) :=
      continuous_subtypeVal.comp continuous_fst
    refine Continuous.subtype_mk (Continuous.subtype_mk (hf.prodMk ?_) _) _
    exact continuous_pl (fun k _ ↦ continuous_const)
      (fun k hk ↦ continuous_knot hf (fun x ↦ x.1.2) (lt_ncut_of_le_nknot hb₀ hk))
      (continuous_subtypeVal.comp continuous_snd) (fun _ k hk ↦ knot_lt hb₀ hk)

/-- **Strata of a family of 1-meshes over a base with Euclidean strata are Euclidean** (the
local form of DD Obs 4.1.75 used at the join-stability step): no bundle condition is needed. -/
theorem isEuclideanStrat_tot (hσ : IsEuclideanStrat σ) : IsEuclideanStrat F.tot := by
  rintro ⟨s, h⟩ ⟨q₀, hq₀⟩
  have hs : σ q₀.1.1 = s := congrArg Prod.fst hq₀
  obtain ⟨d, ⟨e₁⟩⟩ := hσ s ⟨q₀.1.1, hs⟩
  have hne : (F.fibreStratum q₀.1.1 h).Nonempty := ⟨q₀.1.2, q₀.2, congrArg Prod.snd hq₀⟩
  obtain ⟨d', ⟨e₂⟩⟩ := exists_homeomorph_fibreStratum hne
  exact ⟨d + d', ⟨((F.stratumHomeo s h q₀.1.1 hs).trans (e₁.prodCongr e₂)).trans
    (Fin.appendHomeomorph d d')⟩⟩

/-! ### Closed bundles over regular-cell bases -/

lemma isClosed_total_of_closed (hF : F.IsBundle)
    (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) : IsClosed F.total := by
  have : F.total = {p : B × ℝ | F.lo p.1 ≤ p.2 ∧ p.2 ≤ F.hi p.1} := by
    ext p
    refine ⟨fun hp ↦ ⟨F.lo_le_of_mem hp, F.le_hi_of_mem hp⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
    · exact h₁.lt_or_eq.imp_right fun h ↦ ⟨(hcl p.1).1, h.symm⟩
    · exact h₂.lt_or_eq.imp_right fun h ↦ ⟨(hcl p.1).2, h⟩
  rw [this]
  exact (isClosed_le (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd (hF.continuous_hi.comp continuous_fst))

/-- **Closed 1-mesh bundles over regular-cell stratifications have regular-cell total
stratifications** (DD Lemma 4.1.64, uniform closed case). -/
theorem IsClosedBundle.isRegularCellStrat [T2Space B] (hF : F.IsClosedBundle)
    (hB : IsRegularCellStrat σ) : IsRegularCellStrat F.tot :=
  ⟨fun _ ht ↦ IsRegularCell.of_image_val (isClosed_total_of_closed hF.1 hF.2)
    (hF.isRegularCell hB.isRegularCell ht),
    hF.1.isFrontierConstructible_of_closed hF.hasSingularLimits hF.2 hB.frontier⟩

end MeshFamily

/-! ### Towers -/

/-- A regular-cell stratification of a Hausdorff space is cellular (over itself). -/
theorem IsRegularCellStrat.isCellular {X : Type u} [TopologicalSpace X] [T2Space X] {I : Type u}
    {τ : X → I} (h : IsRegularCellStrat τ) : IsCellular τ :=
  ⟨X, inferInstance, inferInstance, I, τ, id, h, IsInducing.id, fun r _ ↦ ⟨r, image_id _⟩⟩

namespace MeshTower

/-- Every stage of the tower has a total stratification with property `P`. -/
def Forall (P : ∀ {X : Type u} [TopologicalSpace X] {I : Type v}, (X → I) → Prop) :
    {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩ => P F.tot ∧ Forall P T

lemma Forall.mono {P Q : ∀ {X : Type u} [TopologicalSpace X] {I : Type v}, (X → I) → Prop}
    (hPQ : ∀ {X : Type u} [TopologicalSpace X] {I : Type v} (τ : X → I), P τ → Q τ) :
    {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (T : MeshTower n σ) → T.Forall P → T.Forall Q
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩ => ⟨hPQ _ hF, Forall.mono hPQ T hT⟩

/-- **Every stratum of every stage of a mesh tower over a base with Euclidean strata is
Euclidean.** -/
theorem forall_isEuclideanStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → IsEuclideanStrat σ → (T : MeshTower n σ) →
    T.Forall IsEuclideanStrat
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, hσ, ⟨F, T⟩ =>
    ⟨MeshFamily.isEuclideanStrat_tot hσ, forall_isEuclideanStrat
      (MeshFamily.isEuclideanStrat_tot (F := F) hσ) T⟩

/-- **Every stage of a closed mesh tower over a regular-cell base is a regular-cell
stratification** (DD Obs 4.1.75, uniform closed case). -/
theorem forall_isRegularCellStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [T2Space B] →
    {S : Type v} → {σ : B → S} → IsRegularCellStrat σ → (T : MeshTower n σ) →
    T.IsClosedTower → T.Forall (fun {X} _ {_} τ ↦ T2Space X ∧ IsRegularCellStrat τ)
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, hσ, ⟨_, T⟩, ⟨hF, hT⟩ =>
    ⟨⟨inferInstance, hF.isRegularCellStrat hσ⟩,
      forall_isRegularCellStrat (hF.isRegularCellStrat hσ) T hT⟩

end MeshTower

/-- The point is Euclidean. -/
lemma isEuclideanStrat_pointStrat : IsEuclideanStrat pointStrat.{u, v} := fun i _ ↦
  haveI : Unique (pointStrat.{u, v} ⁻¹' {i}) :=
    ⟨⟨⟨PUnit.unit, Subsingleton.elim _ _⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  ⟨0, ⟨Homeomorph.homeomorphOfUnique _ _⟩⟩

/-- The point is a regular cell. -/
lemma isRegularCell_univ_of_subsingleton {X : Type u} [TopologicalSpace X] [Subsingleton X]
    (x : X) : IsRegularCell (univ : Set X) := by
  refine ⟨0, fun _ ↦ x, continuous_const, fun a b _ ↦ Subsingleton.elim a b, ?_, fun z ↦ ?_⟩
  · rw [closure_univ]; exact eq_univ_of_forall fun y ↦ ⟨⟨0, by simp⟩, Subsingleton.elim _ _⟩
  · simp only [mem_univ, true_iff]
    rw [Subsingleton.elim (z : EuclideanSpace ℝ (Fin 0)) 0]
    exact Metric.mem_ball_self one_pos

lemma isRegularCellStrat_of_subsingleton {X : Type u} [TopologicalSpace X] [Subsingleton X]
    {I : Type v} [Subsingleton I] (τ : X → I) : IsRegularCellStrat τ := by
  refine ⟨fun i ⟨x, _⟩ ↦ ?_, fun r s _ y hy ↦ ?_⟩
  · rw [show τ ⁻¹' {i} = univ from eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _]
    exact isRegularCell_univ_of_subsingleton x
  · rw [show τ ⁻¹' {r} = univ from eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _, closure_univ]
    trivial

lemma isRegularCellStrat_pointStrat : IsRegularCellStrat pointStrat.{u, v} :=
  isRegularCellStrat_of_subsingleton _

namespace NMesh

/-- **Strata of `n`-meshes are open cells** (the local lemma behind DD Obs 4.1.75): in every
`n`-mesh, open, closed or mixed, every stratum of every stage is homeomorphic to `Fin d → ℝ` for
some `d`. -/
theorem forall_isEuclideanStrat {n : ℕ} (M : NMesh n) : M.Forall IsEuclideanStrat :=
  MeshTower.forall_isEuclideanStrat isEuclideanStrat_pointStrat M

/-- **Closed `n`-meshes are cellular** (DD Obs 4.1.75, uniform closed case): every stage is a
regular-cell stratification of a Hausdorff space. -/
theorem forall_isCellular_of_isClosedTower {n : ℕ} (M : NMesh n) (hM : M.IsClosedTower) :
    M.Forall IsCellular :=
  (MeshTower.forall_isRegularCellStrat isRegularCellStrat_pointStrat M hM).mono
    fun _ ⟨_, h⟩ ↦ h.isCellular

end NMesh

end FCT.Mesh
