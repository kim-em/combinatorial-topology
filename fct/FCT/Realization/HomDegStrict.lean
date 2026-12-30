module

public import FCT.Realization.LCTotals

/-!
# Mesh degeneracies with the interval-strata clause

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Term 4.17 and Term 4.59: a
1-mesh degeneracy is a surjective singular mesh map that maps every interval stratum either
homeomorphically onto its image stratum or onto a point stratum. `MeshFamily.Hom.IsDegeneracy`
(FCT/Realization/HomCrsMsh.lean) omits the interval-strata clause; here it is added.

* `MeshFamily.Hom.IntvStrict` (FCT/Realization/HomFibre.lean): two points of one stratum of a
  fibre whose image stratum is not singular have strictly ordered images.
* **`MeshFamily.Hom.IntvHomeoOrPt`** (DD's clause, literally) and
  **`MeshFamily.Hom.intvStrict_iff`**: for singular maps surjective on fibres the two agree. The
  restriction to an interval stratum not sent to a point stratum is a strictly increasing surjection
  onto the image stratum, hence a homeomorphism (`MeshFamily.Hom.eq_height_of_image`: a preimage of
  a point of the image stratum lies in the stratum, since a cut between them would be sent into the
  interval stratum).
* **`MeshFamily.Hom.IsStrictDegeneracy`** (degeneracy with the interval-strata clause) and
  **`MeshTower.Hom.IsStrictDegeneracy`** (every level), with
  `MeshTower.Hom.isStrictDegeneracy_iff`, `MeshTower.Hom.IsStrictDegeneracy.isDegeneracy` and
  `MeshTower.Hom.isStrictDegeneracy_iff_of_isFibBij` (the clause is automatic for maps bijective on
  fibres).
* **`MeshTower.isDegeneracy_etrsGenMap_of_strict`**: the entrance path truss map of a mesh
  degeneracy is a truss degeneracy.
* **`MeshTower.StrictDegMshHomSp`**, `MeshTower.etrsStrictDegMsh`,
  **`MeshTower.isLocallyConstant_etrsStrictDegMsh`** (DD Prop 4.82 on these spaces).
* Weak faithfulness: the lifts keep the clause (`MeshTower.exists_lift_rel`,
  `MeshTower.exists_liftP_rel`), so **`MeshTower.contractibleSpace_strictDegMshFib`** (closed),
  **`MeshTower.contractibleSpace_strictDegMshFib_lc`** (stage totals locally compact),
  `MeshTower.contractibleSpace_strictDegMshFib_open`, and for `n`-meshes
  **`NMesh.contractibleSpace_strictDegMshFib`**, `NMesh.contractibleSpace_strictDegMshFib_open`,
  **`NMesh.contractibleSpace_strictDegMshFib_mixed`**,
  `NMesh.contractibleSpace_strictDegMshFib_of_allRegEndsMono`: nonempty fibres are contractible.

* `MeshFamily.exists_isDegeneracy_not_intvStrict`: the clause is not implied by the other
  conditions (a plateau map of the closed unit interval).

**Fullness.** The realization `DegMshGenAux` of a truss degeneracy (FCT/Realization/DegMshGen.lean)
need not be strictly increasing on the interval strata it does not collapse. Example: the
degeneracy of closed 2-trusses that collapses the right edge of the square onto a point (the fibre
over the right end of the base has three elements, which go to one element). Let `a` be the element
of the open square and `e` one of the three elements over the right end. Over a base point at
weight `λ` towards the right end, the realization sends the three points `(1 - λ) a + λ e` of the
realization of the total poset to one point, while their heights differ. For closed sources this is
repaired by straightening (FCT/Realization/HomStraight.lean: `NMesh.exists_isStrictDegeneracy_etrs`
and `meshStrictDegWeakEquivClosed`), and for open and mixed sources by straightening over partial
cellular models (FCT/Realization/HomStraightOpen.lean: `NMesh.exists_isStrictDegeneracy_etrs_open`,
`NMesh.contractibleSpace_strictDegMshFib_open_full`, `meshStrictDegWeakEquivOpen`,
`NMesh.contractibleSpace_strictDegMshFib_mixed_full` and `meshStrictDegWeakEquivMixed`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### The interval-strata clause, literally -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f : StratMap σ σ'}

/-- Strata of a fibre are intervals. -/
instance ordConnected_fibreStratum (b : B) (k : ℕ) : (F.fibreStratum b k).OrdConnected := by
  refine ⟨fun y hy y' hy' w hw ↦ ⟨mem_supp_of_between hy.1 hy'.1 hw.1 hw.2, ?_⟩⟩
  exact le_antisymm (hy'.2 ▸ F.height_mono hw.2) (hy.2 ▸ F.height_mono hw.1)

/-- The point of the total space at a height in the fibre over `b`. -/
abbrev pt {b : B} {y : ℝ} (hy : y ∈ F.supp b) : F.total := ⟨(b, y), hy⟩

/-- The height of the image of a point, read over the image of the base point. -/
lemma Hom.height_image (c : Hom F F' f) (p : F.total) :
    F'.height (f.toFun p.1.1) (c.toFun p).1.2 = (F'.tot (c.toFun p)).2 := by
  change _ = F'.height (c.toFun p).1.1 (c.toFun p).1.2
  rw [c.fst]

/-- **A preimage of a point of an interval image stratum lies in the stratum**: for a singular map,
if two points of a fibre have the same image stratum, and it is not singular, they are in the same
stratum (a cut between them would be sent into the image stratum). -/
lemma Hom.eq_height_of_image {c : Hom F F' f} (hs : c.IsSingular) {p q : F.total}
    (hb : p.1.1 = q.1.1) (hl : F'.tot (c.toFun p) = F'.tot (c.toFun q))
    (hn : ¬ F'.IsSing (F'.tot (c.toFun q))) : F.tot p = F.tot q := by
  -- the ordered case
  have key : ∀ p q : F.total, p.1.1 = q.1.1 → p.1.2 ≤ q.1.2 →
      F'.tot (c.toFun p) = F'.tot (c.toFun q) → ¬ F'.IsSing (F'.tot (c.toFun q)) →
      F.height q.1.1 p.1.2 = F.height q.1.1 q.1.2 := by
    intro p q hb hle hl hn
    set b := q.1.1
    have hpb : p.1.2 ∈ F.supp b := hb ▸ p.2
    by_contra hne
    have hlt : F.height b p.1.2 < F.height b q.1.2 :=
      lt_of_le_of_ne (F.height_mono hle) hne
    -- a cut between the two points
    obtain ⟨r, hr₁, hr₂, hrs⟩ : ∃ r, p.1.2 ≤ r ∧ r ≤ q.1.2 ∧ F.height b r % 2 = 1 := by
      rcases Nat.even_or_odd' (F.height b q.1.2) with ⟨m, hm | hm⟩
      · have hm1 : 1 ≤ m := by omega
        have hj : m - 1 < F.ncut (σ b) := by
          have := F.height_le_two_ncut b q.1.2; omega
        refine ⟨F.cut (σ b) (m - 1) b, (F.le_cut_iff_height hj).2 (by omega),
          (F.cut_le_iff_height hj).2 (by omega), ?_⟩
        rw [(F.height_eq_odd_iff (i := m - 1)).2 ⟨hj, rfl⟩]
        omega
      · exact ⟨q.1.2, hle, le_rfl, by omega⟩
    have hrb : r ∈ F.supp b := mem_supp_of_between hpb q.2 hr₁ hr₂
    have hsr : F'.IsSing (F'.tot (c.toFun (pt hrb))) :=
      hs _ ((isSing_tot_iff_odd (F := F) (pt hrb)).2 hrs)
    rw [isSing_tot_iff_odd, ← c.height_image] at hsr
    rw [isSing_tot_iff_odd, ← c.height_image] at hn
    have e₁ := F'.height_mono (b := f.toFun b) (c.mono (pt hpb) (pt hrb) rfl hr₁)
    have e₂ := F'.height_mono (b := f.toFun b) (c.mono (pt hrb) q rfl hr₂)
    have hpq : F'.height (f.toFun b) (c.toFun (pt hpb)).1.2 =
        F'.height (f.toFun b) (c.toFun q).1.2 := by
      rw [c.height_image (pt hpb), c.height_image q]
      have : pt hpb = p := Subtype.ext (Prod.ext hb.symm rfl)
      rw [this, hl]
    change F'.height (f.toFun (pt hrb).1.1) _ % 2 = 1 at hsr
    change F'.height (f.toFun b) _ ≤ F'.height (f.toFun b) _ at e₁ e₂
    change ¬ F'.height (f.toFun b) _ % 2 = 1 at hn
    change F'.height (f.toFun b) _ % 2 = 1 at hsr
    omega
  refine Prod.ext (by change σ p.1.1 = σ q.1.1; rw [hb]) ?_
  change F.height p.1.1 p.1.2 = F.height q.1.1 q.1.2
  rcases le_total p.1.2 q.1.2 with h | h
  · rw [hb]; exact key p q hb h hl hn
  · rw [← hb]; exact (key q p hb.symm h hl.symm (hl ▸ hn)).symm

/-- **DD's interval-strata clause** (Term 4.17), literally: every interval stratum of a fibre is
sent onto a point stratum, or homeomorphically onto its image stratum, by the map of fibres. -/
def Hom.IntvHomeoOrPt (c : Hom F F' f) : Prop :=
  ∀ p : F.total, ¬ F.IsSing (F.tot p) → F'.IsSing (F'.tot (c.toFun p)) ∨
    ∃ e : F.fibreStratum p.1.1 (F.tot p).2 ≃ₜ
        F'.fibreStratum (f.toFun p.1.1) (F'.tot (c.toFun p)).2,
      ∀ y, (e y : ℝ) = (c.toFun (pt y.2.1)).1.2

/-- **The interval-strata clause in strict form agrees with DD's**, for singular maps surjective on
fibres. -/
theorem Hom.intvStrict_iff {c : Hom F F' f} (hs : c.IsSingular) (hsu : c.FibSurj) :
    c.IntvStrict ↔ c.IntvHomeoOrPt := by
  constructor
  · intro hc p _
    by_cases hp : F'.IsSing (F'.tot (c.toFun p))
    · exact .inl hp
    right
    set b := p.1.1
    set I := F.fibreStratum b (F.tot p).2
    set J := F'.fibreStratum (f.toFun b) (F'.tot (c.toFun p)).2
    have htot : ∀ y : I, F.tot (pt y.2.1) = F.tot p := fun y ↦ Prod.ext rfl y.2.2
    have hlab : ∀ y : I, F'.tot (c.toFun (pt y.2.1)) = F'.tot (c.toFun p) := fun y ↦ by
      rw [c.comm, c.comm, htot]
    let g : I → J := fun y ↦ ⟨(c.toFun (pt y.2.1)).1.2, by
      have h1 : (c.toFun (pt y.2.1)).1.2 ∈ F'.supp (c.toFun (pt y.2.1)).1.1 :=
        (c.toFun (pt y.2.1)).2
      rw [c.fst] at h1
      exact ⟨h1, (c.height_image (pt y.2.1)).trans (congrArg Prod.snd (hlab y))⟩⟩
    have hmono : StrictMono g := fun y y' h ↦
      hc (pt y.2.1) (pt y'.2.1) rfl ((htot y).trans (htot y').symm) (by rw [hlab]; exact hp) h
    have hsurj : Function.Surjective g := by
      intro y'
      obtain ⟨q, hqb, hq⟩ := hsu b (pt y'.2.1) rfl
      have hqt : F.tot q = F.tot p := by
        refine Hom.eq_height_of_image hs hqb ?_ hp
        rw [hq]
        exact Prod.ext (by change σ' (f.toFun b) = σ' (c.toFun p).1.1; rw [c.fst])
          y'.2.2
      have hq2 : q.1.2 ∈ F.supp q.1.1 := q.2
      rw [hqb] at hq2
      have hqI : q.1.2 ∈ I := ⟨hq2, by
        rw [← hqb]; exact congrArg Prod.snd hqt⟩
      refine ⟨⟨q.1.2, hqI⟩, Subtype.ext ?_⟩
      change (c.toFun (pt hqI.1)).1.2 = y'.1
      have : pt hqI.1 = q := Subtype.ext (Prod.ext hqb.symm rfl)
      rw [this, hq]
    exact ⟨(hmono.orderIsoOfSurjective g hsurj).toHomeomorph, fun _ ↦ rfl⟩
  · intro hc p q hb ht hn hlt
    have hp : ¬ F.IsSing (F.tot p) := by
      intro hsp
      rw [isSing_tot_iff_odd] at hsp
      have := F.eq_of_height_eq_odd (b := p.1.1) (y := p.1.2) (y' := q.1.2)
        (by
          have h := congrArg Prod.snd ht
          change F.height p.1.1 p.1.2 = F.height q.1.1 q.1.2 at h
          rw [h, hb]) hsp
      exact hlt.ne this
    rcases hc p hp with h | ⟨e, he⟩
    · exact absurd h hn
    have hpI : p.1.2 ∈ F.fibreStratum p.1.1 (F.tot p).2 := ⟨p.2, rfl⟩
    have hqI : q.1.2 ∈ F.fibreStratum p.1.1 (F.tot p).2 :=
      ⟨hb ▸ q.2, by rw [hb]; exact (congrArg Prod.snd ht).symm⟩
    have e₁ := he ⟨_, hpI⟩
    have e₂ := he ⟨_, hqI⟩
    have hpp : pt hpI.1 = p := rfl
    have hqq : pt hqI.1 = q := Subtype.ext (Prod.ext hb rfl)
    simp only [hpp, hqq] at e₁ e₂
    refine lt_of_le_of_ne (c.mono p q hb hlt.le) fun h ↦ hlt.ne ?_
    have : e ⟨_, hpI⟩ = e ⟨_, hqI⟩ := Subtype.ext (by rw [e₁, e₂, h])
    exact congrArg Subtype.val (e.injective this)

/-- A **mesh degeneracy** of 1-mesh families in DD's sense (Term 4.17, with the endpoint condition
of Term 2.214): a mesh degeneracy in the sense of `Hom.IsDegeneracy` that is strictly increasing on
the interval strata it does not collapse. -/
def Hom.IsStrictDegeneracy (c : Hom F F' f) : Prop := c.IsDegeneracy ∧ c.IntvStrict

/-- **The strict degeneracies are DD's**: singular, surjective on fibres, keeping endpoint types,
and sending every interval stratum onto a point stratum or homeomorphically onto its image
stratum. -/
theorem Hom.isStrictDegeneracy_iff (c : Hom F F' f) :
    c.IsStrictDegeneracy ↔ c.IsDegeneracy ∧ c.IntvHomeoOrPt :=
  ⟨fun h ↦ ⟨h.1, (Hom.intvStrict_iff h.1.1 h.1.2.1).1 h.2⟩,
    fun h ↦ ⟨h.1, (Hom.intvStrict_iff h.1.1 h.1.2.1).2 h.2⟩⟩

/-! ### The clause is not automatic -/

/-- The closed unit interval with cuts at its ends, as a family over the point. -/
def unitFamily : MeshFamily pointStrat.{0, 0} where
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
    interval_cases i
    · exact ⟨Or.inr ⟨trivial, by simp⟩, Or.inl (by simp)⟩
    · exact ⟨Or.inl (by simp), Or.inr ⟨trivial, by simp⟩⟩
  lo_cut _ _ := ⟨two_pos, by simp⟩
  hi_cut _ _ := ⟨two_pos, by simp⟩
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

lemma mem_supp_unitFamily {y : ℝ} : y ∈ unitFamily.supp PUnit.unit ↔ 0 ≤ y ∧ y ≤ 1 := by
  simp only [MeshFamily.supp, unitFamily, mem_ofPred_eq, true_and]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.elim le_of_lt fun h ↦ h.ge, h₂.elim le_of_lt fun h ↦ h.le⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.lt_or_eq.imp_right Eq.symm, h₂.lt_or_eq⟩⟩

lemma height_unitFamily {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1) :
    unitFamily.height PUnit.unit y = if y = 0 then 1 else if y = 1 then 3 else 2 := by
  have hcut : y ∈ unitFamily.cutSet PUnit.unit ↔ y = 0 ∨ y = 1 := by
    rw [MeshFamily.mem_cutSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      change i < 2 at hi
      interval_cases i
      · left; simp [unitFamily]
      · right; simp [unitFamily]
    · rintro (rfl | rfl)
      · exact ⟨0, two_pos, by simp [unitFamily]⟩
      · exact ⟨1, one_lt_two, by simp [unitFamily]⟩
  have hb : unitFamily.below PUnit.unit y =
      (if 0 < y then 1 else 0) + if 1 < y then 1 else 0 := by
    unfold MeshFamily.below
    change ((Finset.range 2).filter fun i : ℕ ↦ (i : ℝ) < y).card = _
    rw [show Finset.range 2 = {0, 1} by decide, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp_all
  unfold MeshFamily.height
  rw [hb]
  by_cases hy0 : y = 0
  · subst hy0; simp [hcut]
  by_cases hy1 : y = 1
  · subst hy1; simp [hcut]
  have hp : 0 < y := lt_of_le_of_ne h₀ (Ne.symm hy0)
  have hq : ¬ 1 < y := not_lt.2 h₁
  simp [hcut, hy0, hy1, hp, hq]

/-- A plateau: `[0, 1] → [0, 1]`, increasing, constant on `[1/3, 2/3]`. -/
def plateau (y : ℝ) : ℝ := 3 / 2 * (min y (1 / 3) + max (y - 2 / 3) 0)

lemma plateau_mono {y y' : ℝ} (h : y ≤ y') : plateau y ≤ plateau y' := by
  unfold plateau
  have := min_le_min_right (1 / 3 : ℝ) h
  have := max_le_max_right (0 : ℝ) (sub_le_sub_right h (2 / 3))
  linarith

lemma height_plateau {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1) :
    0 ≤ plateau y ∧ plateau y ≤ 1 ∧
      unitFamily.height PUnit.unit (plateau y) = unitFamily.height PUnit.unit y := by
  have e₀ : 0 ≤ plateau y := by unfold plateau; positivity
  have e₁ : plateau y ≤ 1 := by
    unfold plateau
    have := min_le_right y (1 / 3 : ℝ)
    have : max (y - 2 / 3) 0 ≤ 1 / 3 := max_le (by linarith) (by norm_num)
    linarith
  refine ⟨e₀, e₁, ?_⟩
  rw [height_unitFamily e₀ e₁, height_unitFamily h₀ h₁]
  have k₀ : plateau y = 0 ↔ y = 0 := by
    unfold plateau
    constructor
    · intro h
      by_contra hy
      have : 0 < min y (1 / 3) := lt_min (lt_of_le_of_ne h₀ (Ne.symm hy)) (by norm_num)
      have := le_max_right (y - 2 / 3) 0
      linarith
    · rintro rfl; norm_num
  have k₁ : plateau y = 1 ↔ y = 1 := by
    unfold plateau
    constructor
    · intro h
      by_contra hy
      have hy' : y < 1 := lt_of_le_of_ne h₁ hy
      have := min_le_right y (1 / 3 : ℝ)
      have : max (y - 2 / 3) 0 < 1 / 3 := max_lt (by linarith) (by norm_num)
      linarith
    · rintro rfl; norm_num
  simp only [k₀, k₁]

/-- The plateau as a map of the unit family to itself over the point. -/
def plateauHom : Hom unitFamily unitFamily (StratMap.id pointStrat) where
  toFun p := ⟨(p.1.1, plateau p.1.2), by
    have hp := mem_supp_unitFamily.1 p.2
    obtain ⟨e₀, e₁, -⟩ := height_plateau hp.1 hp.2
    exact mem_supp_unitFamily.2 ⟨e₀, e₁⟩⟩
  continuous := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtypeVal).prodMk ?_
    unfold plateau
    have hy : Continuous fun p : unitFamily.total ↦ p.1.2 :=
      continuous_snd.comp continuous_subtypeVal
    exact continuous_const.mul ((hy.min continuous_const).add
      ((hy.sub continuous_const).max continuous_const))
  lab := id
  comm p := by
    have hp := mem_supp_unitFamily.1 p.2
    exact Prod.ext rfl (height_plateau hp.1 hp.2).2.2
  fst _ := rfl
  mono _ _ _ h := plateau_mono h

/-- **The interval-strata clause is not implied by the other conditions**: the plateau map of the
closed unit interval is singular, surjective on fibres and keeps endpoint types, but is constant on
`[1/3, 2/3]` inside the interval stratum `(0, 1)`. -/
theorem exists_isDegeneracy_not_intvStrict :
    ∃ c : Hom unitFamily unitFamily (StratMap.id pointStrat), c.IsDegeneracy ∧ ¬ c.IntvStrict := by
  refine ⟨plateauHom, ⟨fun z hz ↦ by rw [plateauHom.comm z]; exact hz, fun b q hq ↦ ?_,
    Hom.sameEnds_of_closed _ (fun _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ ⟨trivial, trivial⟩)⟩,
    fun h ↦ ?_⟩
  · -- an explicit preimage
    have hy := mem_supp_unitFamily.1 q.2
    set y := q.1.2
    let x : ℝ := if y ≤ 1 / 2 then 2 / 3 * y else (2 * y + 1) / 3
    have hx : 0 ≤ x ∧ x ≤ 1 := by
      simp only [x]; split_ifs <;> constructor <;> linarith
    have hpx : plateau x = y := by
      simp only [x, plateau]
      split_ifs with h
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    refine ⟨⟨(b, x), mem_supp_unitFamily.2 hx⟩, rfl, Subtype.ext (Prod.ext ?_ hpx)⟩
    exact Subsingleton.elim _ _
  · have h₁ : (2 / 5 : ℝ) ∈ unitFamily.supp PUnit.unit :=
      mem_supp_unitFamily.2 ⟨by norm_num, by norm_num⟩
    have h₂ : (1 / 2 : ℝ) ∈ unitFamily.supp PUnit.unit :=
      mem_supp_unitFamily.2 ⟨by norm_num, by norm_num⟩
    have hh : ∀ y : ℝ, 0 < y → y < 1 → unitFamily.height PUnit.unit y = 2 := fun y h₀ h₁ ↦ by
      rw [height_unitFamily h₀.le h₁.le]; simp [h₀.ne', h₁.ne]
    have := h (pt h₁) (pt h₂) rfl
      (Prod.ext rfl ((hh _ (by norm_num) (by norm_num)).trans
        (hh _ (by norm_num) (by norm_num)).symm))
      (by
        rw [isSing_tot_iff_odd]
        change unitFamily.height PUnit.unit (plateau (2 / 5)) % 2 ≠ 1
        rw [hh _ (by norm_num [plateau]) (by norm_num [plateau])]; omega)
      (by norm_num)
    change plateau (2 / 5) < plateau (1 / 2) at this
    norm_num [plateau] at this

end MeshFamily

/-! ### Mesh towers -/

namespace MeshTower

/-- A map of mesh towers is a **mesh degeneracy** in DD's sense if every level is (DD Term 4.59
with Term 4.17). -/
def Hom.IsStrictDegeneracy : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ =>
    c.IsStrictDegeneracy ∧ Hom.IsStrictDegeneracy h

/-- A map of mesh towers is a strict degeneracy exactly when it is a degeneracy strictly
increasing on the interval strata it does not collapse. -/
theorem Hom.isStrictDegeneracy_iff : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    (h : T.Hom T' f) → (h.IsStrictDegeneracy ↔ h.IsDegeneracy ∧ h.IsIntvStrict)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨_, h⟩ => by
    change (_ ∧ h.IsStrictDegeneracy) ↔ (_ ∧ h.IsDegeneracy) ∧ (_ ∧ h.IsIntvStrict)
    rw [Hom.isStrictDegeneracy_iff h]
    unfold MeshFamily.Hom.IsStrictDegeneracy
    tauto

theorem Hom.IsStrictDegeneracy.isDegeneracy {n : ℕ} {B : Type u} [TopologicalSpace B]
    {S : Type v} {σ : B → S} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    {T : MeshTower n σ} {T' : MeshTower n σ'} {f : StratMap σ σ'} {h : T.Hom T' f}
    (hd : h.IsStrictDegeneracy) : h.IsDegeneracy :=
  ((Hom.isStrictDegeneracy_iff h).1 hd).1

/-- Maps bijective on fibres are strictly increasing on interval strata. -/
theorem Hom.IsFibBij.isIntvStrict : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    {h : T.Hom T' f} → h.IsFibBij → h.IsIntvStrict
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨_, _⟩, ⟨hm, _, hh⟩ =>
    ⟨hm.intvStrict, Hom.IsFibBij.isIntvStrict hh⟩

/-- **For maps bijective on fibres the interval-strata clause is automatic.** -/
theorem Hom.isStrictDegeneracy_iff_of_isFibBij {n : ℕ} {B : Type u} [TopologicalSpace B]
    {S : Type v} {σ : B → S} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    {T : MeshTower n σ} {T' : MeshTower n σ'} {f : StratMap σ σ'} {h : T.Hom T' f}
    (hb : h.IsFibBij) : h.IsStrictDegeneracy ↔ h.IsDegeneracy := by
  rw [Hom.isStrictDegeneracy_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hb.isIntvStrict⟩⟩

/-- **A map surjective on fibres and strictly increasing on interval strata, sending every point to
the same stratum as a mesh degeneracy, is a mesh degeneracy**, when the two base maps send every
point to the same stratum. -/
theorem Hom.isStrictDegeneracy_of_sameLab {n : ℕ} {B : Type u} [TopologicalSpace B]
    {S : Type v} {σ : B → S} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    {T : MeshTower n σ} {T' : MeshTower n σ'} {f g : StratMap σ σ'}
    (hfg : ∀ b, σ' (f.toFun b) = σ' (g.toFun b)) {h : T.Hom T' f} {k : T.Hom T' g}
    (hl : h.SameLab k) (hk : k.IsStrictDegeneracy) (hs : h.IsFibSurj) (hi : h.IsIntvStrict) :
    h.IsStrictDegeneracy :=
  (Hom.isStrictDegeneracy_iff h).2 ⟨Hom.isDegeneracy_of_sameLab hfg hl hk.isDegeneracy hs, hi⟩

/-- **The entrance path truss map of a mesh degeneracy is a truss degeneracy.** -/
theorem isDegeneracy_etrsGenMap_of_strict {n : ℕ} {B : Type u} [TopologicalSpace B]
    {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)] {B' : Type u} [TopologicalSpace B']
    {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
    {T' : MeshTower n σ'} (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    {f : StratMap σ σ'} (c : T.Hom T' f) (hc : c.IsStrictDegeneracy) :
    (ETrsGen.map hT hT' c).IsDegeneracy :=
  isDegeneracy_etrsGenMap hT hT' c hc.isDegeneracy

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

variable (T T' f) in
/-- The **space of mesh degeneracies** in DD's sense (Notn 4.62), as a subspace of `MapData`. -/
def StrictDegMshHomSp : Set (MapData T T') :=
  {e | ∃ h : T.Hom T' f, h.IsStrictDegeneracy ∧ h.data = e}

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
variable (T T' f) in
lemma strictDegMshHomSp_subset : StrictDegMshHomSp T T' f ⊆ DegMshHomSp T T' f :=
  fun _ ⟨h, hd, he⟩ ↦ ⟨h, hd.isDegeneracy, he⟩

/-- The entrance path truss functor on mesh degeneracies in DD's sense. -/
def etrsStrictDegMsh (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (e : StrictDegMshHomSp T T' f) : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos :=
  etrsDegMsh hT hT' ⟨e.1, strictDegMshHomSp_subset T T' f e.2⟩

lemma etrsStrictDegMsh_eq (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (e : StrictDegMshHomSp T T' f) (h : T.Hom T' f) (he : h.data = e.1) :
    etrsStrictDegMsh hT hT' e = ETrsGen.map hT hT' h :=
  etrsDegMsh_eq hT hT' _ h he

/-- **The entrance path truss functor is locally constant on mesh degeneracies** (DD Prop 4.82). -/
theorem isLocallyConstant_etrsStrictDegMsh [Finite (FPos σ)] [Finite (FPos σ')]
    (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) :
    IsLocallyConstant (etrsStrictDegMsh (f := f) hT hT') :=
  (isLocallyConstant_etrsDegMsh hT hT').comp_continuous
    (f := fun e : StrictDegMshHomSp T T' f ↦
      (⟨e.1, strictDegMshHomSp_subset T T' f e.2⟩ : DegMshHomSp T T' f))
    (continuous_subtypeVal.subtype_mk _)

/-! ### Weak faithfulness -/

/-- The **fibre** of the entrance path truss functor on mesh degeneracies in DD's sense. -/
def StrictDegMshFib (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (c : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos) : Set (StrictDegMshHomSp T T' f) :=
  etrsStrictDegMsh hT hT' ⁻¹' {c}

/-- Common part of the contractions: a continuous family of maps over `f`, from the inclusion to the
constant map, sending every point to the same stratum as the base point, surjective on fibres and
strictly increasing on interval strata, contracts the fibre. -/
theorem nonempty_homotopyRel_strictDegMshFib_of_lift (hTf : T.HasEntrBundles)
    (hT'f : T'.HasEntrBundles) (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (x₀ : StrictDegMshFib hTf hT'f c) (wit : StrictDegMshFib hTf hT'f c → T.Hom T' f)
    (hwit : ∀ x, (wit x).IsStrictDegeneracy ∧ (wit x).data = x.1.1)
    (hmap : ∀ x, ETrsGen.map hTf hT'f (wit x) = c)
    (H : StrictDegMshFib hTf hT'f c × unitInterval → T.Hom T' f) (hH : Hom.IsContFam H)
    (hHl : ∀ p, (H p).SameLab (wit x₀)) (hH0 : ∀ x, (H (x, 0)).Agree (wit x))
    (hH1 : ∀ x, (H (x, 1)).Agree (wit x₀)) (hHQ : ∀ x, x = x₀ → ∀ t, (H (x, t)).Agree (wit x₀))
    (hHS : ∀ p, (H p).IsFibSurj) (hHI : ∀ p, (H p).IsIntvStrict) :
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  have hdg : ∀ p, (H p).IsStrictDegeneracy := fun p ↦
    Hom.isStrictDegeneracy_of_sameLab (fun _ ↦ rfl) (hHl p) (hwit x₀).1 (hHS p) (hHI p)
  have hmem : ∀ p, (H p).data ∈ StrictDegMshHomSp T T' f := fun p ↦ ⟨H p, hdg p, rfl⟩
  have hfib : ∀ p, (⟨_, hmem p⟩ : StrictDegMshHomSp T T' f) ∈ StrictDegMshFib hTf hT'f c :=
    fun p ↦ (etrsStrictDegMsh_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  let G : StrictDegMshFib hTf hT'f c × unitInterval → StrictDegMshFib hTf hT'f c :=
    fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  have hG : Continuous G :=
    ((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x).2))
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀).2))
  · have hx : x = x₀ := hx
    change G (x, t) = x
    exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hHQ x hx t)).trans
      ((hwit x₀).2.trans (congrArg (fun y : StrictDegMshFib hTf hT'f c ↦ y.1.1) hx.symm))))

/-- **The fibres of the entrance path truss functor on mesh degeneracies of closed mesh towers
contract onto each of their points, fixing that point** (DD Rmk 4.101 for degeneracies, with
Prop 4.99 and the based form of Prop 4.102), over a locally compact base, when the source has
cellular models of its bases. The contraction of `MeshTower.exists_lift_rel` stays among maps
surjective on fibres and strictly increasing on interval strata. -/
theorem nonempty_homotopyRel_strictDegMshFib [LocallyCompactSpace B] (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos) :
    ∀ x₀ : StrictDegMshFib (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := StrictDegMshFib (T.hasEntrBundles_of_isClosedTower hT)
    (T'.hasEntrBundles_of_isClosedTower hT') c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsStrictDegMsh_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous hT wit hcont
  have hfc : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hfc' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, -, hHS, hHI⟩ := exists_lift_rel hC hT' x₀
    (f := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2)
    wit hk hl (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hd : ∀ x, (wit x).IsDegeneracy ∧ (wit x).IsIntvStrict := fun x ↦
    (Hom.isStrictDegeneracy_iff _).1 (hwit x).1
  exact nonempty_homotopyRel_strictDegMshFib_of_lift _ _ c x₀ wit hwit hmap H hH hHl hH0 hH1 hHQ
    (hHS fun x ↦ (hd x).1.isFibSurj) (hHI fun x ↦ (hd x).2)

/-- **Weak faithfulness on mesh degeneracies** (DD Rmk 4.101 for degeneracies, closed case): the
nonempty fibres of the entrance path truss functor on mesh degeneracies of closed mesh towers are
contractible, over a locally compact base, when the source has cellular models of its bases. -/
theorem contractibleSpace_strictDegMshFib [LocallyCompactSpace B] (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos)
    (hne : (StrictDegMshFib _ _ c).Nonempty) : ContractibleSpace (StrictDegMshFib _ _ c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_strictDegMshFib hT hT' hC c ⟨x₀, hx₀⟩
  have : Nonempty (StrictDegMshFib (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

/-- **The fibres of the entrance path truss functor on mesh degeneracies out of mesh towers with
locally compact stage totals contract onto each of their points, fixing that point** (DD Rmk 4.101
for degeneracies), when the source has partial cellular models of its bases by lower sets and the
target is a mesh bundle tower with singular limits. The source may be mixed. -/
theorem nonempty_homotopyRel_strictDegMshFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) :
    ∀ x₀ : StrictDegMshFib hTf hT'f c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := StrictDegMshFib hTf hT'f c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsStrictDegMsh_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous_lc hT wit hcont
  have hfc : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hfc' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, -, hHS, hHI⟩ := exists_liftP_rel hC hB' hL' x₀
    (f := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2)
    wit hk hl (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hd : ∀ x, (wit x).IsDegeneracy ∧ (wit x).IsIntvStrict := fun x ↦
    (Hom.isStrictDegeneracy_iff _).1 (hwit x).1
  exact nonempty_homotopyRel_strictDegMshFib_of_lift _ _ c x₀ wit hwit hmap H hH hHl hH0 hH1 hHQ
    (hHS fun x ↦ (hd x).1.isFibSurj) (hHI fun x ↦ (hd x).2)

/-- **Weak faithfulness on mesh degeneracies out of mesh towers with locally compact stage totals**
(DD Rmk 4.101 for degeneracies): the nonempty fibres of the entrance path truss functor on mesh
degeneracies are contractible, when the source has partial cellular models of its bases by lower
sets and the target is a mesh bundle tower with singular limits. The source may be mixed. -/
theorem contractibleSpace_strictDegMshFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (hne : (StrictDegMshFib hTf hT'f c).Nonempty) :
    ContractibleSpace (StrictDegMshFib hTf hT'f c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_strictDegMshFib_lc hT hC hB' hL' hTf hT'f c ⟨x₀, hx₀⟩
  have : Nonempty (StrictDegMshFib hTf hT'f c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

/-- **Weak faithfulness on mesh degeneracies, open case** (DD Rmk 4.101 for degeneracies): the
nonempty fibres of the entrance path truss functor on mesh degeneracies out of open mesh towers are
contractible, over a locally compact base, when the source has partial cellular models of its
bases by lower sets and the target is a mesh bundle tower with singular limits. -/
theorem contractibleSpace_strictDegMshFib_open [LocallyCompactSpace B] (hT : T.IsOpenTower)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (hne : (StrictDegMshFib hTf hT'f c).Nonempty) :
    ContractibleSpace (StrictDegMshFib hTf hT'f c) :=
  contractibleSpace_strictDegMshFib_lc (hasLCTotals_of_isOpenTower hT) hC hB' hL' hTf hT'f c hne

end MeshTower

/-! ### `n`-meshes -/

namespace NMesh

variable {n : ℕ} (M M' : NMesh n)

/-- **Weak faithfulness on mesh degeneracies of closed `n`-meshes** (DD Rmk 4.101 for
degeneracies, with Term 4.17 in full): the nonempty fibres of `ETrs` on mesh degeneracies are
contractible. -/
theorem contractibleSpace_strictDegMshFib (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id)
    (hne : (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_strictDegMshFib hM hM' (M.hasCells hM) c hne

/-- **Weak faithfulness on mesh degeneracies of open `n`-meshes with singular limits** (DD
Rmk 4.101 for degeneracies, open case, with Term 4.17 in full): the nonempty fibres of `ETrs` on
mesh degeneracies are contractible. -/
theorem contractibleSpace_strictDegMshFib_open (hM : M.IsOpenTower) (hM' : M'.IsOpenTower)
    (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hne : (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_strictDegMshFib_open hM (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ c hne

section Mixed

variable (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)

/-- **Weak faithfulness on mesh degeneracies of mixed `n`-meshes** (DD Rmk 4.101 for
degeneracies, with Term 4.17 in full): out of an `n`-mesh with singular limits whose entrance path
truss has monotone regular ends below the top and whose stage totals are locally compact, into an
`n`-mesh with singular limits, the nonempty fibres of `ETrs` on mesh degeneracies are
contractible. -/
theorem contractibleSpace_strictDegMshFib_mixed
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hne : (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_strictDegMshFib_lc hLC (M.hasPCells_of_regEndsMono hM hL hU) hM'
    hL' _ _ c hne

/-- **Weak faithfulness on mesh degeneracies of `n`-meshes with monotone open ends at every
stage** (DD Rmk 4.101 for degeneracies, with Term 4.17 in full): the nonempty fibres of `ETrs` on
mesh degeneracies are contractible. -/
theorem contractibleSpace_strictDegMshFib_of_allRegEndsMono (hR : M.AllRegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hne : (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_strictDegMshFib_mixed M M' hM hM' hL hL'
    (regEndsMono_etrs_of_allRegEndsMono M hM hL hR) (M.hasLCTotals_of_allRegEndsMono hM hR) c hne

end Mixed

end NMesh

end FCT.Mesh
