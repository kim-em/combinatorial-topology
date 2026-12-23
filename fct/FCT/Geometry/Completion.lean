module

public import FCT.Geometry.IntervalCompletion
public import FCT.Truss.StratifiedNormalForm
public import Mathlib.Order.UpperLower.Closure

/-!
# Cubical completion of towers

Wei's transfer thesis, Construction 3.4, Appendix A.15–A.16 and Proposition 3.7 (combinatorial
part); `docs/ReferenceResults.md` row GE2.  A snoc tower `T : STower B n F` is completed to a
**closed** tower `D : STower B n F̄` over the same base, with an inclusion `i : F →o F̄` and a
retraction `r : F̄ →o F` such that `r ∘ i = id` and `i ∘ r ≤ id`, and such that `range i` is a
lower set (downward closed, an open subset in the convention of `docs/Conventions.md` §4) when `T`
is fibrewise open.  The construction is fibrewise: at each level the top bundle is pulled back along
the retraction of the lower completion, and every fibre is completed by adding the missing
singular ends (`FCT.Geometry.IntervalCompletion`).

## Main declarations

* `Bundle.CplTot p`, **`Bundle.cpl p : Bundle E p.CplTot`**: the fibrewise completion of a bundle
  over a fixed base.  The fibre over `x` is the completion of the fibre of `p` over `x`
  (`cplFibreIso`, `cplFibreTrussIso`), and the total order is `(x, z) ≤ (y, w)` iff `x ≤ y` and the completed arrow
  bordism relates `z` to `w`.  `cpl_fibre_isClosed`; `cplIncl`, `cplRetr` with `cplRetr_cplIncl`,
  `cplIncl_cplRetr_le`, `cplIncl_le_iff` and `isLowerSet_range_cplIncl` (open fibres).
* `Bundle.stage p r`: the completed stage over a retract `(C, i, r)` of the lower total poset, the
  fibrewise completion of the pullback `r^* p`, with fibres the completed fibres of `p`
  (`stageFibreIso`); `stageIncl`, `stageRetr` and their properties.
* `STower.IsFibClosed`: every fibre of every level is closed.
* `STower.Completion T`: a closed tower over `B` with the inclusion and retraction.
  **`STower.completion T`** constructs it at every height, with `completion_isFibClosed`,
  `Completion.retr_incl`, `Completion.incl_retr_le`, `isLowerSet_range_completion_incl`, and the
  projections `completion_proj_incl`, `proj_completion_retr`.
* Labels (`extends_label`): `Completion.label c L = c.retr ⋙ L` extends a labelling of `F` and
  restricts back to it along `c.incl` (`Completion.incl_label`); `LSTower.completion`.
* Marked stage, Prop 3.7 / A.16 (`STower.completion_marking`): for an upper set `Q` of `F`,
  `z ∈ range i ↔ i (r z) = z`, `r⁻¹ Q = upperClosure (i '' Q)` (`retr_preimage_eq_upperClosure`)
  and `r⁻¹ Q ∩ range i = i '' Q` (`retr_preimage_inter_range`).
* Checks: a lone open regular element and the open interval with one cut complete to the closed
  1-trusses `𝕋(3, 0)` and `𝕋(5, 0)` (`pointCplIso`), and a two-stage tower over `Fin 2` (the
  tower of `regularStepTower` with a trivial bundle on top) completes to a closed tower whose top
  fibres are closed intervals, with old cells downward closed and labels restricting back.

The combinatorial statements correspond to Wei's `CubicalTower.properties`, `exists_completion`,
`extends_label` and `marked_stage` (see ReferenceResults GE2 for the comparison).  The geometric
conclusions of Prop 3.7 (closure, compactness, density of the realised marked set) belong to
`FCT.Geometry.Realisation`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OneTrussStr OneTrussStr.Cpl

universe u u₁ v₁

/-- Points of a fibrewise completion: an old element or a new left or right end. -/
inductive CplPt (F : Type u) : Type u
  /-- A new left end. -/
  | lft : CplPt F
  /-- An old element. -/
  | old (f : F) : CplPt F
  /-- A new right end. -/
  | rgt : CplPt F

namespace Bundle

variable {E : Type u} [PartialOrder E] {F : Type u} [PartialOrder F] (p : Bundle E F)

/-! ### Fibrewise completion over a fixed base -/

/-- Which points lie over `x`: old elements of the fibre, and the new ends that the fibre needs. -/
def CplValid (x : E) : CplPt F → Prop
  | .lft => (p.fibre x).LOpen
  | .old f => p.proj f = x
  | .rgt => (p.fibre x).ROpen

/-- The total poset of the fibrewise completion. -/
def CplTot : Type u := {z : E × CplPt F // p.CplValid z.1 z.2}

variable {p}

/-- A point of the completion over `x`, read in the completion of the fibre. -/
def toCpl : (z : p.CplTot) → (x : E) → z.1.1 = x → (p.fibre x).Cpl
  | ⟨(_, .lft), h⟩, _, rfl => .lft h
  | ⟨(_, .old f), h⟩, _, rfl => .old ⟨f, h⟩
  | ⟨(_, .rgt), h⟩, _, rfl => .rgt h

variable (p) in
/-- A point of the completed fibre over `x` as a point of the total poset. -/
def ofCpl (x : E) : (p.fibre x).Cpl → p.CplTot
  | .lft h => ⟨(x, .lft), h⟩
  | .old a => ⟨(x, .old a.1), a.2⟩
  | .rgt h => ⟨(x, .rgt), h⟩

lemma ofCpl_fst (x : E) (c : (p.fibre x).Cpl) : (p.ofCpl x c).1.1 = x := by cases c <;> rfl

lemma ofCpl_toCpl (z : p.CplTot) (x : E) (hz : z.1.1 = x) : p.ofCpl x (toCpl z x hz) = z := by
  obtain ⟨⟨y, c⟩, h⟩ := z
  subst hz
  cases c <;> rfl

lemma toCpl_ofCpl (x : E) (c : (p.fibre x).Cpl) : toCpl (p.ofCpl x c) x (ofCpl_fst x c) = c := by
  cases c <;> rfl

lemma toCpl_injective {z w : p.CplTot} {x : E} (hz : z.1.1 = x) (hw : w.1.1 = x)
    (h : toCpl z x hz = toCpl w x hw) : z = w := by
  rw [← ofCpl_toCpl z x hz, ← ofCpl_toCpl w x hw, h]

/-- The completed arrow bordism over `x ≤ y`. -/
noncomputable def cplArr {x y : E} (h : x ≤ y) : (p.fibre x).Cpl → (p.fibre y).Cpl → Prop :=
  (p.arrow h).cplRel

/-- The order of the completed total poset. -/
def CplLE (z w : p.CplTot) : Prop :=
  ∃ h : z.1.1 ≤ w.1.1, p.cplArr h (toCpl z _ rfl) (toCpl w _ rfl)

lemma cplArr_iff_le {x : E} (h : x ≤ x) (z w : (p.fibre x).Cpl) : p.cplArr h z w ↔ z ≤ w :=
  (p.arrow h).cplRel_iff_le (fun _ _ => Iff.rfl) z w

lemma cplArr_trans {x y z : E} (h : x ≤ y) (h' : y ≤ z) {a : (p.fibre x).Cpl}
    {b : (p.fibre y).Cpl} {c : (p.fibre z).Cpl} (hab : p.cplArr h a b) (hbc : p.cplArr h' b c) :
    p.cplArr (h.trans h') a c :=
  IsBordism.cplRel_trans (p.arrow h) (p.arrow h') (p.arrow (h.trans h'))
    (fun _ _ _ h1 h2 => le_trans h1 h2) hab hbc

/-- Comparing two points over the same base point. -/
lemma cplLE_iff_of_eq {z w : p.CplTot} {x : E} (hz : z.1.1 = x) (hw : w.1.1 = x) :
    p.CplLE z w ↔ toCpl z x hz ≤ toCpl w x hw := by
  obtain ⟨⟨y, c⟩, hc⟩ := z
  obtain ⟨⟨y', d⟩, hd⟩ := w
  simp only at hz hw
  subst hz hw
  exact ⟨fun ⟨h, r⟩ => (p.cplArr_iff_le h _ _).1 r, fun r => ⟨le_rfl, (p.cplArr_iff_le _ _ _).2 r⟩⟩

variable (p)

instance : PartialOrder p.CplTot where
  le := p.CplLE
  le_refl z := (cplLE_iff_of_eq rfl rfl).2 le_rfl
  le_trans z w v := fun ⟨h, r⟩ ⟨h', r'⟩ => ⟨h.trans h', cplArr_trans h h' r r'⟩
  le_antisymm z w hzw hwz := by
    have hx : z.1.1 = w.1.1 := le_antisymm hzw.1 hwz.1
    exact toCpl_injective hx rfl (le_antisymm ((cplLE_iff_of_eq hx rfl).1 hzw)
      ((cplLE_iff_of_eq rfl hx).1 hwz))

variable {p}

lemma le_iff_of_eq {z w : p.CplTot} {x : E} (hz : z.1.1 = x) (hw : w.1.1 = x) :
    z ≤ w ↔ toCpl z x hz ≤ toCpl w x hw :=
  cplLE_iff_of_eq hz hw

variable (p)

/-- The fibre of the completion over `x` is the completion of the fibre. -/
def cplFibreIso (x : E) : {z : p.CplTot // z.1.1 = x} ≃o (p.fibre x).Cpl where
  toFun z := toCpl z.1 x z.2
  invFun c := ⟨p.ofCpl x c, ofCpl_fst x c⟩
  left_inv z := Subtype.ext (ofCpl_toCpl z.1 x z.2)
  right_inv c := toCpl_ofCpl x c
  map_rel_iff' {z w} := (le_iff_of_eq z.2 w.2).symm

/-- **The fibrewise completion of a bundle**, over the same base. -/
def cpl : Bundle E p.CplTot where
  proj := ⟨fun z => z.1.1, fun _ _ h => h.1⟩
  fibre x := (p.fibre x).cpl.ofOrderIso (p.cplFibreIso x)
  arrow {x y} h := by
    refine ((p.arrow h).isBordism_cplRel.comap (p.cplFibreIso x) (p.cplFibreIso y)).congr ?_
    rintro ⟨⟨⟨_, c⟩, hc⟩, rfl⟩ ⟨⟨⟨_, d⟩, hd⟩, rfl⟩
    exact ⟨fun r => ⟨h, r⟩, fun r => r.2⟩

@[simp] lemma cpl_proj (z : p.CplTot) : p.cpl.proj z = z.1.1 := rfl

/-- **The fibres of the completion are closed.** -/
theorem cpl_fibre_isClosed (x : E) : (p.cpl.fibre x).IsClosed :=
  (isClosed_ofOrderIso _).2 cpl_isClosed

/-- The fibre of the completion is the completion of the fibre, as 1-trusses. -/
def cplFibreTrussIso (x : E) : (p.cpl.fibre x).Iso (p.fibre x).cpl :=
  (p.fibre x).cpl.isoOfOrderIso _

/-- The inclusion of the old total poset. -/
def cplIncl : F →o p.CplTot where
  toFun f := ⟨(p.proj f, .old f), rfl⟩
  monotone' _ _ h := ⟨p.proj.monotone h, ((p.arrow (p.proj.monotone h)).cplRel_old_old).2 h⟩

lemma toCpl_cplIncl (f : F) {x : E} (hx : p.proj f = x) :
    toCpl (p.cplIncl f) x hx = .old ⟨f, hx⟩ := by
  subst hx; rfl

/-- The inclusion is an order embedding. -/
theorem cplIncl_le_iff {f g : F} : p.cplIncl f ≤ p.cplIncl g ↔ f ≤ g :=
  ⟨fun ⟨h', r⟩ => ((p.arrow h').cplRel_old_old).1 r, fun h => p.cplIncl.monotone h⟩

/-- The retraction onto the old total poset. -/
noncomputable def cplRetr : p.CplTot →o F where
  toFun z := (retr (toCpl z _ rfl)).1
  monotone' _ _ := fun ⟨h, r⟩ => (p.arrow h).cplRel_retr r

lemma proj_cplRetr (z : p.CplTot) : p.proj (p.cplRetr z) = z.1.1 := (retr (toCpl z _ rfl)).2

@[simp] lemma cplRetr_cplIncl (f : F) : p.cplRetr (p.cplIncl f) = f := rfl

/-- `i ∘ r ≤ id` for the fibrewise completion. -/
theorem cplIncl_cplRetr_le (z : p.CplTot) : p.cplIncl (p.cplRetr z) ≤ z := by
  rw [le_iff_of_eq (p.proj_cplRetr z) rfl, toCpl_cplIncl]
  exact incl_retr_le _

/-- **The old total poset is downward closed** in the completion of a bundle with open fibres:
no new end lies below an old element. -/
theorem isLowerSet_range_cplIncl (hO : ∀ x, (p.fibre x).IsOpen) :
    IsLowerSet (Set.range p.cplIncl) := by
  rintro w ⟨⟨y, c⟩, hc⟩ hle ⟨f, rfl⟩
  obtain ⟨h, r⟩ := hle
  rcases c with _ | g | _
  · exact (((p.arrow h).cplRel_lft_old r) ((isOpen_iff _).1 (hO _)).1).elim
  · change p.proj g = y at hc
    subst hc
    exact ⟨g, rfl⟩
  · exact (((p.arrow h).cplRel_rgt_old r) ((isOpen_iff _).1 (hO _)).2).elim

/-- A bundle has **monotone regular ends** if along every arrow `x ≤ y` of the base a regular
left (right) frame end of the fibre over `x` stays regular over `y`. Open fibres have this
property, and so does every bundle over a discrete base. -/
def RegEndsMono : Prop :=
  ∀ ⦃x y : E⦄, x ≤ y → ((p.fibre x).LOpen → (p.fibre y).LOpen) ∧
    ((p.fibre x).ROpen → (p.fibre y).ROpen)

variable {p} in
lemma regEndsMono_of_isOpen (hO : ∀ x, (p.fibre x).IsOpen) : p.RegEndsMono :=
  fun _ y _ ↦ ⟨fun _ ↦ ((isOpen_iff _).1 (hO y)).1, fun _ ↦ ((isOpen_iff _).1 (hO y)).2⟩

variable {p} in
/-- **The old total poset is downward closed** in the completion of a bundle with monotone regular
ends: a new end lies below an old element only if the old element's end is singular, and then the
end below it was singular too. -/
theorem isLowerSet_range_cplIncl_of_regEndsMono (hO : p.RegEndsMono) :
    IsLowerSet (Set.range p.cplIncl) := by
  rintro w ⟨⟨y, c⟩, hc⟩ hle ⟨f, rfl⟩
  obtain ⟨h, r⟩ := hle
  rcases c with _ | g | _
  · exact (((p.arrow h).cplRel_lft_old r) ((hO h).1 hc)).elim
  · change p.proj g = y at hc
    subst hc
    exact ⟨g, rfl⟩
  · exact (((p.arrow h).cplRel_rgt_old r) ((hO h).2 hc)).elim

/-! ### A completed stage over a retract of the base -/

variable {C : Type u} [PartialOrder C] (r : C →o E)

/-- **The completed stage** over a retract `r : C →o E`: the fibrewise completion of the
pullback `r^* p`.  The fibre over `c` is the completion of the fibre of `p` over `r c`. -/
def stage : Bundle C (p.pullback r).CplTot := (p.pullback r).cpl

/-- The inclusion of the old total poset into the completed stage, over `i`. -/
def stageIncl (i : E →o C) (hri : ∀ x, r (i x) = x) : F →o (p.pullback r).CplTot :=
  (p.pullback r).cplIncl.comp
    ⟨fun f => ⟨(i (p.proj f), f), hri _⟩, fun _ _ h => ⟨i.monotone (p.proj.monotone h), h⟩⟩

/-- The retraction of the completed stage, over `r`. -/
noncomputable def stageRetr : (p.pullback r).CplTot →o F :=
  ⟨fun z => ((p.pullback r).cplRetr z).1.2, fun _ _ h => ((p.pullback r).cplRetr.monotone h).2⟩

variable {r}

@[simp] lemma stageRetr_stageIncl {i : E →o C} (hri : ∀ x, r (i x) = x) (f : F) :
    p.stageRetr r (p.stageIncl r i hri f) = f := rfl

theorem stageIncl_stageRetr_le {i : E →o C} (hri : ∀ x, r (i x) = x) (hir : ∀ c, i (r c) ≤ c)
    (z : (p.pullback r).CplTot) : p.stageIncl r i hri (p.stageRetr r z) ≤ z := by
  refine le_trans ?_ ((p.pullback r).cplIncl_cplRetr_le z)
  refine (p.pullback r).cplIncl.monotone ⟨?_, le_rfl⟩
  have hz := ((p.pullback r).cplRetr z).2
  show i (p.proj ((p.pullback r).cplRetr z).1.2) ≤ ((p.pullback r).cplRetr z).1.1
  rw [← hz]
  exact hir _

lemma stage_proj_stageIncl {i : E →o C} (hri : ∀ x, r (i x) = x) (f : F) :
    (p.stage r).proj (p.stageIncl r i hri f) = i (p.proj f) := rfl

lemma proj_stageRetr (z : (p.pullback r).CplTot) :
    p.proj (p.stageRetr r z) = r ((p.stage r).proj z) := by
  have h1 := ((p.pullback r).cplRetr z).2
  have h2 := (p.pullback r).proj_cplRetr z
  exact h1.symm.trans (congrArg r h2)

/-- The fibre of the completed stage over `c` is the completion of the fibre of `p` over `r c`. -/
def stageFibreIso (c : C) : ((p.stage r).fibre c).Iso (p.fibre (r c)).cpl :=
  ((p.pullback r).cplFibreTrussIso c).trans ((p.fibre (r c)).isoOfOrderIso _).cpl

theorem stage_fibre_isClosed (c : C) : ((p.stage r).fibre c).IsClosed :=
  (p.pullback r).cpl_fibre_isClosed c

/-- **The old total poset is downward closed in the completed stage** if it is so at the level
below and the fibres are open. -/
theorem isLowerSet_range_stageIncl {i : E →o C} (hri : ∀ x, r (i x) = x)
    (hi : IsLowerSet (Set.range i)) (hO : ∀ x, (p.fibre x).IsOpen) :
    IsLowerSet (Set.range (p.stageIncl r i hri)) := by
  rintro z w hwz ⟨f, rfl⟩
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  obtain ⟨y, rfl⟩ := (p.pullback r).isLowerSet_range_cplIncl hO' hwz ⟨_, rfl⟩
  have hy := ((p.pullback r).cplIncl_le_iff).1 hwz
  obtain ⟨⟨c, g⟩, hcg⟩ := y
  obtain ⟨e, rfl⟩ := hi hy.1 ⟨_, rfl⟩
  have he : e = p.proj g := (hri e).symm.trans hcg
  subst he
  exact ⟨g, rfl⟩

/-- Monotone regular ends pass to pullbacks along monotone maps. -/
theorem regEndsMono_pullback (hO : p.RegEndsMono) : (p.pullback r).RegEndsMono := by
  intro x y hxy
  have h := hO (r.monotone hxy)
  exact ⟨fun h1 ↦ (lOpen_ofOrderIso _).2 (h.1 ((lOpen_ofOrderIso _).1 h1)),
    fun h1 ↦ (rOpen_ofOrderIso _).2 (h.2 ((rOpen_ofOrderIso _).1 h1))⟩

/-- **The old total poset is downward closed in the completed stage** if it is so at the level
below and the bundle has monotone regular ends. -/
theorem isLowerSet_range_stageIncl_of_regEndsMono {i : E →o C} (hri : ∀ x, r (i x) = x)
    (hi : IsLowerSet (Set.range i)) (hO : p.RegEndsMono) :
    IsLowerSet (Set.range (p.stageIncl r i hri)) := by
  rintro z w hwz ⟨f, rfl⟩
  obtain ⟨y, rfl⟩ :=
    isLowerSet_range_cplIncl_of_regEndsMono (regEndsMono_pullback p hO) hwz ⟨_, rfl⟩
  have hy := ((p.pullback r).cplIncl_le_iff).1 hwz
  obtain ⟨⟨c, g⟩, hcg⟩ := y
  obtain ⟨e, rfl⟩ := hi hy.1 ⟨_, rfl⟩
  have he : e = p.proj g := (hri e).symm.trans hcg
  subst he
  exact ⟨g, rfl⟩

end Bundle

/-! ### Completion of towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- A snoc tower is **fibrewise closed** if every fibre of every bundle is a closed 1-truss. -/
def IsFibClosed : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → Prop
  | 0, _, base => True
  | _ + 1, _, snoc T p => T.IsFibClosed ∧ ∀ x, (p.fibre x).IsClosed

/-- A **completion** of a snoc tower `T : STower B n F` (Wei, Constr 3.4, A.15): a tower over the
same base with an inclusion of `F` and a retraction onto it, `r ∘ i = id` and `i ∘ r ≤ id`. -/
structure Completion {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) where
  /-- The completed top total poset. -/
  top : PartOrd.{u}
  /-- The completed tower. -/
  tower : STower B n top
  /-- The inclusion of the old top total poset. -/
  incl : F →o top
  /-- The retraction onto the old top total poset. -/
  retr : top →o F
  retr_incl : ∀ x, retr (incl x) = x
  incl_retr_le : ∀ z, incl (retr z) ≤ z

/-- **The cubical completion of a snoc tower**, at every height: complete the lower tower, pull
the top bundle back along its retraction, and complete every fibre. -/
noncomputable def completion : {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) → T.Completion
  | 0, _, base => ⟨B, base, OrderHom.id, OrderHom.id, fun _ => rfl, fun _ => le_rfl⟩
  | _ + 1, _, snoc T p =>
    let c := T.completion
    { top := PartOrd.of (p.pullback c.retr).CplTot
      tower := snoc c.tower (p.stage c.retr)
      incl := p.stageIncl c.retr c.incl c.retr_incl
      retr := p.stageRetr c.retr
      retr_incl := fun _ => rfl
      incl_retr_le := p.stageIncl_stageRetr_le c.retr_incl c.incl_retr_le }

@[simp] lemma completion_base : (base : STower B 0 B).completion.top = B := rfl

/-- **The completion is closed.** -/
theorem completion_isFibClosed {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.completion.tower.IsFibClosed := by
  induction T with
  | base => trivial
  | snoc T p ih => exact ⟨ih, p.stage_fibre_isClosed⟩

/-- **The old cells are downward closed** in the completion of a fibrewise open tower. -/
theorem isLowerSet_range_completion_incl {n : ℕ} {F : PartOrd.{u}} (T : STower B n F)
    (hT : T.IsFibOpen) : IsLowerSet (Set.range T.completion.incl) := by
  induction T with
  | base =>
    rintro _ y - -
    exact ⟨y, rfl⟩
  | snoc T p ih =>
    exact p.isLowerSet_range_stageIncl T.completion.retr_incl (ih hT.1) hT.2

/-- The inclusion lies over the identity of the base. -/
theorem completion_proj_incl {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) :
    T.completion.tower.proj (T.completion.incl x) = T.proj x := by
  induction T with
  | base => rfl
  | snoc T p ih => exact ih (p.proj x)

/-- The retraction lies over the identity of the base. -/
theorem proj_completion_retr {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (z : T.completion.top) :
    T.proj (T.completion.retr z) = T.completion.tower.proj z := by
  induction T with
  | base => rfl
  | snoc T p ih =>
    have h := p.proj_stageRetr (r := T.completion.retr)
      (z : (p.pullback T.completion.retr).CplTot)
    exact (congrArg T.proj h).trans (ih _)

namespace Completion

variable {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} (c : T.Completion)

lemma retr_comp_incl : c.retr.comp c.incl = OrderHom.id := OrderHom.ext _ _ (funext c.retr_incl)

lemma incl_injective : Function.Injective c.incl :=
  Function.LeftInverse.injective c.retr_incl

lemma retr_surjective : Function.Surjective c.retr :=
  Function.LeftInverse.surjective c.retr_incl

/-- The inclusion is an order embedding. -/
lemma incl_le_iff {x y : F} : c.incl x ≤ c.incl y ↔ x ≤ y :=
  ⟨fun h => by simpa [c.retr_incl] using c.retr.monotone h, fun h => c.incl.monotone h⟩

/-! #### Labels -/

variable {D : Type u₁} [Category.{v₁} D]

/-- **The extended labelling** of the completion: pull back along the retraction. -/
def label (L : F ⥤ D) : c.top ⥤ D := c.retr.monotone.functor ⋙ L

/-- **Labels extend along `r` and restrict along `i`** (Wei `extends_label`): the extended
labelling restricts to the original one, strictly. -/
theorem incl_label (L : F ⥤ D) : c.incl.monotone.functor ⋙ c.label L = L := by
  change (c.retr.comp c.incl).monotone.functor ⋙ L = L
  rw [c.retr_comp_incl]
  rfl

/-! #### Marked stages (Prop 3.7, A.16) -/

lemma mem_range_incl_iff (z : c.top) : z ∈ Set.range c.incl ↔ c.incl (c.retr z) = z :=
  ⟨by rintro ⟨x, rfl⟩; rw [c.retr_incl], fun h => ⟨_, h⟩⟩

/-- The extended marking is the upward closure of the old marked cells. -/
theorem retr_preimage_eq_upperClosure {Q : Set F} (hQ : IsUpperSet Q) :
    c.retr ⁻¹' Q = (upperClosure (c.incl '' Q) : Set c.top) := by
  ext z
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_upperClosure, Set.mem_image]
  constructor
  · intro hz
    exact ⟨_, ⟨_, hz, rfl⟩, c.incl_retr_le z⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    exact hQ (by simpa [c.retr_incl] using c.retr.monotone hz) hx

/-- Restricting the extended marking to the old cells recovers the original one. -/
theorem retr_preimage_inter_range (Q : Set F) :
    c.retr ⁻¹' Q ∩ Set.range c.incl = c.incl '' Q := by
  ext z
  constructor
  · rintro ⟨hz, ⟨x, rfl⟩⟩
    exact ⟨x, by simpa [c.retr_incl] using hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa [c.retr_incl] using hx, ⟨x, rfl⟩⟩

/-- The extended marking of a closed (upward closed) marking is closed. -/
theorem isUpperSet_retr_preimage {Q : Set F} (hQ : IsUpperSet Q) : IsUpperSet (c.retr ⁻¹' Q) :=
  fun _ _ h hz => hQ (c.retr.monotone h) hz

end Completion

/-- **The marked stage of Prop 3.7** (A.16) on the cubical completion: for a closed marking `Q`
(an upper set of `F`), old cells are the fixed points of `i ∘ r`, the extended marking is the
upward closure of the old marked cells, it restricts to `Q`, and, for a fibrewise open tower, the
old cells are downward closed. -/
theorem completion_marking {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) {Q : Set F} (hQ : IsUpperSet Q) :
    (∀ z, z ∈ Set.range T.completion.incl ↔ T.completion.incl (T.completion.retr z) = z) ∧
    T.completion.retr ⁻¹' Q = (upperClosure (T.completion.incl '' Q) : Set _) ∧
    T.completion.retr ⁻¹' Q ∩ Set.range T.completion.incl = T.completion.incl '' Q ∧
    (T.IsFibOpen → IsLowerSet (Set.range T.completion.incl)) :=
  ⟨T.completion.mem_range_incl_iff, T.completion.retr_preimage_eq_upperClosure hQ,
    T.completion.retr_preimage_inter_range Q, T.isLowerSet_range_completion_incl⟩

end STower

/-- **The completion of a labelled snoc tower**: complete the tower, extend the labels along the
retraction. -/
noncomputable def LSTower.completion {B : PartOrd.{u}} {n : ℕ} {D : Type u₁} [Category.{v₁} D]
    (A : LSTower B n D) : LSTower B n D :=
  ⟨_, A.tower.completion.tower, A.tower.completion.label A.label⟩

/-! ### Checks -/

section Checks

open Coord STower LSTower Bundle

/-- A 1-truss as a tower of height one over the point. -/
abbrev pointTowerOf {T : Type} [PartialOrder T] (X : OneTrussStr T) :
    STower (PartOrd.of PUnit.{1}) 1 (PartOrd.of T) :=
  .snoc (E := PartOrd.of PUnit.{1}) (F := PartOrd.of T) .base (pointBundle X)

/-- A lone open regular element, as a tower of height one over the point. -/
abbrev loneTower : STower (PartOrd.of PUnit.{1}) 1 (PartOrd.of (Coord 1 1)) :=
  pointTowerOf (str 1 1)

/-- The open interval with one cut `r ≺ s ≺ r`, as a tower of height one over the point. -/
abbrev cutTower : STower (PartOrd.of PUnit.{1}) 1 (PartOrd.of (Coord 3 1)) :=
  pointTowerOf (str 3 1)

lemma pointBundle_isOpen {k : ℕ} (x : PUnit.{1}) :
    ((pointBundle (str (2 * k + 1) 1)).fibre x).IsOpen :=
  (isOpen_ofOrderIso _).2 (isOpen_open k)

/-- The fibre of the completed point tower of the open 1-truss of length `k` is the closed
1-truss with `k + 1` regular elements. -/
def pointCplIso (k : ℕ) (x : (pointTowerOf (str (2 * k + 1) 1)).completion.tower.lowerTop) :
    ((pointTowerOf (str (2 * k + 1) 1)).completion.tower.topBundle.fibre x).Iso
      (str (2 * k + 3) 0) :=
  ((pointBundle (str (2 * k + 1) 1)).stageFibreIso (C := PUnit.{1}) (r := OrderHom.id)
    (x : PUnit.{1})).trans (((str (2 * k + 1) 1).isoOfOrderIso _).cpl.trans (openCplIso k))

/-- **A lone open regular element completes to a closed interval** `s ≺ r ≺ s`. -/
example (x) : Nonempty ((loneTower.completion.tower.topBundle.fibre x).Iso (str 3 0)) :=
  ⟨pointCplIso 0 x⟩

/-- **The open interval with one cut completes to the closed interval with two regular
elements.** -/
example (x) : Nonempty ((cutTower.completion.tower.topBundle.fibre x).Iso (str 5 0)) :=
  ⟨pointCplIso 1 x⟩

/-- The completion of the lone open regular element is closed, and its old cell is downward
closed: the realisation will be the open interval inside the closed one. -/
example : loneTower.completion.tower.IsFibClosed ∧
    IsLowerSet (Set.range loneTower.completion.incl) :=
  ⟨loneTower.completion_isFibClosed,
    loneTower.isLowerSet_range_completion_incl ⟨trivial, pointBundle_isOpen (k := 0)⟩⟩

/-- The old cell of the lone element is its only regular cell; the two new ends are not old. -/
example : Set.range loneTower.completion.incl = {loneTower.completion.incl ⟨0⟩} := by
  ext z
  constructor
  · rintro ⟨⟨i⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · intro hz
    exact ⟨_, (Set.mem_singleton_iff.1 hz).symm⟩

/-- The trivial bundle with fibre the lone open regular element, over any poset. -/
abbrev constBundle (E : Type) [PartialOrder E] :=
  (pointBundle (str 1 1)).pullback (OrderHom.const E PUnit.unit)

/-- The top total poset of the two-stage tower. -/
abbrev TwoTop : Type :=
  PullTotal (pointBundle (str 1 1)) (OrderHom.const (Collage (idBordism 1 1)) PUnit.unit)

/-- **A two-stage tower over `Fin 2`**: the identity bordism of the lone regular element over the
arrow `0 ≤ 1` (the tower of `regularStepTower`), and the trivial bundle over its total poset. -/
abbrev twoStage : STower (PartOrd.of (Fin 2)) 2 (PartOrd.of TwoTop) :=
  .snoc (E := PartOrd.of (Collage (idBordism 1 1))) (F := PartOrd.of TwoTop)
    (.snoc (E := PartOrd.of (Fin 2)) (F := PartOrd.of (Collage (idBordism 1 1))) .base
      (collageBundle (idBordism 1 1)))
    (constBundle (Collage (idBordism 1 1)))

lemma twoStage_isFibOpen : twoStage.IsFibOpen := by
  refine ⟨⟨trivial, ?_⟩, fun z => (isOpen_ofOrderIso _).2 (pointBundle_isOpen (k := 0) _)⟩
  rintro ⟨x, hx⟩
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  · exact (isOpen_ofOrderIso _).2 (isOpen_open 0)
  · exact (isOpen_ofOrderIso _).2 (isOpen_open 0)

/-- The completion of the two-stage tower is closed and its old cells are downward closed. -/
example : twoStage.completion.tower.IsFibClosed ∧
    IsLowerSet (Set.range twoStage.completion.incl) :=
  ⟨twoStage.completion_isFibClosed, twoStage.isLowerSet_range_completion_incl twoStage_isFibOpen⟩

/-- Every fibre of the completed top stage of the two-stage tower is a closed interval. -/
example (c : twoStage.completion.tower.lowerTop) :
    Nonempty ((twoStage.completion.tower.topBundle.fibre c).Iso (str 3 0)) :=
  ⟨((constBundle (Collage (idBordism 1 1))).stageFibreIso
      (r := (STower.snoc (E := PartOrd.of (Fin 2)) (F := PartOrd.of (Collage (idBordism 1 1)))
        .base (collageBundle (idBordism 1 1))).completion.retr) c).trans
    ((((pointBundle (str 1 1)).fibre PUnit.unit).isoOfOrderIso _).trans
      ((str 1 1).isoOfOrderIso _) |>.cpl.trans (openCplIso 0))⟩

/-- The labelling of `regularStepTower`, pulled back to the top total poset of the two-stage
tower, extends to the completion and restricts back to itself. -/
example : twoStage.completion.incl.monotone.functor ⋙
    twoStage.completion.label
      ((show Monotone (fun z : TwoTop => z.1.1) from fun _ _ h => h.1).functor ⋙
        stepLabel (idBordism 1 1)) =
    (show Monotone (fun z : TwoTop => z.1.1) from fun _ _ h => h.1).functor ⋙
      stepLabel (idBordism 1 1) :=
  twoStage.completion.incl_label _

end Checks

end FCT.Truss
