module

public import FCT.Truss.BundleCoarsening
public import FCT.Truss.LabelledCoarsening

/-!
# Labelled bundle coarsenings and the fixed-base normal form

A *labelled bundle* over `B` is a bundle `p : Bundle B E` with a functor `L : E ⥤ C` out of its
total poset.  A *labelled coarsening* `(p, L) → (p', L')` is a bundle coarsening `c` with
`c ⋙ L' = L` strictly.  This file proves that the normal form of `(p, L)` over the fixed base `B`
is the coarsening whose retained family is the forward-stable closure of the nontrivially
labelled family, and that it is terminal (`docs/ReferenceResults.md` row CN5; Wei, Prop. 2.36,
Thm. 2.37 of the normalisation chapter).

## Main declarations

* `Bundle.fibreLabel p L x`: the restriction of `L` to the fibre over `x`.
* `Bundle.nonTriv p L x := NonTriv (p.fibre x) (p.fibreLabel L x)`: the **nontrivially labelled
  family** (Wei `BundleFibre.lean` `nonTrivFam`).
* `Bundle.closure p R`: the **forward closure**, `t ∈ closure R y` iff `t = σ_{xy}(s)` for some
  `x ≤ y` and singular `s ∈ R x` (`mem_closure_iff_sing`); `closure_isForwardStable`,
  `closure_subset` (it is the least forward-stable family containing `R`).
* `Bundle.Hom.IsLabelled c L L'`: `c ⋙ L' = L`.
* `Hom.descend`, `Hom.isLabelled_descend`, `Hom.descend_unique`, `Hom.exists_isLabelled_iff`,
  `Hom.exists_isLabelled_iff_closure`: **label descent** (Wei 2.36): a coarsening `c` carries `L`
  to a (unique) labelling iff `closure (nonTriv L) ⊆ retFam c`.
* `Hom.IsNormalising`: terminality among labelled bundle coarsenings over `B`.
* `Bundle.normalMap`, `Bundle.normalLabel`, `Bundle.normalMap_isNormalising`: the normal form
  exists (Wei Thm. 2.37).
* `Hom.isNormalising_iff_retFam_eq_closure`: **a labelled coarsening is normalising iff its
  retained family is `closure (nonTriv L)`** (Wei 2.36).
* `Bundle.isNormal_iff`: `(p, L)` is normal iff every singular element lies in the closure.
* `Bundle.pullback`, `Bundle.pullLabel`, `Bundle.Hom.pullback`: reindexing along a monotone
  `G : B' →o B` (Wei 2.38).  `Hom.mem_retFam_pullback`, `mem_nonTriv_pullback`: retained and
  nontrivial families pull back fibrewise; `mem_closure_pullback`: closures commute with pullback
  when `G` is open (every `x ≤ G x'` is `G y'` with `y' ≤ x'`; `exists_le_of_isLowerSet` for an
  embedding onto a lower set).  `Hom.IsNormalising.pullback`: **the pullback of a normal form along
  an open map is a normal form** (Wei `isNormalising_reindex`, same openness hypothesis).

## Which arrows count for triviality

`nonTriv` only looks at face arrows *inside a fibre*: a singular `s` over `x` is nontrivial iff
some `r < s` **in the fibre over `x`** is not labelled by an identity.  Cross arrows `r ≤ s` with
`r` over `x' < x` are ignored, deliberately.  A bundle map preserves the projection, so the arrows
it collapses lie in a single fibre; a cross arrow `r ≤ s` is never collapsed, and its label is
carried to the label of the cross arrow `c r ≤ c s`.  What cross arrows do contribute is
consistency: two lifts of the same arrow of the target must carry the same label.  This is
`Hom.labelEqv_of_lifts`, proved by walking along the fibres of `c`
(`Hom.labelEqv_col`, `Hom.labelEqv_of_map_eq`), and is the bundle form of the
arrow-fibre-connectedness clause of Wei's poset coarsenings.  Forward stability enters only
through the retained family: if `s` is retained then `σ(s)` must be, whatever its label, which is
why the criterion uses the closure.  `Checks` exhibits such a forced level.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {E' : Type u}
  [PartialOrder E'] {C : Type u₁} [Category.{v₁} C]

/-! ### Fibre labels, nontrivial families, closures -/

/-- The restriction of a labelling to the fibre over `x`. -/
def fibreLabel (p : Bundle B E) (L : E ⥤ C) (x : B) : {e : E // p.proj e = x} ⥤ C :=
  (show Monotone (Subtype.val : {e : E // p.proj e = x} → E) from fun _ _ h => h).functor ⋙ L

/-- The **nontrivially labelled family**: fibrewise, the singular elements with an incoming face
arrow *in the fibre* that is not labelled by an identity. -/
def nonTriv (p : Bundle B E) (L : E ⥤ C) (x : B) : Set {e : E // p.proj e = x} :=
  (p.fibre x).NonTriv (p.fibreLabel L x)

lemma dim_eq_zero_of_mem_nonTriv {p : Bundle B E} {L : E ⥤ C} {x : B}
    {a : {e : E // p.proj e = x}} (h : a ∈ p.nonTriv L x) : (p.fibre x).dim a = 0 := h.1

/-- The **forward closure** of a family: the elements above a singular element of the family. -/
def closure (p : Bundle B E) (R : ∀ x, Set {e : E // p.proj e = x}) (y : B) :
    Set {e : E // p.proj e = y} :=
  {t | ∃ (x : B) (s : {e : E // p.proj e = x}), (p.fibre x).dim s = 0 ∧ s ∈ R x ∧ s.1 ≤ t.1}

variable {p : Bundle B E} {R S : ∀ x, Set {e : E // p.proj e = x}}

/-- The closure by `σ`-reachability: `t ∈ closure R y` iff `t = σ_{xy}(s)` for a singular
`s ∈ R x` with `x ≤ y`. -/
lemma mem_closure_iff_sing {y : B} {t : {e : E // p.proj e = y}} :
    t ∈ p.closure R y ↔
      ∃ (x : B) (h : x ≤ y) (s : {a // (p.fibre x).dim a = 0}), s.1 ∈ R x ∧ (p.sing h s).1 = t := by
  constructor
  · rintro ⟨x, s, hs, hR, hst⟩
    exact ⟨x, p.proj_le_of_le hst, ⟨s, hs⟩, hR, p.sing_eq_of_le _ hs hst⟩
  · rintro ⟨x, h, s, hR, rfl⟩
    exact ⟨x, s.1, s.2, hR, p.le_sing h s⟩

lemma dim_eq_zero_of_mem_closure {y : B} {t : {e : E // p.proj e = y}} (h : t ∈ p.closure R y) :
    (p.fibre y).dim t = 0 := by
  obtain ⟨_, _, hs, -, hst⟩ := h
  exact (p.arrow (p.proj_le_of_le hst)).dim_eq_zero_of_rel hs hst

lemma subset_closure (hR : ∀ x, ∀ a ∈ R x, (p.fibre x).dim a = 0) (x : B) :
    R x ⊆ p.closure R x :=
  fun a ha => ⟨x, a, hR x a ha, ha, le_rfl⟩

theorem closure_isForwardStable (R : ∀ x, Set {e : E // p.proj e = x}) :
    p.IsForwardStable (p.closure R) :=
  isForwardStable_iff.2 fun _ _ _ _ _ ⟨x, s, hs, hR, hle⟩ hst => ⟨x, s, hs, hR, hle.trans hst⟩

/-- The closure is contained in every forward-stable family containing `R`. -/
theorem closure_subset (hRS : ∀ x, R x ⊆ S x) (hS : p.IsForwardStable S) (y : B) :
    p.closure R y ⊆ S y :=
  fun _ ⟨_, _, hs, hR, hst⟩ => hS.mem_of_le hs (hRS _ hR) hst

/-- **The closure is the least forward-stable family containing `R`.** -/
theorem closure_subset_iff (hR : ∀ x, ∀ a ∈ R x, (p.fibre x).dim a = 0)
    (hS : p.IsForwardStable S) : (∀ y, p.closure R y ⊆ S y) ↔ ∀ x, R x ⊆ S x :=
  ⟨fun h x => (subset_closure hR x).trans (h x), fun h => closure_subset h hS⟩

/-! ### Labelled bundle maps -/

namespace Hom

variable {p' : Bundle B E'}

/-- The total map of a bundle map as a functor. -/
abbrev functor (c : Hom p p') : E ⥤ E' := c.toFun.monotone.functor

/-- `c` carries the labelling `L` to `L'`, strictly: `c ⋙ L' = L`. -/
def IsLabelled (c : Hom p p') (L : E ⥤ C) (L' : E' ⥤ C) : Prop := c.functor ⋙ L' = L

/-- A **labelled bundle coarsening** `(p, L) → (p', L')`. -/
def IsLabelledCoarsening (c : Hom p p') (L : E ⥤ C) (L' : E' ⥤ C) : Prop :=
  c.IsCoarsening ∧ c.IsLabelled L L'

lemma functor_comp_eq {E'' : Type u} [PartialOrder E''] {p'' : Bundle B E''} {c : Hom p p'}
    {h : Hom p' p''} {q : Hom p p''} (e : ∀ a, h.toFun (c.toFun a) = q.toFun a) :
    c.functor ⋙ h.functor = q.functor :=
  CategoryTheory.Functor.ext e fun _ _ _ => Subsingleton.elim _ _

variable {c : Hom p p'} {L : E ⥤ C} {L' : E' ⥤ C}

/-- A labelled bundle map is labelled on each fibre. -/
theorem IsLabelled.fib (h : c.IsLabelled L L') (x : B) :
    (c.fib x).IsLabelled (p.fibreLabel L x) (p'.fibreLabel L' x) := by
  have e : (c.fib x).faceFunctor ⋙
      (show Monotone (Subtype.val : {e : E' // p'.proj e = x} → E') from fun _ _ h => h).functor =
      (show Monotone (Subtype.val : {e : E // p.proj e = x} → E) from fun _ _ h => h).functor ⋙
        c.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  unfold OneTrussStr.Hom.IsLabelled fibreLabel
  rw [← Functor.assoc, e, Functor.assoc, h]

/-- A labelled regular bundle map retains every nontrivially labelled singular element. -/
theorem nonTriv_subset_retFam (hc : ∀ x, (c.fib x).IsRegular) (h : c.IsLabelled L L') (x : B) :
    p.nonTriv L x ⊆ c.retFam x :=
  OneTrussStr.Hom.nonTriv_subset_ret (hc x) (h.fib x)

/-- A labelled regular bundle map retains the closure of the nontrivially labelled family. -/
theorem closure_nonTriv_subset_retFam (hc : ∀ x, (c.fib x).IsRegular) (h : c.IsLabelled L L')
    (y : B) : p.closure (p.nonTriv L) y ⊆ c.retFam y :=
  closure_subset (nonTriv_subset_retFam hc h) c.isForwardStable_retFam y

/-! ### Labels of lifts -/

variable (L) in
/-- Two face arrows `a ≤ b` and `a' ≤ b'` of `E` **carry the same label** up to identifications
of their ends. -/
def LabelEqv {a b a' b' : E} (hab : a ≤ b) (hab' : a' ≤ b') : Prop :=
  ∃ (e₁ : L.obj a = L.obj a') (e₂ : L.obj b = L.obj b'),
    L.map (homOfLE hab) ≫ eqToHom e₂ = eqToHom e₁ ≫ L.map (homOfLE hab')

namespace LabelEqv

variable {a b a' b' a'' b'' : E}

lemma refl (hab : a ≤ b) : LabelEqv L hab hab := ⟨rfl, rfl, by simp⟩

lemma symm {hab : a ≤ b} {hab' : a' ≤ b'} (h : LabelEqv L hab hab') : LabelEqv L hab' hab := by
  obtain ⟨e₁, e₂, h⟩ := h
  refine ⟨e₁.symm, e₂.symm, ?_⟩
  rw [comp_eqToHom_iff] at h
  rw [h]
  simp

lemma trans {hab : a ≤ b} {hab' : a' ≤ b'} {hab'' : a'' ≤ b''} (h : LabelEqv L hab hab')
    (h' : LabelEqv L hab' hab'') : LabelEqv L hab hab'' := by
  obtain ⟨e₁, e₂, h⟩ := h
  obtain ⟨e₁', e₂', h'⟩ := h'
  refine ⟨e₁.trans e₁', e₂.trans e₂', ?_⟩
  rw [← eqToHom_trans e₂ e₂', ← Category.assoc, h, Category.assoc, h', ← Category.assoc,
    eqToHom_trans]

/-- Extending the target along an identity-labelled arrow. -/
lemma move_tgt (hab : a ≤ b) (hbb : b ≤ b') (hid : IsIdLabelled L hbb) :
    LabelEqv L hab (hab.trans hbb) := by
  obtain ⟨e, he⟩ := hid
  refine ⟨rfl, e, ?_⟩
  rw [eqToHom_refl, Category.id_comp, ← he, ← L.map_comp]
  exact congrArg L.map (Subsingleton.elim _ _)

/-- Extending the source along an identity-labelled arrow. -/
lemma move_src (haa : a ≤ a') (hab : a' ≤ b) (hid : IsIdLabelled L haa) :
    LabelEqv L (haa.trans hab) hab := by
  obtain ⟨e, he⟩ := hid
  refine ⟨e, rfl, ?_⟩
  rw [eqToHom_refl, Category.comp_id, ← he, ← L.map_comp]
  exact congrArg L.map (Subsingleton.elim _ _)

end LabelEqv

section Lifts

variable (hc : c.IsCoarsening) (hN : ∀ x, p.nonTriv L x ⊆ c.retFam x)
include hc hN

/-- If `c` retains the nontrivially labelled family, `L` is constant on the fibres of `c`. -/
theorem obj_eq_of_map_eq {a b : E} (e : c.toFun a = c.toFun b) : L.obj a = L.obj b := by
  have hb : p.proj b = p.proj a := by rw [← c.proj_toFun a, ← c.proj_toFun b, e]
  exact OneTrussStr.Hom.obj_eq_of_map_eq (hc (p.proj a)).1 (hN _) (a := ⟨a, rfl⟩)
    (b := ⟨b, hb⟩) (Subtype.ext e)

/-- If `c` retains the nontrivially labelled family, arrows collapsed by `c` are labelled by
identities. -/
theorem isIdLabelled_of_map_eq {a b : E} (hab : a ≤ b) (e : c.toFun a = c.toFun b) :
    IsIdLabelled L hab := by
  have hb : p.proj b = p.proj a := by rw [← c.proj_toFun a, ← c.proj_toFun b, e]
  obtain ⟨e', he'⟩ := OneTrussStr.Hom.isIdLabelled_of_map_eq (hc (p.proj a)).1 (hN _)
    (a := ⟨a, rfl⟩) (b := ⟨b, hb⟩) hab (Subtype.ext e)
  exact ⟨e', he'⟩

/-- **Lifts with a common target.**  Two arrows into `b` whose sources have the same image carry
the same label. -/
theorem labelEqv_col {x y : B} {a₁ a₂ : {e : E // p.proj e = x}} {b : {e : E // p.proj e = y}}
    (e : c.toFun a₁.1 = c.toFun a₂.1) (r₁ : a₁.1 ≤ b.1) (r₂ : a₂.1 ≤ b.1) :
    LabelEqv L r₁ r₂ := by
  have key : ∀ {a₁ a₂ : {e : E // p.proj e = x}}, (p.fibre x).FLE a₁ a₂ →
      c.toFun a₁.1 = c.toFun a₂.1 → ∀ (r₁ : a₁.1 ≤ b.1) (r₂ : a₂.1 ≤ b.1), LabelEqv L r₁ r₂ := by
    intro a₁ a₂ hle
    refine (p.fibre x).fLE_induction (b := a₂) (P := fun m => c.toFun m.1 = c.toFun a₂.1 →
      ∀ (r₁ : m.1 ≤ b.1) (r₂ : a₂.1 ≤ b.1), LabelEqv L r₁ r₂)
      (fun _ r₁ _ => LabelEqv.refl r₁) ?_ a₁ hle
    intro m k hmk hka ih e r₁ r₂
    have hmk' := (p.fibre x).fLE_of_fLT ((p.fibre x).fLT_of_fCov hmk)
    have ek : c.toFun k.1 = c.toFun m.1 := congrArg Subtype.val
      (OneTrussStr.Hom.map_eq_of_fLE_of_fLE (F := c.fib x) (Subtype.ext e) hmk' hka)
    have rk : k.1 ≤ b.1 := (p.arrow (p.proj_le_of_le r₁)).rel_of_fLE_of_fLE' r₁ r₂ hmk' hka
    refine LabelEqv.trans ?_ (ih (ek.trans e) rk r₂)
    rcases ((p.fibre x).lt_or_gt_iff_fAdj m k).2 (Or.inl hmk) with hlt | hlt
    · have hle : m.1 ≤ k.1 := hlt.le
      exact LabelEqv.move_src hle rk (isIdLabelled_of_map_eq hc hN hle ek.symm)
    · have hle : k.1 ≤ m.1 := hlt.le
      exact (LabelEqv.move_src hle r₁ (isIdLabelled_of_map_eq hc hN hle ek)).symm
  rcases le_total (α := (p.fibre x).Fr) a₁ a₂ with hle | hle
  · exact key hle e r₁ r₂
  · exact (key hle e.symm r₂ r₁).symm

/-- **Lifts of the same arrow carry the same label**, fibre form: the walk along the fibre of `c`
containing the targets. -/
theorem labelEqv_of_map_eq {x y : B} {a a' : {e : E // p.proj e = x}}
    {b b' : {e : E // p.proj e = y}} (ea : c.toFun a.1 = c.toFun a'.1)
    (eb : c.toFun b.1 = c.toFun b'.1) (r : a.1 ≤ b.1) (r' : a'.1 ≤ b'.1) : LabelEqv L r r' := by
  have key : ∀ {a' : {e : E // p.proj e = x}} {b b' : {e : E // p.proj e = y}}
      (r' : a'.1 ≤ b'.1), (p.fibre y).FLE b b' → c.toFun b.1 = c.toFun b'.1 →
      ∀ (a : {e : E // p.proj e = x}), c.toFun a.1 = c.toFun a'.1 → ∀ (r : a.1 ≤ b.1),
        LabelEqv L r r' := by
    intro a' b b' r' hle
    refine (p.fibre y).fLE_induction (b := b') (P := fun m => c.toFun m.1 = c.toFun b'.1 →
      ∀ (a : {e : E // p.proj e = x}), c.toFun a.1 = c.toFun a'.1 → ∀ (r : a.1 ≤ m.1),
        LabelEqv L r r') (fun _ a ea r => labelEqv_col hc hN ea r r') ?_ b hle
    intro m k hmk hkb ih em a ea r
    have hmk' := (p.fibre y).fLE_of_fLT ((p.fibre y).fLT_of_fCov hmk)
    have ek : c.toFun k.1 = c.toFun m.1 := congrArg Subtype.val
      (OneTrussStr.Hom.map_eq_of_fLE_of_fLE (F := c.fib y) (Subtype.ext em) hmk' hkb)
    rcases ((p.fibre y).lt_or_gt_iff_fAdj m k).2 (Or.inl hmk) with hlt | hlt
    · have hle : m.1 ≤ k.1 := hlt.le
      exact (LabelEqv.move_tgt r hle (isIdLabelled_of_map_eq hc hN hle ek.symm)).trans
        (ih (ek.trans em) a ea (r.trans hle))
    · have hle : k.1 ≤ m.1 := hlt.le
      have hxy := p.proj_le_of_le r
      obtain ⟨a₀, h₀⟩ := (p.arrow hxy).exists_rel_left k
      have hm : m ∉ c.retFam y := fun hm => by
        have h1 := (hc y).1 k ((p.fibre y).dim_of_lt hlt).1
        rw [show (c.fib y).toFun k = (c.fib y).toFun m from Subtype.ext ek, hm.2] at h1
        exact absurd h1 (by decide)
      have e₀ : c.toFun a₀.1 = c.toFun a.1 := congrArg Subtype.val
        ((p.arrow hxy).map_eq_of_rel_of_rel (F := c.fib x) (G := c.fib y) (hc x).1
          (fun _ _ hs r => c.mem_retFam_of_le hs r) hm (h₀.trans hle) r)
      exact ((labelEqv_col hc hN e₀.symm r (h₀.trans hle)).trans
        (LabelEqv.move_tgt h₀ hle (isIdLabelled_of_map_eq hc hN hle ek)).symm).trans
        (ih (ek.trans em) a₀ (e₀.trans ea) h₀)
  rcases le_total (α := (p.fibre y).Fr) b b' with hle | hle
  · exact key r' hle eb a ea r
  · exact (key r hle eb.symm a' ea.symm r').symm

/-- **Lifts of the same arrow carry the same label.** -/
theorem labelEqv_of_lifts {a b a' b' : E} (hab : a ≤ b) (hab' : a' ≤ b')
    (ea : c.toFun a = c.toFun a') (eb : c.toFun b = c.toFun b') : LabelEqv L hab hab' := by
  have ha : p.proj a' = p.proj a := by rw [← c.proj_toFun a, ← c.proj_toFun a', ea]
  have hb : p.proj b' = p.proj b := by rw [← c.proj_toFun b, ← c.proj_toFun b', eb]
  exact labelEqv_of_map_eq hc hN (a := ⟨a, rfl⟩) (a' := ⟨a', ha⟩) (b := ⟨b, rfl⟩)
    (b' := ⟨b', hb⟩) ea eb hab hab'

end Lifts

/-! ### Label descent (Wei 2.36) -/

/-- The descended labelling on objects: the label of a chosen preimage. -/
noncomputable def descendObj (hc : c.IsCoarsening) (L : E ⥤ C) (y : E') : C :=
  L.obj (Function.surjInv hc.surjective y)

section Descend

variable (hc : c.IsCoarsening) (hN : ∀ x, p.nonTriv L x ⊆ c.retFam x)

/-- A chosen lift of an arrow of `E'`. -/
noncomputable def liftPair {y y' : E'} (h : y ≤ y') : E × E :=
  ((exists_lift_le hc h).choose, (exists_lift_le hc h).choose_spec.choose)

lemma liftPair_spec {y y' : E'} (h : y ≤ y') :
    (liftPair hc h).1 ≤ (liftPair hc h).2 ∧ c.toFun (liftPair hc h).1 = y ∧
      c.toFun (liftPair hc h).2 = y' :=
  (exists_lift_le hc h).choose_spec.choose_spec

include hN in
lemma descendObj_eq {a : E} {y : E'} (h : c.toFun a = y) : descendObj hc L y = L.obj a :=
  obj_eq_of_map_eq hc hN ((Function.surjInv_eq hc.surjective y).trans h.symm)

/-- The descended labelling on arrows: the label of a chosen lift. -/
noncomputable def descendMap {y y' : E'} (f : y ⟶ y') : descendObj hc L y ⟶ descendObj hc L y' :=
  eqToHom (descendObj_eq hc hN (liftPair_spec hc f.le).2.1) ≫
    L.map (homOfLE (liftPair_spec hc f.le).1) ≫
      eqToHom (descendObj_eq hc hN (liftPair_spec hc f.le).2.2).symm

/-- The descended label of `y ⟶ y'` is the label of **any** lift. -/
lemma descendMap_eq {y y' : E'} (f : y ⟶ y') {a b : E} (hab : a ≤ b) (ha : c.toFun a = y)
    (hb : c.toFun b = y') :
    descendMap hc hN f = eqToHom (descendObj_eq hc hN ha) ≫ L.map (homOfLE hab) ≫
      eqToHom (descendObj_eq hc hN hb).symm := by
  obtain ⟨e₁, e₂, h⟩ := labelEqv_of_lifts hc hN (liftPair_spec hc f.le).1 hab
    ((liftPair_spec hc f.le).2.1.trans ha.symm) ((liftPair_spec hc f.le).2.2.trans hb.symm)
  rw [comp_eqToHom_iff] at h
  unfold descendMap
  rw [h]
  simp

lemma descendMap_id (y : E') : descendMap hc hN (𝟙 y) = 𝟙 _ := by
  rw [descendMap_eq hc hN (𝟙 y) (le_refl (Function.surjInv hc.surjective y))
    (Function.surjInv_eq _ _) (Function.surjInv_eq _ _),
    show homOfLE (le_refl (Function.surjInv hc.surjective y)) = 𝟙 _ from Subsingleton.elim _ _,
    L.map_id]
  simp

/-- **Label descent.**  The labelling of `E'` descended from `L` along `c`. -/
noncomputable def descend : E' ⥤ C where
  obj := descendObj hc L
  map := descendMap hc hN
  map_id := descendMap_id hc hN
  map_comp := by
    intro y₁ y₂ y₃ f g
    obtain ⟨b, d, hbd, hb, hd⟩ := exists_lift_le hc g.le
    obtain ⟨a, hab, ha⟩ := exists_le_of_le_map hc (b := b) (e := y₁) (by rw [hb]; exact f.le)
    rw [descendMap_eq hc hN f hab ha hb, descendMap_eq hc hN g hbd hb hd,
      descendMap_eq hc hN (f ≫ g) (hab.trans hbd) ha hd,
      show homOfLE (hab.trans hbd) = homOfLE hab ≫ homOfLE hbd from Subsingleton.elim _ _,
      L.map_comp]
    simp

/-- The descended labelling satisfies `c ⋙ descend = L`. -/
theorem isLabelled_descend : c.IsLabelled L (descend hc hN) := by
  refine CategoryTheory.Functor.ext (fun a => descendObj_eq hc hN rfl) fun a b f => ?_
  change descendMap hc hN (c.functor.map f) = _
  rw [descendMap_eq hc hN _ f.le rfl rfl]
  rfl

end Descend

/-- **Uniqueness of descent** along a bundle coarsening. -/
theorem descend_unique (hc : c.IsCoarsening) {L₁ L₂ : E' ⥤ C} (h₁ : c.IsLabelled L L₁)
    (h₂ : c.IsLabelled L L₂) : L₁ = L₂ := by
  subst h₁
  refine CategoryTheory.Functor.ext (fun y => ?_) fun y y' f => ?_
  · obtain ⟨a, rfl⟩ := hc.surjective y
    exact (Functor.congr_obj h₂ a).symm
  · obtain ⟨a, b, hab, rfl, rfl⟩ := exists_lift_le hc f.le
    rw [show f = c.functor.map (homOfLE hab) from Subsingleton.elim _ _]
    exact Functor.congr_hom h₂.symm (homOfLE hab)

/-- **Label descent** (Wei 2.36): a bundle coarsening carries `L` to some labelling iff it retains
every nontrivially labelled singular element. -/
theorem exists_isLabelled_iff (hc : c.IsCoarsening) :
    (∃ L' : E' ⥤ C, c.IsLabelled L L') ↔ ∀ x, p.nonTriv L x ⊆ c.retFam x :=
  ⟨fun ⟨_, h⟩ => nonTriv_subset_retFam (fun x => (hc x).1) h,
    fun hN => ⟨descend hc hN, isLabelled_descend hc hN⟩⟩

/-- **Label descent, closed form**: iff `closure (nonTriv L) ⊆ retFam c`. -/
theorem exists_isLabelled_iff_closure (hc : c.IsCoarsening) :
    (∃ L' : E' ⥤ C, c.IsLabelled L L') ↔ ∀ y, p.closure (p.nonTriv L) y ⊆ c.retFam y := by
  rw [exists_isLabelled_iff hc,
    closure_subset_iff (fun _ _ h => dim_eq_zero_of_mem_nonTriv h) c.isForwardStable_retFam]

theorem existsUnique_isLabelled (hc : c.IsCoarsening) (hN : ∀ x, p.nonTriv L x ⊆ c.retFam x) :
    ∃! L' : E' ⥤ C, c.IsLabelled L L' :=
  ⟨descend hc hN, isLabelled_descend hc hN,
    fun _ h => descend_unique hc h (isLabelled_descend hc hN)⟩

/-- If `h ∘ r = q` with `r` a labelled coarsening and `q` labelled, then `h` is labelled. -/
theorem isLabelled_of_comp {D : Type u} [PartialOrder D] {pD : Bundle B D} {LD : D ⥤ C}
    {r : Hom p pD} {q : Hom p p'} {h : Hom pD p'} (hr : r.IsLabelledCoarsening L LD)
    (hq : q.IsLabelled L L') (e : ∀ a, h.toFun (r.toFun a) = q.toFun a) : h.IsLabelled LD L' := by
  refine descend_unique hr.1 ?_ hr.2
  change (r.functor ⋙ h.functor) ⋙ L' = L
  rw [functor_comp_eq e]
  exact hq

/-! ### Terminality and the normal form -/

/-- A labelled bundle coarsening `q : (p, L) → (p', L')` is **normalising** if it is terminal
among labelled coarsenings over `B`: every labelled coarsening `r : (p, L) → (pD, LD)` (with total
poset in `Type u`) factors as `h ∘ r = q` through a unique labelled coarsening `h`. -/
def IsNormalising (q : Hom p p') (L : E ⥤ C) (L' : E' ⥤ C) : Prop :=
  q.IsLabelledCoarsening L L' ∧
    ∀ (D : Type u) [PartialOrder D] (pD : Bundle B D) (LD : D ⥤ C) (r : Hom p pD),
      r.IsLabelledCoarsening L LD →
        ∃! h : Hom pD p', h.IsLabelledCoarsening LD L' ∧ ∀ a, h.toFun (r.toFun a) = q.toFun a

/-- A labelled coarsening retaining exactly the closure of the nontrivially labelled family is
normalising. -/
theorem isNormalising_of_retFam_eq {q : Hom p p'} (hq : q.IsLabelledCoarsening L L')
    (h : ∀ x, q.retFam x = p.closure (p.nonTriv L) x) : q.IsNormalising L L' := by
  refine ⟨hq, fun D _ pD LD r hr => ?_⟩
  have hsub : ∀ x, q.retFam x ⊆ r.retFam x := fun x =>
    (h x).symm ▸ closure_nonTriv_subset_retFam (fun x => (hr.1 x).1) hr.2 x
  exact ⟨factor hr.1 hq.1 hsub, ⟨⟨isCoarsening_factor hr.1 hq.1 hsub,
      isLabelled_of_comp hr hq.2 (factor_apply hr.1 hq.1 hsub)⟩, factor_apply hr.1 hq.1 hsub⟩,
    fun _ hH => factor_unique hr.1 hH.2 (factor_apply hr.1 hq.1 hsub)⟩

end Hom

variable (p) (L : E ⥤ C)

/-- The **normal form** map of `(p, L)`: the quotient by `closure (nonTriv L)`. -/
noncomputable def normalMap :
    Hom p (p.quot (p.closure (p.nonTriv L)) (closure_isForwardStable _)) :=
  p.quotMap _ _

lemma retFam_normalMap : (p.normalMap L).retFam = p.closure (p.nonTriv L) :=
  p.retFam_quotMap_of_subset _ _ fun _ _ h => dim_eq_zero_of_mem_closure h

lemma isCoarsening_normalMap : (p.normalMap L).IsCoarsening := p.isCoarsening_quotMap _ _

lemma nonTriv_subset_retFam_normalMap (x : B) : p.nonTriv L x ⊆ (p.normalMap L).retFam x := by
  rw [retFam_normalMap]
  exact subset_closure (fun _ _ h => dim_eq_zero_of_mem_nonTriv h) x

/-- The labelling of the normal form, descended from `L`. -/
noncomputable def normalLabel :
    Total (p.quotFunctor _ (closure_isForwardStable (p.nonTriv L))) ⥤ C :=
  Hom.descend (p.isCoarsening_normalMap L) (p.nonTriv_subset_retFam_normalMap L)

/-- **Wei Thm. 2.37: the normal form exists.** -/
theorem normalMap_isNormalising : (p.normalMap L).IsNormalising L (p.normalLabel L) :=
  Hom.isNormalising_of_retFam_eq ⟨p.isCoarsening_normalMap L,
    Hom.isLabelled_descend _ (p.nonTriv_subset_retFam_normalMap L)⟩
    fun x => congrFun (p.retFam_normalMap L) x

variable {p L}

/-- **Wei 2.36.**  A labelled bundle coarsening is normalising iff its retained family is the
forward closure of the nontrivially labelled family. -/
theorem Hom.isNormalising_iff_retFam_eq_closure {p' : Bundle B E'} {q : Hom p p'} {L' : E' ⥤ C}
    (hq : q.IsLabelledCoarsening L L') :
    q.IsNormalising L L' ↔ ∀ x, q.retFam x = p.closure (p.nonTriv L) x := by
  refine ⟨fun h x => ?_, Hom.isNormalising_of_retFam_eq hq⟩
  obtain ⟨H, ⟨hH, he⟩, -⟩ := h.2 _ _ _ _ (p.normalMap_isNormalising L).1
  refine le_antisymm ?_ (Hom.closure_nonTriv_subset_retFam (fun x => (hq.1 x).1) hq.2 x)
  rw [← p.retFam_normalMap L]
  exact Hom.retFam_subset_of_comp (fun x => (hH.1 x).1) he x

variable (p L)

/-- `(p, L)` is **normal** if its identity is normalising. -/
def IsNormal : Prop := (Hom.id p).IsNormalising L L

/-- `(p, L)` is normal iff every singular element lies in the closure of the nontrivially labelled
family. -/
theorem isNormal_iff : p.IsNormal L ↔ ∀ x, p.closure (p.nonTriv L) x = {a | (p.fibre x).dim a = 0} := by
  have hid : (Hom.id p).IsLabelled L L := rfl
  rw [IsNormal, Hom.isNormalising_iff_retFam_eq_closure ⟨Hom.isCoarsening_id, hid⟩]
  simp only [Hom.retFam_id, eq_comm]

/-! ### Reindexing along a base map (Wei 2.38) -/

section Reindex

variable {p L} {B' : Type u} [PartialOrder B'] (G : B' →o B)

/-- The total poset of the pullback `G^* p`: pairs `(x', e)` with `G x' = p e`. -/
abbrev PullTotal (p : Bundle B E) (G : B' →o B) : Type u := {z : B' × E // G z.1 = p.proj z.2}

/-- The fibre of the pullback over `x'` is the fibre of `p` over `G x'`. -/
def pullFibreIso (p : Bundle B E) (x' : B') :
    {z : PullTotal p G // z.1.1 = x'} ≃o {e : E // p.proj e = G x'} where
  toFun z := ⟨z.1.1.2, z.1.2.symm.trans (congrArg G z.2)⟩
  invFun a := ⟨⟨(x', a.1), a.2.symm⟩, rfl⟩
  left_inv := by rintro ⟨⟨⟨y, e⟩, h⟩, rfl⟩; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨y, e⟩, h⟩, rfl⟩ ⟨⟨⟨y', e'⟩, h'⟩, hy⟩
    obtain rfl : y' = y := hy
    exact ⟨fun h => ⟨le_rfl, h⟩, fun h => h.2⟩

variable (p) in
/-- **The pullback** `G^* p` of a bundle along a monotone base map. -/
def pullback : Bundle B' (PullTotal p G) where
  proj := ⟨fun z => z.1.1, fun _ _ h => h.1⟩
  fibre x' := (p.fibre (G x')).ofOrderIso (pullFibreIso G p x')
  arrow {x' y'} h := by
    refine ((p.arrow (G.monotone h)).comap (pullFibreIso G p x') (pullFibreIso G p y')).congr ?_
    rintro ⟨⟨⟨_, a⟩, ha⟩, rfl⟩ ⟨⟨⟨_, b⟩, hb⟩, rfl⟩
    exact ⟨fun r => ⟨h, r⟩, fun r => r.2⟩

/-- The pulled-back labelling. -/
def pullLabel (p : Bundle B E) (L : E ⥤ C) : PullTotal p G ⥤ C :=
  (show Monotone (fun z : PullTotal p G => z.1.2) from fun _ _ h => h.2).functor ⋙ L

namespace Hom

variable {p' : Bundle B E'}

/-- The pullback of a bundle map. -/
def pullback (c : Hom p p') : Hom (p.pullback G) (p'.pullback G) where
  toFun := ⟨fun z => ⟨(z.1.1, c.toFun z.1.2), z.2.trans (c.proj_toFun _).symm⟩,
    fun _ _ h => ⟨h.1, c.toFun.monotone h.2⟩⟩
  proj_toFun _ := rfl
  frame_mono x' _ _ h := c.frame_mono (G x') h

lemma pullFibreIso_pullback_fib (c : Hom p p') (x' : B')
    (z : {z : PullTotal p G // z.1.1 = x'}) :
    pullFibreIso G p' x' (((c.pullback G).fib x').toFun z) =
      (c.fib (G x')).toFun (pullFibreIso G p x' z) := rfl

/-- The retained family of a pullback is the pullback of the retained family. -/
lemma mem_retFam_pullback (c : Hom p p') {x' : B'} (a : {z : PullTotal p G // z.1.1 = x'}) :
    a ∈ (c.pullback G).retFam x' ↔ pullFibreIso G p x' a ∈ c.retFam (G x') := Iff.rfl

/-- Pullbacks of coarsenings are coarsenings. -/
theorem IsCoarsening.pullback {c : Hom p p'} (hc : c.IsCoarsening) :
    (c.pullback G).IsCoarsening := by
  intro x'
  refine ⟨fun a ha => (hc (G x')).1 (pullFibreIso G p x' a) ha, fun β => ?_⟩
  obtain ⟨a, ha⟩ := (hc (G x')).2 (pullFibreIso G p' x' β)
  refine ⟨(pullFibreIso G p x').symm a, (pullFibreIso G p' x').injective ?_⟩
  rw [pullFibreIso_pullback_fib, OrderIso.apply_symm_apply, ha]

/-- Pullbacks of labelled maps are labelled. -/
theorem IsLabelled.pullback {c : Hom p p'} {L : E ⥤ C} {L' : E' ⥤ C} (h : c.IsLabelled L L') :
    (c.pullback G).IsLabelled (p.pullLabel G L) (p'.pullLabel G L') := by
  have e : (c.pullback G).functor ⋙
      (show Monotone (fun z : PullTotal p' G => z.1.2) from fun _ _ h => h.2).functor =
      (show Monotone (fun z : PullTotal p G => z.1.2) from fun _ _ h => h.2).functor ⋙
        c.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  unfold IsLabelled pullLabel
  rw [← Functor.assoc, e, Functor.assoc, h]

end Hom

/-- The nontrivially labelled family of a pullback is the pullback of the nontrivially labelled
family: the fibres and their labels are those of `p`. -/
lemma mem_nonTriv_pullback {x' : B'} (a : {z : PullTotal p G // z.1.1 = x'}) :
    a ∈ (p.pullback G).nonTriv (p.pullLabel G L) x' ↔
      pullFibreIso G p x' a ∈ p.nonTriv L (G x') := by
  refine and_congr Iff.rfl (not_congr ⟨fun H r' hr => ?_, fun H r hr => ?_⟩)
  · obtain ⟨r, rfl⟩ := (pullFibreIso G p x').surjective r'
    exact H r ((pullFibreIso G p x').lt_iff_lt.1 hr)
  · exact H (pullFibreIso G p x' r) ((pullFibreIso G p x').lt_iff_lt.2 hr)

/-- An order embedding onto a lower set is open in the sense used below. -/
lemma exists_le_of_isLowerSet {G : B' →o B} (hemb : ∀ a b, G a ≤ G b → a ≤ b)
    (hlow : IsLowerSet (Set.range G)) (x' : B') (x : B) (h : x ≤ G x') :
    ∃ y', y' ≤ x' ∧ G y' = x := by
  obtain ⟨y', rfl⟩ := hlow h ⟨x', rfl⟩
  exact ⟨y', hemb _ _ h, rfl⟩

/-- **Closures commute with pullback along an open base map**: one for which every `x ≤ G x'` is
`G y'` for some `y' ≤ x'` (for instance, an embedding onto a lower set). -/
theorem mem_closure_pullback (hG : ∀ (x' : B') (x : B), x ≤ G x' → ∃ y', y' ≤ x' ∧ G y' = x)
    (R : ∀ x, Set {e : E // p.proj e = x}) {x' : B'} (t : {z : PullTotal p G // z.1.1 = x'}) :
    t ∈ (p.pullback G).closure (fun y' => pullFibreIso G p y' ⁻¹' R (G y')) x' ↔
      pullFibreIso G p x' t ∈ p.closure R (G x') := by
  obtain ⟨⟨⟨y, e⟩, h⟩, rfl⟩ := t
  constructor
  · rintro ⟨y', s, hs, hR, hst⟩
    exact ⟨G y', pullFibreIso G p y' s, hs, hR, hst.2⟩
  · rintro ⟨x, s, hs, hR, hst⟩
    obtain ⟨y', hy', rfl⟩ := hG y x (p.proj_le_of_le hst)
    exact ⟨y', (pullFibreIso G p y').symm s, hs, hR, hy', hst⟩

/-- **Wei 2.38: open pullbacks preserve normalisation.**  If `q` is a normal form of `(p, L)` over
`B` and `G : B' → B` is open (`hG`; e.g. an embedding onto a lower set), then `G^* q` is a normal
form of `(G^* p, G^* L)` over `B'`. -/
theorem Hom.IsNormalising.pullback (hG : ∀ (x' : B') (x : B), x ≤ G x' → ∃ y', y' ≤ x' ∧ G y' = x)
    {p' : Bundle B E'} {q : Hom p p'} {L' : E' ⥤ C} (hq : q.IsNormalising L L') :
    (q.pullback G).IsNormalising (p.pullLabel G L) (p'.pullLabel G L') := by
  have hret := (Hom.isNormalising_iff_retFam_eq_closure hq.1).1 hq
  refine (Hom.isNormalising_iff_retFam_eq_closure
    ⟨hq.1.1.pullback G, hq.1.2.pullback G⟩).2 fun x' => ?_
  have hN : (p.pullback G).nonTriv (p.pullLabel G L) =
      fun y' => pullFibreIso G p y' ⁻¹' p.nonTriv L (G y') :=
    funext fun y' => Set.ext fun a => mem_nonTriv_pullback G a
  ext t
  refine (Hom.mem_retFam_pullback G q t).trans ?_
  rw [hret, hN]
  exact (mem_closure_pullback G hG _ t).symm

end Reindex

end Bundle

/-! ### Checks: a forced retained level over `Fin 2` -/

section Checks

open Coord

/-- The collage bundle of the identity bordism of `𝕋(3, 1)` over `0 < 1`. -/
abbrev idCollage : Bundle (Fin 2) (Collage (idBordism 3 1)) := collageBundle (idBordism 3 1)

/-- The labelling of `idCollage` in the walking arrow: `0` on the source regular `r₀`, `1`
elsewhere. -/
def forcedLabel : Collage (idBordism 3 1) ⥤ Fin 2 :=
  (show Monotone (fun c : Collage (idBordism 3 1) => Sum.elim
      (fun a : Coord 3 1 => if a.idx.val = 0 then (0 : Fin 2) else 1) (fun _ => 1) c) by
    rintro (a | b) (a' | b') h
    · show (if a.idx.val = 0 then (0 : Fin 2) else 1) ≤ (if a'.idx.val = 0 then 0 else 1)
      have h' : a ≤ a' := h
      clear h
      revert a a'
      decide
    · show (if a.idx.val = 0 then (0 : Fin 2) else 1) ≤ 1
      split_ifs <;> decide
    · exact absurd h id
    · exact le_refl (1 : Fin 2)).functor

/-- The singular element `s₀` of the source fibre. -/
def srcSing : {e : Collage (idBordism 3 1) // idCollage.proj e = 0} := ⟨Sum.inl ⟨1⟩, rfl⟩

/-- The singular element `s₀` of the target fibre. -/
def tgtSing : {e : Collage (idBordism 3 1) // idCollage.proj e = 1} := ⟨Sum.inr ⟨1⟩, rfl⟩

/-- `s₀` of the source fibre is nontrivially labelled: `r₀ → s₀` is `0 ⟶ 1`. -/
lemma srcSing_mem_nonTriv : srcSing ∈ idCollage.nonTriv forcedLabel 0 := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨e, -⟩ := h ⟨Sum.inl ⟨0⟩, rfl⟩ (by
    refine lt_of_le_of_ne (show (⟨0⟩ : Coord 3 1) ≤ ⟨1⟩ by decide) fun e => ?_
    have := Sum.inl.inj (Subtype.ext_iff.1 e)
    exact absurd this (by decide))
  exact absurd e (by decide)

/-- `s₀` of the target fibre is trivially labelled: every label there is `1`. -/
lemma tgtSing_notMem_nonTriv : tgtSing ∉ idCollage.nonTriv forcedLabel 1 := by
  rintro ⟨-, h⟩
  refine h fun r _ => ⟨?_, Subsingleton.elim _ _⟩
  obtain ⟨a | b, hr⟩ := r
  · exact absurd (show (0 : Fin 2) = 1 from hr) (by decide)
  · rfl

/-- **Forward stability forces a level**: `s₀` of the target fibre is in the closure of the
nontrivially labelled family, so every labelled coarsening retains it, although its label is
trivial. -/
lemma tgtSing_mem_closure : tgtSing ∈ idCollage.closure (idCollage.nonTriv forcedLabel) 1 :=
  ⟨0, srcSing, rfl, srcSing_mem_nonTriv, show (⟨1⟩ : Coord 3 1) ≤ ⟨1⟩ from le_rfl⟩

example {E' : Type} [PartialOrder E'] {p' : Bundle (Fin 2) E'} (c : Bundle.Hom idCollage p')
    (L' : E' ⥤ Fin 2) (hc : c.IsLabelledCoarsening forcedLabel L') : tgtSing ∈ c.retFam 1 :=
  Bundle.Hom.closure_nonTriv_subset_retFam (fun x => (hc.1 x).1) hc.2 1 tgtSing_mem_closure

/-- The normal form of `(idCollage, forcedLabel)` retains the trivially labelled `s₀` of the
target fibre. -/
example : tgtSing ∈ (idCollage.normalMap forcedLabel).retFam 1 := by
  rw [Bundle.retFam_normalMap]
  exact tgtSing_mem_closure

end Checks

end FCT.Truss
