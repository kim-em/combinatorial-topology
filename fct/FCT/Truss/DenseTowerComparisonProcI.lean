module

public import FCT.Truss.DenseTowerComparisonRev
public import FCT.Tangle.RawGlobular

/-!
# Procedure I's certificate is normality (B4, row CN7; `wt/briefs/N-fct-tower.md`)

Wei's legacy Procedure I (W `Normalization/TowerProcedureI.lean:333` `procedureI`, `:2227`
`procedureI_isNormalForm`, statements only) certifies its output by a Boolean predicate,
`IsNormalisedB`, on the output tower with the Boolean labelling of its generating arrows ("is
this arrow labelled by an identity?", W `TowerProcedure.lean:156` `boolOf`).  The predicate
recurses down the tower: the top bundle is uncollapsible for the Boolean labels (the closure of
the nontrivially labelled singulars is every singular, `normStepB`), and the lower tower is
normalised for the descended Boolean labels (`descendLabel`: a base arrow is labelled true iff
the arrow fibre is an identity bordism and every cross arrow over it is labelled true).

This file restates that certificate natively and proves that, for the Boolean shadow of
category labels, it is exactly FCT's normality.  So a procedure certified in this way produces
normal towers for the original labels, and its output corresponds to diagram's normaliser
(`LSTower.Out.isNormal_tgt_iff_dense`).

* `BLabel F`: a Boolean labelling, a proposition for each `x ≤ y` of a poset, and `idBLabel L`,
  the Boolean shadow `IsIdLabelled L` of a category labelling.  Wei labels covers only; the
  native predicates consult a Boolean labelling only on covers (`r < s` into a singular of a
  fibre, and `e ≤ φ e` across a strictly trivial arrow), so the two agree.
* `Bundle.nonTrivB`, `Bundle.IsNormalB`: Boolean uncollapsibility of a bundle (`normStepB`
  retains every singular).
* `Bundle.descendB`: the descended labelling.  Wei asks for equal fibres and an identity
  bordism; natively fibres over different points are different types, so the condition is a
  fibre isomorphism `φ` generating the arrow-fibre relation (`e ≤ e' ↔ φ e ≤ e'`), with the
  arrows `e ≤ φ e`, the cross covers, labelled true.
* `STower.IsNormalB`, `LSTower.IsNormalB`: the recursion (Wei `IsNormalisedB`).
* **`Bundle.isIdLabelled_skClassifier_iff`**: an arrow is sent to an identity by the strict
  classifier iff the descended Boolean labelling holds on it.
* **`LSTower.isNormalB_iff`**: `A.IsNormalB ↔ A.IsNormal`, for labels in any category, through
  normality in blocks (`LSTower.isNormal_iff_blocks`).
* `LSTower.Out.isNormalB_tgt_iff_dense`, `LSTower.isNormalB_iff_NF_denseZ`: the comparison with
  diagram's normaliser.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize

universe u w u₁ v₁

/-! ### Boolean labellings -/

/-- A **Boolean labelling** of a poset: a proposition for each arrow `x ≤ y`. -/
abbrev BLabel (F : Type*) [PartialOrder F] : Type _ := ∀ ⦃x y : F⦄, x ≤ y → Prop

/-- The **Boolean shadow** of a category labelling: an arrow is labelled true iff it is sent to an
identity (Wei `boolOf`). -/
def idBLabel {F : Type*} [PartialOrder F] {C : Type u₁} [Category.{v₁} C] (L : F ⥤ C) :
    BLabel F := fun _ _ h => IsIdLabelled L h

namespace Bundle

variable {B E : Type u} [PartialOrder B] [PartialOrder E]

/-- The singular elements of a fibre with an incoming fibre arrow labelled false (Wei
`nonTrivialSeedB`). -/
def nonTrivB (p : Bundle B E) (lab : BLabel E) (x : B) : Set {e : E // p.proj e = x} :=
  {s | (p.fibre x).dim s = 0 ∧ ¬ ∀ r (h : r < s), lab (show r.1 ≤ s.1 from h.le)}

/-- **Boolean uncollapsibility** of a bundle: the closure of the nontrivially labelled singulars
is every singular (Wei: `normStepB` retains every singular). -/
def IsNormalB (p : Bundle B E) (lab : BLabel E) : Prop :=
  ∀ x, p.closure (p.nonTrivB lab) x = {a | (p.fibre x).dim a = 0}

/-- **The descended Boolean labelling** (Wei `descendLabel`): an arrow `x ≤ y` of the base is
labelled true iff a fibre isomorphism generates its arrow-fibre relation and the cross arrows
`e ≤ φ e` are labelled true. -/
def descendB (p : Bundle B E) (lab : BLabel E) : BLabel B := fun x y _ =>
  ∃ (φ : (p.fibre x).Iso (p.fibre y)) (hφ : ∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e'),
    ∀ e, lab ((hφ e (φ.toOrderIso e)).2 le_rfl)

variable {C : Type u₁} [Category.{v₁} C]

lemma nonTrivB_idBLabel (p : Bundle B E) (L : E ⥤ C) (x : B) :
    p.nonTrivB (idBLabel L) x = p.nonTriv L x := rfl

/-- For the Boolean shadow of category labels, Boolean uncollapsibility is fixed-base
normality. -/
lemma isNormalB_idBLabel_iff (p : Bundle B E) (L : E ⥤ C) : p.IsNormalB (idBLabel L) ↔ p.IsNormal L :=
  (isNormal_iff p L).symm

end Bundle

/-! ### Identities of the strict classifier -/

namespace Bundle

variable {C : Type u₁} [Category.{v₁} C] {B E : Type u} [PartialOrder B] [PartialOrder E]

/-- **A strict fibre isomorphism with identity labels is the labelled arrow bordism**, as an
isomorphism of `LTBord C`. -/
lemma toLFunctor_map_eq_isoOfIso' (q : Bundle B E) (L : E ⥤ C) {x y : B} (h : x ≤ y)
    (φ : (q.fibre x).Iso (q.fibre y)) (hφ : ∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e')
    (hL : ∀ e (h' : e.1 ≤ (φ.toOrderIso e).1), IsIdLabelled L h') :
    ∃ hlab : φ.toOrderIso.monotone.functor ⋙ q.fibreLabel L y = q.fibreLabel L x,
      (q.toLFunctor L).map (homOfLE h) =
        (LTBord.isoOfIso (P := (q.toLFunctor L).obj x) (Q := (q.toLFunctor L).obj y) φ hlab).hom := by
  have hle : ∀ e, e.1 ≤ (φ.toOrderIso e).1 := fun e => (hφ e _).2 le_rfl
  have hobj : ∀ e, L.obj (φ.toOrderIso e).1 = L.obj e.1 := fun e => (hL e (hle e)).1.symm
  have hcross : ∀ (a : {e : E // q.proj e = x}) (c : {e : E // q.proj e = y}) (hac : a.1 ≤ c.1)
      (hac' : (φ.toOrderIso a).1 ≤ c.1),
      L.map (homOfLE hac) = eqToHom (hobj a).symm ≫ L.map (homOfLE hac') := by
    intro a c hac hac'
    obtain ⟨e, he⟩ := hL a (hle a)
    rw [show homOfLE hac = homOfLE (hle a) ≫ homOfLE hac' from Subsingleton.elim _ _, L.map_comp,
      he]
  have hlab : φ.toOrderIso.monotone.functor ⋙ q.fibreLabel L y = q.fibreLabel L x := by
    refine CategoryTheory.Functor.ext hobj fun a b f => ?_
    have hab : a.1 ≤ b.1 := leOfHom f
    have hφab : (φ.toOrderIso a).1 ≤ (φ.toOrderIso b).1 := φ.toOrderIso.monotone hab
    have h1 := hcross a (φ.toOrderIso b) (hab.trans (hle b)) hφab
    obtain ⟨eb, heb⟩ := hL b (hle b)
    have h2 : L.map (homOfLE (hab.trans (hle b))) = L.map (homOfLE hab) ≫ eqToHom eb := by
      rw [show homOfLE (hab.trans (hle b)) = homOfLE hab ≫ homOfLE (hle b) from
        Subsingleton.elim _ _, L.map_comp, heb]
    change L.map (homOfLE hφab) = eqToHom (hobj a) ≫ L.map (homOfLE hab) ≫ eqToHom (hobj b).symm
    calc L.map (homOfLE hφab)
        = eqToHom (hobj a) ≫ (eqToHom (hobj a).symm ≫ L.map (homOfLE hφab)) := by simp
      _ = eqToHom (hobj a) ≫ (L.map (homOfLE hab) ≫ eqToHom eb) := by rw [← h1, h2]
      _ = _ := rfl
  refine ⟨hlab, ?_⟩
  · have h0 : q.arrowBordism (leOfHom (homOfLE h)) = Bordism.ofIso φ :=
      Bordism.ext <| funext fun a => funext fun c => propext (hφ a c)
    refine Sigma.ext h0 (LBordism.heq_of_crossLabel h0 fun a c h₁ h₂ => ?_)
    exact (Bundle.arrowLBordism_crossLabel q L _ h₁).trans
      ((hcross a c _ _).trans (LBordism.ofIso_crossLabel φ hlab h₂).symm)

/-- **The strict classifier sends an arrow to an identity iff the descended Boolean labelling
holds on it**: the arrow fibre is a strict isomorphism with identity labels on the cross arrows
(Wei §6.4: an arrow of `TBord` is an identity iff its bordism is and its cross arrows are). -/
theorem isIdLabelled_skClassifier_iff (p : Bundle B E) (L : E ⥤ C) {x y : B} (h : x ≤ y) :
    IsIdLabelled (p.skClassifier L) h ↔ p.descendB (idBLabel L) h := by
  set P := (p.toLFunctor L).obj x
  set Q := (p.toLFunctor L).obj y
  set f : P ⟶ Q := (p.toLFunctor L).map (homOfLE h)
  constructor
  · rintro ⟨e₀, hm⟩
    have e : LTBord.Sk.mk P = LTBord.Sk.mk Q := e₀
    have k : (LTBord.Sk.rep P).hom ≫ f ≫ (LTBord.Sk.rep Q).inv =
        eqToHom (congrArg LTBord.Sk.out e) :=
      (LTBord.toSk_map f).symm.trans (hm.trans (LTBord.Sk.eqToHom_def e))
    let i : P ≅ Q := (LTBord.Sk.rep P).symm ≪≫ eqToIso (congrArg LTBord.Sk.out e) ≪≫
      LTBord.Sk.rep Q
    have hi : LTBord.IsStrict i := (LTBord.Sk.isStrict_rep P).symm.trans
      ((LTBord.isStrict_eqToIso _).trans (LTBord.Sk.isStrict_rep Q))
    have hf : f = i.hom := by
      change f = (LTBord.Sk.rep P).inv ≫ eqToHom (congrArg LTBord.Sk.out e) ≫ (LTBord.Sk.rep Q).hom
      calc f = (LTBord.Sk.rep P).inv ≫ ((LTBord.Sk.rep P).hom ≫ f ≫ (LTBord.Sk.rep Q).inv) ≫
            (LTBord.Sk.rep Q).hom := by simp
        _ = _ := by rw [k]
    obtain ⟨φ, hlab, hi'⟩ := hi
    have hf' : f = (LTBord.isoOfIso φ hlab).hom := hf.trans (congrArg Iso.hom hi')
    refine ⟨φ, fun a c => iff_of_eq (congrArg (fun g : P ⟶ Q => g.1.rel a c) hf'), fun a => ?_⟩
    · have h₁ : (p.arrowBordism h).rel a (φ.toOrderIso a) :=
        (iff_of_eq (congrArg (fun g : P ⟶ Q => g.1.rel a (φ.toOrderIso a)) hf')).2
          (le_refl (φ.toOrderIso a))
      have key := LTBord.crossLabel_congr hf' (a := a) (b := φ.toOrderIso a) h₁
        (le_refl (φ.toOrderIso a))
      exact ⟨_, (Bundle.arrowLBordism_crossLabel p L h h₁).symm.trans
        (key.trans (LBordism.ofIso_crossLabel_self φ hlab a _))⟩
  · rintro ⟨φ, hφ, hL⟩
    obtain ⟨hlab, hm⟩ := p.toLFunctor_map_eq_isoOfIso' L h φ hφ fun e _ => hL e
    have hα := LTBord.isStrict_isoOfIso (P := P) (Q := Q) φ hlab
    have w : f ≫ (Iso.refl Q).hom = (LTBord.isoOfIso φ hlab).hom ≫ 𝟙 Q := by
      simp only [Iso.refl_hom, Category.comp_id]
      exact hm
    refine ⟨LTBord.Sk.mk_eq_mk hα, ?_⟩
    have k := LTBord.toSk_map_eq hα (LTBord.isStrict_refl Q) w
    rw [CategoryTheory.Functor.map_id] at k
    exact k.trans ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

end Bundle

/-! ### The Boolean recursion -/

namespace STower

variable {B : PartOrd.{u}}

/-- **Boolean normality of a tower** (Wei `IsNormalisedB`): the top bundle is Boolean
uncollapsible and the lower tower is Boolean normal for the descended labelling. -/
def IsNormalB : (n : ℕ) → {F : PartOrd.{u}} → STower B n F → BLabel F → Prop
  | 0, _, _, _ => True
  | _ + 1, _, snoc T p, lab => p.IsNormalB lab ∧ IsNormalB _ T (p.descendB lab)

end STower

namespace LSTower

/-- **Procedure I's certificate**: Boolean normality for the Boolean shadow of the labels. -/
def IsNormalB {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C] (A : LSTower B n C) :
    Prop :=
  A.tower.IsNormalB n (idBLabel A.label)

/-- The universe-restricted form of `isNormalB_iff`, by induction on the height: the labels of
the lower tower live in the strict skeleton. -/
theorem isNormalB_iff_aux : ∀ {n : ℕ} {C : Type (max (u + 1) w)} [Category.{max (u + 1) w} C]
    {B : PartOrd.{u}} (A : LSTower B n C), A.IsNormalB ↔ A.IsNormal
  | 0, _, _, _, A => ⟨fun _ => isTop_refl_zero A, fun _ => by
      unfold IsNormalB STower.IsNormalB
      trivial⟩
  | n + 1, C, _, B, A => by
    obtain ⟨F, T₀, L⟩ := A
    cases T₀ with | snoc T p =>
    rw [isNormal_iff_blocks]
    change p.IsNormalB (idBLabel L) ∧ T.IsNormalB n (p.descendB (idBLabel L)) ↔ _
    have hd : p.descendB (idBLabel L) = idBLabel (p.skClassifier L) := by
      funext x y h
      exact propext (p.isIdLabelled_skClassifier_iff L h).symm
    have hT : p.IsNormalB (idBLabel L) ↔ LSTower.TopNormal ⟨F, .snoc T p, L⟩ :=
      p.isNormalB_idBLabel_iff L
    have hlow : ∀ hN : LSTower.TopNormal ⟨F, .snoc T p, L⟩,
        LSTower.lowerSk ⟨F, .snoc T p, L⟩ = ⟨_, T, p.skClassifier L⟩ := fun hN => by
      change (⟨_, T, (LSTower.lowerSk ⟨F, .snoc T p, L⟩).label⟩ : LSTower B n _) = _
      rw [lowerSk_label_of_topNormal _ hN]
      rfl
    rw [hd]
    constructor
    · rintro ⟨h₁, h₂⟩
      have hN := hT.1 h₁
      refine ⟨hN, ?_⟩
      rw [hlow hN]
      exact (isNormalB_iff_aux (A := ⟨_, T, p.skClassifier L⟩)).1 h₂
    · rintro ⟨hN, h₂⟩
      refine ⟨hT.2 hN, ?_⟩
      rw [hlow hN] at h₂
      exact (isNormalB_iff_aux (A := ⟨_, T, p.skClassifier L⟩)).2 h₂

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

lemma idBLabel_up {F : Type*} [PartialOrder F] (L : F ⥤ C) :
    idBLabel (L ⋙ (AsSmall.up : C ⥤ AsSmall.{u + 1} C)) = idBLabel L := by
  funext x y h
  refine propext ⟨fun ⟨e, he⟩ => ⟨congrArg AsSmall.down.obj e, ?_⟩, fun ⟨e, he⟩ => ⟨?_, ?_⟩⟩
  · have := congrArg (fun g => AsSmall.down.map g) he
    simp only [Functor.comp_map, eqToHom_map] at this
    exact this
  · exact congrArg AsSmall.up.obj e
  · change AsSmall.up.map (L.map (homOfLE h)) = _
    rw [he, eqToHom_map]

lemma isNormalB_toSmall_iff (A : LSTower B n C) : A.toSmall.IsNormalB ↔ A.IsNormalB := by
  unfold IsNormalB toSmall
  dsimp only
  rw [idBLabel_up]

/-- **Procedure I's certificate is normality**: a labelled tower is Boolean normal for the
Boolean shadow of its labels iff it is normal. -/
theorem isNormalB_iff (A : LSTower B n C) : A.IsNormalB ↔ A.IsNormal :=
  (isNormalB_toSmall_iff A).symm.trans
    ((isNormalB_iff_aux.{u, max u₁ v₁} A.toSmall).trans isNormal_toSmall_iff)

end LSTower

/-! ### Comparison with diagram's normaliser -/

namespace LSTower

open scoped IterDec

variable {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]
  {n : ℕ} {B : PartOrd.{0}} [Finite B] {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)

/-- **A coarsening certified by Procedure I's predicate corresponds to diagram's normaliser**:
the target is Boolean normal for its labels iff the coarsening corresponds to `TC.N`. -/
theorem Out.isNormalB_tgt_iff_dense (R : Out A) :
    R.tgt.IsNormalB ↔ Out.orderIsoDense hA (toAntisymmetrization (· ≤ ·) R) =
      TC.N n (A.denseZ hA) (A.denseZ_ok hA) :=
  (isNormalB_iff R.tgt).trans (Out.isNormal_tgt_iff_dense hA R)

/-- A tower satisfies Procedure I's predicate iff its dense tower is a fixed point of `NF`. -/
theorem isNormalB_iff_NF_denseZ :
    A.IsNormalB ↔ NF n (A.denseZ hA) (A.denseZ_ok hA) = A.denseZ hA :=
  (isNormalB_iff A).trans (isNormal_iff_NF_denseZ hA)

end LSTower

end FCT.Truss
