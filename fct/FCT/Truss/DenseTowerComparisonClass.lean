module

public import FCT.Truss.DenseTowerComparisonTop
public import FCT.Tangle.RawClassifier

/-!
# Descent of towers along first-level coarsenings (B4, `wt/briefs/N-fct-tower.md`)

To realise a diagram tower coarsening `⟨r₁, r₂⟩` of height `n + 2` by an FCT coarsening, the
upper target tower of `r₁`, a labelled tower over the total poset of the first bundle, must
descend along the first-level coarsening `c` with retained family `r₂`.  FCT's snoc classifier
`LSTower.clS` (`FCT.Truss.SnocClassifier`) reduces this to label descent along the bundle
coarsening `c` (`Bundle.Hom.descend`, Wei 2.36): a fibrewise-open tower is determined by its
classifier (`LSTower.isIso_iff_clS_eq`), classifiers commute with pullback (`LSTower.clS_pull`)
and every functor is a classifier (`LSTower.clS_totS`).  So the tower descends as soon as `c`
retains every singular whose fibre legs the classifier does not send to identities.

The classifier is computed in snoc form, the top bundle first; strict triviality (`TrivOver`)
is stated in cons form, the first bundle first.  `TrivOver.lastLayer` moves strict triviality
through one step of the classifier, so a strictly trivial arrow goes to an identity
(`TrivOver.isIdLabelled_clS`).

## Main declarations

* `Bundle.toLFunctor_map_eq_isoOfIso`: over an arrow whose fibre isomorphism generates the
  arrow-fibre relation, with identity labels along it, the labelled arrow bordism is that
  isomorphism in `LTBord C`.
* `Zig.isIdLabelled_ofOpenFunctor`: such an arrow goes to an identity of `Zig C`.
* `TrivOver.lastLayer`, **`TrivOver.isIdLabelled_clS`**.
* **`LSTower.exists_descend`**: a fibrewise-open tower over the total poset of `p` descends along
  a coarsening `c : p → p'` retaining the nontrivially labelled family of its classifier, up to
  isomorphism.
* `STower.isFibOpen_cons`, `Bundle.Shape.isOpen`, `TPres.isFibOpen`: presented towers are
  fibrewise open.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize

universe u w

/-! ### Strictly trivial arrows in the classifier -/

section Classifier

variable {C : Type} [Category.{0} C]

/-- **A strict fibre isomorphism with identity labels is the labelled arrow bordism.** -/
lemma Bundle.toLFunctor_map_eq_isoOfIso {X F : Type} [PartialOrder X] [PartialOrder F]
    (q : Bundle X F) (L : F ⥤ C) {x y : X} (h : x ≤ y) (φ : (q.fibre x).Iso (q.fibre y))
    (hφ : ∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e')
    (hL : ∀ e (h' : e.1 ≤ (φ.toOrderIso e).1), IsIdLabelled L h') :
    ∃ hlab : φ.toOrderIso.monotone.functor ⋙ q.fibreLabel L y = q.fibreLabel L x,
      (q.toLFunctor L).map (homOfLE h) =
        (LTBord.isoOfIso (P := (q.toLFunctor L).obj x) (Q := (q.toLFunctor L).obj y) φ hlab).hom := by
  have hle : ∀ e, e.1 ≤ (φ.toOrderIso e).1 := fun e => (hφ e _).2 le_rfl
  have hobj : ∀ e, L.obj (φ.toOrderIso e).1 = L.obj e.1 := fun e => (hL e (hle e)).1.symm
  have hcross : ∀ (a : {e : F // q.proj e = x}) (c : {e : F // q.proj e = y}) (hac : a.1 ≤ c.1)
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

/-- **A strict fibre isomorphism goes to an identity of `Zig C`.** -/
lemma Zig.isIdLabelled_ofOpenFunctor {B : Type} [PartialOrder B] (F : B ⥤ LTBord.{0} C)
    (hF : ∀ x, (F.obj x).truss.str.IsOpen) {x y : B} (h : x ≤ y)
    (φ : (F.obj x).truss.str.Iso (F.obj y).truss.str)
    (hlab : φ.toOrderIso.monotone.functor ⋙ (F.obj y).label = (F.obj x).label)
    (hm : F.map (homOfLE h) = (LTBord.isoOfIso φ hlab).hom) :
    IsIdLabelled (Zig.ofOpenFunctor F hF) h := by
  have hobj : (Zig.ofOpenFunctor F hF).obj x = (Zig.ofOpenFunctor F hF).obj y :=
    Zig.ofOpen_eq_of_strict φ hlab (hF x) (hF y)
  refine ⟨hobj, ?_⟩
  have hiso : ((Zig.isoOfOpen _ (hF x)).symm ≪≫ LTBord.isoOfIso φ hlab) ≪≫
      Zig.isoOfOpen _ (hF y) = eqToIso (congrArg Zig.toLT hobj) :=
    (((LTBord.isStrict_isoOfIso _ _).symm.trans (LTBord.isStrict_isoOfIso _ _)).trans
      (LTBord.isStrict_isoOfIso _ _)).eq (LTBord.isStrict_eqToIso _)
  have key := Zig.eq_eqToHom_of_toLT hobj rfl ((Zig.ofOpenFunctor F hF).map (homOfLE h)) (𝟙 _) ?_
  · exact key.trans (by rw [eqToHom_refl, Category.comp_id]; exact Category.comp_id (obj := LTBord.{0} C) _)
  · change ((Zig.isoOfOpen _ (hF x)).inv ≫ F.map (homOfLE h) ≫ (Zig.isoOfOpen _ (hF y)).hom) ≫
      eqToHom rfl = eqToHom (congrArg Zig.toLT hobj) ≫ 𝟙 _
    have hh := congrArg Iso.hom hiso
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc] at hh
    rw [hm, hh]
    exact (eqToHom_trans _ _).trans (Category.comp_id (obj := LTBord.{0} C) _).symm

/-- **Strict triviality through one classifier step**: if `(T, q, L)` is strictly trivial from
`x` to `y`, so is the lower tower `T` labelled by the classifier of `(q, L)`. -/
theorem TrivOver.lastLayer : ∀ (n : ℕ) {E F' F : PartOrd.{0}} (T : STower E (n + 1) F')
    (q : Bundle F' F) (L : F ⥤ C) (hq : ∀ x, (q.fibre x).IsOpen) {x y : E},
    TrivOver (n + 1) (.snoc T q) L x y →
      TrivOver n T (Zig.ofOpenFunctor (q.toLFunctor L) hq) x y
  | 0, _, _, _, T, q, L, hq, x, y, hT => by
    cases T with | snoc T₀ p =>
    cases T₀
    obtain ⟨φ, hφ, hU⟩ := hT
    refine ⟨φ, hφ, fun e h => ?_⟩
    obtain ⟨ψ, hψ, hL⟩ := hU e
    obtain ⟨hlab, hm⟩ := q.toLFunctor_map_eq_isoOfIso L h ψ hψ hL
    exact Zig.isIdLabelled_ofOpenFunctor _ hq h ψ hlab hm
  | n + 1, _, _, _, T, q, L, hq, x, y, hT => by
    obtain ⟨φ, hφ, hU⟩ := hT
    exact ⟨φ, hφ, fun e => TrivOver.lastLayer n _ q L hq (hU e)⟩

end Classifier

/-- **The classifier sends strictly trivial arrows to identities.** -/

theorem TrivOver.isIdLabelled_clS {C : Type} [Category.{0} C] : ∀ (n : ℕ) {E : PartOrd.{0}}
    (U : LSTower E (n + 1) C) (hU : U.tower.IsFibOpen) {x y : E} (h : x ≤ y),
    TrivOver (C := C) n U.tower U.label x y → IsIdLabelled (LSTower.clS (n + 1) U hU) h
  | 0, _, ⟨_, .snoc .base q, L⟩, hU, x, y, h, hT => by
    obtain ⟨φ, hφ, hL⟩ := hT
    obtain ⟨hlab, hm⟩ := q.toLFunctor_map_eq_isoOfIso L h φ hφ hL
    exact Zig.isIdLabelled_ofOpenFunctor _ _ h φ hlab hm
  | n + 1, _, ⟨F, .snoc T q, L⟩, hU, x, y, h, hT =>
    TrivOver.isIdLabelled_clS n (C := Zig C) (LSTower.lastLayer ⟨F, .snoc T q, L⟩ hU)
      (LSTower.isFibOpen_lastLayer hU) h (TrivOver.lastLayer n T q L _ hT)

/-! ### Descent along a first-level coarsening -/

/-- **Towers descend along bundle coarsenings retaining the nontrivial family of their
classifier**, up to isomorphism. -/
theorem LSTower.exists_descend {B E E' : PartOrd.{0}} {p : Bundle B E} {p' : Bundle B E'}
    {c : Bundle.Hom p p'} (hc : c.IsCoarsening) {n : ℕ} {C : Type w} [Category.{w} C]
    (U : LSTower E n C) (hU : U.tower.IsFibOpen)
    (hN : ∀ x, p.nonTriv (LSTower.clS n U hU) x ⊆ c.retFam x) :
    ∃ D : LSTower E' n C, D.tower.IsFibOpen ∧ ∃ k : Coarsening U (D.pull c.toFun), k.IsIso := by
  have hD := LSTower.isFibOpen_totS n (Bundle.Hom.descend hc hN)
  refine ⟨_, hD, (LSTower.isIso_iff_clS_eq hU (STower.IsFibOpen.pull _ hD)).2 ?_⟩
  rw [LSTower.clS_pull n _ hD c.toFun, LSTower.clS_totS]
  exact (Bundle.Hom.isLabelled_descend hc hN).symm

/-! ### Presented towers are fibrewise open -/

lemma STower.isFibOpen_cons {B E : PartOrd.{u}} (p : Bundle B E) : ∀ {n : ℕ} {F : PartOrd.{u}}
    (T : STower E n F), (STower.cons p T).IsFibOpen ↔ (∀ x, (p.fibre x).IsOpen) ∧ T.IsFibOpen
  | _, _, .base => by simp [STower.cons, STower.IsFibOpen]
  | _, _, .snoc T q => by
    simp only [STower.cons, STower.IsFibOpen, isFibOpen_cons p T, and_assoc]

lemma Bundle.Shape.isOpen {B E : Type u} [PartialOrder B] [PartialOrder E] {p : Bundle B E}
    {O : OBundle} {pt : Fin O.n ≃ B} (S : p.Shape O pt) (x : B) :
    (p.fibre x).IsOpen := by
  obtain ⟨b, rfl⟩ := pt.surjective x
  exact (Coord.isOpen_open _).of_iso (S.ps b)

variable {C : Type} [Category.{0} C]

/-- **Presented towers are fibrewise open.** -/
theorem TPres.isFibOpen : ∀ (n : ℕ) {B F : PartOrd.{u}} (T : STower B (n + 1) F) (L : F ⥤ C)
    {G : Graph} (pt : Fin G.n ≃ B)
    (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK),
    TPres n T L pt Z hZ → T.IsFibOpen
  | 0, _, _, .snoc .base _, _, _, _, _, _, P => ⟨trivial, P.S.isOpen⟩
  | n + 1, _, _, T, L, _, _, _, _, P => by
    rw [← STower.cons_uncons T, STower.isFibOpen_cons]
    exact ⟨P.shape.isOpen, TPres.isFibOpen n _ L _ _ _ P.upper⟩

end FCT.Truss
