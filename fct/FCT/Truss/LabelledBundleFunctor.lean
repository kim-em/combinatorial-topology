module

public import FCT.Truss.BundleFunctor
public import FCT.Truss.LabelledComposition

/-!
# Labelled 1-truss bundles are functors into the category of labelled 1-trusses

DD Constr. 2.2.67–2.2.68 and Obs. 2.2.73 (`docs/ReferenceResults.md` row `BU9`) assert that
`C`-labelled 1-truss bundles over a poset `B` correspond to functors `B ⥤ TBord_{/C}`.  A
labelled bundle is a bundle `p : Bundle B E` in total-poset form together with a labelling
`L : E ⥤ C` of its total poset; labels are strict throughout.  This file is the labelled
counterpart of `FCT.Truss.BundleFunctor`.

## Main declarations

* `LBordism.ofIso`, `LTBord.isoOfIso`: an isomorphism of 1-trusses that preserves labels
  strictly, `e ⋙ L' = L`, is an isomorphism in `LTBord C`.  Labelled bordisms over
  `Bordism.ofIso e` are not unique in general (compare DD Rmk. 2.2.72); `LBordism.ofIso` is the
  one whose cross labels at `(a, e a)` are identities (`LBordism.ofIso_crossLabel_self`).
* `Bundle.toLFunctor p L : B ⥤ LTBord C`: the fibres, labelled by restriction of `L`, and the
  arrow-fibre bordisms, labelled by restriction of `L` to their collages (`Bundle.arrowLBordism`,
  DD Constr. 2.2.67).  Its cross labels are the arrows `L.map` of `E`
  (`Bundle.arrowLBordism_crossLabel`), so functoriality is `Bundle.arrow_comp` together with
  `LBordism.comp_crossLabel`.
* `Bundle.ofLFunctor F`, `Bundle.ofLFunctorLabel F`: the bundle of `F ⋙ LTBord.forget`
  (`Bundle.ofFunctor`) with the labelling of its total poset by the fibre labels and the cross
  labels of `F` (DD Constr. 2.2.68).
* `Bundle.toLFunctorOfLFunctorIso : (ofLFunctor F).toLFunctor (ofLFunctorLabel F) ≅ F` and
  `Bundle.totalIso_label`: `p.totalIso` carries the label of `ofLFunctor (p.toLFunctor L)` to `L`
  strictly.  These are the two round trips of DD Obs. 2.2.73 on objects.

The reference development (Wei, `Truss/LabeledBundle/`) was not consulted for this file.
Labelled bundle maps and the equivalence of categories are not set up here.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u' v' u₁ v₁

variable {C : Type u₁} [Category.{v₁} C]

/-! ### Labelled isomorphisms -/

lemma eqToHom_comp_map_homOfLE {T : Type u'} [Preorder T] (P : T ⥤ C) {a y b : T} (hy : a = y)
    (hh : P.obj a = P.obj y) (h : y ≤ b) (h' : a ≤ b) :
    eqToHom hh ≫ P.map (homOfLE h) = P.map (homOfLE h') := by
  subst hy
  simp

lemma comp_eqToHom_eq_eqToHom_comp {A B : C} (g : A ⟶ B) (h₁ : B = B) (h₂ : A = A) :
    g ≫ eqToHom h₁ = eqToHom h₂ ≫ g := by
  simp

namespace LBordism

variable {T : Type u'} [PartialOrder T] {S : Type v'} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

/-- The map from the collage of `Bordism.ofIso e` onto the target: `e` on the source fibre and the
identity on the target fibre. -/
def isoCollageMap (e : X.Iso Y) : Collage (Bordism.ofIso e) →o S where
  toFun x := match x with
    | Sum.inl a => e.toOrderIso a
    | Sum.inr b => b
  monotone' := by
    rintro (a | b) (a' | b') h
    · exact e.toOrderIso.monotone h
    · exact h
    · exact (show False from h).elim
    · exact h

/-- **The labelled bordism of a label-preserving isomorphism**: for `e : X ≅ Y` with
`e ⋙ L' = L` strictly, the collage of `Bordism.ofIso e` labelled through `isoCollageMap e`. -/
def ofIso (e : X.Iso Y) {L : T ⥤ C} {L' : S ⥤ C} (he : e.toOrderIso.monotone.functor ⋙ L' = L) :
    LBordism (Bordism.ofIso e) L L' where
  label := (isoCollageMap e).monotone.functor ⋙ L'
  inl_comp := he
  inr_comp := rfl

lemma _root_.FCT.Truss.Bordism.ofIso_rel (e : X.Iso Y) {a : T} {b : S} :
    (Bordism.ofIso e).rel a b ↔ e.toOrderIso a ≤ b := Iff.rfl

lemma ofIso_crossLabel (e : X.Iso Y) {L : T ⥤ C} {L' : S ⥤ C}
    (he : e.toOrderIso.monotone.functor ⋙ L' = L) {a : T} {b : S} (h : (Bordism.ofIso e).rel a b) :
    (ofIso e he).crossLabel h = eqToHom (Functor.congr_obj he a).symm ≫
      L'.map (homOfLE ((Bordism.ofIso_rel e).1 h)) := by
  change eqToHom (Functor.congr_obj he a).symm ≫
    L'.map (homOfLE ((Bordism.ofIso_rel e).1 h)) ≫ 𝟙 (L'.obj b) = _
  rw [Category.comp_id]

lemma _root_.FCT.Truss.OneTrussStr.Iso.symm_apply_apply (e : X.Iso Y) (a : T) :
    e.symm.toOrderIso (e.toOrderIso a) = a :=
  e.toOrderIso.symm_apply_apply a

lemma _root_.FCT.Truss.OneTrussStr.Iso.apply_symm_apply (e : X.Iso Y) (b : S) :
    e.toOrderIso (e.symm.toOrderIso b) = b :=
  e.toOrderIso.apply_symm_apply b

/-- The cross label of `ofIso e` at `(a, e a)` is the identity, up to the strict label equality. -/
lemma ofIso_crossLabel_self (e : X.Iso Y) {L : T ⥤ C} {L' : S ⥤ C}
    (he : e.toOrderIso.monotone.functor ⋙ L' = L) (a : T)
    (h : (Bordism.ofIso e).rel a (e.toOrderIso a)) :
    (ofIso e he).crossLabel h = eqToHom (Functor.congr_obj he a).symm := by
  rw [ofIso_crossLabel, map_homOfLE_self]
  exact Category.comp_id _

/-- The inverse of a label-preserving isomorphism preserves labels. -/
lemma symm_label (e : X.Iso Y) {L : T ⥤ C} {L' : S ⥤ C}
    (he : e.toOrderIso.monotone.functor ⋙ L' = L) :
    e.symm.toOrderIso.monotone.functor ⋙ L = L' := by
  subst he
  have h : e.symm.toOrderIso.monotone.functor ⋙ e.toOrderIso.monotone.functor = 𝟭 S :=
    CategoryTheory.Functor.ext (fun b => e.toOrderIso.apply_symm_apply b)
      (fun _ _ _ => Subsingleton.elim _ _)
  change (e.symm.toOrderIso.monotone.functor ⋙ e.toOrderIso.monotone.functor) ⋙ L' = L'
  rw [h, Functor.id_comp]

end LBordism

namespace LTBord

/-- Cross labels of equal morphisms of `LTBord C` agree. -/
lemma crossLabel_congr {P Q : LTBord.{u} C} {f g : P ⟶ Q} (e : f = g)
    {a : P.truss.carrier} {b : Q.truss.carrier} (h₁ : f.1.rel a b) (h₂ : g.1.rel a b) :
    f.2.crossLabel h₁ = g.2.crossLabel h₂ := by
  subst e
  rfl

/-- The cross labels of an identity of `LTBord C` are the arrows of the label. -/
lemma id_crossLabel (P : LTBord.{u} C) {a a' : P.truss.carrier} (h : (𝟙 P : P ⟶ P).1.rel a a') :
    (𝟙 P : P ⟶ P).2.crossLabel h = P.label.map (homOfLE (show a ≤ a' from h)) :=
  LBordism.id_crossLabel _ h

/-- **An isomorphism of 1-trusses preserving labels strictly is an isomorphism in `LTBord C`.** -/
noncomputable def isoOfIso {P Q : LTBord.{u} C} (e : P.truss.str.Iso Q.truss.str)
    (he : e.toOrderIso.monotone.functor ⋙ Q.label = P.label) : P ≅ Q where
  hom := ⟨Bordism.ofIso e, LBordism.ofIso e he⟩
  inv := ⟨Bordism.ofIso e.symm, LBordism.ofIso e.symm (LBordism.symm_label e he)⟩
  hom_inv_id := by
    have h0 : (Bordism.ofIso e).comp (Bordism.ofIso e.symm) = Bordism.id P.truss.str :=
      Bordism.ofIso_comp_ofIso_symm e
    have key : HEq ((LBordism.ofIso e he).comp (LBordism.ofIso e.symm (LBordism.symm_label e he)))
        (LBordism.id (X := P.truss.str) P.label) := by
      refine LBordism.heq_of_crossLabel h0 fun a a' h₁ h₂ => ?_
      have h₂' : a ≤ a' := h₂
      rw [LBordism.comp_crossLabel _ _ h₁ (b := e.toOrderIso a)
          ((Bordism.ofIso_rel e).2 (le_refl (e.toOrderIso a)))
          ((Bordism.ofIso_rel e.symm).2 ((e.symm_apply_apply a).le.trans h₂')),
        LBordism.ofIso_crossLabel, LBordism.ofIso_crossLabel, LBordism.id_crossLabel,
        LBordism.map_homOfLE_self]
      erw [Category.comp_id, eqToHom_trans_assoc]
      exact eqToHom_comp_map_homOfLE _ (e.symm_apply_apply a).symm _ _ _
    exact Sigma.ext h0 key
  inv_hom_id := by
    have h0 : (Bordism.ofIso e.symm).comp (Bordism.ofIso e) = Bordism.id Q.truss.str :=
      (TBord.isoOfIso (X := P.truss) (Y := Q.truss) e).inv_hom_id
    have key : HEq ((LBordism.ofIso e.symm (LBordism.symm_label e he)).comp (LBordism.ofIso e he))
        (LBordism.id (X := Q.truss.str) Q.label) := by
      refine LBordism.heq_of_crossLabel h0 fun b b' h₁ h₂ => ?_
      have h₂' : b ≤ b' := h₂
      rw [LBordism.comp_crossLabel _ _ h₁ (b := e.symm.toOrderIso b)
          ((Bordism.ofIso_rel e.symm).2 (le_refl (e.symm.toOrderIso b)))
          ((Bordism.ofIso_rel e).2 ((e.apply_symm_apply b).le.trans h₂')),
        LBordism.ofIso_crossLabel, LBordism.ofIso_crossLabel, LBordism.id_crossLabel,
        LBordism.map_homOfLE_self]
      erw [Category.comp_id, eqToHom_trans_assoc]
      exact eqToHom_comp_map_homOfLE _ (e.apply_symm_apply b).symm _ _ _
    exact Sigma.ext h0 key

end LTBord

namespace Bundle

variable {B : Type u} [PartialOrder B]

/-! ### From labelled bundles to functors -/

section ToLFunctor

variable {E : Type u} [PartialOrder E] (p : Bundle B E) (L : E ⥤ C)

/-- The inclusion of the fibre over `x` into the total poset. -/
def fibreIncl (x : B) : {e : E // p.proj e = x} →o E := ⟨Subtype.val, fun _ _ h => h⟩

/-- The label of the fibre over `x`: the restriction of `L`. -/
def fibreLabel (x : B) : {e : E // p.proj e = x} ⥤ C := (p.fibreIncl x).monotone.functor ⋙ L

/-- The map from the collage of the arrow fibre over `x ≤ y` to the total poset. -/
noncomputable def arrowCollageMap {x y : B} (h : x ≤ y) : Collage (p.arrowBordism h) →o E where
  toFun c := match c with
    | Sum.inl a => a.1
    | Sum.inr b => b.1
  monotone' := by
    rintro (a | b) (a' | b') h
    · exact h
    · exact h
    · exact (show False from h).elim
    · exact h

/-- **The labelled arrow-fibre bordism** over `x ≤ y` (DD Constr. 2.2.67): the collage of the
arrow fibre, labelled by restricting `L`. -/
noncomputable def arrowLBordism {x y : B} (h : x ≤ y) :
    LBordism (p.arrowBordism h) (p.fibreLabel L x) (p.fibreLabel L y) where
  label := (p.arrowCollageMap h).monotone.functor ⋙ L
  inl_comp := rfl
  inr_comp := rfl

lemma arrowBordism_rel {x y : B} (h : x ≤ y) {a : {e : E // p.proj e = x}}
    {b : {e : E // p.proj e = y}} : (p.arrowBordism h).rel a b ↔ a.1 ≤ b.1 := Iff.rfl

/-- The cross labels of an arrow-fibre bordism are the arrows of `L`. -/
lemma arrowLBordism_crossLabel {x y : B} (h : x ≤ y) {a : {e : E // p.proj e = x}}
    {b : {e : E // p.proj e = y}} (hab : (p.arrowBordism h).rel a b) :
    (p.arrowLBordism L h).crossLabel hab = L.map (homOfLE ((p.arrowBordism_rel h).1 hab)) := by
  change 𝟙 (L.obj a.1) ≫ L.map (homOfLE ((p.arrowBordism_rel h).1 hab)) ≫ 𝟙 (L.obj b.1) = _
  rw [Category.id_comp, Category.comp_id]

/-- Over `x ≤ x` the labelled arrow fibre is the labelled identity. -/
lemma arrowLBordism_refl (x : B) :
    HEq (p.arrowLBordism L (le_refl x)) (LBordism.id (X := p.fibre x) (p.fibreLabel L x)) :=
  LBordism.heq_of_crossLabel (B₂ := Bordism.id (p.fibre x))
    (show p.arrowBordism (le_refl x) = Bordism.id (p.fibre x) from Bordism.ext rfl)
    fun _ _ h₁ h₂ => by
    rw [arrowLBordism_crossLabel, LBordism.id_crossLabel]
    rfl

/-- **The labelled arrow fibres compose**: the labelled version of `Bundle.arrow_comp`. -/
lemma arrowLBordism_trans {x y z : B} (hxy : x ≤ y) (hyz : y ≤ z) :
    HEq (p.arrowLBordism L (hxy.trans hyz))
      ((p.arrowLBordism L hxy).comp (p.arrowLBordism L hyz)) :=
  LBordism.heq_of_crossLabel
    (Bordism.ext <| funext fun a => funext fun c => propext <| p.arrow_comp hxy hyz a c)
    fun _ _ h₁ h₂ => by
      obtain ⟨b, hab, hbc⟩ := id h₂
      rw [LBordism.comp_crossLabel _ _ h₂ hab hbc, arrowLBordism_crossLabel,
        arrowLBordism_crossLabel, arrowLBordism_crossLabel]
      exact L.map_comp _ _

/-- **The functor `B ⥤ LTBord C` of a labelled bundle**: labelled fibres and labelled
arrow-fibre bordisms. -/
noncomputable def toLFunctor : B ⥤ LTBord.{u} C where
  obj x := ⟨TBord.of (p.fibre x), p.fibreLabel L x⟩
  map f := ⟨p.arrowBordism (leOfHom f), p.arrowLBordism L (leOfHom f)⟩
  map_id x := Sigma.ext (p.toFunctor.map_id x) (p.arrowLBordism_refl L x)
  map_comp f g := Sigma.ext (p.toFunctor.map_comp f g)
    (p.arrowLBordism_trans L (leOfHom f) (leOfHom g))

@[simp] lemma toLFunctor_obj_truss (x : B) : ((p.toLFunctor L).obj x).truss = p.toFunctor.obj x :=
  rfl

@[simp] lemma toLFunctor_obj_label (x : B) : ((p.toLFunctor L).obj x).label = p.fibreLabel L x :=
  rfl

/-- Forgetting labels recovers the unlabelled functor `Bundle.toFunctor`. -/
lemma toLFunctor_comp_forget : p.toLFunctor L ⋙ LTBord.forget = p.toFunctor := rfl

end ToLFunctor

/-! ### From functors to labelled bundles -/

section OfLFunctor

variable (F : B ⥤ LTBord.{u} C)

/-- The bundle of a functor `B ⥤ LTBord C`: the bundle of its underlying functor to `TBord`. -/
noncomputable abbrev ofLFunctor : Bundle B (Total (F ⋙ LTBord.forget)) := ofFunctor (F ⋙ LTBord.forget)

/-- Over a loop `x ≤ x` the cross labels of `F` are the arrows of the fibre label. -/
lemma crossLabel_map_refl {x : B} (h : x ≤ x) {a b : (F.obj x).truss.carrier}
    (r : (F.map (homOfLE h)).1.rel a b) :
    (F.map (homOfLE h)).2.crossLabel r =
      (F.obj x).label.map (homOfLE ((map_rel_refl (F ⋙ LTBord.forget) x h a b).1 r)) := by
  have hF : F.map (homOfLE h) = 𝟙 (F.obj x) :=
    (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id x)
  exact (LTBord.crossLabel_congr hF r ((map_rel_refl (F ⋙ LTBord.forget) x h a b).1 r)).trans
    (LTBord.id_crossLabel _ _)

/-- Cross labels of `F` compose along composable arrows of `B`. -/
lemma crossLabel_map_trans {x y z : B} (h : x ≤ y) (h' : y ≤ z) {a : (F.obj x).truss.carrier}
    {b : (F.obj y).truss.carrier} {c : (F.obj z).truss.carrier}
    (r : (F.map (homOfLE (h.trans h'))).1.rel a c) (r₁ : (F.map (homOfLE h)).1.rel a b)
    (r₂ : (F.map (homOfLE h')).1.rel b c) :
    (F.map (homOfLE (h.trans h'))).2.crossLabel r =
      (F.map (homOfLE h)).2.crossLabel r₁ ≫ (F.map (homOfLE h')).2.crossLabel r₂ := by
  have hF : F.map (homOfLE (h.trans h')) = F.map (homOfLE h) ≫ F.map (homOfLE h') :=
    (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)
  exact (LTBord.crossLabel_congr hF r ⟨b, r₁, r₂⟩).trans (LBordism.comp_crossLabel _ _ _ r₁ r₂)

/-- **The labelling of the total poset of `F : B ⥤ LTBord C`** (DD Constr. 2.2.68): the fibre
labels on objects, the cross labels of `F` on arrows. -/
noncomputable def ofLFunctorLabel : Total (F ⋙ LTBord.forget) ⥤ C where
  obj e := (F.obj e.base).label.obj e.pt
  map f := (F.map (homOfLE (leOfHom f).1)).2.crossLabel (leOfHom f).2
  map_id := by
    rintro ⟨x, a⟩
    exact (crossLabel_map_refl F _ _).trans (LBordism.map_homOfLE_self _ _)
  map_comp := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ f g
    exact crossLabel_map_trans F (leOfHom f).1 (leOfHom g).1 _ (leOfHom f).2 (leOfHom g).2

@[simp] lemma ofLFunctorLabel_obj (x : B) (a : (F.obj x).truss.carrier) :
    (ofLFunctorLabel F).obj ⟨x, a⟩ = (F.obj x).label.obj a := rfl

end OfLFunctor

/-! ### The round trips -/

section RoundTrip

variable (F : B ⥤ LTBord.{u} C)

/-- The fibre isomorphism `fibreTrussIso` preserves labels strictly. -/
lemma fibreTrussIso_label (x : B) :
    (fibreTrussIso (F ⋙ LTBord.forget) x).toOrderIso.monotone.functor ⋙ (F.obj x).label =
      (ofLFunctor F).fibreLabel (ofLFunctorLabel F) x := by
  fapply CategoryTheory.Functor.ext
  · rintro ⟨⟨_, a⟩, rfl⟩
    rfl
  · rintro ⟨⟨x', a⟩, hx⟩ ⟨⟨x'', b⟩, hb⟩ f
    subst hx
    obtain rfl : x' = x'' := hb.symm
    have hf : (⟨x', a⟩ : Total (F ⋙ LTBord.forget)) ≤ ⟨x', b⟩ := leOfHom f
    obtain ⟨hxx, r⟩ := hf
    change _ = 𝟙 ((F.obj x').label.obj a) ≫ (F.map (homOfLE hxx)).2.crossLabel r ≫
      𝟙 ((F.obj x').label.obj b)
    rw [Category.id_comp, Category.comp_id]
    exact (crossLabel_map_refl F hxx r).symm

/-- **Functor → labelled bundle → functor is the identity up to isomorphism** (DD Obs. 2.2.73). -/
noncomputable def toLFunctorOfLFunctorIso : (ofLFunctor F).toLFunctor (ofLFunctorLabel F) ≅ F :=
  NatIso.ofComponents (fun x => LTBord.isoOfIso
    (P := ((ofLFunctor F).toLFunctor (ofLFunctorLabel F)).obj x) (Q := F.obj x)
    (fibreTrussIso (F ⋙ LTBord.forget) x) (fibreTrussIso_label F x)) <| by
    intro x y f
    have h0 : ((ofLFunctor F).arrowBordism (leOfHom f)).comp
          (Bordism.ofIso (fibreTrussIso (F ⋙ LTBord.forget) y)) =
        (Bordism.ofIso (fibreTrussIso (F ⋙ LTBord.forget) x)).comp (F.map f).1 :=
      (toFunctorOfFunctorIso (F ⋙ LTBord.forget)).hom.naturality f
    have key : HEq (((ofLFunctor F).arrowLBordism (ofLFunctorLabel F) (leOfHom f)).comp
          (LBordism.ofIso _ (fibreTrussIso_label F y)))
        ((LBordism.ofIso _ (fibreTrussIso_label F x)).comp (F.map f).2) := by
      refine LBordism.heq_of_crossLabel h0 fun a c h₁ h₂ => ?_
      obtain ⟨⟨x', a⟩, rfl⟩ := a
      have hac : (F.map f).1.rel a c := by
        obtain ⟨a', haa', r⟩ := h₂
        exact (F.map f).1.isBordism.mono haa' le_rfl r
      refine (LBordism.comp_crossLabel _ _ h₁
        (b := ((fibreIso (F ⋙ LTBord.forget) y).symm c : {e // totalProj _ e = y}))
        ⟨leOfHom f, hac⟩ (le_refl c)).trans ?_
      refine Eq.trans ?_ (LBordism.comp_crossLabel _ _ h₂ (b := a) (le_refl a) hac).symm
      refine (congrArg₂ (· ≫ ·) (arrowLBordism_crossLabel _ _ _ _)
        (LBordism.ofIso_crossLabel_self _ _ ((fibreIso (F ⋙ LTBord.forget) y).symm c) _)).trans
        (Eq.trans ?_ (congrArg₂ (· ≫ ·)
          (LBordism.ofIso_crossLabel_self _ _ ((fibreIso (F ⋙ LTBord.forget) x').symm a) _) rfl).symm)
      exact comp_eqToHom_eq_eqToHom_comp _ _ _
    exact Sigma.ext h0 key

variable {E : Type u} [PartialOrder E] (p : Bundle B E) (L : E ⥤ C)

/-- **Labelled bundle → functor → labelled bundle is the identity up to isomorphism**:
`totalIso p` carries the label of `ofLFunctor (p.toLFunctor L)` to `L`, strictly. -/
theorem totalIso_label :
    (p.totalIso).monotone.functor ⋙ ofLFunctorLabel (p.toLFunctor L) = L := by
  fapply CategoryTheory.Functor.ext
  · intro _
    rfl
  · intro e e' f
    have r : (p.arrowBordism (p.proj.monotone (leOfHom f))).rel ⟨e, rfl⟩ ⟨e', rfl⟩ :=
      (p.arrowBordism_rel _).2 (leOfHom f)
    change (p.arrowLBordism L _).crossLabel r = 𝟙 (L.obj e) ≫ L.map f ≫ 𝟙 (L.obj e')
    rw [arrowLBordism_crossLabel, Category.id_comp, Category.comp_id]
    rfl

end RoundTrip

end Bundle

end FCT.Truss
