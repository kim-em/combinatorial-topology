module

public import FCT.Truss.Composition

/-!
# Composition of labelled bordisms and the category of labelled 1-trusses

Labelled bordisms (`FCT.Truss.LBordism`, DD Def. 2.2.40) compose (Dorn–Douglas, *Framed
combinatorial topology*, Lemma 2.2.43 and Def. 2.2.42; `docs/ReferenceResults.md` rows `LB3`,
`LB4`).  The composite of `F : (T, L) ⇸ (S, L')` and `G : (S, L') ⇸ (U, L'')` over `B ⨾ B'`
labels a related pair `(a, c)` by `F(a, b) ≫ G(b, c)` for any middle witness `b`; the point is
that this does not depend on `b`.

## Proof route

DD prove the independence by truss induction over the 2-simplex.  Here we follow the frame walk
of Wei's `crossLbl_well_defined_reg_sing` (`docs/Provenance.md` P3): the witnesses of `(a, c)`
form a frame interval (`IsBordism.rel_of_fLE_of_fLE` for rows, `IsBordism.rel_of_fLE_of_fLE'`
for columns, both by one application of bimonotonicity to an element related to the middle one),
frame-adjacent witnesses are face-comparable, and along a face relation `b ≤ b'` the two
composites agree by naturality of the two labels.  The walk is a downward well-founded induction
on the frame order of the middle 1-truss.

## Main declarations

* `IsBordism.rel_of_fLE_of_fLE`, `IsBordism.rel_of_fLE_of_fLE'`: rows and columns of a bordism
  are frame-convex (DD Obs. 2.1.55 and Cor. 2.1.56, row `BD5`).
* `LBordism.crossLabel_comp_crossLabel_eq`: **DD Lemma 2.2.43.**  The composite cross label does
  not depend on the middle witness.
* `LBordism.comp`: **DD Def. 2.2.42**, the composite labelled bordism over `B.comp B'`, with
  `LBordism.comp_crossLabel`.
* `LBordism.id`: the identity labelled bordism over `Bordism.id X`, with `LBordism.id_crossLabel`.
* `LBordism.ext`: a labelled bordism is determined by its cross labels;
  `LBordism.heq_of_crossLabel` compares labelled bordisms over equal bordisms.
* `LBordism.id_comp`, `LBordism.comp_id`, `LBordism.assoc`: the category laws, as `HEq` over the
  bordism laws `Bordism.id_comp`, `Bordism.comp_id`, `Bordism.assoc`.
* `LTBord C`: **the category of `C`-labelled 1-trusses and labelled bordisms** (DD Notn. 2.2.46
  `TBord_{/C}`, Wei's `LabOneTruss C`), with the forgetful functor `LTBord.forget : LTBord C ⥤
  TBord`.

## Universes

For `C : Type u₁` with `[Category.{v₁} C]`, `LTBord.{u} C : Type (max (u + 1) u₁ v₁)` (objects
are 1-trusses with carrier in `Type u` and a label `carrier ⥤ C`) and its morphisms live in
`Type (max u u₁ v₁)`: a morphism stores its label functor on the collage, whose type involves the
objects and morphisms of `C`.  For `C = LTBord.{u} D` this is again a large category, so iterating
`LTBord` raises universes (compare `ReferenceResults.md` row `LB4`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OneTrussStr

universe u v w w' u₁ v₁

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w} [PartialOrder U]
  {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-! ### Frame convexity of rows and columns -/

namespace IsBordism

variable {R : T → S → Prop}

/-- Rows are frame-convex, strict form. -/
theorem rel_of_fLT_of_fLT (h : IsBordism X Y R) {a : T} {b₁ b b₂ : S} (h₁ : R a b₁)
    (h₂ : R a b₂) (hb₁ : Y.FLT b₁ b) (hb₂ : Y.FLT b b₂) : R a b := by
  obtain ⟨a', ha'⟩ := h.exists_rel_left b
  by_cases e : a' = a
  · exact e ▸ ha'
  rcases X.fLT_or_fLT_of_ne e with h' | h'
  · exact (h.bimono h' hb₁ ha' h₁).elim
  · exact (h.bimono h' hb₂ h₂ ha').elim

/-- **Rows are frame-convex** (DD Obs. 2.1.55): if `a` is related to `b₁ ≼ b ≼ b₂` at both ends, it
is related to `b`. -/
theorem rel_of_fLE_of_fLE (h : IsBordism X Y R) {a : T} {b₁ b b₂ : S} (h₁ : R a b₁)
    (h₂ : R a b₂) (hb₁ : Y.FLE b₁ b) (hb₂ : Y.FLE b b₂) : R a b := by
  by_cases e₁ : b₁ = b
  · exact e₁ ▸ h₁
  by_cases e₂ : b = b₂
  · exact e₂ ▸ h₂
  exact h.rel_of_fLT_of_fLT h₁ h₂ (Y.fLT_of_fLE_of_ne hb₁ e₁) (Y.fLT_of_fLE_of_ne hb₂ e₂)

/-- Columns are frame-convex, strict form. -/
theorem rel_of_fLT_of_fLT' (h : IsBordism X Y R) {a₁ a a₂ : T} {b : S} (h₁ : R a₁ b)
    (h₂ : R a₂ b) (ha₁ : X.FLT a₁ a) (ha₂ : X.FLT a a₂) : R a b := by
  obtain ⟨b', hb'⟩ := h.exists_rel_right a
  by_cases e : b' = b
  · exact e ▸ hb'
  rcases Y.fLT_or_fLT_of_ne e with h' | h'
  · exact (h.bimono ha₁ h' h₁ hb').elim
  · exact (h.bimono ha₂ h' hb' h₂).elim

/-- **Columns are frame-convex** (DD Cor. 2.1.56). -/
theorem rel_of_fLE_of_fLE' (h : IsBordism X Y R) {a₁ a a₂ : T} {b : S} (h₁ : R a₁ b)
    (h₂ : R a₂ b) (ha₁ : X.FLE a₁ a) (ha₂ : X.FLE a a₂) : R a b := by
  by_cases e₁ : a₁ = a
  · exact e₁ ▸ h₁
  by_cases e₂ : a = a₂
  · exact e₂ ▸ h₂
  exact h.rel_of_fLT_of_fLT' h₁ h₂ (X.fLT_of_fLE_of_ne ha₁ e₁) (X.fLT_of_fLE_of_ne ha₂ e₂)

end IsBordism

/-- Case analysis on the collage through its two inclusions, so that goals mention
`Collage.inl`/`Collage.inr` (typed in the collage) rather than `Sum.inl`/`Sum.inr`. -/
@[elab_as_elim]
theorem Collage.cases {B : Bordism X Y} {motive : Collage B → Prop} (x : Collage B)
    (inl : ∀ a, motive (Collage.inl B a)) (inr : ∀ b, motive (Collage.inr B b)) : motive x :=
  match x with
  | Sum.inl a => inl a
  | Sum.inr b => inr b

namespace LBordism

variable {C : Type u₁} [Category.{v₁} C]

/-! ### Labels of a labelled bordism in terms of its boundary and cross labels -/

section Basic

variable {B : Bordism X Y} {L : T ⥤ C} {L' : S ⥤ C} (F : LBordism B L L')

/-- On the source fibre the label is `L`. -/
lemma label_map_inl {a a' : T} (f : Collage.inl B a ⟶ Collage.inl B a') :
    F.label.map f = eqToHom (F.obj_inl a) ≫ L.map (homOfLE (show a ≤ a' from (leOfHom f :))) ≫
      eqToHom (F.obj_inl a').symm :=
  Functor.congr_hom F.inl_comp (homOfLE (show a ≤ a' from (leOfHom f :)))

/-- On the target fibre the label is `L'`. -/
lemma label_map_inr {b b' : S} (f : Collage.inr B b ⟶ Collage.inr B b') :
    F.label.map f = eqToHom (F.obj_inr b) ≫ L'.map (homOfLE (show b ≤ b' from (leOfHom f :))) ≫
      eqToHom (F.obj_inr b').symm :=
  Functor.congr_hom F.inr_comp (homOfLE (show b ≤ b' from (leOfHom f :)))

/-- Across the fibres the label is the cross label. -/
lemma label_map_cross {a : T} {b : S} (f : Collage.inl B a ⟶ Collage.inr B b) :
    F.label.map f = eqToHom (F.obj_inl a) ≫ F.crossLabel (show B.rel a b from (leOfHom f :)) ≫
      eqToHom (F.obj_inr b).symm := by
  simp only [crossLabel, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]
  rfl

/-- `L` through the label of the collage. -/
lemma map_eq_label_map_inl {a a' : T} (f : a ⟶ a') :
    L.map f = eqToHom (F.obj_inl a).symm ≫
      F.label.map (homOfLE (show Collage.inl B a ≤ Collage.inl B a' from (leOfHom f :))) ≫
      eqToHom (F.obj_inl a') := by
  rw [F.label_map_inl]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
    Category.comp_id]
  rfl

/-- `L'` through the label of the collage. -/
lemma map_eq_label_map_inr {b b' : S} (g : b ⟶ b') :
    L'.map g = eqToHom (F.obj_inr b).symm ≫
      F.label.map (homOfLE (show Collage.inr B b ≤ Collage.inr B b' from (leOfHom g :))) ≫
      eqToHom (F.obj_inr b') := by
  rw [F.label_map_inr]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
    Category.comp_id]
  rfl

/-- Naturality of cross labels in the source. -/
lemma map_crossLabel {a a' : T} {b : S} (f : a ⟶ a') (h : B.rel a' b) :
    L.map f ≫ F.crossLabel h = F.crossLabel (B.isBordism.mono (leOfHom f) le_rfl h) := by
  simp only [F.map_eq_label_map_inl f, crossLabel, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← F.label.map_comp_assoc, homOfLE_comp]

/-- Naturality of cross labels in the target. -/
lemma crossLabel_map {a : T} {b b' : S} (h : B.rel a b) (g : b ⟶ b') :
    F.crossLabel h ≫ L'.map g = F.crossLabel (B.isBordism.mono le_rfl (leOfHom g) h) := by
  simp only [F.map_eq_label_map_inr g, crossLabel, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← F.label.map_comp_assoc, homOfLE_comp]

/-- **A labelled bordism is determined by its cross labels.** -/
@[ext] theorem ext {F₁ F₂ : LBordism B L L'}
    (h : ∀ ⦃a b⦄ (hab : B.rel a b), F₁.crossLabel hab = F₂.crossLabel hab) : F₁ = F₂ := by
  have hl : F₁.label = F₂.label := by
    fapply CategoryTheory.Functor.ext
    · intro x
      cases x using Collage.cases with
      | inl a => exact (F₁.obj_inl a).trans (F₂.obj_inl a).symm
      | inr b => exact (F₁.obj_inr b).trans (F₂.obj_inr b).symm
    · intro x y
      cases x using Collage.cases with
      | inl a =>
        cases y using Collage.cases with
        | inl a' =>
          intro f
          rw [F₁.label_map_inl f, F₂.label_map_inl f]
          simp
        | inr b' =>
          intro f
          rw [F₁.label_map_cross f, F₂.label_map_cross f, h]
          simp
      | inr b =>
        cases y using Collage.cases with
        | inl a' => intro f; exact absurd (leOfHom f) (Collage.not_inr_le_inl B)
        | inr b' =>
          intro f
          rw [F₁.label_map_inr f, F₂.label_map_inr f]
          simp
  cases F₁
  cases F₂
  cases hl
  rfl

/-- Labelled bordisms over equal bordisms with equal cross labels are equal, as `HEq`. -/
theorem heq_of_crossLabel {B₁ B₂ : Bordism X Y} (e : B₁ = B₂) {F₁ : LBordism B₁ L L'}
    {F₂ : LBordism B₂ L L'}
    (h : ∀ a b (h₁ : B₁.rel a b) (h₂ : B₂.rel a b), F₁.crossLabel h₁ = F₂.crossLabel h₂) :
    HEq F₁ F₂ := by
  subst e
  exact heq_of_eq (ext fun a b hab => h a b hab hab)

end Basic

/-! ### Independence of the middle witness (DD Lemma 2.2.43) -/

section Comp

variable {B : Bordism X Y} {B' : Bordism Y Z} {L : T ⥤ C} {L' : S ⥤ C} {L'' : U ⥤ C}
  (F : LBordism B L L') (G : LBordism B' L' L'')

/-- Along a face relation `b ≤ b'` between witnesses the composite cross labels agree. -/
theorem crossLabel_comp_crossLabel_of_le {a : T} {b b' : S} {c : U} (hbb : b ≤ b')
    (h₁ : B.rel a b) (h₂ : B'.rel b c) (h₁' : B.rel a b') (h₂' : B'.rel b' c) :
    F.crossLabel h₁ ≫ G.crossLabel h₂ = F.crossLabel h₁' ≫ G.crossLabel h₂' := by
  calc F.crossLabel h₁ ≫ G.crossLabel h₂
      = F.crossLabel h₁ ≫ (L'.map (homOfLE hbb) ≫ G.crossLabel h₂') := by
        rw [G.map_crossLabel]
    _ = (F.crossLabel h₁ ≫ L'.map (homOfLE hbb)) ≫ G.crossLabel h₂' := (Category.assoc ..).symm
    _ = F.crossLabel h₁' ≫ G.crossLabel h₂' := by rw [F.crossLabel_map]

/-- The walk: from a witness `b₁ ≼ b₂` to the witness `b₂`, through frame successors. -/
theorem crossLabel_comp_crossLabel_of_fLE {a : T} {b₂ : S} {c : U} (hb₂ : B.rel a b₂)
    (hb₂' : B'.rel b₂ c) (b₁ : S) (hle : Y.FLE b₁ b₂) (h₁ : B.rel a b₁) (h₂ : B'.rel b₁ c) :
    F.crossLabel h₁ ≫ G.crossLabel h₂ = F.crossLabel hb₂ ≫ G.crossLabel hb₂' := by
  induction b₁ using WellFoundedGT.induction (α := Y.Fr) with
  | ind b₁ ih =>
    by_cases e : b₁ = b₂
    · subst e
      rfl
    obtain ⟨b, hcov, hb⟩ := Y.exists_fCov_of_fLT (Y.fLT_of_fLE_of_ne hle e)
    have hlt : Y.FLT b₁ b := Y.fLT_of_fCov hcov
    have hb₁ : Y.FLE b₁ b := le_of_lt (α := Y.Fr) hlt
    have w₁ : B.rel a b := B.isBordism.rel_of_fLE_of_fLE h₁ hb₂ hb₁ hb
    have w₂ : B'.rel b c := B'.isBordism.rel_of_fLE_of_fLE' h₂ hb₂' hb₁ hb
    rw [← ih b hlt hb w₁ w₂]
    rcases (Y.lt_or_gt_iff b₁ b).2 (Or.inl hcov) with hfa | hfa
    · exact crossLabel_comp_crossLabel_of_le F G hfa.le h₁ h₂ w₁ w₂
    · exact (crossLabel_comp_crossLabel_of_le F G hfa.le w₁ w₂ h₁ h₂).symm

/-- **DD Lemma 2.2.43: the composite cross label is independent of the middle witness.**  For
witnesses `b₁`, `b₂` of `(a, c)`, `F(a, b₁) ≫ G(b₁, c) = F(a, b₂) ≫ G(b₂, c)`. -/
theorem crossLabel_comp_crossLabel_eq {a : T} {b₁ b₂ : S} {c : U} (h₁ : B.rel a b₁)
    (h₂ : B'.rel b₁ c) (h₁' : B.rel a b₂) (h₂' : B'.rel b₂ c) :
    F.crossLabel h₁ ≫ G.crossLabel h₂ = F.crossLabel h₁' ≫ G.crossLabel h₂' := by
  rcases le_total (α := Y.Fr) b₁ b₂ with hle | hle
  · exact crossLabel_comp_crossLabel_of_fLE F G h₁' h₂' b₁ hle h₁ h₂
  · exact (crossLabel_comp_crossLabel_of_fLE F G h₁ h₂ b₂ hle h₁' h₂').symm

/-! ### The composite labelled bordism (DD Def. 2.2.42) -/

/-- The composite cross label of a pair related by `B.comp B'`, through a chosen witness. -/
noncomputable def compCross {a : T} {c : U} (h : (B.comp B').rel a c) : L.obj a ⟶ L''.obj c :=
  F.crossLabel h.choose_spec.1 ≫ G.crossLabel h.choose_spec.2

lemma compCross_eq {a : T} {b : S} {c : U} (h : (B.comp B').rel a c) (h₁ : B.rel a b)
    (h₂ : B'.rel b c) : F.compCross G h = F.crossLabel h₁ ≫ G.crossLabel h₂ :=
  crossLabel_comp_crossLabel_eq F G _ _ h₁ h₂

/-- The objects of the composite labelling: `L` on the source and `L''` on the target. -/
def compObj : Collage (B.comp B') → C
  | Sum.inl a => L.obj a
  | Sum.inr c => L''.obj c

/-- The arrows of the composite labelling: `L`, `L''`, or the composite cross label. -/
noncomputable def compMap : ∀ x y : Collage (B.comp B'), x ≤ y →
    (compObj (L := L) (L'' := L'') x ⟶ compObj (L := L) (L'' := L'') y)
  | Sum.inl _, Sum.inl _, h => L.map (homOfLE h)
  | Sum.inl _, Sum.inr _, h => F.compCross G h
  | Sum.inr _, Sum.inl _, h => (show False from h).elim
  | Sum.inr _, Sum.inr _, h => L''.map (homOfLE h)

/-- The labelling of the collage of `B.comp B'`. -/
noncomputable def compLabel : Collage (B.comp B') ⥤ C where
  obj := compObj
  map f := compMap F G _ _ (leOfHom f)
  map_id := by
    intro x
    cases x using Collage.cases with
    | inl a => exact L.map_id a
    | inr c => exact L''.map_id c
  map_comp := by
    intro x y z
    cases x using Collage.cases with
    | inr c =>
      cases y using Collage.cases with
      | inl a' => intro f; exact absurd (leOfHom f) (Collage.not_inr_le_inl _)
      | inr c' =>
        cases z using Collage.cases with
        | inl a'' => intro _ g; exact absurd (leOfHom g) (Collage.not_inr_le_inl _)
        | inr c'' =>
          intro f g
          exact L''.map_comp (homOfLE (show c ≤ c' from (leOfHom f :)))
            (homOfLE (show c' ≤ c'' from (leOfHom g :)))
    | inl a =>
      cases y using Collage.cases with
      | inl a' =>
        cases z using Collage.cases with
        | inl a'' =>
          intro f g
          exact L.map_comp (homOfLE (show a ≤ a' from (leOfHom f :)))
            (homOfLE (show a' ≤ a'' from (leOfHom g :)))
        | inr c'' =>
          intro f g
          obtain ⟨b, h₁, h₂⟩ : (B.comp B').rel a' c'' := leOfHom g
          let φ : a ⟶ a' := homOfLE (show a ≤ a' from (leOfHom f :))
          change F.compCross G _ = L.map φ ≫ F.compCross G _
          refine (compCross_eq F G _ (B.isBordism.mono (leOfHom φ) le_rfl h₁) h₂).trans ?_
          refine Eq.trans ?_ (congrArg (L.map φ ≫ ·) (compCross_eq F G _ h₁ h₂).symm)
          rw [← Category.assoc, F.map_crossLabel]
      | inr c' =>
        cases z using Collage.cases with
        | inl a'' => intro _ g; exact absurd (leOfHom g) (Collage.not_inr_le_inl _)
        | inr c'' =>
          intro f g
          obtain ⟨b, h₁, h₂⟩ : (B.comp B').rel a c' := leOfHom f
          let ψ : c' ⟶ c'' := homOfLE (show c' ≤ c'' from (leOfHom g :))
          change F.compCross G _ = F.compCross G _ ≫ L''.map ψ
          refine (compCross_eq F G _ h₁ (B'.isBordism.mono le_rfl (leOfHom ψ) h₂)).trans ?_
          refine Eq.trans ?_ (congrArg (· ≫ L''.map ψ) (compCross_eq F G _ h₁ h₂).symm)
          rw [Category.assoc, G.crossLabel_map]

/-- **The composite labelled bordism** `F ⨾ G : (T, L) ⇸ (U, L'')` over `B.comp B'` (DD
Def. 2.2.42). -/
noncomputable def comp : LBordism (B.comp B') L L'' where
  label := compLabel F G
  inl_comp := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    change L.map _ = 𝟙 _ ≫ L.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  inr_comp := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    change L''.map _ = 𝟙 _ ≫ L''.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- **The cross labels of the composite**: `(F ⨾ G)(a, c) = F(a, b) ≫ G(b, c)` for every
witness `b`. -/
theorem comp_crossLabel {a : T} {b : S} {c : U} (h : (B.comp B').rel a c) (h₁ : B.rel a b)
    (h₂ : B'.rel b c) : (F.comp G).crossLabel h = F.crossLabel h₁ ≫ G.crossLabel h₂ := by
  refine Eq.trans ?_ (compCross_eq F G h h₁ h₂)
  change 𝟙 _ ≫ F.compCross G h ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end Comp

/-! ### The identity labelled bordism -/

section Id

/-- The fold map of the collage of the identity bordism onto the 1-truss. -/
def _root_.FCT.Truss.Collage.fold (X : OneTrussStr T) : Collage (Bordism.id X) →o T where
  toFun x := match x with
    | Sum.inl a => a
    | Sum.inr a => a
  monotone' := by
    rintro (a | a) (a' | a') h
    · exact h
    · exact h
    · exact h.elim
    · exact h

/-- **The identity labelled bordism** of `(T, L)`: the collage of the face order, labelled through
the fold map. -/
def id (L : T ⥤ C) : LBordism (Bordism.id X) L L where
  label := (Collage.fold X).monotone.functor ⋙ L
  inl_comp := rfl
  inr_comp := rfl

/-- The cross labels of the identity are the arrows of `L`. -/
theorem id_crossLabel (L : T ⥤ C) {a a' : T} (h : (Bordism.id X).rel a a') :
    (LBordism.id (X := X) L).crossLabel h = L.map (homOfLE ((Bordism.id_rel a a').1 h)) := by
  change 𝟙 _ ≫ L.map (homOfLE h) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end Id

/-! ### The category laws -/

section Laws

variable {B : Bordism X Y} {L : T ⥤ C} {L' : S ⥤ C}

lemma map_homOfLE_self (L : T ⥤ C) {a : T} (h : a ≤ a) : L.map (homOfLE h) = 𝟙 (L.obj a) :=
  L.map_id a

/-- **Left unit law** over `Bordism.id_comp`. -/
theorem id_comp (F : LBordism B L L') :
    HEq ((LBordism.id (X := X) L).comp F) F :=
  heq_of_crossLabel (Bordism.id_comp B) fun a _ h h₂ => by
    rw [comp_crossLabel _ _ h ((Bordism.id_rel a a).2 le_rfl) h₂, id_crossLabel, map_homOfLE_self, Category.id_comp]

/-- **Right unit law** over `Bordism.comp_id`. -/
theorem comp_id (F : LBordism B L L') :
    HEq (F.comp (LBordism.id (X := Y) L')) F :=
  heq_of_crossLabel (Bordism.comp_id B) fun _ b h h₂ => by
    rw [comp_crossLabel _ _ h h₂ ((Bordism.id_rel b b).2 le_rfl), id_crossLabel, map_homOfLE_self, Category.comp_id]

/-- **Associativity** over `Bordism.assoc`. -/
theorem assoc {T' : Type w'} [PartialOrder T'] {W : OneTrussStr T'} {B' : Bordism Y Z}
    {B'' : Bordism Z W} {L'' : U ⥤ C} {L''' : T' ⥤ C} (F : LBordism B L L')
    (G : LBordism B' L' L'') (H : LBordism B'' L'' L''') :
    HEq ((F.comp G).comp H) (F.comp (G.comp H)) :=
  heq_of_crossLabel (Bordism.assoc B B' B'') fun a d h h' => by
    obtain ⟨c, ⟨b, h₁, h₂⟩, h₃⟩ : ∃ c, (∃ b, B.rel a b ∧ B'.rel b c) ∧ B''.rel c d := _root_.id h
    rw [comp_crossLabel _ _ h ((Bordism.comp_rel _ _ _ _).2 ⟨b, h₁, h₂⟩) h₃,
      comp_crossLabel _ _ _ h₁ h₂,
      comp_crossLabel _ _ h' h₁ ((Bordism.comp_rel _ _ _ _).2 ⟨c, h₂, h₃⟩),
      comp_crossLabel _ _ _ h₂ h₃, Category.assoc]

end Laws

end LBordism

/-! ### The category of labelled 1-trusses -/

/-- A **`C`-labelled 1-truss** (DD Def. 2.2.39): a 1-truss with a labelling of its face order. -/
structure LTBord.{u', u₁', v₁'} (C : Type u₁') [Category.{v₁'} C] :
    Type (max (u' + 1) u₁' v₁') where
  /-- The underlying 1-truss. -/
  truss : TBord.{u'}
  /-- The labelling. -/
  label : truss.carrier ⥤ C

namespace LTBord

variable {C : Type u₁} [Category.{v₁} C]

/-- **The category of `C`-labelled 1-trusses and labelled bordisms** (DD Notn. 2.2.46
`TBord_{/C}`; Wei `LabOneTruss C`).  A morphism is a bordism together with a labelling of its
collage, so the hom types live in `Type (max u u₁ v₁)`. -/
noncomputable instance : Category.{max u u₁ v₁} (LTBord.{u} C) where
  Hom P Q := Σ B : Bordism P.truss.str Q.truss.str, LBordism B P.label Q.label
  id P := ⟨Bordism.id P.truss.str, LBordism.id P.label⟩
  comp f g := ⟨f.1.comp g.1, f.2.comp g.2⟩
  id_comp f := Sigma.ext (Bordism.id_comp f.1) (LBordism.id_comp f.2)
  comp_id f := Sigma.ext (Bordism.comp_id f.1) (LBordism.comp_id f.2)
  assoc f g h := Sigma.ext (Bordism.assoc f.1 g.1 h.1) (LBordism.assoc f.2 g.2 h.2)

/-- The forgetful functor to the bordism category. -/
noncomputable def forget : LTBord.{u} C ⥤ TBord.{u} where
  obj P := P.truss
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

end LTBord

/-! ### Checks -/

section Checks

open Coord

/-- Precomposing `regularStep` with the labelled identity does not change its cross label. -/
example (h : ((Bordism.id (str 1 1)).comp (idBordism 1 1)).rel ⟨0⟩ ⟨0⟩)
    (h₁ : (Bordism.id (str 1 1)).rel ⟨0⟩ ⟨0⟩) (h₂ : (idBordism 1 1).rel ⟨0⟩ ⟨0⟩) :
    ((LBordism.id (constLabel 0)).comp regularStep).crossLabel h = regularStep.crossLabel h₂ := by
  rw [LBordism.comp_crossLabel _ _ h h₁ h₂, LBordism.id_crossLabel, LBordism.map_homOfLE_self,
    Category.id_comp]

/-- The composite cross label in `Fin 2` is the regular slice `0 ⟶ 1`. -/
example (h : ((Bordism.id (str 1 1)).comp (idBordism 1 1)).rel ⟨0⟩ ⟨0⟩) :
    ((LBordism.id (constLabel 0)).comp regularStep).crossLabel h =
      (homOfLE (by decide : (0 : Fin 2) ≤ 1) : (0 : Fin 2) ⟶ 1) :=
  Subsingleton.elim _ _

/-- The point appearing `𝕋(1, 1) ⇸ 𝕋(3, 1)`, labelled `0` on the source and `1` on the
target. -/
def pointStep : LBordism pointAppears (constLabel 0) (constLabel 1) where
  label := stepLabel pointAppears
  inl_comp := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  inr_comp := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The point appearing, labelled constantly by `1`. -/
def pointConst : LBordism pointAppears (constLabel 1) (constLabel 1) where
  label := (show Monotone (fun _ : Collage pointAppears => (1 : Fin 2)) from
    fun _ _ _ => le_rfl).functor
  inl_comp := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  inr_comp := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The labelled identity followed by `pointStep`: its cross label from the regular source element
to the new singular point is that of `pointStep`. -/
example (h : ((Bordism.id (str 1 1)).comp pointAppears).rel ⟨0⟩ ⟨1⟩) :
    ((LBordism.id (constLabel 0)).comp pointStep).crossLabel h =
      pointStep.crossLabel (a := ⟨0⟩) (b := ⟨1⟩) trivial := by
  rw [LBordism.comp_crossLabel _ _ h ((Bordism.id_rel _ _).2 le_rfl) trivial,
    LBordism.id_crossLabel, LBordism.map_homOfLE_self, Category.id_comp]

/-- `regularStep` followed by the constant `pointConst`: the composite is a labelled bordism
`(𝕋(1, 1), 0) ⇸ (𝕋(3, 1), 1)` whose labels restrict strictly to the boundary labels. -/
example : (regularStep.comp pointConst).label.obj (Collage.inr _ ⟨1⟩) = 1 := rfl

/-- In `LTBord (Fin 2)`, composition lies over composition in `TBord`. -/
example : LTBord.forget.map
    ((⟨Bordism.id (str 1 1), regularStep⟩ : LTBord.mk (TBord.of (str 1 1)) (constLabel 0) ⟶
      LTBord.mk (TBord.of (str 1 1)) (constLabel 1)) ≫
      (⟨pointAppears, pointConst⟩ : LTBord.mk (TBord.of (str 1 1)) (constLabel 1) ⟶
        LTBord.mk (TBord.of (str 3 1)) (constLabel 1))) =
      (Bordism.id (str 1 1)).comp pointAppears :=
  rfl

end Checks

end FCT.Truss
