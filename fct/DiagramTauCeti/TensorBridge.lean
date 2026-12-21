module

public import Diagram.Theory.Template.Free
public import TauCeti.CategoryTheory.Monoidal.Presentation.Basic
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Interpretation

open CategoryTheory MonoidalCategory TauCeti Diagram.Theory.Template

@[expose] public section

namespace Diagram.TauCeti.Bridge

variable (S : Signature)

/-- The formal tensor word of a list of generating objects, `x₁ ⊗ (x₂ ⊗ … ⊗ xₙ)` with
`[] ↦ 𝟙` and `[x] ↦ x` (the same shape as `Free.word`). -/
def wordF : List S.Obj → FreeMonoidalCategory S.Obj
  | [] => .unit
  | [x] => .of x
  | x :: y :: xs => (FreeMonoidalCategory.of x).tensor (wordF (y :: xs))

/-- The tensor signature of a T0 signature: the same objects and generators, ports as words. -/
abbrev tensorSig : TensorSignature.{0, 0} where
  Obj := S.Obj
  Coupon := S.Gen
  src g := wordF S (S.src g)
  tgt g := wordF S (S.tgt g)

open TensorSignature (FreeMonoidal)
open TensorSignature.FreeMonoidal (Hom homMk)

variable {S}

/-- The structural comparison `word (xs ++ ys) → word xs ⊗ word ys` as a formal morphism
(the syntax of `Signature.Model.appendIso`). -/
def appendF : (xs ys : List S.Obj) → Hom (S := tensorSig S) (wordF S (xs ++ ys)) ((wordF S xs).tensor (wordF S ys))
  | [], _ => .l_inv _
  | [_], [] => .ρ_inv _
  | [_], _ :: _ => .id _
  | x :: x' :: xs, ys =>
    show Hom (S := tensorSig S) ((FreeMonoidalCategory.of x).tensor (wordF S (x' :: (xs ++ ys)))) _ from
    .comp (.whiskerLeft (FreeMonoidalCategory.of x) (appendF (x' :: xs) ys)) (.α_inv _ _ _)

/-- Its inverse. -/
def appendF' : (xs ys : List S.Obj) → Hom (S := tensorSig S) ((wordF S xs).tensor (wordF S ys)) (wordF S (xs ++ ys))
  | [], _ => .l_hom _
  | [_], [] => .ρ_hom _
  | [_], _ :: _ => .id _
  | x :: x' :: xs, ys =>
    show Hom (S := tensorSig S) _ ((FreeMonoidalCategory.of x).tensor (wordF S (x' :: (xs ++ ys)))) from
    .comp (.α_hom _ _ _) (.whiskerLeft (FreeMonoidalCategory.of x) (appendF' (x' :: xs) ys))

/-- The translation of free T0 terms into formal morphisms of the Tau Ceti signature. -/
def toHom : {xs ys : List S.Obj} → Free.Hom S xs ys → Hom (S := tensorSig S) (wordF S xs) (wordF S ys)
  | _, _, .id _ => .id _
  | _, _, .gen g => Hom.coupon (S := tensorSig S) g
  | _, _, .comp f g => .comp (toHom f) (toHom g)
  | _, _, .tensor (xs := xs) (ys := ys) (xs' := xs') (ys' := ys') f g =>
    .comp (appendF xs xs') (.comp (.tensor (toHom f) (toHom g)) (appendF' ys ys'))

/-- A free T0 term as a morphism of Tau Ceti's free monoidal category. -/
abbrev toFree {xs ys : List S.Obj} (e : Free.Hom S xs ys) :
    (⟨wordF S xs⟩ : (tensorSig S).FreeMonoidal) ⟶ ⟨wordF S ys⟩ :=
  homMk (toHom e)


/-! ## Evaluation -/

section Eval

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] (M : S.Model D)

open FreeMonoidalCategory (projectObj)

/-- The comparison of the two spellings of an interpreted word.  It is the identity in each
case, but only propositionally for a variable list, so it is kept as an isomorphism. -/
def wordIso (obj : S.Obj → D) : (xs : List S.Obj) → projectObj obj (wordF S xs) ≅ Free.word obj xs
  | [] => Iso.refl _
  | [_] => Iso.refl _
  | x :: y :: xs => whiskerLeftIso (obj x) (wordIso obj (y :: xs))

/-- A T0 model as a Tau Ceti interpretation: the same objects, and each coupon is the model's
generator read through `wordIso`. -/
abbrev toInterp : (tensorSig S).Interpretation D where
  obj := M.obj
  coupon g := (wordIso M.obj (S.src g)).hom ≫ M.gen g ≫ (wordIso M.obj (S.tgt g)).inv

/-- The interpretation functor of the free monoidal category determined by a model. -/
abbrev liftModel : (tensorSig S).FreeMonoidal ⥤ D :=
  FreeMonoidal.lift M.obj (toInterp M).coupon

/-! Helpers for the case analysis of `liftModel_appendF`, over arbitrary objects (so that they
apply up to definitional unfolding of `wordIso`, `appendIso` and `projectObj`). -/

private theorem aux_nil {A B : D} (w : A ≅ B) :
    (λ_ A).inv = w.hom ≫ (λ_ B).symm.hom ≫ ((Iso.refl (𝟙_ D)).inv ⊗ₘ w.inv) := by
  rw [Iso.refl_inv, id_tensorHom, Iso.symm_hom, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← whiskerLeft_comp,
    Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

private theorem aux_single (X : D) :
    (ρ_ X).inv = (Iso.refl X).hom ≫ (ρ_ X).symm.hom ≫ ((Iso.refl X).inv ⊗ₘ (Iso.refl (𝟙_ D)).inv) := by
  simp

private theorem aux_cons (X : D) {A B : D} (w : A ≅ B) :
    𝟙 (X ⊗ A) = (whiskerLeftIso X w).hom ≫ (Iso.refl _).hom ≫ ((Iso.refl X).inv ⊗ₘ w.inv) := by
  simp [tensorHom_def]

private theorem aux_cons_cons (X : D) {A A' B B' C C' : D} (h : A' ⟶ B' ⊗ C') (wA : A' ≅ A)
    (wB : B' ≅ B) (wC : C' ≅ C) (app : A ≅ B ⊗ C)
    (ih : h = wA.hom ≫ app.hom ≫ (wB.inv ⊗ₘ wC.inv)) :
    X ◁ h ≫ (α_ X B' C').inv =
      (whiskerLeftIso X wA).hom ≫ (whiskerLeftIso X app ≪≫ (α_ X B C).symm).hom ≫
        ((whiskerLeftIso X wB).inv ⊗ₘ wC.inv) := by
  subst ih
  simp [tensorHom_def]

/-- The structural comparison is interpreted as `appendIso`. -/
theorem liftModel_appendF (xs ys : List S.Obj) :
    (liftModel M).map (homMk (X := ⟨wordF S (xs ++ ys)⟩) (Y := ⟨(wordF S xs).tensor (wordF S ys)⟩)
        (appendF xs ys)) =
      (wordIso M.obj (xs ++ ys)).hom ≫ (Signature.Model.appendIso M.obj xs ys).hom ≫
        ((wordIso M.obj xs).inv ⊗ₘ (wordIso M.obj ys).inv) := by
  match xs, ys with
  | [], ys =>
    exact (FreeMonoidal.lift_map_leftUnitor_inv (X := (⟨wordF S ys⟩ : (tensorSig S).FreeMonoidal))
      _ _).trans (aux_nil (wordIso M.obj ys))
  | [x], [] =>
    exact (FreeMonoidal.lift_map_rightUnitor_inv (X := (⟨wordF S [x]⟩ : (tensorSig S).FreeMonoidal))
      _ _).trans (aux_single (M.obj x))
  | [x], y :: ys =>
    exact ((liftModel M).map_id _).trans (aux_cons (M.obj x) (wordIso M.obj (y :: ys)))
  | x :: x' :: xs, ys =>
    have ih := liftModel_appendF (x' :: xs) ys
    exact ((liftModel M).map_comp
      (FreeMonoidal.of x ◁ homMk (X := ⟨wordF S (x' :: xs ++ ys)⟩)
        (Y := ⟨(wordF S (x' :: xs)).tensor (wordF S ys)⟩) (appendF (x' :: xs) ys))
      (α_ (FreeMonoidal.of x) (⟨wordF S (x' :: xs)⟩ : (tensorSig S).FreeMonoidal)
        (⟨wordF S ys⟩ : (tensorSig S).FreeMonoidal)).inv).trans
      ((congrArg₂ (· ≫ ·) (FreeMonoidal.lift_map_whiskerLeft _ _ _ _)
        (FreeMonoidal.lift_map_associator_inv _ _ _ _ _)).trans
        (aux_cons_cons (M.obj x) _ (wordIso M.obj (x' :: xs ++ ys)) (wordIso M.obj (x' :: xs))
          (wordIso M.obj ys) (Signature.Model.appendIso M.obj (x' :: xs) ys) ih))

private theorem aux'_nil {A B : D} (w : A ≅ B) :
    (λ_ A).hom = ((Iso.refl (𝟙_ D)).hom ⊗ₘ w.hom) ≫ (λ_ B).symm.inv ≫ w.inv := by
  simp [tensorHom_def]

private theorem aux'_single (X : D) :
    (ρ_ X).hom = ((Iso.refl X).hom ⊗ₘ (Iso.refl (𝟙_ D)).hom) ≫ (ρ_ X).symm.inv ≫ (Iso.refl X).inv := by
  simp

private theorem aux'_cons (X : D) {A B : D} (w : A ≅ B) :
    𝟙 (X ⊗ A) = ((Iso.refl X).hom ⊗ₘ w.hom) ≫ (Iso.refl _).inv ≫ (whiskerLeftIso X w).inv := by
  simp [tensorHom_def]

private theorem aux'_cons_cons (X : D) {A A' B B' C C' : D} (h : B' ⊗ C' ⟶ A') (wA : A' ≅ A)
    (wB : B' ≅ B) (wC : C' ≅ C) (app : A ≅ B ⊗ C)
    (ih : h = (wB.hom ⊗ₘ wC.hom) ≫ app.inv ≫ wA.inv) :
    (α_ X B' C').hom ≫ X ◁ h =
      ((whiskerLeftIso X wB).hom ⊗ₘ wC.hom) ≫ (whiskerLeftIso X app ≪≫ (α_ X B C).symm).inv ≫
        (whiskerLeftIso X wA).inv := by
  subst ih
  simp [tensorHom_def]

/-- The inverse structural comparison is interpreted as `appendIso.inv`. -/
theorem liftModel_appendF' (xs ys : List S.Obj) :
    (liftModel M).map (homMk (X := ⟨(wordF S xs).tensor (wordF S ys)⟩) (Y := ⟨wordF S (xs ++ ys)⟩)
        (appendF' xs ys)) =
      ((wordIso M.obj xs).hom ⊗ₘ (wordIso M.obj ys).hom) ≫
        (Signature.Model.appendIso M.obj xs ys).inv ≫ (wordIso M.obj (xs ++ ys)).inv := by
  match xs, ys with
  | [], ys =>
    exact (FreeMonoidal.lift_map_leftUnitor_hom (X := (⟨wordF S ys⟩ : (tensorSig S).FreeMonoidal))
      _ _).trans (aux'_nil (wordIso M.obj ys))
  | [x], [] =>
    exact (FreeMonoidal.lift_map_rightUnitor_hom (X := (⟨wordF S [x]⟩ : (tensorSig S).FreeMonoidal))
      _ _).trans (aux'_single (M.obj x))
  | [x], y :: ys =>
    exact ((liftModel M).map_id _).trans (aux'_cons (M.obj x) (wordIso M.obj (y :: ys)))
  | x :: x' :: xs, ys =>
    have ih := liftModel_appendF' (x' :: xs) ys
    refine ((liftModel M).map_comp
      (α_ (FreeMonoidal.of x) (⟨wordF S (x' :: xs)⟩ : (tensorSig S).FreeMonoidal)
        (⟨wordF S ys⟩ : (tensorSig S).FreeMonoidal)).hom
      (FreeMonoidal.of (S := tensorSig S) x ◁ homMk
        (X := (⟨wordF S (x' :: xs)⟩ : (tensorSig S).FreeMonoidal) ⊗ ⟨wordF S ys⟩)
        (Y := ⟨wordF S (x' :: xs ++ ys)⟩) (appendF' (x' :: xs) ys))).trans ?_
    refine (congrArg₂ (· ≫ ·) (FreeMonoidal.lift_map_associator_hom M.obj (toInterp M).coupon
          (FreeMonoidal.of x) (⟨wordF S (x' :: xs)⟩ : (tensorSig S).FreeMonoidal)
          (⟨wordF S ys⟩ : (tensorSig S).FreeMonoidal))
        (FreeMonoidal.lift_map_whiskerLeft M.obj (toInterp M).coupon (FreeMonoidal.of x)
          (homMk (X := (⟨wordF S (x' :: xs)⟩ : (tensorSig S).FreeMonoidal) ⊗ ⟨wordF S ys⟩)
            (Y := ⟨wordF S (x' :: xs ++ ys)⟩) (appendF' (x' :: xs) ys)))).trans ?_
    exact aux'_cons_cons (M.obj x) _ (wordIso M.obj (x' :: xs ++ ys)) (wordIso M.obj (x' :: xs))
      (wordIso M.obj ys) (Signature.Model.appendIso M.obj (x' :: xs) ys) ih

omit [MonoidalCategory D] in
private theorem aux_id {A B : D} (w : A ≅ B) : 𝟙 A = w.hom ≫ 𝟙 B ≫ w.inv := by simp

omit [MonoidalCategory D] in
private theorem aux_comp {A B C A' B' C' : D} (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    {f : A ⟶ B} {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'}
    (hf : f = a.hom ≫ f' ≫ b.inv) (hg : g = b.hom ≫ g' ≫ c.inv) :
    f ≫ g = a.hom ≫ (f' ≫ g') ≫ c.inv := by
  subst hf hg; simp

private theorem aux_tensor {A A' B B' X X' Y Y' P P' Q Q' : D}
    (wP : P' ≅ P) (wQ : Q' ≅ Q) (wA : A' ≅ A) (wB : B' ≅ B) (wX : X' ≅ X) (wY : Y' ≅ Y)
    (appS : P ≅ A ⊗ X) (appT : Q ≅ B ⊗ Y)
    {l : P' ⟶ A' ⊗ X'} {f : A' ⟶ B'} {g : X' ⟶ Y'} {r : B' ⊗ Y' ⟶ Q'} {f' : A ⟶ B} {g' : X ⟶ Y}
    (hl : l = wP.hom ≫ appS.hom ≫ (wA.inv ⊗ₘ wX.inv)) (hf : f = wA.hom ≫ f' ≫ wB.inv)
    (hg : g = wX.hom ≫ g' ≫ wY.inv) (hr : r = (wB.hom ⊗ₘ wY.hom) ≫ appT.inv ≫ wQ.inv) :
    l ≫ (f ⊗ₘ g) ≫ r = wP.hom ≫ (appS.hom ≫ (f' ⊗ₘ g') ≫ appT.inv) ≫ wQ.inv := by
  subst hl hf hg hr
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Category.comp_id]

/-- **Evaluation.**  Interpreting a free T0 term through Tau Ceti's free monoidal category is the
T0 interpretation, up to the comparison `wordIso` on the boundary words. -/
theorem liftModel_toFree : {xs ys : List S.Obj} → (e : Free.Hom S xs ys) →
    (liftModel M).map (toFree e) = (wordIso M.obj xs).hom ≫ M.interp e ≫ (wordIso M.obj ys).inv
  | _, _, .id xs => ((liftModel M).map_id _).trans (aux_id (wordIso M.obj xs))
  | _, _, .gen g => FreeMonoidal.lift_map_coupon (S := tensorSig S) M.obj (toInterp M).coupon g
  | _, _, .comp (xs := xs) (ys := ys) (zs := zs) f g =>
    ((liftModel M).map_comp (toFree f) (toFree g)).trans
      (aux_comp (wordIso M.obj xs) (wordIso M.obj ys) (wordIso M.obj zs)
        (liftModel_toFree f) (liftModel_toFree g))
  | _, _, .tensor (xs := xs) (ys := ys) (xs' := xs') (ys' := ys') f g =>
    ((liftModel M).map_comp _ _).trans <| (congrArg (_ ≫ ·) (((liftModel M).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (FreeMonoidal.lift_map_tensorHom _ _ (toFree f) (toFree g)) rfl))).trans
      (aux_tensor (wordIso M.obj (xs ++ xs')) (wordIso M.obj (ys ++ ys')) (wordIso M.obj xs)
        (wordIso M.obj ys) (wordIso M.obj xs') (wordIso M.obj ys')
        (Signature.Model.appendIso M.obj xs xs') (Signature.Model.appendIso M.obj ys ys')
        (liftModel_appendF M xs xs') (liftModel_toFree f) (liftModel_toFree g)
        (liftModel_appendF' M ys ys'))

end Eval

/-! ## Generators and structure (definitional) -/

theorem toFree_gen (g : S.Gen) : toFree (.gen g) = FreeMonoidal.coupon (S := tensorSig S) g := rfl

theorem toFree_id (xs : List S.Obj) : toFree (.id xs) = 𝟙 (⟨wordF S xs⟩ : (tensorSig S).FreeMonoidal) :=
  rfl

theorem toFree_comp {xs ys zs : List S.Obj} (f : Free.Hom S xs ys) (g : Free.Hom S ys zs) :
    toFree (.comp f g) = toFree f ≫ toFree g := rfl

/-! ## Relations and descent

A family of T0 relations becomes a relation on Tau Ceti's free monoidal category; the presented
category records it (no generated axiom), and every model satisfying the relations descends to a
strong monoidal functor out of it. -/

section Descent

universe v u

variable {ι : Type} (rels : ι → Free.Rel S)

/-- The T0 relations as a relation on the free monoidal category of `tensorSig S`. -/
inductive RelOf : HomRel (tensorSig S).FreeMonoidal
  | rel (i : ι) : RelOf (toFree (rels i).lhs) (toFree (rels i).rhs)

/-- The category presented by a T0 signature and relations. -/
abbrev Pres : Type := (tensorSig S).Presented (RelOf rels)

/-- The quotient functor onto the presented category. -/
abbrev quot : (tensorSig S).FreeMonoidal ⥤ Pres rels :=
  TensorSignature.Presented.quotientFunctor (RelOf rels)

/-- The relations hold in the presented category. -/
theorem pres_rel (i : ι) :
    (quot rels).map (toFree (rels i).lhs) = (quot rels).map (toFree (rels i).rhs) :=
  TensorSignature.Presented.sound (.rel i)

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] (M : S.Model D)

omit [MonoidalCategory D] in
private theorem conj_eq {A B A' B' : D} (a : A ≅ A') (b : B ≅ B') {f g : A' ⟶ B'} (e : f = g) :
    a.hom ≫ f ≫ b.inv = a.hom ≫ g ≫ b.inv := by rw [e]

/-- A model satisfying the relations respects them in the free monoidal category. -/
theorem liftModel_respects (h : ∀ i, M.Holds (rels i)) : ∀ ⦃X Y : (tensorSig S).FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄,
    RelOf rels f g → (liftModel M).map f = (liftModel M).map g
  | _, _, _, _, .rel i =>
    (liftModel_toFree M _).trans ((conj_eq _ _ (h i)).trans (liftModel_toFree M _).symm)

/-- **Descent**: the strong monoidal functor out of the presented category determined by a model
satisfying the relations. -/
def descend (h : ∀ i, M.Holds (rels i)) : Pres rels ⥤ D :=
  TensorSignature.Presented.lift (S := tensorSig S) M.obj (toInterp M).coupon (liftModel_respects rels M h)

instance (h : ∀ i, M.Holds (rels i)) : (descend rels M h).Monoidal :=
  inferInstanceAs (TensorSignature.Presented.lift (S := tensorSig S) M.obj (toInterp M).coupon
    (liftModel_respects rels M h)).Monoidal

/-- The descended functor computes the T0 interpretation. -/
theorem descend_toFree (h : ∀ i, M.Holds (rels i)) {xs ys : List S.Obj} (e : Free.Hom S xs ys) :
    (descend rels M h).map ((quot rels).map (toFree e)) =
      (wordIso M.obj xs).hom ≫ M.interp e ≫ (wordIso M.obj ys).inv :=
  liftModel_toFree M e

/-- On generators: the model's generator. -/
theorem descend_gen (h : ∀ i, M.Holds (rels i)) (g : S.Gen) :
    (descend rels M h).map ((quot rels).map (FreeMonoidal.coupon (S := tensorSig S) g)) =
      (wordIso M.obj (S.src g)).hom ≫ M.gen g ≫ (wordIso M.obj (S.tgt g)).inv :=
  descend_toFree rels M h (.gen g)

/-- **Soundness of diagrammatic proofs in the presented category**: an equation between free
terms proved in `Pres rels` holds in every model satisfying the relations. -/
theorem interp_eq_of_pres (h : ∀ i, M.Holds (rels i)) {xs ys : List S.Obj} {a b : Free.Hom S xs ys}
    (e : (quot rels).map (toFree a) = (quot rels).map (toFree b)) : M.interp a = M.interp b := by
  have := (descend_toFree rels M h a).symm.trans
    ((congrArg (descend rels M h).map e).trans (descend_toFree rels M h b))
  exact (Iso.cancel_iso_inv_right _ _ _).1 ((Iso.cancel_iso_hom_left _ _ _).1 this)

end Descent

end Diagram.TauCeti.Bridge
