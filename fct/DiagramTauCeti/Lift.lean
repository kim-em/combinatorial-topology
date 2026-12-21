module

public import TauCeti.CategoryTheory.Monoidal.Presentation.Interpretation

/-!
# Strictness of `Presented.lift` (candidate Tau Ceti lemmas)

Tau Ceti's braided and rigid presentations (`PresentedBraided.lift_map_whiskerLeft`,
`PresentedRigid.lift_map_whiskerLeft`, …) state that the descended interpretation functor is
strict on whiskerings, tensor products and structure isomorphisms.  The plain monoidal
`TensorSignature.Presented.lift` at our Tau Ceti pin (`234714a1a48`) only has `lift_obj`,
`lift_map` (on classes `(quotientFunctor R).map f`) and the identity comparison maps.  We prove
the missing strictness rules here, with the same names, statements and proofs as the braided row,
so that the three rows of presentations have the same evaluation API.

`presentation_transport` does not need them: it evaluates by definitional unfolding, which works
in non-`module` files.  They are what a rewriting-based evaluation needs, e.g. inside a Lean
`module`, where `FreeMonoidal.liftMap` is not exposed.  They are proposed upstream in
`fct/docs-notes/TC-adapters.md` §4; when they land, delete this file.
-/

public section

universe u v u' v'

open CategoryTheory MonoidalCategory

namespace TauCeti.TensorSignature.Presented

variable {S : TensorSignature.{u, v}} {R : HomRel S.FreeMonoidal}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon,
    FreeMonoidalCategory.projectObj fo (S.src g) ⟶ FreeMonoidalCategory.projectObj fo (S.tgt g))
  (h : ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
    (FreeMonoidal.lift fo fc).map f = (FreeMonoidal.lift fo fc).map g)

/-- `lift fo fc h` preserves tensor products of objects strictly. -/
@[simp]
theorem lift_obj_tensor (X Y : S.Presented R) :
    (lift fo fc h).obj (X ⊗ Y) = (lift fo fc h).obj X ⊗ (lift fo fc h).obj Y :=
  rfl

/-- `lift fo fc h` preserves the tensor unit strictly. -/
@[simp]
theorem lift_obj_tensorUnit : (lift fo fc h).obj (𝟙_ (S.Presented R)) = 𝟙_ D :=
  rfl

/-- `lift fo fc h` sends the class of a generating object to its interpretation. -/
@[simp]
theorem lift_obj_of (a : S.Obj) :
    (lift fo fc h).obj ((quotientFunctor R).obj (FreeMonoidal.of a)) = fo a :=
  rfl

/-- `lift fo fc h` sends the class of a coupon to its interpretation. -/
@[simp]
theorem lift_map_coupon (g : S.Coupon) :
    (lift fo fc h).map ((quotientFunctor R).map (FreeMonoidal.coupon g)) = fc g :=
  (lift_map fo fc h _).trans (FreeMonoidal.lift_map_coupon fo fc g)

/-- `lift fo fc h` preserves left whiskering strictly. -/
@[simp]
theorem lift_map_whiskerLeft (X : S.Presented R) {Y₁ Y₂ : S.Presented R} (f : Y₁ ⟶ Y₂) :
    (lift fo fc h).map (X ◁ f) = (lift fo fc h).obj X ◁ (lift fo fc h).map f := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact FreeMonoidal.lift_map_whiskerLeft fo fc X.as f

/-- `lift fo fc h` preserves right whiskering strictly. -/
@[simp]
theorem lift_map_whiskerRight {X₁ X₂ : S.Presented R} (f : X₁ ⟶ X₂) (Y : S.Presented R) :
    (lift fo fc h).map (f ▷ Y) = (lift fo fc h).map f ▷ (lift fo fc h).obj Y := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact FreeMonoidal.lift_map_whiskerRight fo fc f Y.as

/-- `lift fo fc h` preserves tensor products of morphisms strictly. -/
@[simp]
theorem lift_map_tensorHom {X₁ Y₁ X₂ Y₂ : S.Presented R} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (lift fo fc h).map (f ⊗ₘ g) = (lift fo fc h).map f ⊗ₘ (lift fo fc h).map g := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  obtain ⟨g, rfl⟩ := (quotientFunctor R).map_surjective g
  exact (congrArg (lift fo fc h).map (CategoryTheory.Quotient.map_tensorHom_map f g)).trans
    (FreeMonoidal.lift_map_tensorHom fo fc f g)

/-- `lift fo fc h` sends the forward associator to the forward associator of `D`. -/
@[simp]
theorem lift_map_associator_hom (X Y Z : S.Presented R) :
    (lift fo fc h).map (α_ X Y Z).hom =
      (α_ ((lift fo fc h).obj X) ((lift fo fc h).obj Y) ((lift fo fc h).obj Z)).hom :=
  FreeMonoidal.lift_map_associator_hom fo fc X.as Y.as Z.as

/-- `lift fo fc h` sends the inverse associator to the inverse associator of `D`. -/
@[simp]
theorem lift_map_associator_inv (X Y Z : S.Presented R) :
    (lift fo fc h).map (α_ X Y Z).inv =
      (α_ ((lift fo fc h).obj X) ((lift fo fc h).obj Y) ((lift fo fc h).obj Z)).inv :=
  FreeMonoidal.lift_map_associator_inv fo fc X.as Y.as Z.as

/- The unitor lemmas are not `@[simp]`, matching `FreeMonoidal.lift`. -/

/-- `lift fo fc h` sends the forward left unitor to the forward left unitor of `D`. -/
theorem lift_map_leftUnitor_hom (X : S.Presented R) :
    (lift fo fc h).map (λ_ X).hom = (λ_ ((lift fo fc h).obj X)).hom :=
  FreeMonoidal.lift_map_leftUnitor_hom fo fc X.as

/-- `lift fo fc h` sends the inverse left unitor to the inverse left unitor of `D`. -/
theorem lift_map_leftUnitor_inv (X : S.Presented R) :
    (lift fo fc h).map (λ_ X).inv = (λ_ ((lift fo fc h).obj X)).inv :=
  FreeMonoidal.lift_map_leftUnitor_inv fo fc X.as

/-- `lift fo fc h` sends the forward right unitor to the forward right unitor of `D`. -/
theorem lift_map_rightUnitor_hom (X : S.Presented R) :
    (lift fo fc h).map (ρ_ X).hom = (ρ_ ((lift fo fc h).obj X)).hom :=
  FreeMonoidal.lift_map_rightUnitor_hom fo fc X.as

/-- `lift fo fc h` sends the inverse right unitor to the inverse right unitor of `D`. -/
theorem lift_map_rightUnitor_inv (X : S.Presented R) :
    (lift fo fc h).map (ρ_ X).inv = (ρ_ ((lift fo fc h).obj X)).inv :=
  FreeMonoidal.lift_map_rightUnitor_inv fo fc X.as

end TauCeti.TensorSignature.Presented
