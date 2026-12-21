import Diagram.Tactic.Select
import Diagram.Tactic.Template.Palette
import DiagramTauCeti.Presentation

/-!
# End to end: the Frobenius presentation, a free proof, and its evaluation in every model

1. **Presentation (Tau Ceti data).**  `FrobSig` is a `TauCeti.TensorSignature` with one
   generating object and four coupons (multiplication, unit, comultiplication, counit), and
   `FrobRel : HomRel FrobSig.FreeMonoidal` lists the Frobenius monoid axioms as equations in Tau
   Ceti's free monoidal category.
2. **Template.**  `diagram_presentation Frob for FrobSig FrobRel` makes the presented category
   `FrobSig.Presented FrobRel` editable: the coupons are the generators `Frob.mul`, …, the
   relations are the laws `Frob.assoc`, … (theorems, from `Presented.sound`).
3. **Diagrammatic proofs in the free category.**  The snake equations (a Frobenius monoid is
   self-dual) and spider fusion, by `diagram_rw` with the presentation's laws.  These are
   statements about Tau Ceti's presented category, i.e. consequences of the relations alone.
4. **Evaluation.**  For *any* monoidal category `D` and *any* `I : Interpretation FrobSig D`
   satisfying the relations, `Presented.lift` carries the free proofs to equations between the
   interpreted coupons in `D` (`presentation_transport`).  No Frobenius structure on `D` is
   assumed beyond `I`'s relations, and none is defined in Mathlib.
-/

open CategoryTheory MonoidalCategory TauCeti TauCeti.TensorSignature

namespace Diagram.TauCeti.Examples

/-- The coupons of the Frobenius signature. -/
inductive FrobCoupon
  | mul | unit | comul | counit

/-- The Frobenius signature: one colour, a merge `mul : A ⊗ A ⟶ A`, a nullary `unit : 𝟙 ⟶ A`,
a split `comul : A ⟶ A ⊗ A` and `counit : A ⟶ 𝟙`. -/
abbrev FrobSig : TensorSignature.{0, 0} where
  Obj := Unit
  Coupon := FrobCoupon
  src
    | .mul => (FreeMonoidalCategory.of ()).tensor (.of ()) | .unit => .unit
    | .comul => .of () | .counit => .of ()
  tgt
    | .mul => .of () | .unit => .of ()
    | .comul => (FreeMonoidalCategory.of ()).tensor (.of ()) | .counit => .unit

namespace FrobSig

/-- The generating object, in the free monoidal category. -/
abbrev A : FrobSig.FreeMonoidal := FreeMonoidal.of ()
/-- Multiplication, in the free monoidal category. -/
abbrev μ : A ⊗ A ⟶ A := FreeMonoidal.coupon (S := FrobSig) .mul
/-- Unit. -/
abbrev η : 𝟙_ _ ⟶ A := FreeMonoidal.coupon (S := FrobSig) .unit
/-- Comultiplication. -/
abbrev Δ : A ⟶ A ⊗ A := FreeMonoidal.coupon (S := FrobSig) .comul
/-- Counit. -/
abbrev ε : A ⟶ 𝟙_ _ := FreeMonoidal.coupon (S := FrobSig) .counit

end FrobSig

open FrobSig in
/-- The Frobenius monoid axioms, as equations in Tau Ceti's free monoidal category. -/
inductive FrobRel : HomRel FrobSig.FreeMonoidal
  | assoc : FrobRel (μ ▷ A ≫ μ) ((α_ A A A).hom ≫ A ◁ μ ≫ μ)
  | one_mul : FrobRel (η ▷ A ≫ μ) (λ_ A).hom
  | mul_one : FrobRel (A ◁ η ≫ μ) (ρ_ A).hom
  | coassoc : FrobRel (Δ ≫ Δ ▷ A) (Δ ≫ A ◁ Δ ≫ (α_ A A A).inv)
  | counit_comul : FrobRel (Δ ≫ ε ▷ A) (λ_ A).inv
  | comul_counit : FrobRel (Δ ≫ A ◁ ε) (ρ_ A).inv
  | frobenius_left : FrobRel (Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ) (μ ≫ Δ)
  | frobenius_right : FrobRel (A ◁ Δ ≫ (α_ A A A).inv ≫ μ ▷ A) (μ ≫ Δ)

/-- The free Frobenius monoid as a diagram template. -/
diagram_presentation Frob for FrobSig FrobRel

/-! ## The template -/

/--
info: template Diagram.TauCeti.Examples.Frob (schema 1, version 1)
binding: none
parents: []
uses: []
telescope:
  ⏎
generators:
  mul : [Frob.obj (), Frob.obj ()] → [Frob.obj ()] [merge]
  unit : [] → [Frob.obj ()] [unit]
  comul : [Frob.obj ()] → [Frob.obj (), Frob.obj ()] [split]
  counit : [Frob.obj ()] → [] [counit]
laws:
  assoc ↔ : [mul] ⟶ [mul]
  one_mul ↔ : [unit, mul] ⟶ []
  mul_one ↔ : [unit, mul] ⟶ []
  coassoc ↔ : [comul] ⟶ [comul]
  counit_comul ↔ : [comul, counit] ⟶ []
  comul_counit ↔ : [comul, counit] ⟶ []
  frobenius_left ↔ : [comul, mul] ⟶ [mul, comul]
  frobenius_right ↔ : [comul, mul] ⟶ [mul, comul]
-/
#guard_msgs in
#diagram_template Frob

/-- The generating object of the presented category. -/
abbrev A : FrobSig.Presented FrobRel := Frob.obj ()

example : Frob.mul = (Presented.quotientFunctor FrobRel).map FrobSig.μ := rfl
example : (Frob.mul : A ⊗ A ⟶ A) = Frob.mul := rfl

/-! ## Diagrammatic proofs in the free (presented) category -/

/-- Self-duality: the cup `η ≫ Δ` and the cap `μ ≫ ε` satisfy the first snake equation. -/
theorem snake_left :
    (Frob.unit ≫ Frob.comul) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (Frob.mul ≫ Frob.counit) =
      (λ_ A).hom ≫ (ρ_ A).inv := by
  diagram_rw lhs [Frob.frobenius_left]   -- unit ▷ A, mul, comul, A ◁ counit
  diagram_rw lhs [Frob.one_mul]          -- comul, A ◁ counit
  diagram_rw lhs [Frob.comul_counit]
  diagram_close

/-- The second snake equation. -/
theorem snake_right :
    A ◁ (Frob.unit ≫ Frob.comul) ≫ (α_ A A A).inv ≫ (Frob.mul ≫ Frob.counit) ▷ A =
      (ρ_ A).hom ≫ (λ_ A).inv := by
  diagram_rw lhs [Frob.frobenius_right]
  diagram_rw lhs [Frob.mul_one]
  diagram_rw lhs [Frob.counit_comul]
  diagram_close

/-- Spider fusion: two spiders joined along one leg fuse. -/
theorem spider_fusion :
    (Frob.mul ≫ Frob.comul) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (Frob.mul ≫ Frob.comul) =
      (α_ A A A).hom ≫ A ◁ Frob.mul ≫ Frob.mul ≫ Frob.comul ≫ A ◁ Frob.comul := by
  diagram_rw lhs [Frob.frobenius_left]
  diagram_rw lhs [Frob.assoc]
  diagram_close

/-! ## Evaluation in an arbitrary model

An interpretation of `FrobSig` in `D` is an object `I.obj ()` and four morphisms `I.coupon c`;
`Interpretation.monoidalRelations FrobRel D I` says that they satisfy the Frobenius axioms.  The
free proofs above transport along `Presented.lift`. -/

section Models

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] (I : Interpretation FrobSig D)

/-- The interpretation functor of a model of the presentation. -/
noncomputable abbrev eval (hI : Interpretation.monoidalRelations FrobRel D I) : FrobSig.Presented FrobRel ⥤ D :=
  Presented.lift I.obj I.coupon ((Interpretation.monoidalRelations_iff FrobRel D I).1 hI)

/-- The snake equation in every model, obtained from the free proof `snake_left`. -/
theorem snake_left_eval (hI : Interpretation.monoidalRelations FrobRel D I) :
    (I.coupon .unit ≫ I.coupon .comul) ▷ I.obj () ≫ (α_ _ _ _).hom ≫
        I.obj () ◁ (I.coupon .mul ≫ I.coupon .counit) =
      (λ_ (I.obj ())).hom ≫ (ρ_ (I.obj ())).inv := by
  presentation_transport snake_left using eval I hI

/-- Spider fusion in every model. -/
theorem spider_fusion_eval (hI : Interpretation.monoidalRelations FrobRel D I) :
    (I.coupon .mul ≫ I.coupon .comul) ▷ I.obj () ≫ (α_ _ _ _).hom ≫
        I.obj () ◁ (I.coupon .mul ≫ I.coupon .comul) =
      (α_ _ _ _).hom ≫ I.obj () ◁ I.coupon .mul ≫ I.coupon .mul ≫ I.coupon .comul ≫
        I.obj () ◁ I.coupon .comul := by
  presentation_transport spider_fusion using eval I hI

end Models

/-! ## Negative tests and the palette -/

/-- The free category has no relation beyond `FrobRel`: in particular no "special" law
`Δ ≫ μ = 𝟙`, and `diagram_rw` refuses a rule whose source does not occur. -/
example : Frob.comul ≫ Frob.mul = Frob.comul ≫ Frob.mul := by
  fail_if_success diagram_rw lhs [Frob.frobenius_left]
  rfl

set_option linter.unusedTactic false in
/-- The palette offers the presentation's relations at a selection. -/
example : Frob.comul ▷ A ≫ (α_ A A A).hom ≫ A ◁ Frob.mul = Frob.mul ≫ Frob.comul := by
  run_tac do
    let p ← Diagram.Tactic.Template.paletteAt (← Lean.Elab.Tactic.getMainGoal) false 1 2
    unless p.entries.any (·.decl == ``Frob.frobenius_left) do throwError "palette misses the law"
  diagram_rw lhs [Frob.frobenius_left] at 1 2
  diagram_close

end Diagram.TauCeti.Examples

/-! ## Rejections -/

namespace Diagram.TauCeti.Examples.Rejections

/-- A one-constructor coupon type. -/
inductive Unit2 | a

/-- A second signature, with a different coupon type. -/
abbrev OtherSig : TensorSignature.{0, 0} where
  Obj := Unit
  Coupon := Unit2
  src _ := .of ()
  tgt _ := .of ()

-- The relations must live on the free category of the given signature.
/--
error: diagram_presentation: `FrobRel` is a relation on the free category of
  FrobSig
-/
#guard_msgs in
diagram_presentation Bad for OtherSig FrobRel

-- A relation that is not an inductive family (here an anonymous `fun`) is refused.
/--
error: diagram_presentation: the relations must have type `HomRel C`, not
  (x x_1 : FrobSig.FreeMonoidal) → (x ⟶ x_1) → (x ⟶ x_1) → Prop
-/
#guard_msgs in
diagram_presentation Bad' for FrobSig (fun _ _ _ _ => False : HomRel FrobSig.FreeMonoidal)

end Diagram.TauCeti.Examples.Rejections
