import Diagram.Tactic.Select
import Diagram.Tactic.Template.Breadth
import DiagramTauCeti.Presentation

/-!
# Braided and rigid presentations as templates

The same `diagram_presentation` command for the two other rows of Tau Ceti's presentations:

* **braided** (`TensorSignature.PresentedBraided`): a commutative monoid, presented in the free
  *braided* (not symmetric) monoidal category.  The inverse crossing also commutes with the
  multiplication; the proof uses the relation backwards and cancels a crossing against its
  inverse.  Evaluated in any braided category.
* **rigid** (`DualitySignature.PresentedRigid`): an involution `f ≫ f = 𝟙`, presented in the
  free rigid category.  Its mate is again an involution: a snake straightens the two mates into
  the mate of `f ≫ f`, the relation applies under the cup and cap, and a second snake closes.
  Rotation by the rigid structure needs no pivotal structure here (the mate lives on `Xᘁ`).
  Evaluated in any rigid category.
-/

open CategoryTheory MonoidalCategory TauCeti TauCeti.TensorSignature TauCeti.DualitySignature
open Diagram.Templates

namespace Diagram.TauCeti.Examples

/-! ## Braided: a commutative monoid -/

/-- The coupons of the monoid signature. -/
inductive MonCoupon
  | mul | unit

/-- The monoid signature: `mul : A ⊗ A ⟶ A`, `unit : 𝟙 ⟶ A`. -/
abbrev MonSig : TensorSignature.{0, 0} where
  Obj := Unit
  Coupon := MonCoupon
  src | .mul => (FreeMonoidalCategory.of ()).tensor (.of ()) | .unit => .unit
  tgt | .mul => .of () | .unit => .of ()

namespace MonSig

/-- The generating object of the free braided category. -/
abbrev A : MonSig.FreeBraided := FreeBraided.of ()
/-- Multiplication. -/
abbrev μ : A ⊗ A ⟶ A := FreeBraided.coupon (S := MonSig) .mul
/-- Unit. -/
abbrev η : 𝟙_ _ ⟶ A := FreeBraided.coupon (S := MonSig) .unit

end MonSig

open MonSig in
/-- Commutative monoid axioms in the free braided monoidal category. -/
inductive CommRel : HomRel MonSig.FreeBraided
  | assoc : CommRel (μ ▷ A ≫ μ) ((α_ A A A).hom ≫ A ◁ μ ≫ μ)
  | one_mul : CommRel (η ▷ A ≫ μ) (λ_ A).hom
  | mul_one : CommRel (A ◁ η ≫ μ) (ρ_ A).hom
  | comm : CommRel ((β_ A A).hom ≫ μ) μ

/-- The free braided commutative monoid as a template. -/
diagram_presentation CommMon for MonSig CommRel

/-- The generating object. -/
abbrev M : MonSig.PresentedBraided CommRel := CommMon.obj ()

/-- The inverse crossing also commutes with the multiplication (no symmetry is assumed). -/
theorem braiding_inv_mul : (β_ M M).inv ≫ CommMon.mul = CommMon.mul := by
  diagram_rw lhs [← CommMon.comm] at 2 2    -- β⁻¹, β, mul
  diagram_rw lhs [Iso.inv_hom_id] at 1 2    -- mul
  diagram_close

/-- In any braided category, an interpretation of the commutative monoid relations commutes
with the inverse braiding. -/
theorem braiding_inv_mul_eval {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (I : Interpretation MonSig D) (hI : Interpretation.braidedRelations CommRel D I) :
    (β_ (I.obj ()) (I.obj ())).inv ≫ I.coupon .mul = I.coupon .mul := by
  presentation_transport braiding_inv_mul using
    PresentedBraided.lift I.obj I.coupon ((Interpretation.braidedRelations_iff CommRel D I).1 hI)

/-- The presentation is braided, not symmetric: two equal crossings do not cancel, and the
relation only applies to a crossing directly below the multiplication. -/
example : (β_ M M).hom ≫ (β_ M M).hom = (β_ M M).hom ≫ (β_ M M).hom := by
  fail_if_success diagram_rw lhs [Iso.hom_inv_id] at 1 2
  fail_if_success diagram_rw lhs [CommMon.comm]
  rfl

/-! ## Rigid: an involution and its mate -/

/-- The single coupon `f : X ⟶ X`. -/
inductive InvCoupon
  | f

/-- One generating object and one endomorphism, in a duality signature. -/
abbrev InvSig : DualitySignature.{0, 0} where
  Obj := Unit
  Coupon := InvCoupon
  src | .f => .of ()
  tgt | .f => .of ()

namespace InvSig

/-- The generating object of the free rigid category. -/
abbrev X : InvSig.FreeRigid := FreeRigid.of ()
/-- The endomorphism. -/
abbrev f : X ⟶ X := FreeRigid.coupon (S := InvSig) .f

end InvSig

open InvSig in
/-- `f` is an involution. -/
inductive InvRel : HomRel InvSig.FreeRigid
  | invol : InvRel (f ≫ f) (𝟙 X)

/-- The free rigid category on an involution, as a template. -/
diagram_presentation Invol for InvSig InvRel

/-- The generating object. -/
abbrev X : InvSig.PresentedRigid InvRel := Invol.obj ()

/-- The mate of an involution is an involution. -/
theorem mate_invol : (Invol.f)ᘁ ≫ (Invol.f)ᘁ = 𝟙 (Xᘁ) := by
  dsimp only [rightAdjointMate]
  diagram_rw lhs [RigidPairing.snake_left]   -- the snake between the two mates
  diagram_rw lhs [Invol.invol]               -- f ≫ f under the cup and the cap
  diagram_rw lhs [RigidPairing.snake_right]
  diagram_close

/-- In any rigid category, the mate of an interpreted involution is an involution. -/
theorem mate_invol_eval {D : Type*} [Category D] [MonoidalCategory D] [RigidCategory D]
    (I : DualitySignature.Interpretation InvSig D)
    (hI : DualitySignature.Interpretation.rigidRelations InvRel D I) :
    (I.coupon .f)ᘁ ≫ (I.coupon .f)ᘁ = 𝟙 ((I.obj ())ᘁ) := by
  presentation_transport mate_invol using
    PresentedRigid.lift I.obj I.coupon
      ((DualitySignature.Interpretation.rigidRelations_iff InvRel D I).1 hI)

end Diagram.TauCeti.Examples
