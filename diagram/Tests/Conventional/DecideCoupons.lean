import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# `decide braided` on atoms of any arity (PLAN §7.2 N5)

Braided words whose atoms have any numbers of input and output wires: multiplications,
comultiplications, units, counits, scalars (`Diagram.Decide.Coupon`).  The atoms with one output
are pushed up and the atoms with one input down through the crossings by naturality; a
refutation compares the two sides as string diagrams of the free symmetric monoidal category.

The first section lists the braided steps of the judging demos (`Tests/Demos/R6.lean`, `R7.lean`,
`Tests/Reproofs/R5TensorAssociativity.lean`): each equation is the side before and after a run
of naturality, hexagon and unit-crossing steps, closed by `decide braided` alone.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v u

namespace Diagram.Tests.DecideCoupons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A B X Y Z W : C}

/-! ## The braided steps of the judging demos -/

/-- R6 `mul_antipode₂`, `← hexagon_forward` then `braiding_naturality_right`: `x₂` crosses
`y₁ ⊗ y₂`, or crosses `y` before `Δ y`. -/
example (A : C) [HopfObj A] :
    Δ[A] ▷ A ⊗≫ A ◁ A ◁ Δ[A] ⊗≫ A ◁ (β_ A A).hom ▷ A ⊗≫ A ◁ A ◁ (β_ A A).hom ≫ A ◁ A ◁ 𝒮[A] ▷ A ≫
      A ◁ A ◁ A ◁ 𝒮[A] ⊗≫ A ◁ μ[A] ▷ A ⊗≫ μ[A] ▷ A ≫ μ[A] =
    Δ[A] ▷ A ⊗≫ A ◁ (β_ A A).hom ≫ A ◁ Δ[A] ▷ A ⊗≫ A ◁ A ◁ 𝒮[A] ▷ A ≫ A ◁ A ◁ A ◁ 𝒮[A] ⊗≫
      A ◁ μ[A] ▷ A ⊗≫ μ[A] ▷ A ≫ μ[A] := by
  diagram conventional using HopfMonoid
    decide braided

/-- R6 `mul_antipode₂`, `← braiding_naturality_right` then `braiding_tensorUnit_right`: the
counit `ε y` absorbs the crossing. -/
example (A : C) [HopfObj A] :
    Δ[A] ▷ A ⊗≫ A ◁ (β_ A A).hom ≫ A ◁ A ◁ 𝒮[A] ≫ A ◁ ε[A] ▷ A ⊗≫ μ[A] =
    Δ[A] ▷ A ⊗≫ A ◁ A ◁ ε[A] ⊗≫ A ◁ 𝒮[A] ≫ μ[A] := by
  diagram conventional using HopfMonoid
    decide braided

/-- R7 `antipode_comul₂`, `← braiding_naturality`, `← hexagon_reverse`,
`← braiding_naturality_left`: `q₂` crosses `p₂ ⊗ q₁`, then `p₂ · S q₁`. -/
example (A : C) [HopfObj A] :
    Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ A ◁ Δ[A] ≫ A ◁ A ◁ (β_ A A).hom ≫
      A ◁ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫ A ◁ (α_ A A A).inv ≫ A ◁ (β_ A A).hom ▷ A ≫ A ◁ (α_ A A A).hom ≫
      (α_ A A (A ⊗ A)).inv ≫ (μ[A] ⊗ₘ μ[A]) =
    Δ[A] ≫ Δ[A] ▷ A ⊗≫ A ◁ A ◁ Δ[A] ≫ A ◁ A ◁ 𝒮[A] ▷ A ≫ A ◁ A ◁ A ◁ 𝒮[A] ⊗≫ A ◁ μ[A] ▷ A ≫
      A ◁ (β_ A A).hom ⊗≫ μ[A] ▷ A := by
  diagram conventional using HopfMonoid
    decide braided

/-- R7 `antipode_comul₂`, `braiding_naturality_left` then `braiding_tensorUnit_left`: the unit
absorbs the crossing. -/
example (A : C) [HopfObj A] :
    Δ[A] ≫ A ◁ Δ[A] ≫ A ◁ A ◁ 𝒮[A] ≫ A ◁ ε[A] ▷ A ≫ A ◁ η[A] ▷ A ≫ A ◁ (β_ A A).hom ⊗≫ μ[A] ▷ A =
    Δ[A] ≫ A ◁ Δ[A] ≫ A ◁ A ◁ 𝒮[A] ≫ A ◁ ε[A] ▷ A ⊗≫ A ◁ A ◁ η[A] ⊗≫ μ[A] ▷ A := by
  diagram conventional using HopfMonoid
    decide braided

open MonObj in
/-- R5 `Mon_tensor_mul_assoc`, with elementary crossings: the multiplications are pushed up through
the middle crossings (`diagram_slide`, `diagram_expand`, `diagram_exchange` in the re-proof), then
associativity of `M` and `N` leaves a braided residual. -/
example (M N : C) [MonObj M] [MonObj N] :
    ((tensorμ M N M N ≫ (μ ⊗ₘ μ)) ▷ (M ⊗ N)) ≫ tensorμ M N M N ≫ (μ ⊗ₘ μ) =
      (α_ (M ⊗ N : C) (M ⊗ N) (M ⊗ N)).hom ≫ ((M ⊗ N : C) ◁ (tensorμ M N M N ≫ (μ ⊗ₘ μ))) ≫
        tensorμ M N M N ≫ (μ ⊗ₘ μ) := by
  diagram conventional using BraidedMonoidal
    lhs normalize braided
    rhs normalize braided
    lhs apply (mul_assoc M)
    lhs apply (mul_assoc N)
    decide braided

open MonObj in
/-- The derived braided module test (`Tests/Reproofs/DerivedBraidedModule.lean`), the morphism law
of `f ⊗ₘ g`: `side normalize braided` slides `f` and `g` up through the middle crossing, which
exposes both multiplicativity laws. -/
example {A B A' B' : C} [MonObj A] [MonObj B] [MonObj A'] [MonObj B'] (f : A ⟶ A') (g : B ⟶ B')
    [IsMonHom f] [IsMonHom g] :
    (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ≫ (f ⊗ₘ g) =
      ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) ≫ tensorμ A' B' A' B' ≫ (μ[A'] ⊗ₘ μ[B']) := by
  diagram conventional using BraidedMonoidal
    rhs normalize braided
    rhs apply ← (IsMonHom.mul_hom f)
    rhs apply ← (IsMonHom.mul_hom g)
    decide braided

/-! ## Multiplications and comultiplications -/

/-- A multiplication passes up through a crossing of its output, which then crosses both
inputs. -/
example (m : X ⊗ Y ⟶ Z) :
    m ▷ W ≫ (β_ Z W).hom = 𝟙 _ ⊗≫ X ◁ (β_ Y W).hom ⊗≫ (β_ X W).hom ▷ Y ⊗≫ W ◁ m := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A comultiplication passes down through a crossing of its input, inverse crossings. -/
example (d : X ⟶ Y ⊗ Z) :
    W ◁ d ≫ (β_ (Y ⊗ Z) W).inv = (β_ X W).inv ≫ d ▷ W := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A full twist of a strand around a multiplication. -/
example (m : X ⊗ Y ⟶ Z) :
    m ▷ W ≫ (β_ Z W).hom ≫ (β_ W Z).hom = ((β_ (X ⊗ Y) W).hom ≫ (β_ W (X ⊗ Y)).hom) ≫ m ▷ W := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A unit absorbs a crossing of its output, on either side. -/
example (u : 𝟙_ C ⟶ X) :
    u ▷ Y ≫ (β_ X Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ u := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A counit absorbs a crossing of its input. -/
example (c : X ⟶ 𝟙_ C) :
    (β_ X Y).inv ≫ c ▷ Y = Y ◁ c ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- Scalars commute with everything, a crossing included. -/
example (s t : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (X ⊗ Y)).inv ≫ s ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom ≫ (β_ X Y).hom ≫ (λ_ (Y ⊗ X)).inv ≫
        t ▷ (Y ⊗ X) ≫ (λ_ (Y ⊗ X)).hom =
      (β_ X Y).hom ≫ (λ_ (Y ⊗ X)).inv ≫ (t ≫ s) ▷ (Y ⊗ X) ≫ (λ_ (Y ⊗ X)).hom := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- `normalize braided` uses the same decision. -/
example (m : X ⊗ Y ⟶ Z) :
    m ▷ W ≫ (β_ Z W).hom = 𝟙 _ ⊗≫ X ◁ (β_ Y W).hom ⊗≫ (β_ X W).hom ▷ Y ⊗≫ W ◁ m := by
  diagram conventional using BraidedMonoidal
    normalize braided

/-! ## Bundles at pairings, copairings and atoms with several inputs and outputs -/

/-- A pairing absorbs a strand crossing its two inputs, from the right. -/
example (e : X ⊗ X ⟶ 𝟙_ C) : (β_ (X ⊗ X) Y).hom ≫ Y ◁ e = e ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A pairing absorbs an inverse crossing of its inputs, from the right. -/
example (e : X ⊗ X ⟶ 𝟙_ C) : (β_ Y (X ⊗ X)).inv ≫ Y ◁ e = e ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A pairing absorbs a strand crossing its two inputs, from the left. -/
example (e : X ⊗ X ⟶ 𝟙_ C) : (β_ Y (X ⊗ X)).hom ≫ e ▷ Y = Y ◁ e ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A copairing absorbs a strand crossing its two outputs, from the right. -/
example (c : 𝟙_ C ⟶ X ⊗ X) : c ▷ Y ≫ (β_ (X ⊗ X) Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ c := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A copairing absorbs an inverse crossing of its outputs, from the left. -/
example (c : 𝟙_ C ⟶ X ⊗ X) : Y ◁ c ≫ (β_ (X ⊗ X) Y).inv = (ρ_ Y).hom ≫ (λ_ Y).inv ≫ c ▷ Y := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- An atom with two inputs and two outputs: a crossing of its output bundle is a crossing of its
input bundle. -/
example (f : X ⊗ X ⟶ Z ⊗ Z) : f ▷ W ≫ (β_ (Z ⊗ Z) W).hom = (β_ (X ⊗ X) W).hom ≫ W ◁ f := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- The same, with an inverse crossing from the left. -/
example (f : X ⊗ X ⟶ Z ⊗ Z) : W ◁ f ≫ (β_ (Z ⊗ Z) W).inv = (β_ (X ⊗ X) W).inv ≫ f ▷ W := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- A full twist of a strand around an atom with two inputs and two outputs. -/
example (f : X ⊗ X ⟶ Z ⊗ Z) :
    f ▷ W ≫ (β_ (Z ⊗ Z) W).hom ≫ (β_ W (Z ⊗ Z)).hom =
      ((β_ (X ⊗ X) W).hom ≫ (β_ W (X ⊗ X)).hom) ≫ f ▷ W := by
  diagram conventional using BraidedMonoidal
    decide braided

/-! ## Braids between the atoms -/

/-- A crossing and its inverse cancel below a multiplication: the braids below the atom are
equal in the braid group (Garside's normal form). -/
example (m : X ⊗ X ⟶ Y) : (β_ X X).hom ≫ (β_ X X).inv ≫ m = m := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- The braid relation with mixed signs, below a three-input atom. -/
example (m : X ⊗ X ⊗ X ⟶ Y) :
    (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ m =
      (α_ X X X).hom ≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫ m := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- Braids between atoms that do not move: each one is decided in its braid group. -/
example (m : X ⊗ X ⊗ X ⟶ Y) (d : Y ⟶ X ⊗ X ⊗ X) :
    (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ m ≫ d ⊗≫
        X ◁ (β_ X X).hom ⊗≫ X ◁ (β_ X X).inv ⊗≫ m =
      (α_ X X X).hom ≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫ m ≫ d ⊗≫ m := by
  diagram conventional using BraidedMonoidal
    decide braided

/-- The atoms are sorted by interchange before the braids are compared: the counit goes first on
both sides. -/
example (m : X ⊗ X ⟶ Y) (c : Z ⟶ 𝟙_ C) :
    c ▷ (X ⊗ X) ≫ (λ_ _).hom ≫ (β_ X X).hom ≫ (β_ X X).inv ≫ m =
      Z ◁ ((β_ X X).inv ≫ (β_ X X).hom) ≫ Z ◁ m ≫ c ▷ Y ≫ (λ_ _).hom := by
  diagram conventional using BraidedMonoidal
    decide braided

/-! ## Refutations and inconclusive answers -/

-- Exchanging the inputs of a multiplication is a different string diagram.
/--
error: diagram [decide/refuted]: the two sides are different string diagrams: read in the free symmetric monoidal category, their strands or their atoms without outputs carry different terms (checked by `Diagram.Decide.Coupon.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 1 atoms
-/
#guard_msgs in
example (m : X ⊗ X ⟶ Y) : (β_ X X).hom ≫ m = m := by
  diagram conventional using BraidedMonoidal
    decide braided

-- Different counits.
/--
error: diagram [decide/refuted]: the two sides are different string diagrams: read in the free symmetric monoidal category, their strands or their atoms without outputs carry different terms (checked by `Diagram.Decide.Coupon.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 2 atoms
-/
#guard_msgs in
example (c c' : X ⟶ 𝟙_ C) : c ▷ X ≫ (λ_ X).hom = X ◁ c' ≫ (ρ_ X).hom := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A crossing and its inverse below a multiplication: the same string diagram, different
-- braidings, separated by the phases of the crossings.
/--
error: diagram [decide/refuted]: the two sides are the same string diagram with different braidings: read in graded modules with the braiding of a bicharacter, their crossings carry different phases (checked by `Diagram.Decide.Coupon.Link.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 1 atoms
-/
#guard_msgs in
example (m : X ⊗ X ⟶ Y) : (β_ X X).hom ≫ m = (β_ X X).inv ≫ m := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A full twist below a multiplication.
/--
error: diagram [decide/refuted]: the two sides are the same string diagram with different braidings: read in graded modules with the braiding of a bicharacter, their crossings carry different phases (checked by `Diagram.Decide.Coupon.Link.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 1 atoms
-/
#guard_msgs in
example (m : X ⊗ Y ⟶ Z) : ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ m = m := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A crossing and its inverse below a pairing: the charges of its inputs add up to zero.
/--
error: diagram [decide/refuted]: the two sides are the same string diagram with different braidings: read in graded modules with the braiding of a bicharacter, their crossings carry different phases (checked by `Diagram.Decide.Coupon.Link.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 1 atoms
-/
#guard_msgs in
example (e : X ⊗ X ⟶ 𝟙_ C) : (β_ X X).hom ≫ e = (β_ X X).inv ≫ e := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A crossing and its inverse above a copairing.
/--
error: diagram [decide/refuted]: the two sides are the same string diagram with different braidings: read in graded modules with the braiding of a bicharacter, their crossings carry different phases (checked by `Diagram.Decide.Coupon.Link.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 1 atoms
-/
#guard_msgs in
example (c : 𝟙_ C ⟶ X ⊗ X) : c ≫ (β_ X X).hom = c ≫ (β_ X X).inv := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A crossing and its inverse below a multiplication, then a counit.
/--
error: diagram [decide/refuted]: the two sides are the same string diagram with different braidings: read in graded modules with the braiding of a bicharacter, their crossings carry different phases (checked by `Diagram.Decide.Coupon.Link.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 2 atoms
-/
#guard_msgs in
example (m : X ⊗ X ⟶ Y) (c : Y ⟶ 𝟙_ C) : (β_ X X).hom ≫ m ≫ c = (β_ X X).inv ≫ m ≫ c := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A strand linked with the circle of a copairing and a pairing.
/--
error: diagram [decide/refuted]: the two sides are the same string diagram with different braidings: read in graded modules with the braiding of a bicharacter, their crossings carry different phases (checked by `Diagram.Decide.Coupon.Link.not_equiv_of_refutes`), so they are not equal in the free braided monoidal category on their 2 atoms
-/
#guard_msgs in
example (c : 𝟙_ C ⟶ X ⊗ X) (e : X ⊗ X ⟶ 𝟙_ C) :
    (λ_ Y).inv ≫ c ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫ X ◁ (β_ Y X).hom ⊗≫ e ▷ Y ≫ (λ_ Y).hom =
      (λ_ Y).inv ≫ c ▷ Y ≫ e ▷ Y ≫ (λ_ Y).hom := by
  diagram conventional using BraidedMonoidal
    decide braided

-- A commutator of pure braids below a three-input atom: the phases do not see it.
/--
error: diagram [unsupported/decide]: no decision in `braided`: after pushing the atoms through the crossings by naturality, the two sides are the same string diagram and their crossings carry the same phases, but their braidings are not matched by interchange and Yang–Baxter moves of one sign, nor braid by braid between their atoms; equality of such braidings is not decided
-/
#guard_msgs in
example (m : X ⊗ X ⊗ X ⟶ Y) :
    (β_ X X).hom ▷ X ≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ≫ X ◁ (β_ X X).hom ⊗≫
      (β_ X X).inv ▷ X ≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ≫ X ◁ (β_ X X).inv ≫ m =
      (α_ X X X).hom ≫ m := by
  diagram conventional using BraidedMonoidal
    decide braided

/--
info: 'Diagram.Decide.Coupon.not_equiv_of_refutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diagram.Decide.Coupon.not_equiv_of_refutes

/--
info: 'Diagram.Decide.Coupon.Link.not_equiv_of_refutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diagram.Decide.Coupon.Link.not_equiv_of_refutes

end Diagram.Tests.DecideCoupons
