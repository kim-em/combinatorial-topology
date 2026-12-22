import Diagram.Tactic.Block
import Diagram.Tactic.Template.Mathlib
import Tests.Template.Telescope

/-!
# The conventional `diagram` block (`docs/Syntax.md`, PLAN §8.2 C3)

* The C3 smoke test, verbatim: `diagram conventional using LaxTensor F` / `lhs slide f g at
  (mu F X' Y')` / `close`, with the test template `LaxTensor` (`Tests.Template.Telescope`), and
  the same with the registry's `LaxMonoidalFunctor` (generator `μ`, law `μ_natural`).
* Every command: `select`, `apply` (law of the template by name, `←`, ordinary rule terms, layer
  ranges, pattern selectors with `#k`, the selection, pattern-directed), `exchange`, `slide`, on
  either side, and `close`.
* The R3 convolution branches (`Tests.Template.DiagramRw`) rewritten as blocks.
* The proof term is the C2 one: the block and the layer tactics give the same kind of term, and
  only standard axioms.
* Rejections with the codes of `docs/Syntax.md` §4.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v₁ v₂ u₁ u₂

namespace Diagram.Tests.Template.Block

open Diagram.Tests.Template

section Lax

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-! ## C3, first smoke test -/

/-- PLAN §8.2 C3, verbatim. -/
theorem c3 (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F X' Y')
    close

/-- info: 'Diagram.Tests.Template.Block.c3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c3

/-- The same with the registry's template for `Functor.LaxMonoidal` (law `μ_natural`), the side
defaulted, and the atom named by an ordinary term (`μ` is the monoid notation here). -/
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxMonoidalFunctor F
    slide f g at (Functor.LaxMonoidal.μ F X' Y')
    close

/-- The law by name at a layer range (the `diagram_rw lhs [LaxTensor.slide] at 1 3` of
`Tests.Template.Telescope`), and by a selection. -/
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    lhs apply slide at 1..3
    close

example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    select 1..3
    apply slide
    close

/-- The reverse direction, on the right-hand side. -/
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    rhs apply ← slide
    close

/-- Two functors: the slide happens at the atom that is named, and `#k` picks among equal
patterns. -/
example (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') (h : F.obj (X' ⊗ Y') ⟶ G.obj X ⊗ G.obj Y) :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' ≫ h ≫ Functor.LaxMonoidal.μ G X Y =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) ≫ h ≫ Functor.LaxMonoidal.μ G X Y := by
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F _ _)
    close

example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : F.obj (X' ⊗ Y') ⟶ F.obj X ⊗ F.obj Y) :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' ≫ h ≫ Functor.LaxMonoidal.μ F X Y =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) ≫ h ≫ Functor.LaxMonoidal.μ F X Y := by
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F _ _) #1
    close

/-! ## Rejections -/

/--
error: diagram [select/ambiguous]: pattern mu F _ _ matches 2 times (layers 3, 5); add #k to choose
-/
#guard_msgs in
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : F.obj (X' ⊗ Y') ⟶ F.obj X ⊗ F.obj Y) :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' ≫ h ≫ Functor.LaxMonoidal.μ F X Y =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) ≫ h ≫ Functor.LaxMonoidal.μ F X Y := by
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F _ _)
    close

/-- error: diagram [select/out-of-range]: layer range 2..4 out of bounds (3 layers on lhs) -/
#guard_msgs in
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    lhs apply slide at 2..4
    close

/-- error: diagram [unsupported/open-block]: a conventional block ends with `close` or `normalize <profile>` -/
#guard_msgs in
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F X' Y')

/-- error: diagram [select/no-match]: `NoSuchTemplate` is not a registered template -/
#guard_msgs in
example (F : C ⥤ D) [F.LaxMonoidal] {X Y : C} :
    Functor.LaxMonoidal.μ F X Y = Functor.LaxMonoidal.μ F X Y := by
  diagram conventional using NoSuchTemplate F
    close

/--
error: diagram [goal/not-equation]: the goal is not an equation of morphisms: True
-/
#guard_msgs in
example : True := by
  diagram conventional using LaxTensor
    close

set_option linter.unusedVariables false in
/-- `slide` names the morphisms that move: a morphism the law does not move is rejected. -/
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (k : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  fail_if_success
    diagram conventional using LaxTensor F
      lhs slide f k at (mu F X' Y')
      close
  exact c3 F f g

end Lax

/-! ## R3 as blocks -/

section Hopf

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- Left convolution branch of R3 (`Tests.Template.DiagramRw.hom_antipode_left`): rules of
other templates are ordinary terms; `antipode_left` is the block template's own law. -/
theorem hom_antipode_left {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram conventional using HopfMonoid
    lhs exchange at 3..4                    -- Δ, f ▷ A, B ◁ f, 𝒮 ▷ B, μ
    lhs apply ← BimonHom.hom_comul at 1..3  -- f, Δ, 𝒮 ▷ B, μ
    lhs apply antipode_left at 2..4         -- f, ε, η
    lhs apply BimonHom.hom_counit           -- ε, η
    close

/-- Right convolution branch, with a pattern selector and a selection. -/
theorem hom_antipode_right {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  diagram conventional using HopfMonoid
    lhs exchange at 2                       -- Δ, A ◁ 𝒮, f ▷ A, B ◁ f, μ
    lhs select 3..5
    lhs apply ← (BimonHom.mul_hom f)        -- Δ, A ◁ 𝒮, μ, f
    lhs apply antipode_right at 1..3        -- ε, η, f
    lhs apply BimonHom.one_hom at (η ≫ f)    -- ε, η
    close

/--
info: 'Diagram.Tests.Template.Block.hom_antipode_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms hom_antipode_right

/-- error: diagram [select/no-match]: `exchange` needs two adjacent layers, not 1..3 -/
#guard_msgs in
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  diagram conventional using HopfMonoid
    lhs exchange at 1..3
    close

/--
error: diagram [rule/unlicensed]: sliding through Δ requires a naturality law for `CategoryTheory.ComonObj.comul`, which `Diagram.Templates.MonoidObject` does not provide
-/
#guard_msgs in
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  diagram conventional using MonoidObject
    lhs slide f at 1
    close

/-! ## Occurrence tie-break `apply r #k` (interface request D1-2)

In R6's `mul_antipode₂`, after `mul_assoc_flip` the source `μ ▷ A ≫ μ` of `mul_assoc` occurs
twice: at the non-consecutive layers `{4, 8}` (exposable by interchanges) and at `8..9`.  The
first is meant; a bare `apply` is ambiguous. -/

/-- The goal of `mul_antipode₂` after its first move. -/
abbrev MulAntipode₂ (A : C) [HopfObj A] : Prop :=
    (Δ[A] ⊗ₘ Δ[A]) ≫ (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ (β_ A A).hom ▷ A ≫
      (α_ A (A ⊗ A) A).inv ≫ (α_ A A A).inv ▷ A ≫ μ[A] ▷ A ▷ A ≫ (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫ A ◁ (𝒮[A] ⊗ₘ 𝒮[A]) ≫ A ◁ μ[A] ≫ μ[A] =
    (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom ≫ η[A]

/-- `#1` is the occurrence `{4, 8}`; the proof then runs to `close`. -/
example (A : C) [HopfObj A] : MulAntipode₂ A := by
  unfold MulAntipode₂
  diagram conventional using HopfMonoid
    lhs apply (MonObj.mul_assoc_flip A)
    lhs apply (MonObj.mul_assoc A) #1
    lhs apply ← (BraidedCategory.hexagon_forward A A A)
    lhs apply (BraidedCategory.braiding_naturality_right)
    lhs apply (HopfObj.antipode_right A)
    lhs apply (MonObj.mul_one A)
    lhs apply ← (BraidedCategory.braiding_naturality_right)
    lhs apply braiding_tensorUnit_right
    lhs apply (HopfObj.antipode_right A)
    close

/--
error: diagram [select/ambiguous]: pattern μ ▷ A ≫ μ matches 2 times (layers {4, 8}, 8..9); add #k to choose
-/
#guard_msgs in
example (A : C) [HopfObj A] : MulAntipode₂ A := by
  unfold MulAntipode₂
  diagram conventional using HopfMonoid
    lhs apply (MonObj.mul_assoc_flip A)
    lhs apply (MonObj.mul_assoc A)
    close

/-- error: diagram [select/out-of-range]: (MonObj.mul_assoc A) has no occurrence #3 (2 occurrences on lhs) -/
#guard_msgs in
example (A : C) [HopfObj A] : MulAntipode₂ A := by
  unfold MulAntipode₂
  diagram conventional using HopfMonoid
    lhs apply (MonObj.mul_assoc_flip A)
    lhs apply (MonObj.mul_assoc A) #3
    close

/--
error: diagram [unsupported/occurrence]: `apply r #k` with a selection is not supported in conventional mode yet; the selection already fixes the occurrence
-/
#guard_msgs in
example (A : C) [HopfObj A] : MulAntipode₂ A := by
  unfold MulAntipode₂
  diagram conventional using HopfMonoid
    lhs apply (MonObj.mul_assoc_flip A) #1 at 8..9
    close

/-- `#2` picks `8..9`, the other occurrence: it undoes the first move, and the antipode can then
not be exposed (the wrong occurrence is a checked, located failure). -/
example (A : C) [HopfObj A] : MulAntipode₂ A := by
  unfold MulAntipode₂
  fail_if_success
    diagram conventional using HopfMonoid
      lhs apply (MonObj.mul_assoc_flip A)
      lhs apply (MonObj.mul_assoc A) #2
      lhs apply ← (BraidedCategory.hexagon_forward A A A)
      lhs apply (BraidedCategory.braiding_naturality_right)
      lhs apply (HopfObj.antipode_right A)
      close
  exact HopfObj.mul_antipode₂ A

end Hopf

end Diagram.Tests.Template.Block
