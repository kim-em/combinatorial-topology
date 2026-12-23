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
* The block commands of PLAN §8.4 / C3 (`insert`, `insert_unit`, `fold`, `reassociate`, `whisker`,
  `focus`, `slice`, `convolution inverses`), each with its rejections.
* A self-action goal written with `⊗`: `apply (ModObj.one_smul X)` in a monoidal block, and the
  coherence step next to `γ` that the kernel used to reject.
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

/--
error: diagram [unsupported/open-block]: a conventional block ends with `close`, `normalize <profile>`, `decide` or `convolution inverses`
-/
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

/-! ## Block commands of PLAN §8.4 / C3: `insert`, `insert_unit`, `fold`, `reassociate`,
`whisker`, `focus`, `slice`, `convolution inverses` -/

section Commands

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- `insert` above and below a named layer: the antipode uniqueness argument as one block. -/
theorem insert_antipode_unique {A : C} [BimonObj A] (S T : A ⟶ A)
    (hS : Δ[A] ≫ S ▷ A ≫ μ[A] = ε[A] ≫ η[A]) (hT : Δ[A] ≫ A ◁ T ≫ μ[A] = ε[A] ≫ η[A]) :
    S = T := by
  diagram conventional using Bimonoid
    lhs insert ← (ComonObj.comul_counit A) above (S)
    lhs insert ← (MonObj.mul_one A) below (S)
    lhs apply ← hT
    lhs apply (ComonObj.comul_assoc A)
    lhs apply (MonObj.mul_assoc_flip A)
    lhs apply hS
    lhs apply (ComonObj.counit_comul A)
    lhs apply (MonObj.one_mul A)
    close

/-- `insert` lowers to `diagram_insert … above/below t`: the same side. -/
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  diagram conventional using Bimonoid
    lhs insert ← (ComonObj.comul_counit A) above (S)
    close

/-- `insert_unit` with `#k`: the candidates are the template's unit laws that fit, in order. -/
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  diagram conventional using Bimonoid
    lhs insert_unit above (S) #4
    close

/--
error: diagram [select/ambiguous]: 4 unit laws fit above layer 1; add #k to choose:
  #1: lhs insert ← (@MonoidObject.one_mul C _ _ A _) above (S)  -- inserts η ▷ A ≫ μ
  #2: lhs insert ← (@MonoidObject.mul_one C _ _ A _) above (S)  -- inserts A ◁ η ≫ μ
  #3: lhs insert ← (@ComonoidObject.counit_comul C _ _ A _) above (S)  -- inserts Δ ≫ ε ▷ A
  #4: lhs insert ← (@ComonoidObject.comul_counit C _ _ A _) above (S)  -- inserts Δ ≫ A ◁ ε
-/
#guard_msgs in
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  diagram conventional using Bimonoid
    lhs insert_unit above (S)
    close

/--
error: diagram [select/out-of-range]: no unit law #5 (4 fit above layer 1)
-/
#guard_msgs in
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  diagram conventional using Bimonoid
    lhs insert_unit above (S) #5
    close

/-- Only the block's template counts: over `ComonoidObject` the counit laws remain. -/
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  diagram conventional using ComonoidObject
    lhs insert_unit above (S) #2
    close

/--
error: diagram [select/ambiguous]: 2 unit laws fit above layer 1; add #k to choose:
  #1: lhs insert ← (@ComonoidObject.counit_comul C _ _ A _) above (S)  -- inserts Δ ≫ ε ▷ A
  #2: lhs insert ← (@ComonoidObject.comul_counit C _ _ A _) above (S)  -- inserts Δ ≫ A ◁ ε
-/
#guard_msgs in
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  diagram conventional using ComonoidObject
    lhs insert_unit above (S)
    close

/--
error: diagram [select/no-match]: pattern S ≫ T does not occur on lhs
-/
#guard_msgs in
example {A : C} [BimonObj A] (S T : A ⟶ A) : S ≫ T = S ≫ T := by
  diagram conventional using Bimonoid
    lhs insert ← (ComonObj.comul_counit A) above (S ≫ T)
    close

/--
error: diagram [select/ambiguous]: pattern S matches 2 times (layers 1, 2); name the layer with its whiskering
-/
#guard_msgs in
example {A : C} [BimonObj A] (S : A ⟶ A) : S ≫ S = S ≫ S := by
  diagram conventional using Bimonoid
    lhs insert ← (ComonObj.comul_counit A) above (S)
    close

/--
error: diagram [select/no-match]: the source of (ComonObj.comul_counit
    A) has 2 layers; `insert` inserts a rule whose source is structural (use `apply` to rewrite layers)
  Δ ≫ A ◁ ε
-/
#guard_msgs in
example {A : C} [BimonObj A] (S : A ⟶ A) : S = S := by
  diagram conventional using Bimonoid
    lhs insert (ComonObj.comul_counit A) above (S)
    close

/-- `fold r` is `apply ← r`; `reassociate` redisplays a side. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram conventional using HopfMonoid
    lhs reassociate
    lhs fold (IsComonHom.hom_comul f)
    lhs apply (HopfObj.antipode_left B)
    lhs fold ← (IsComonHom.hom_counit f)
    close

/--
error: diagram [select/no-match]: no occurrence of the target of (IsMonHom.mul_hom f) on lhs
diagram: no occurrence of
  (f ⊗ₘ f) ≫ μ
that can be exposed by exchanges of independent layers
-/
#guard_msgs in
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram conventional using HopfMonoid
    lhs fold (IsMonHom.mul_hom f)
    close

/-- `focus`: the steps edit layers `1..4` (with their whiskering) and the result is put back. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram conventional using HopfMonoid
    lhs focus 1..4 =>
      exchange at 3..4
      fold (IsComonHom.hom_comul f)
    lhs apply (HopfObj.antipode_left B)
    lhs apply (IsComonHom.hom_counit f)
    close

/-- `slice`: the unit law on the strands of `η ▷ A ≫ μ`, without the strand `X` on their left. -/
example {A : C} [MonObj A] {X Y : C} (g : Y ⟶ X) :
    g ▷ (𝟙_ C ⊗ A) ≫ X ◁ (η[A] ▷ A ≫ μ[A]) = g ▷ (𝟙_ C ⊗ A) ≫ X ◁ (λ_ A).hom := by
  diagram conventional using MonoidObject
    lhs slice 2..3 =>
      apply (MonObj.one_mul A)
    close

/--
error: diagram [unsupported/open-block]: the steps of `slice` edit the selected layers and end with the last one; `close`, `normalize p`, `decide`, `whisker` and `convolution inverses` act on the whole goal
-/
#guard_msgs in
example {A : C} [MonObj A] {X Y : C} (g : Y ⟶ X) :
    g ▷ (𝟙_ C ⊗ A) ≫ X ◁ (η[A] ▷ A ≫ μ[A]) = g ▷ (𝟙_ C ⊗ A) ≫ X ◁ (λ_ A).hom := by
  diagram conventional using MonoidObject
    lhs slice 2..3 =>
      apply (MonObj.one_mul A)
      close
    close

/--
error: diagram [unsupported/slice]: the steps of `slice` edit the selected layers; write them without a side (or with `lhs`)
-/
#guard_msgs in
example {A : C} [MonObj A] {X Y : C} (g : Y ⟶ X) :
    g ▷ (𝟙_ C ⊗ A) ≫ X ◁ (η[A] ▷ A ≫ μ[A]) = g ▷ (𝟙_ C ⊗ A) ≫ X ◁ (λ_ A).hom := by
  diagram conventional using MonoidObject
    lhs slice 2..3 =>
      rhs apply (MonObj.one_mul A)
    close

/-- `whisker`: the strand `X` on the left of every layer is removed. -/
example {A : C} [MonObj A] (X : C) :
    X ◁ (η[A] ▷ A ≫ μ[A]) = X ◁ (λ_ A).hom := by
  diagram conventional using MonoidObject
    whisker
    lhs apply (MonObj.one_mul A)
    close

/--
error: diagram [select/no-match]: no strand passes on the left or on the right of every layer of both sides
-/
#guard_msgs in
example {A : C} [MonObj A] (f : A ⟶ A) : f ≫ f = f ≫ f := by
  diagram conventional using MonoidObject
    whisker
    close

/-- `convolution inverses around f` with its two cases: R3 (`Tests/Demos/R3.lean`). -/
theorem conv_hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram conventional using HopfMonoid
    convolution inverses around f
    case left =>
      lhs fold (IsComonHom.hom_comul f)
      lhs apply (HopfObj.antipode_left B)
      lhs apply (IsComonHom.hom_counit f)
      close
    case right =>
      lhs fold (IsMonHom.mul_hom f)
      lhs apply (HopfObj.antipode_right A)
      lhs apply (IsMonHom.one_hom f)
      close

/--
error: diagram [unsupported/open-block]: case `right` of `convolution inverses` is missing
-/
#guard_msgs in
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram conventional using HopfMonoid
    convolution inverses around f
    case left =>
      lhs fold (IsComonHom.hom_comul f)
      lhs apply (HopfObj.antipode_left B)
      lhs apply (IsComonHom.hom_counit f)
      close

/--
error: diagram [select/no-match]: `convolution inverses` has the cases `left` and `right`, not `middle`
-/
#guard_msgs in
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram conventional using HopfMonoid
    convolution inverses around f
    case middle =>
      close

/--
error: diagram [unsupported/convolution]: `convolution inverses around (f ≫
  f)` needs an equation `l = r` of morphisms `M ⟶ N` with `[ComonObj M]` and `[MonObj N]`, and `(f ≫ f) : M ⟶ N`
Application type mismatch: The last
  f
argument has type
  A ⟶ B
but is expected to have type
  B ⟶ B
in the application
  f ≫ f
-/
#guard_msgs in
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  diagram conventional using HopfMonoid
    lhs reassociate
    convolution inverses around (f ≫ f)
    case left =>
      close
    case right =>
      close

end Commands

/-! ## A self-action goal written with `⊗` in a monoidal block

`γ[A, X] : A ⊙ₗ X ⟶ X` for the self-action of `C`, where `c ⊙ₗ d` is `c ⊗ d` only by unfolding
the instance `selfLeftAction`.  A rule stated with the action operations (`ModObj.one_smul X :
η ⊵ₗ X ≫ γ = (λₗ X).hom`) is read in tensor form; the acting category it leaves open is the
category of `X`.  The coherence step next to `γ` (whose source is `A ⊙ₗ X`) used to be proved by
an ill-typed compiled proof, which the kernel rejected ("application type mismatch") after the
step had been accepted. -/

section SelfAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

example {A : C} [MonObj A] (X : C) [ModObj A X] : (η[A] ▷ X) ≫ γ[A, X] = (λ_ X).hom := by
  diagram conventional using ModuleObject
    lhs apply (ModObj.one_smul X)
    close

/-- The unit of a tensor product of monoids, by definition. -/
theorem tensor_one_def (M N : C) [MonObj M] [MonObj N] :
    η[M ⊗ N] = (λ_ (𝟙_ C)).inv ≫ (η[M] ⊗ₘ η[N]) := rfl

theorem self_action_one_smul {A B : C} [MonObj A] [MonObj B] (X : C) [ModObj (A ⊗ B) X] :
    ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ X ≫ γ[A ⊗ B, X] = (λ_ X).hom := by
  diagram conventional using ModuleObject
    lhs apply ← (tensor_one_def A B)
    lhs apply (ModObj.one_smul X)
    close

/--
info: 'Diagram.Tests.Template.Block.self_action_one_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms self_action_one_smul

/--
error: diagram [unsupported/action]: (ModObj.one_smul
    M) is stated with the operations of a monoidal action (`⊙ₗ`, `⊵ₗ`, `⊴ₗ`, `αₗ`, `λₗ`) that are not the self-action of the goal's category; a monoidal block reads `⊗` only. Over an action, restate the goal with `⊵ₗ`, `⊴ₗ`, `αₗ` (by `show`) to edit it in action mode
  MonoidalLeftActionStruct.actionHomLeft η M ≫ γ = (MonoidalLeftActionStruct.actionUnitIso M).hom
-/
#guard_msgs in
/-- A rule over another action has no tensor form: refused with a code. -/
example {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] {A : C} [MonObj A] (X : C)
    (M : D) [ModObj A M] (h : X ⟶ X) : h = h := by
  diagram conventional using ModuleObject
    lhs apply (ModObj.one_smul M)
    close

end SelfAction

end Diagram.Tests.Template.Block
