import Diagram.Tactic.Export
import Tests.Template.Telescope
import Tests.Reproofs.T1BicatAdjunction
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# `#diagram_export`: diagram proofs as ordinary Mathlib proofs (PLAN §8.2, §10.2 M4)

Each `#diagram_export` below prints a theorem whose proof is a `calc` of the displayed
intermediate goals, each step closed by `monoidal`/`bicategory`, by `rw` with the rule the
diagram step used, or by `simp only [tensorHom_def]`.  The command has already re-elaborated the
text, checked that it proves the original statement and that its proof depends on no `Diagram`
constant.  `Tests/Export/MathlibOnly.lean` contains the printed texts verbatim, in a file that
imports only Mathlib, and is replayed headlessly.

* the C3 smoke test, proved with the template law `LaxTensor.slide` (a `Diagram` theorem, which
  the export unfolds to `Functor.LaxMonoidal.μ_natural`);
* R3's left convolution branch: an exchange and three rule steps under whiskering;
* T1's bicategory zigzag idempotence (a hypothesis as the rule), renamed with `as`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Tests.Template Diagram.Templates

universe w₁ v₁ v₂ u₁ u₂

namespace Diagram.Tests.Export

theorem c3 {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram_rw lhs [LaxTensor.slide] at 1 3
  diagram_close

/--
info: theorem c3.{v₁, v₂, u₁, u₂} {C : Type u₁} [inst_2 : Category.{v₁, u₁} C] [inst_3 : MonoidalCategory C] {D : Type u₂} [inst_5 : Category.{v₂, u₂} D] [inst_6 : MonoidalCategory D] (F : C ⥤ D) [inst_8 : F.LaxMonoidal] {X : C} {X' : C} {Y : C} {Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' = Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  calc (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y'
      _ = Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by rw [Functor.LaxMonoidal.μ_natural F f g]
-/
#guard_msgs in
#diagram_export c3

theorem hom_antipode_left {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [BraidedCategory C] {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram_exchange lhs at 3
  diagram_rw lhs [← BimonHom.hom_comul] at 1 3
  diagram_rw lhs [HopfMonoid.antipode_left] at 2 4
  diagram_rw lhs [BimonHom.hom_counit] at 1 2
  diagram_close

/--
info: theorem hom_antipode_left.{v₁, u₁} {C : Type u₁} [inst_2 : Category.{v₁, u₁} C] [inst_3 : MonoidalCategory C] [inst_4 : BraidedCategory C] {A : C} {B : C} [inst_7 : HopfObj A] [inst_8 : HopfObj B] (f : A ⟶ B) [inst_10 : IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  calc Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ
      _ = Δ ≫ f ▷ A ≫ (𝒮 ▷ A ≫ B ◁ f) ≫ μ := by monoidal
      _ = Δ ≫ f ▷ A ≫ (B ◁ f ≫ 𝒮 ▷ B) ≫ μ := by rw [← whisker_exchange 𝒮 f]
      _ = (Δ ≫ (f ⊗ₘ f)) ≫ 𝒮 ▷ B ≫ μ := by (simp only [CategoryTheory.MonoidalCategory.tensorHom_def]; monoidal)
      _ = (f ≫ Δ) ≫ 𝒮 ▷ B ≫ μ := by rw [← IsComonHom.hom_comul f]
      _ = f ≫ Δ ≫ 𝒮 ▷ B ≫ μ := by monoidal
      _ = f ≫ ε ≫ η := by rw [HopfObj.antipode_left B]
      _ = (f ≫ ε) ≫ η := by monoidal
      _ = ε ≫ η := by rw [IsComonHom.hom_counit f]
-/
#guard_msgs in
#diagram_export hom_antipode_left

/--
info: theorem zigzag.{w₁, v₁, u₁} {B : Type u₁} [inst_2 : Bicategory.{w₁, v₁, u₁} B] {a : B} {b : B} {f : a ⟶ b} {g : b ⟶ a} («η» : 𝟙 a ⟶ f ≫ g) («ε» : g ≫ f ⟶ 𝟙 b) (h : Bicategory.leftZigzag «η» «ε» = (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv) :
    bicategoricalComp (Bicategory.rightZigzag «η» «ε») (Bicategory.rightZigzag «η» «ε») = Bicategory.rightZigzag «η» «ε» := by
  calc bicategoricalComp (Bicategory.rightZigzag «η» «ε») (Bicategory.rightZigzag «η» «ε»)
      _ = bicategoricalComp (Bicategory.whiskerLeft g «η») (bicategoricalComp (Bicategory.whiskerRight «ε» (g ≫ 𝟙 a) ≫ Bicategory.whiskerLeft (𝟙 b) (Bicategory.whiskerLeft g «η»)) (Bicategory.whiskerRight «ε» g)) := by bicategory
      _ = bicategoricalComp (Bicategory.whiskerLeft g «η») (bicategoricalComp (Bicategory.whiskerLeft (g ≫ f) (Bicategory.whiskerLeft g «η») ≫ Bicategory.whiskerRight «ε» (g ≫ f ≫ g)) (Bicategory.whiskerRight «ε» g)) := by rw [← Bicategory.whisker_exchange «ε» (Bicategory.whiskerLeft g «η»)]
      _ = Bicategory.whiskerLeft g «η» ≫ BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerLeft g (Bicategory.whiskerLeft f (Bicategory.whiskerLeft g «η»)) ≫ BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerRight (Bicategory.whiskerRight «ε» (g ≫ f) ≫ Bicategory.whiskerLeft (𝟙 b) «ε») g ≫ BicategoricalCoherence.iso.hom := by bicategory
      _ = Bicategory.whiskerLeft g «η» ≫ BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerLeft g (Bicategory.whiskerLeft f (Bicategory.whiskerLeft g «η»)) ≫ BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerRight (Bicategory.whiskerLeft (g ≫ f) «ε» ≫ Bicategory.whiskerRight «ε» (𝟙 b)) g ≫ BicategoricalCoherence.iso.hom := by rw [← Bicategory.whisker_exchange «ε» «ε»]
      _ = (BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerLeft g (Bicategory.whiskerRight «η» (𝟙 a) ≫ Bicategory.whiskerLeft (f ≫ g) «η») ≫ BicategoricalCoherence.iso.hom) ≫ bicategoricalComp (Bicategory.whiskerLeft g (Bicategory.whiskerLeft f (Bicategory.whiskerRight «ε» g))) (Bicategory.whiskerRight «ε» g) := by bicategory
      _ = (BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerLeft g (Bicategory.whiskerLeft (𝟙 a) «η» ≫ Bicategory.whiskerRight «η» (f ≫ g)) ≫ BicategoricalCoherence.iso.hom) ≫ bicategoricalComp (Bicategory.whiskerLeft g (Bicategory.whiskerLeft f (Bicategory.whiskerRight «ε» g))) (Bicategory.whiskerRight «ε» g) := by rw [← Bicategory.whisker_exchange «η» «η»]
      _ = Bicategory.whiskerLeft g «η» ≫ (BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerLeft g (Bicategory.whiskerRight (Bicategory.leftZigzag «η» «ε») g) ≫ BicategoricalCoherence.iso.hom) ≫ Bicategory.whiskerRight «ε» g := by bicategory
      _ = Bicategory.whiskerLeft g «η» ≫ (BicategoricalCoherence.iso.hom ≫ Bicategory.whiskerLeft g (Bicategory.whiskerRight ((Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv) g) ≫ BicategoricalCoherence.iso.hom) ≫ Bicategory.whiskerRight «ε» g := by rw [h]
      _ = Bicategory.rightZigzag «η» «ε» := by bicategory
-/
#guard_msgs in
#diagram_export Diagram.Reproofs.T1Bicat.rightZigzag_idempotent_of_left_triangle as zigzag

/-! ## Rejections -/

theorem notAnEquation : True := trivial

/-- error: #diagram_export: the statement of `Diagram.Tests.Export.notAnEquation` is not an equation -/
#guard_msgs in #diagram_export notAnEquation

end Diagram.Tests.Export
