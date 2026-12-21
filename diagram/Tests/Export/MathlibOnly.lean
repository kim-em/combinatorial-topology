import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Exported diagram proofs, replayed with Mathlib only (PLAN §11.1 item 5, §10.2 M4)

The three theorems below are the texts printed by `#diagram_export` in
`Tests/Export/Basic.lean`, verbatim. This file imports only Mathlib, and nothing here refers to
this project or to editor state. `scripts/replay.sh` elaborates it in a fresh process.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Diagram.Tests.ExportMathlibOnly

theorem c3.{v₁, v₂, u₁, u₂} {C : Type u₁} [inst_2 : Category.{v₁, u₁} C] [inst_3 : MonoidalCategory C] {D : Type u₂} [inst_5 : Category.{v₂, u₂} D] [inst_6 : MonoidalCategory D] (F : C ⥤ D) [inst_8 : F.LaxMonoidal] {X : C} {X' : C} {Y : C} {Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' = Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  calc (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y'
      _ = Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by rw [Functor.LaxMonoidal.μ_natural F f g]

theorem hom_antipode_left.{v₁, u₁} {C : Type u₁} [inst_2 : Category.{v₁, u₁} C] [inst_3 : MonoidalCategory C] [inst_4 : BraidedCategory C] {A : C} {B : C} [inst_7 : HopfObj A] [inst_8 : HopfObj B] (f : A ⟶ B) [inst_10 : IsBimonHom f] :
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

theorem zigzag.{w₁, v₁, u₁} {B : Type u₁} [inst_2 : Bicategory.{w₁, v₁, u₁} B] {a : B} {b : B} {f : a ⟶ b} {g : b ⟶ a} («η» : 𝟙 a ⟶ f ≫ g) («ε» : g ≫ f ⟶ 𝟙 b) (h : Bicategory.leftZigzag «η» «ε» = (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv) :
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

/-- info: 'Diagram.Tests.ExportMathlibOnly.c3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c3

end Diagram.Tests.ExportMathlibOnly
