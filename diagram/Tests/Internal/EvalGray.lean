import Diagram.Internal.Eval

/-!
# Gray categories (K1-eval, `n = 3`)

A strict 2-category is a Gray category with identity interchangers (`StrictGray`). In any Gray
category the interchanger with an identity 2-cell is an identity: strict unitality forces it,
as in Dorn's worked example in dimension 3 (`anc.tex`). A Gray structure that omits an axiom does
not typecheck.
-/

open CategoryTheory Diagram.Internal.Eval

namespace K1EvalGrayTest

universe w v u

section Strict

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- A strict 2-category is a Gray category. -/
example : GrayCategory (StrictGray B) := inferInstance

/-- Its interchanger is the identity 3-cell given by the interchange law. -/
example {a b c : StrictGray B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    (GrayCategory.interchange α β).hom =
      eqToHom (by exact (Bicategory.whisker_exchange (B := B) α β).symm) :=
  StrictGray.interchange_hom α β

/-- error: Fields missing: `interchange_comp_left` -/
#guard_msgs in
example : GrayCategory.{0, w, v} (StrictGray B) where
  homBicategory a b := @thinBicategory (a ⟶ b) (Bicategory.homCategory (B := B) a b)
  homStrict a b := @thinBicategory_strict (a ⟶ b) (Bicategory.homCategory (B := B) a b)
  whiskerLeft f _ _ η := Bicategory.whiskerLeft (B := B) f η
  whiskerRight η h := Bicategory.whiskerRight (B := B) η h
  whiskerLeft₃ f _ _ _ _ Θ := ⟨congrArg (Bicategory.whiskerLeft (B := B) f ·) Θ.down⟩
  whiskerRight₃ Θ h := ⟨congrArg (Bicategory.whiskerRight (B := B) · h) Θ.down⟩
  whiskerLeft_id f g := Bicategory.whiskerLeft_id (B := B) f g
  whiskerLeft_comp f _ _ _ η θ := Bicategory.whiskerLeft_comp (B := B) f η θ
  id_whiskerRight f g := Bicategory.id_whiskerRight (B := B) f g
  comp_whiskerRight η θ i := Bicategory.comp_whiskerRight (B := B) η θ i
  whiskerLeft₃_id := by intros; rfl
  whiskerLeft₃_comp := by intros; rfl
  id_whiskerRight₃ := by intros; rfl
  comp_whiskerRight₃ := by intros; rfl
  whiskerLeft₃_whiskerLeft := by intros; rfl
  whiskerLeft₃_whiskerRight := by intros; rfl
  whiskerRight₃_whiskerLeft := by intros; rfl
  whiskerRight₃_whiskerRight := by intros; rfl
  id_whiskerLeft η := StrictGray.id_whiskerLeft' (B := B) η
  comp_whiskerLeft f g _ _ η := StrictGray.comp_whiskerLeft' (B := B) f g η
  whiskerRight_id η := StrictGray.whiskerRight_id' (B := B) η
  whiskerRight_comp η g h := StrictGray.whiskerRight_comp' (B := B) η g h
  whisker_assoc f _ _ η h := StrictGray.whisker_assoc' (B := B) f η h
  id_whiskerLeft₃ := by intros; rfl
  comp_whiskerLeft₃ := by intros; rfl
  whiskerRight₃_id := by intros; rfl
  whiskerRight₃_comp := by intros; rfl
  whisker_assoc₃ := by intros; rfl
  interchange {a _ c} _ _ _ _ α β := @thinIso (a ⟶ c) (Bicategory.homCategory (B := B) a c) _ _ _ _
    (Bicategory.whisker_exchange (B := B) α β).symm
  interchange_naturality_left := by intros; rfl
  interchange_naturality_right := by intros; rfl
  interchange_comp_right := by intros; rfl
  whiskerLeft₃_interchange := by intros; rfl
  interchange_whiskerRight_left := by intros; rfl
  whiskerRight₃_interchange := by intros; rfl


end Strict

section Units

variable {C : Type u} [Category.{v} C] [GrayCategory.{w, w, v} C] {a b c : C}

/-- The interchanger with an identity on either side is an identity. -/
example {f : a ⟶ b} {g g' : b ⟶ c} (β : g ⟶ g') :
    (GrayCategory.interchange (𝟙 f) β).hom = eqToHom (by
      rw [GrayCategory.id_whiskerRight, GrayCategory.id_whiskerRight, Category.id_comp,
        Category.comp_id]) :=
  GrayCategory.interchange_id_left β

example {f f' : a ⟶ b} {g : b ⟶ c} (α : f ⟶ f') :
    (GrayCategory.interchange α (𝟙 g)).hom = eqToHom (by
      rw [GrayCategory.whiskerLeft_id, GrayCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id]) :=
  GrayCategory.interchange_id_right α

end Units

end K1EvalGrayTest
