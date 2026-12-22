import Diagram.Internal.Eval

/-!
# Gray-enriched sesquicategories (K1-eval, `n = 4`)

A Gray category is a Gray-enriched sesquicategory whose 4-cells are equalities of 3-cells
(`StrictGray4`). Its whiskering by 1-cells is the whiskering of the Gray category. A structure
that omits an axiom does not typecheck.
-/

open CategoryTheory Diagram.Internal.Eval GraySesqui

namespace K1EvalGraySesquiTest

universe w₃ w₂ v u

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

/-- A Gray category is a Gray-enriched sesquicategory. -/
example : GraySesqui (StrictGray4 B) := inferInstance

/-- Its whiskering of 3-cells by 1-cells is that of the Gray category. -/
example {a b c : StrictGray4 B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (Θ : η ⟶ θ) :
    f ⊴₃ Θ = GrayCategory.whiskerLeft₃ (B := B) f Θ := rfl

/-- Its 4-cells are equalities: any two parallel 4-cells are equal. -/
example {a b : StrictGray4 B} {f g : a ⟶ b} {η θ : f ⟶ g} {Θ Φ : η ⟶ θ} (α β : Θ ⟶ Φ) :
    α = β := by cases α; cases β; rfl

/-- error: Fields missing: `wassoc₄` -/
#guard_msgs in
example : GraySesqui.{0, w₃, w₂, v} (StrictGray4 B) where
  homCat a b := @StrictGray.instCategory (a ⟶ b) (GrayCategory.homBicategory (B := B) a b)
    (GrayCategory.homStrict (B := B) a b)
  homGray a b := @StrictGray.instGrayCategory (a ⟶ b) (GrayCategory.homBicategory (B := B) a b)
    (GrayCategory.homStrict (B := B) a b)
  wl f _ _ η := GrayCategory.whiskerLeft (B := B) f η
  wr η h := GrayCategory.whiskerRight (B := B) η h
  wl₃ f _ _ _ _ Θ := GrayCategory.whiskerLeft₃ (B := B) f Θ
  wr₃ Θ h := GrayCategory.whiskerRight₃ (B := B) Θ h
  wl₄ f _ _ _ _ _ _ α := ⟨congrArg (GrayCategory.whiskerLeft₃ (B := B) f ·) α.down⟩
  wr₄ α h := ⟨congrArg (GrayCategory.whiskerRight₃ (B := B) · h) α.down⟩
  wl_id f g := GrayCategory.whiskerLeft_id (B := B) f g
  wl_comp f _ _ _ η θ := GrayCategory.whiskerLeft_comp (B := B) f η θ
  id_wr f g := GrayCategory.id_whiskerRight (B := B) f g
  comp_wr η θ i := GrayCategory.comp_whiskerRight (B := B) η θ i
  id_wl η := GrayCategory.id_whiskerLeft (B := B) η
  comp_wl f g _ _ η := GrayCategory.comp_whiskerLeft (B := B) f g η
  wr_id η := GrayCategory.whiskerRight_id (B := B) η
  wr_comp η g h := GrayCategory.whiskerRight_comp (B := B) η g h
  wassoc f _ _ η h := GrayCategory.whisker_assoc (B := B) f η h
  wl₃_id f _ _ η := GrayCategory.whiskerLeft₃_id (B := B) f η
  wl₃_comp f _ _ _ _ _ Θ Φ := GrayCategory.whiskerLeft₃_comp (B := B) f Θ Φ
  id_wr₃ η h := GrayCategory.id_whiskerRight₃ (B := B) η h
  comp_wr₃ Θ Φ h := GrayCategory.comp_whiskerRight₃ (B := B) Θ Φ h
  wl₃_whiskerLeft f _ _ _ X _ _ Θ := GrayCategory.whiskerLeft₃_whiskerLeft (B := B) f X Θ
  wl₃_whiskerRight f _ _ _ _ _ Θ Y := GrayCategory.whiskerLeft₃_whiskerRight (B := B) f Θ Y
  wr₃_whiskerLeft X _ _ Θ i := GrayCategory.whiskerRight₃_whiskerLeft (B := B) X Θ i
  wr₃_whiskerRight Θ Y i := GrayCategory.whiskerRight₃_whiskerRight (B := B) Θ Y i
  id_wl₃ Θ := GrayCategory.id_whiskerLeft₃ (B := B) Θ
  comp_wl₃ f g _ _ _ _ Θ := GrayCategory.comp_whiskerLeft₃ (B := B) f g Θ
  wr₃_id Θ := GrayCategory.whiskerRight₃_id (B := B) Θ
  wr₃_comp Θ g h := GrayCategory.whiskerRight₃_comp (B := B) Θ g h
  wassoc₃ f _ _ _ _ Θ h := GrayCategory.whisker_assoc₃ (B := B) f Θ h
  wl₄_id := by intros; rfl
  wl₄_comp := by intros; rfl
  id_wr₄ := by intros; rfl
  comp_wr₄ := by intros; rfl
  wl₄_whiskerLeft := by intros; rfl
  wl₄_whiskerRight := by intros; rfl
  wr₄_whiskerLeft := by intros; rfl
  wr₄_whiskerRight := by intros; rfl
  wl₄_whiskerLeft₃ := by intros; rfl
  wl₄_whiskerRight₃ := by intros; rfl
  wr₄_whiskerLeft₃ := by intros; rfl
  wr₄_whiskerRight₃ := by intros; rfl
  wl₄_interchange := by intros; rfl
  wr₄_interchange := by intros; rfl
  id_wl₄ := by intros; rfl
  comp_wl₄ := by intros; rfl
  wr₄_id := by intros; rfl
  wr₄_comp := by intros; rfl

end K1EvalGraySesquiTest
