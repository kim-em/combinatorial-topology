module

public import Diagram.Internal.Eval.Gray

/-!
# Diagram.Internal.Eval.GraySesqui — Gray-enriched sesquicategories (PLAN §7.1 K1, `n = 4`)

The stated models of K1 in dimension 4 have 0-cells, 1-cells, 2-cells, 3-cells and 4-cells.
Everything is strict except the interchange laws, which hold up to invertible cells of one
dimension more. In dimension 3 these are Gray categories (`Eval.Gray`): each hom `a ⟶ b` is a
strict 2-category of 2- and 3-cells, and the interchanger of two 2-cells along a 0-cell is an
invertible 3-cell. One dimension up, two 3-cells composed along a 1-cell also interchange only up
to an invertible 4-cell, so each hom `a ⟶ b` is itself a Gray category.

`GraySesqui B` is a mixin on a Mathlib category `B` (0- and 1-cells, strictly associative and
unital):

* each hom `a ⟶ b` is a Gray category (`homCat`, `homGray`). Its objects are the 1-cells of `B`,
  its 1-cells the 2-cells, its 2-cells the 3-cells and its 3-cells the 4-cells. Vertical
  composition of 2-cells, all composition of 3- and 4-cells along 2- and 3-cells, and the
  interchanger of two 3-cells along a 1-cell (a 4-cell) live there;
* whiskering by a 1-cell on either side, on 2-cells (`f ⊴ η`, `η ⊵ g`), on 3-cells (`f ⊴₃ Θ`,
  `Θ ⊵₃ g`) and on 4-cells (`f ⊴₄ α`, `α ⊵₄ g`), is a strict functor of Gray categories between
  homs: it preserves composition, whiskering and the interchanger on the nose (up to the
  `eqToHom` that the equations of lower cells force). It is strictly associative and unital in
  the 1-cell.

This is the part of a semistrict 4-category that the values of 4-generators and of
interchangers of 3-events use: a 2-diagram is evaluated as an event list (the vertical composite
of its events, each whiskered by 1-cells), a 3-event as a 3-generator whiskered by 1-cells and
by the values of the events around it, and a 4-event one dimension up.

**Support boundary.** A semistrict 4-category also has an interchanger of two 2-cells along a
0-cell, an invertible 3-cell (the Gray interchanger of `Eval.Gray`), natural in 3-cells up to
4-cells. It is not part of `GraySesqui`; it is needed for the values of 3-diagrams with
interchanger steps (merge cospans), one dimension up from §8m of `docs-notes/K1-eval.md`.

**Gray categories.** A Gray category is a `GraySesqui` whose 4-cells are equalities of 3-cells
(`StrictGray4`): each hom is the Gray category `StrictGray` of its strict 2-category of 2- and
3-cells, and whiskering is the whiskering of the Gray category.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open CategoryTheory GrayCategory
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-- A **Gray-enriched sesquicategory** on a category `B`: a Gray category of 2-, 3- and 4-cells
on each hom, and strict whiskering by 1-cells on 2-, 3- and 4-cells. -/
class GraySesqui (B : Type u) [Category.{v} B] where
  /-- 2-cells: the morphisms of each hom. -/
  homCat : ∀ a b : B, Category.{w₂} (a ⟶ b)
  /-- Each hom is a Gray category of 2-, 3- and 4-cells. -/
  homGray : ∀ a b : B, GrayCategory.{w₄, w₃, w₂} (a ⟶ b)
  /-- Left whiskering of a 2-cell by a 1-cell. -/
  wl {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h
  /-- Right whiskering of a 2-cell by a 1-cell. -/
  wr {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h
  /-- Left whiskering of a 3-cell by a 1-cell. -/
  wl₃ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (Θ : η ⟶ θ) : wl f η ⟶ wl f θ
  /-- Right whiskering of a 3-cell by a 1-cell. -/
  wr₃ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) (h : b ⟶ c) : wr η h ⟶ wr θ h
  /-- Left whiskering of a 4-cell by a 1-cell. -/
  wl₄ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ) :
    wl₃ f Θ ⟶ wl₃ f Φ
  /-- Right whiskering of a 4-cell by a 1-cell. -/
  wr₄ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ) (h : b ⟶ c) :
    wr₃ Θ h ⟶ wr₃ Φ h
  -- 2-cells: whiskering is a functor, strictly associative and unital in the 1-cell
  wl_id {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : wl f (𝟙 g) = 𝟙 (f ≫ g)
  wl_comp {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (η : g ⟶ h) (θ : h ⟶ i) :
    wl f (η ≫ θ) = wl f η ≫ wl f θ
  id_wr {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : wr (𝟙 f) g = 𝟙 (f ≫ g)
  comp_wr {a b c : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    wr (η ≫ θ) i = wr η i ≫ wr θ i
  id_wl {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    wl (𝟙 a) η = eqToHom (Category.id_comp f) ≫ η ≫ eqToHom (Category.id_comp g).symm
  comp_wl {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    wl (f ≫ g) η = eqToHom (Category.assoc f g h) ≫ wl f (wl g η) ≫
      eqToHom (Category.assoc f g h').symm
  wr_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    wr η (𝟙 b) = eqToHom (Category.comp_id f) ≫ η ≫ eqToHom (Category.comp_id g).symm
  wr_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    wr η (g ≫ h) = eqToHom (Category.assoc f g h).symm ≫ wr (wr η g) h ≫
      eqToHom (Category.assoc f' g h)
  wassoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    wr (wl f η) h = eqToHom (Category.assoc f g h) ≫ wl f (wr η h) ≫
      eqToHom (Category.assoc f g' h).symm
  -- 3-cells: whiskering is a functor of Gray categories on 2- and 3-cells
  wl₃_id {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : wl₃ f (𝟙 η) = 𝟙 (wl f η)
  wl₃_comp {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ κ : g ⟶ h} (Θ : η ⟶ θ) (Φ : θ ⟶ κ) :
    wl₃ f (Θ ≫ Φ) = wl₃ f Θ ≫ wl₃ f Φ
  id_wr₃ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : wr₃ (𝟙 η) h = 𝟙 (wr η h)
  comp_wr₃ {a b c : B} {f g : a ⟶ b} {η θ κ : f ⟶ g} (Θ : η ⟶ θ) (Φ : θ ⟶ κ) (h : b ⟶ c) :
    wr₃ (Θ ≫ Φ) h = wr₃ Θ h ≫ wr₃ Φ h
  wl₃_whiskerLeft {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (X : g ⟶ h) {η θ : h ⟶ i}
    (Θ : η ⟶ θ) : wl₃ f (X ⊲ Θ) = eqToHom (wl_comp f X η) ≫ wl f X ⊲ wl₃ f Θ ≫
      eqToHom (wl_comp f X θ).symm
  wl₃_whiskerRight {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} {η θ : g ⟶ h} (Θ : η ⟶ θ)
    (Y : h ⟶ i) : wl₃ f (Θ ⊳ Y) = eqToHom (wl_comp f η Y) ≫ wl₃ f Θ ⊳ wl f Y ≫
      eqToHom (wl_comp f θ Y).symm
  wr₃_whiskerLeft {a b c : B} {f g h : a ⟶ b} (X : f ⟶ g) {η θ : g ⟶ h} (Θ : η ⟶ θ)
    (i : b ⟶ c) : wr₃ (X ⊲ Θ) i = eqToHom (comp_wr X η i) ≫ wr X i ⊲ wr₃ Θ i ≫
      eqToHom (comp_wr X θ i).symm
  wr₃_whiskerRight {a b c : B} {f g h : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) (Y : g ⟶ h)
    (i : b ⟶ c) : wr₃ (Θ ⊳ Y) i = eqToHom (comp_wr η Y i) ≫ wr₃ Θ i ⊳ wr Y i ≫
      eqToHom (comp_wr θ Y i).symm
  -- 3-cells: strictly associative and unital in the 1-cell
  id_wl₃ {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) :
    wl₃ (𝟙 a) Θ = eqToHom (id_wl η) ≫
      eqToHom (Category.id_comp f) ⊲ Θ ⊳ eqToHom (Category.id_comp g).symm ≫
      eqToHom (id_wl θ).symm
  comp_wl₃ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} {η θ : h ⟶ h'}
    (Θ : η ⟶ θ) : wl₃ (f ≫ g) Θ = eqToHom (comp_wl f g η) ≫
      eqToHom (Category.assoc f g h) ⊲ wl₃ f (wl₃ g Θ) ⊳
        eqToHom (Category.assoc f g h').symm ≫ eqToHom (comp_wl f g θ).symm
  wr₃_id {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) :
    wr₃ Θ (𝟙 b) = eqToHom (wr_id η) ≫
      eqToHom (Category.comp_id f) ⊲ Θ ⊳ eqToHom (Category.comp_id g).symm ≫
      eqToHom (wr_id θ).symm
  wr₃_comp {a b c d : B} {f f' : a ⟶ b} {η θ : f ⟶ f'} (Θ : η ⟶ θ) (g : b ⟶ c)
    (h : c ⟶ d) : wr₃ Θ (g ≫ h) = eqToHom (wr_comp η g h) ≫
      eqToHom (Category.assoc f g h).symm ⊲ wr₃ (wr₃ Θ g) h ⊳
        eqToHom (Category.assoc f' g h) ≫ eqToHom (wr_comp θ g h).symm
  wassoc₃ {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} {η θ : g ⟶ g'} (Θ : η ⟶ θ)
    (h : c ⟶ d) : wr₃ (wl₃ f Θ) h = eqToHom (wassoc f η h) ≫
      eqToHom (Category.assoc f g h) ⊲ wl₃ f (wr₃ Θ h) ⊳
        eqToHom (Category.assoc f g' h).symm ≫ eqToHom (wassoc f θ h).symm
  -- 4-cells: whiskering is a functor of Gray categories on 3-cells
  wl₄_id {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (Θ : η ⟶ θ) :
    wl₄ f (𝟙 Θ) = 𝟙 (wl₃ f Θ)
  wl₄_comp {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} {Θ Φ Ψ : η ⟶ θ} (α : Θ ⟶ Φ)
    (β : Φ ⟶ Ψ) : wl₄ f (α ≫ β) = wl₄ f α ≫ wl₄ f β
  id_wr₄ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) (h : b ⟶ c) :
    wr₄ (𝟙 Θ) h = 𝟙 (wr₃ Θ h)
  comp_wr₄ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} {Θ Φ Ψ : η ⟶ θ} (α : Θ ⟶ Φ) (β : Φ ⟶ Ψ)
    (h : b ⟶ c) : wr₄ (α ≫ β) h = wr₄ α h ≫ wr₄ β h
  wl₄_whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ κ : g ⟶ h} (Θ : η ⟶ θ)
    {Φ Φ' : θ ⟶ κ} (α : Φ ⟶ Φ') : wl₄ f (Θ ◁ α) = eqToHom (wl₃_comp f Θ Φ) ≫
      wl₃ f Θ ◁ wl₄ f α ≫ eqToHom (wl₃_comp f Θ Φ').symm
  wl₄_whiskerRight {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ κ : g ⟶ h} {Θ Θ' : η ⟶ θ}
    (α : Θ ⟶ Θ') (Φ : θ ⟶ κ) : wl₄ f (α ▷ Φ) = eqToHom (wl₃_comp f Θ Φ) ≫
      wl₄ f α ▷ wl₃ f Φ ≫ eqToHom (wl₃_comp f Θ' Φ).symm
  wr₄_whiskerLeft {a b c : B} {f g : a ⟶ b} {η θ κ : f ⟶ g} (Θ : η ⟶ θ) {Φ Φ' : θ ⟶ κ}
    (α : Φ ⟶ Φ') (h : b ⟶ c) : wr₄ (Θ ◁ α) h = eqToHom (comp_wr₃ Θ Φ h) ≫
      wr₃ Θ h ◁ wr₄ α h ≫ eqToHom (comp_wr₃ Θ Φ' h).symm
  wr₄_whiskerRight {a b c : B} {f g : a ⟶ b} {η θ κ : f ⟶ g} {Θ Θ' : η ⟶ θ} (α : Θ ⟶ Θ')
    (Φ : θ ⟶ κ) (h : b ⟶ c) : wr₄ (α ▷ Φ) h = eqToHom (comp_wr₃ Θ Φ h) ≫
      wr₄ α h ▷ wr₃ Φ h ≫ eqToHom (comp_wr₃ Θ' Φ h).symm
  wl₄_whiskerLeft₃ {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (X : g ⟶ h) {η θ : h ⟶ i}
    {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ) : wl₄ f (X ⊲₃ α) = eqToHom (wl₃_whiskerLeft f X Θ) ≫
      eqToHom (wl_comp f X η) ◁ (wl f X ⊲₃ wl₄ f α) ▷ eqToHom (wl_comp f X θ).symm ≫
      eqToHom (wl₃_whiskerLeft f X Φ).symm
  wl₄_whiskerRight₃ {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} {η θ : g ⟶ h} {Θ Φ : η ⟶ θ}
    (α : Θ ⟶ Φ) (Y : h ⟶ i) : wl₄ f (α ⊳₃ Y) = eqToHom (wl₃_whiskerRight f Θ Y) ≫
      eqToHom (wl_comp f η Y) ◁ (wl₄ f α ⊳₃ wl f Y) ▷ eqToHom (wl_comp f θ Y).symm ≫
      eqToHom (wl₃_whiskerRight f Φ Y).symm
  wr₄_whiskerLeft₃ {a b c : B} {f g h : a ⟶ b} (X : f ⟶ g) {η θ : g ⟶ h} {Θ Φ : η ⟶ θ}
    (α : Θ ⟶ Φ) (i : b ⟶ c) : wr₄ (X ⊲₃ α) i = eqToHom (wr₃_whiskerLeft X Θ i) ≫
      eqToHom (comp_wr X η i) ◁ (wr X i ⊲₃ wr₄ α i) ▷ eqToHom (comp_wr X θ i).symm ≫
      eqToHom (wr₃_whiskerLeft X Φ i).symm
  wr₄_whiskerRight₃ {a b c : B} {f g h : a ⟶ b} {η θ : f ⟶ g} {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ)
    (Y : g ⟶ h) (i : b ⟶ c) : wr₄ (α ⊳₃ Y) i = eqToHom (wr₃_whiskerRight Θ Y i) ≫
      eqToHom (comp_wr η Y i) ◁ (wr₄ α i ⊳₃ wr Y i) ▷ eqToHom (comp_wr θ Y i).symm ≫
      eqToHom (wr₃_whiskerRight Φ Y i).symm
  -- 4-cells: whiskering preserves the interchanger of 3-cells
  wl₄_interchange {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} {η η' : g ⟶ h} {θ θ' : h ⟶ i}
    (Θ : η ⟶ η') (Φ : θ ⟶ θ') :
    wl₄ f (interchange Θ Φ).hom =
      eqToHom (by simp only [wl₃_comp, wl₃_whiskerLeft, wl₃_whiskerRight, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) ≫
        eqToHom (wl_comp f η θ) ◁ (interchange (wl₃ f Θ) (wl₃ f Φ)).hom ▷
          eqToHom (wl_comp f η' θ').symm ≫
        eqToHom (by simp only [wl₃_comp, wl₃_whiskerLeft, wl₃_whiskerRight, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  wr₄_interchange {a b c : B} {f g h : a ⟶ b} {η η' : f ⟶ g} {θ θ' : g ⟶ h}
    (Θ : η ⟶ η') (Φ : θ ⟶ θ') (i : b ⟶ c) :
    wr₄ (interchange Θ Φ).hom i =
      eqToHom (by simp only [comp_wr₃, wr₃_whiskerLeft, wr₃_whiskerRight, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) ≫
        eqToHom (comp_wr η θ i) ◁ (interchange (wr₃ Θ i) (wr₃ Φ i)).hom ▷
          eqToHom (comp_wr η' θ' i).symm ≫
        eqToHom (by simp only [comp_wr₃, wr₃_whiskerLeft, wr₃_whiskerRight, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  -- 4-cells: strictly associative and unital in the 1-cell
  id_wl₄ {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ) :
    wl₄ (𝟙 a) α = eqToHom (id_wl₃ Θ) ≫
      eqToHom (id_wl η) ◁ (eqToHom (Category.id_comp f) ⊲₃ α ⊳₃
        eqToHom (Category.id_comp g).symm) ▷ eqToHom (id_wl θ).symm ≫
      eqToHom (id_wl₃ Φ).symm
  comp_wl₄ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} {η θ : h ⟶ h'}
    {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ) : wl₄ (f ≫ g) α = eqToHom (comp_wl₃ f g Θ) ≫
      eqToHom (comp_wl f g η) ◁ (eqToHom (Category.assoc f g h) ⊲₃ wl₄ f (wl₄ g α) ⊳₃
        eqToHom (Category.assoc f g h').symm) ▷ eqToHom (comp_wl f g θ).symm ≫
      eqToHom (comp_wl₃ f g Φ).symm
  wr₄_id {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ) :
    wr₄ α (𝟙 b) = eqToHom (wr₃_id Θ) ≫
      eqToHom (wr_id η) ◁ (eqToHom (Category.comp_id f) ⊲₃ α ⊳₃
        eqToHom (Category.comp_id g).symm) ▷ eqToHom (wr_id θ).symm ≫
      eqToHom (wr₃_id Φ).symm
  wr₄_comp {a b c d : B} {f f' : a ⟶ b} {η θ : f ⟶ f'} {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ) (g : b ⟶ c)
    (h : c ⟶ d) : wr₄ α (g ≫ h) = eqToHom (wr₃_comp Θ g h) ≫
      eqToHom (wr_comp η g h) ◁ (eqToHom (Category.assoc f g h).symm ⊲₃ wr₄ (wr₄ α g) h ⊳₃
        eqToHom (Category.assoc f' g h)) ▷ eqToHom (wr_comp θ g h).symm ≫
      eqToHom (wr₃_comp Φ g h).symm
  wassoc₄ {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} {η θ : g ⟶ g'} {Θ Φ : η ⟶ θ} (α : Θ ⟶ Φ)
    (h : c ⟶ d) : wr₄ (wl₄ f α) h = eqToHom (wassoc₃ f Θ h) ≫
      eqToHom (wassoc f η h) ◁ (eqToHom (Category.assoc f g h) ⊲₃ wl₄ f (wr₄ α h) ⊳₃
        eqToHom (Category.assoc f g' h).symm) ▷ eqToHom (wassoc f θ h).symm ≫
      eqToHom (wassoc₃ f Φ h).symm

namespace GraySesqui

attribute [instance_reducible, instance] homCat homGray

@[inherit_doc] scoped infixr:81 " ⊴ " => GraySesqui.wl
@[inherit_doc] scoped infixl:81 " ⊵ " => GraySesqui.wr
@[inherit_doc] scoped infixr:81 " ⊴₃ " => GraySesqui.wl₃
@[inherit_doc] scoped infixl:81 " ⊵₃ " => GraySesqui.wr₃
@[inherit_doc] scoped infixr:81 " ⊴₄ " => GraySesqui.wl₄
@[inherit_doc] scoped infixl:81 " ⊵₄ " => GraySesqui.wr₄

attribute [simp] wl_id wl_comp id_wr comp_wr wl₃_id wl₃_comp id_wr₃ comp_wr₃ wl₄_id wl₄_comp
  id_wr₄ comp_wr₄

end GraySesqui

/-! ## Gray categories as Gray-enriched sesquicategories -/

/-- A Gray category, as a Gray-enriched sesquicategory whose 4-cells are equalities of 3-cells. -/
def StrictGray4 (B : Type u) := B

namespace StrictGray4

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

instance : Category.{v} (StrictGray4 B) := inferInstanceAs (Category B)

/-- The Gray-enriched sesquicategory of a Gray category: each hom is the Gray category of its
strict 2-category of 2- and 3-cells (`StrictGray`), and whiskering by 1-cells is the whiskering
of the Gray category. -/
instance : GraySesqui.{0, w₃, w₂, v} (StrictGray4 B) where
  homCat a b := @StrictGray.instCategory (a ⟶ b) (homBicategory (B := B) a b)
    (homStrict (B := B) a b)
  homGray a b := @StrictGray.instGrayCategory (a ⟶ b) (homBicategory (B := B) a b)
    (homStrict (B := B) a b)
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
  wassoc₄ := by intros; rfl

end StrictGray4

end Diagram.Internal.Eval
