module

public import Diagram.Internal.Eval.GraySesqui

/-!
# Diagram.Internal.Eval.GraySesquiI — the interchanger of 2-cells along a 0-cell
(PLAN §7.1 K1, `n = 4`)

`GraySesqui B` has no interchanger of two 2-cells composed along a 0-cell. In a semistrict
4-category it is an invertible 3-cell, as in a Gray category (`Eval.Gray`), but it is natural in
3-cells only up to invertible 4-cells. `GraySesquiI B` is this extra structure on a
`GraySesqui`:

* the **interchanger** `ι α β : α ⊵ g ≫ f' ⊴ β ≅ f ⊴ β ≫ α ⊵ g'`, an invertible 3-cell (an
  isomorphism of 2-cells in the hom Gray category of `a ⟶ c`);
* its **naturality 4-cells** `ιL Θ β` and `ιR α Φ`, invertible 4-cells (isomorphisms of
  3-cells) in place of the naturality equations of a Gray category;
* the laws of a Gray interchanger that hold strictly one dimension up: the interchanger of a
  composite in each variable (`ι_comp_left`, `ι_comp_right`) and of whiskered 2-cells
  (`wl₃_ι`, `ι_wr_left`, `wr₃_ι`), as equations of 3-cells.

**Support boundary.** The coherence axioms of the naturality 4-cells (their behaviour on
composites and identities of 3-cells, on 4-cells, and with whiskering and the interchanger of
3-cells) are not stated. The values of 3-diagrams use only `ι`; the naturality and braid 4-cells
of the block interchanger (`Eval.BlkS`) use `ιR`.

**Gray categories.** `StrictGray4 B` is a `GraySesquiI` for every Gray category `B`: the
interchanger is the Gray interchanger, and the naturality 4-cells are its naturality equations.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-- **The interchanger of 2-cells along a 0-cell** on a Gray-enriched sesquicategory: an
invertible 3-cell, natural in 3-cells up to invertible 4-cells. -/
class GraySesquiI (B : Type u) [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B] where
  /-- The interchanger of two 2-cells along a 0-cell. -/
  ι {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    α ⊵ g ≫ f' ⊴ β ≅ f ⊴ β ≫ α ⊵ g'
  /-- Naturality in the left 2-cell, up to an invertible 4-cell. -/
  ιL {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {α α' : f ⟶ f'} (Θ : α ⟶ α') (β : g ⟶ g') :
    (Θ ⊵₃ g) ⊳ (f' ⊴ β) ≫ (ι α' β).hom ≅ (ι α β).hom ≫ (f ⊴ β) ⊲ (Θ ⊵₃ g')
  /-- Naturality in the right 2-cell, up to an invertible 4-cell. -/
  ιR {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') {β β' : g ⟶ g'} (Φ : β ⟶ β') :
    (α ⊵ g) ⊲ (f' ⊴₃ Φ) ≫ (ι α β').hom ≅ (ι α β).hom ≫ (f ⊴₃ Φ) ⊳ (α ⊵ g')
  -- vertical composition in each variable
  ι_comp_left {a b c : B} {f f' f'' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (α' : f' ⟶ f'')
    (β : g ⟶ g') :
    (ι (α ≫ α') β).hom =
      eqToHom (by rw [comp_wr, Category.assoc]) ≫
        (α ⊵ g) ⊲ (ι α' β).hom ≫ eqToHom (Category.assoc _ _ _).symm ≫
        (ι α β).hom ⊳ (α' ⊵ g') ≫ eqToHom (by rw [comp_wr, Category.assoc])
  ι_comp_right {a b c : B} {f f' : a ⟶ b} {g g' g'' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g')
    (β' : g' ⟶ g'') :
    (ι α (β ≫ β')).hom =
      eqToHom (by rw [wl_comp, Category.assoc]) ≫
        (ι α β).hom ⊳ (f' ⊴ β') ≫ eqToHom (Category.assoc _ _ _) ≫
        (f ⊴ β) ⊲ (ι α β').hom ≫ eqToHom (by rw [wl_comp, Category.assoc])
  -- whiskering by 1-cells
  wl₃_ι {z a b c : B} (h : z ⟶ a) {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    h ⊴₃ (ι α β).hom =
      eqToHom (by simp only [wl_comp, wassoc, comp_wl, Category.assoc, eqToHom_trans,
          eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]) ≫
        eqToHom (Category.assoc h f g).symm ⊲ (ι (h ⊴ α) β).hom ⊳
          eqToHom (Category.assoc h f' g') ≫
        eqToHom (by simp only [wl_comp, wassoc, comp_wl, Category.assoc, eqToHom_trans,
          eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp])
  ι_wr_left {a b c d : B} {f f' : a ⟶ b} (α : f ⟶ f') (h : b ⟶ c) {g g' : c ⟶ d}
    (β : g ⟶ g') :
    (ι (α ⊵ h) β).hom =
      eqToHom (by simp only [wr_comp, comp_wl, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]) ≫
        eqToHom (Category.assoc f h g) ⊲ (ι α (h ⊴ β)).hom ⊳ eqToHom (Category.assoc f' h g').symm ≫
        eqToHom (by simp only [wr_comp, comp_wl, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id])
  wr₃_ι {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') (h : c ⟶ d) :
    (ι α β).hom ⊵₃ h =
      eqToHom (by simp only [comp_wr, wr_comp, wassoc, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]) ≫
        eqToHom (Category.assoc f g h) ⊲ (ι α (β ⊵ h)).hom ⊳ eqToHom (Category.assoc f' g' h).symm ≫
        eqToHom (by simp only [comp_wr, wr_comp, wassoc, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id])

/-! ## Gray categories -/

namespace StrictGray4

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

/-- The interchanger of a Gray category, with its naturality equations as 4-cells. -/
instance : GraySesquiI.{0, w₃, w₂, v} (StrictGray4 B) where
  ι α β := ⟨(GrayCategory.interchange (B := B) α β).hom,
    (GrayCategory.interchange (B := B) α β).inv,
    (GrayCategory.interchange (B := B) α β).hom_inv_id,
    (GrayCategory.interchange (B := B) α β).inv_hom_id⟩
  ιL Θ β := ⟨⟨GrayCategory.interchange_naturality_left (B := B) Θ β⟩,
    ⟨(GrayCategory.interchange_naturality_left (B := B) Θ β).symm⟩, rfl, rfl⟩
  ιR α _ _ Φ := ⟨⟨GrayCategory.interchange_naturality_right (B := B) α Φ⟩,
    ⟨(GrayCategory.interchange_naturality_right (B := B) α Φ).symm⟩, rfl, rfl⟩
  ι_comp_left α α' β := GrayCategory.interchange_comp_left (B := B) α α' β
  ι_comp_right α β β' := GrayCategory.interchange_comp_right (B := B) α β β'
  wl₃_ι h _ _ _ _ α β := GrayCategory.whiskerLeft₃_interchange (B := B) h α β
  ι_wr_left α h _ _ β := GrayCategory.interchange_whiskerRight_left (B := B) α h β
  wr₃_ι α β h := GrayCategory.whiskerRight₃_interchange (B := B) α β h

end StrictGray4

end Diagram.Internal.Eval
