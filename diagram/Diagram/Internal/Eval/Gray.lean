module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Diagram.Internal.Eval.Gray — Gray categories (PLAN §7.1 K1, `n = 3`)

A **Gray category** (Gordon–Power–Street) is a semistrict 3-category: everything is strict except
the interchange of 2-cells, which holds up to an invertible 3-cell, the *interchanger*. Dorn's
associative 3-categories are unbiased Gray categories (`anc.tex` 9769–10064), so Gray categories
are the stated models of K1 in dimension 3.

Mathlib has no Gray categories. A `Bicategory` satisfies the interchange law
(`whisker_exchange`), so it cannot be the 2-cell layer. `GrayCategory B` is a mixin on a Mathlib
category `B` (0- and 1-cells, strictly associative and unital):

* each hom `a ⟶ b` is a strict 2-category, a Mathlib `Bicategory` with `Bicategory.Strict`.
  Its 1-morphisms are the 2-cells of `B`, and its 2-morphisms are the 3-cells. Vertical
  composition of 2-cells and all composition of 3-cells along 2-cells live here, and there the
  interchange law holds;
* whiskering by a 1-cell on either side (`f ⊲ η`, `η ⊳ g` on 2-cells, `f ⊲₃ Θ`, `Θ ⊳₃ g` on
  3-cells) is a strict 2-functor between hom 2-categories, and it is strictly associative and
  unital in the 1-cell (the equations carry `eqToHom` for the 1-cell associativity of `B`);
* the **interchanger** `ι α β : α ⊳ g ≫ f' ⊲ β ≅ f ⊲ β ≫ α ⊳ g'` is an invertible 3-cell,
  natural in `α` and `β`, compatible with vertical composition in each variable, and compatible
  with whiskering by 1-cells (`ι (h ⊲ α) β = h ⊲₃ ι α β`, `ι (α ⊳ h) β = ι α (h ⊲ β)`,
  `ι α (β ⊳ h) = ι α β ⊳₃ h`, up to the associativity of `B`).

The axioms are those of the unpacked definition of a Gray category (as in Gurski, *Coherence in
three-dimensional category theory*). The unit axioms `ι 𝟙 β = 𝟙` and `ι α 𝟙 = 𝟙` follow from composition and
invertibility (`interchange_id_left`, `interchange_id_right`). This is Dorn's observation that
strict unitality forces `𝔐(ir_{α,id}) = id` (`anc.tex`, the worked example in dimension 3).

**Strict 2-categories.** A strict 2-category in Mathlib's sense (`Bicategory` with
`Bicategory.Strict`) is a Gray category whose 3-cells are equalities of 2-cells, with the
interchanger the identity given by `whisker_exchange` (`StrictGray`, `StrictGray.interchange_hom`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open CategoryTheory
open scoped Bicategory

universe w₃ w₂ v u

/-- A **Gray category** on a category `B`: strict 2-categories of 2- and 3-cells on each hom,
strict whiskering by 1-cells, and an invertible interchanger 3-cell satisfying the Gray axioms. -/
class GrayCategory (B : Type u) [Category.{v} B] where
  /-- Each hom is a 2-category: 2-cells are its 1-morphisms, 3-cells its 2-morphisms. -/
  homBicategory : ∀ a b : B, Bicategory.{w₃, w₂} (a ⟶ b)
  /-- Each hom 2-category is strict. -/
  homStrict : ∀ a b : B, Bicategory.Strict (a ⟶ b)
  /-- Left whiskering of a 2-cell by a 1-cell. -/
  whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h
  /-- Right whiskering of a 2-cell by a 1-cell. -/
  whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h
  /-- Left whiskering of a 3-cell by a 1-cell. -/
  whiskerLeft₃ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (Θ : η ⟶ θ) :
    whiskerLeft f η ⟶ whiskerLeft f θ
  /-- Right whiskering of a 3-cell by a 1-cell. -/
  whiskerRight₃ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) (h : b ⟶ c) :
    whiskerRight η h ⟶ whiskerRight θ h
  -- whiskering is a strict 2-functor on the hom 2-categories
  whiskerLeft_id {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : whiskerLeft f (𝟙 g) = 𝟙 (f ≫ g)
  whiskerLeft_comp {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (η : g ⟶ h) (θ : h ⟶ i) :
    whiskerLeft f (η ≫ θ) = whiskerLeft f η ≫ whiskerLeft f θ
  id_whiskerRight {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : whiskerRight (𝟙 f) g = 𝟙 (f ≫ g)
  comp_whiskerRight {a b c : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    whiskerRight (η ≫ θ) i = whiskerRight η i ≫ whiskerRight θ i
  whiskerLeft₃_id {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    whiskerLeft₃ f (𝟙 η) = 𝟙 (whiskerLeft f η)
  whiskerLeft₃_comp {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ κ : g ⟶ h} (Θ : η ⟶ θ)
    (Φ : θ ⟶ κ) : whiskerLeft₃ f (Θ ≫ Φ) = whiskerLeft₃ f Θ ≫ whiskerLeft₃ f Φ
  id_whiskerRight₃ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    whiskerRight₃ (𝟙 η) h = 𝟙 (whiskerRight η h)
  comp_whiskerRight₃ {a b c : B} {f g : a ⟶ b} {η θ κ : f ⟶ g} (Θ : η ⟶ θ) (Φ : θ ⟶ κ)
    (h : b ⟶ c) : whiskerRight₃ (Θ ≫ Φ) h = whiskerRight₃ Θ h ≫ whiskerRight₃ Φ h
  whiskerLeft₃_whiskerLeft {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (η : g ⟶ h) {θ θ' : h ⟶ i}
    (Θ : θ ⟶ θ') : whiskerLeft₃ f (η ◁ Θ) = eqToHom (whiskerLeft_comp f η θ) ≫
      whiskerLeft f η ◁ whiskerLeft₃ f Θ ≫ eqToHom (whiskerLeft_comp f η θ').symm
  whiskerLeft₃_whiskerRight {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} {η η' : g ⟶ h}
    (Θ : η ⟶ η') (θ : h ⟶ i) : whiskerLeft₃ f (Θ ▷ θ) = eqToHom (whiskerLeft_comp f η θ) ≫
      whiskerLeft₃ f Θ ▷ whiskerLeft f θ ≫ eqToHom (whiskerLeft_comp f η' θ).symm
  whiskerRight₃_whiskerLeft {a b c : B} {f g h : a ⟶ b} (η : f ⟶ g) {θ θ' : g ⟶ h}
    (Θ : θ ⟶ θ') (i : b ⟶ c) : whiskerRight₃ (η ◁ Θ) i = eqToHom (comp_whiskerRight η θ i) ≫
      whiskerRight η i ◁ whiskerRight₃ Θ i ≫ eqToHom (comp_whiskerRight η θ' i).symm
  whiskerRight₃_whiskerRight {a b c : B} {f g h : a ⟶ b} {η η' : f ⟶ g} (Θ : η ⟶ η')
    (θ : g ⟶ h) (i : b ⟶ c) : whiskerRight₃ (Θ ▷ θ) i = eqToHom (comp_whiskerRight η θ i) ≫
      whiskerRight₃ Θ i ▷ whiskerRight θ i ≫ eqToHom (comp_whiskerRight η' θ i).symm
  -- whiskering is strictly associative and unital in the 1-cell, on 2-cells
  id_whiskerLeft {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerLeft (𝟙 a) η = eqToHom (Category.id_comp f) ≫ η ≫ eqToHom (Category.id_comp g).symm
  comp_whiskerLeft {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    whiskerLeft (f ≫ g) η = eqToHom (Category.assoc f g h) ≫ whiskerLeft f (whiskerLeft g η) ≫
      eqToHom (Category.assoc f g h').symm
  whiskerRight_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerRight η (𝟙 b) = eqToHom (Category.comp_id f) ≫ η ≫ eqToHom (Category.comp_id g).symm
  whiskerRight_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    whiskerRight η (g ≫ h) = eqToHom (Category.assoc f g h).symm ≫
      whiskerRight (whiskerRight η g) h ≫ eqToHom (Category.assoc f' g h)
  whisker_assoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    whiskerRight (whiskerLeft f η) h = eqToHom (Category.assoc f g h) ≫
      whiskerLeft f (whiskerRight η h) ≫ eqToHom (Category.assoc f g' h).symm
  -- the same on 3-cells
  id_whiskerLeft₃ {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) :
    whiskerLeft₃ (𝟙 a) Θ = eqToHom (id_whiskerLeft η) ≫
      eqToHom (Category.id_comp f) ◁ Θ ▷ eqToHom (Category.id_comp g).symm ≫
      eqToHom (id_whiskerLeft θ).symm
  comp_whiskerLeft₃ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} {η θ : h ⟶ h'}
    (Θ : η ⟶ θ) : whiskerLeft₃ (f ≫ g) Θ = eqToHom (comp_whiskerLeft f g η) ≫
      eqToHom (Category.assoc f g h) ◁ whiskerLeft₃ f (whiskerLeft₃ g Θ) ▷
        eqToHom (Category.assoc f g h').symm ≫ eqToHom (comp_whiskerLeft f g θ).symm
  whiskerRight₃_id {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ⟶ θ) :
    whiskerRight₃ Θ (𝟙 b) = eqToHom (whiskerRight_id η) ≫
      eqToHom (Category.comp_id f) ◁ Θ ▷ eqToHom (Category.comp_id g).symm ≫
      eqToHom (whiskerRight_id θ).symm
  whiskerRight₃_comp {a b c d : B} {f f' : a ⟶ b} {η θ : f ⟶ f'} (Θ : η ⟶ θ) (g : b ⟶ c)
    (h : c ⟶ d) : whiskerRight₃ Θ (g ≫ h) = eqToHom (whiskerRight_comp η g h) ≫
      eqToHom (Category.assoc f g h).symm ◁ whiskerRight₃ (whiskerRight₃ Θ g) h ▷
        eqToHom (Category.assoc f' g h) ≫ eqToHom (whiskerRight_comp θ g h).symm
  whisker_assoc₃ {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} {η θ : g ⟶ g'} (Θ : η ⟶ θ)
    (h : c ⟶ d) : whiskerRight₃ (whiskerLeft₃ f Θ) h = eqToHom (whisker_assoc f η h) ≫
      eqToHom (Category.assoc f g h) ◁ whiskerLeft₃ f (whiskerRight₃ Θ h) ▷
        eqToHom (Category.assoc f g' h).symm ≫ eqToHom (whisker_assoc f θ h).symm
  /-- The interchanger. -/
  interchange {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    whiskerRight α g ≫ whiskerLeft f' β ≅ whiskerLeft f β ≫ whiskerRight α g'
  -- naturality
  interchange_naturality_left {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {α α' : f ⟶ f'}
    (Θ : α ⟶ α') (β : g ⟶ g') :
    whiskerRight₃ Θ g ▷ whiskerLeft f' β ≫ (interchange α' β).hom =
      (interchange α β).hom ≫ whiskerLeft f β ◁ whiskerRight₃ Θ g'
  interchange_naturality_right {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f')
    {β β' : g ⟶ g'} (Φ : β ⟶ β') :
    whiskerRight α g ◁ whiskerLeft₃ f' Φ ≫ (interchange α β').hom =
      (interchange α β).hom ≫ whiskerLeft₃ f Φ ▷ whiskerRight α g'
  -- vertical composition in each variable
  interchange_comp_left {a b c : B} {f f' f'' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f')
    (α' : f' ⟶ f'') (β : g ⟶ g') :
    (interchange (α ≫ α') β).hom =
      eqToHom (by rw [comp_whiskerRight, Category.assoc]) ≫
        whiskerRight α g ◁ (interchange α' β).hom ≫ eqToHom (Category.assoc _ _ _).symm ≫
        (interchange α β).hom ▷ whiskerRight α' g' ≫
        eqToHom (by rw [comp_whiskerRight, Category.assoc])
  interchange_comp_right {a b c : B} {f f' : a ⟶ b} {g g' g'' : b ⟶ c} (α : f ⟶ f')
    (β : g ⟶ g') (β' : g' ⟶ g'') :
    (interchange α (β ≫ β')).hom =
      eqToHom (by rw [whiskerLeft_comp, Category.assoc]) ≫
        (interchange α β).hom ▷ whiskerLeft f' β' ≫ eqToHom (Category.assoc _ _ _) ≫
        whiskerLeft f β ◁ (interchange α β').hom ≫
        eqToHom (by rw [whiskerLeft_comp, Category.assoc])
  -- whiskering by 1-cells
  whiskerLeft₃_interchange {z a b c : B} (h : z ⟶ a) {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : f ⟶ f') (β : g ⟶ g') :
    whiskerLeft₃ h (interchange α β).hom =
      eqToHom (by simp only [whiskerLeft_comp, whisker_assoc, comp_whiskerLeft, Category.assoc,
          eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]) ≫
        eqToHom (Category.assoc h f g).symm ◁
          (interchange (whiskerLeft h α) β).hom ▷ eqToHom (Category.assoc h f' g') ≫
        eqToHom (by simp only [whiskerLeft_comp, whisker_assoc, comp_whiskerLeft, Category.assoc,
          eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp])
  interchange_whiskerRight_left {a b c d : B} {f f' : a ⟶ b} (α : f ⟶ f') (h : b ⟶ c)
    {g g' : c ⟶ d} (β : g ⟶ g') :
    (interchange (whiskerRight α h) β).hom =
      eqToHom (by simp only [whiskerRight_comp, comp_whiskerLeft, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) ≫
        eqToHom (Category.assoc f h g) ◁
          (interchange α (whiskerLeft h β)).hom ▷ eqToHom (Category.assoc f' h g').symm ≫
        eqToHom (by simp only [whiskerRight_comp, comp_whiskerLeft, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id])
  whiskerRight₃_interchange {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f')
    (β : g ⟶ g') (h : c ⟶ d) :
    whiskerRight₃ (interchange α β).hom h =
      eqToHom (by simp only [comp_whiskerRight, whiskerRight_comp, whisker_assoc,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) ≫
        eqToHom (Category.assoc f g h) ◁
          (interchange α (whiskerRight β h)).hom ▷ eqToHom (Category.assoc f' g' h).symm ≫
        eqToHom (by simp only [comp_whiskerRight, whiskerRight_comp, whisker_assoc,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

namespace GrayCategory

attribute [instance_reducible, instance] homBicategory
attribute [instance] homStrict

@[inherit_doc] scoped infixr:81 " ⊲ " => GrayCategory.whiskerLeft
@[inherit_doc] scoped infixl:81 " ⊳ " => GrayCategory.whiskerRight
@[inherit_doc] scoped infixr:81 " ⊲₃ " => GrayCategory.whiskerLeft₃
@[inherit_doc] scoped infixl:81 " ⊳₃ " => GrayCategory.whiskerRight₃

attribute [simp] whiskerLeft_id whiskerLeft_comp id_whiskerRight comp_whiskerRight whiskerLeft₃_id
  whiskerLeft₃_comp id_whiskerRight₃ comp_whiskerRight₃

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂} B]

section Transport

variable {a b : B}

/-- Whiskering a 3-cell by a 2-cell that equals an identity. -/
theorem whiskerLeft_of_eq_id {f g : a ⟶ b} {X : f ⟶ f} (p : X = 𝟙 f) {η θ : f ⟶ g}
    (Θ : η ⟶ θ) : X ◁ Θ = eqToHom (by rw [p, Category.id_comp]) ≫ Θ ≫
      eqToHom (by rw [p, Category.id_comp]) := by
  subst p
  simp [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso]

/-- Whiskering a 3-cell by a 2-cell that equals an identity, on the right. -/
theorem whiskerRight_of_eq_id {f g : a ⟶ b} {X : g ⟶ g} (p : X = 𝟙 g) {η θ : f ⟶ g}
    (Θ : η ⟶ θ) : Θ ▷ X = eqToHom (by rw [p, Category.comp_id]) ≫ Θ ≫
      eqToHom (by rw [p, Category.comp_id]) := by
  subst p
  simp [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso]

end Transport

section Interchanger

variable {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}

theorem interchange_congr_left {α α' : f ⟶ f'} (h : α = α') (β : g ⟶ g') :
    (interchange α β).hom = eqToHom (by rw [h]) ≫ (interchange α' β).hom ≫ eqToHom (by rw [h]) := by
  subst h; simp

theorem interchange_congr_right (α : f ⟶ f') {β β' : g ⟶ g'} (h : β = β') :
    (interchange α β).hom = eqToHom (by rw [h]) ≫ (interchange α β').hom ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- An iso `x` with `x = x ≫ eqToHom p ≫ x` is `eqToHom p.symm`. -/
theorem eq_eqToHom_of_idem {C : Type*} [Category C] {X Y : C} (x : X ≅ Y) (p : Y = X)
    (h : x.hom = x.hom ≫ eqToHom p ≫ x.hom) : x.hom = eqToHom p.symm := by
  have h' : x.hom ≫ 𝟙 Y = x.hom ≫ (eqToHom p ≫ x.hom) := by simpa using h
  have := (cancel_epi x.hom).mp h'
  calc x.hom = eqToHom p.symm ≫ (eqToHom p ≫ x.hom) := by simp
    _ = eqToHom p.symm := by rw [← this, Category.comp_id]

/-- Cancelling transports around an idempotent-like equation. -/
theorem eq_eqToHom_of_idem' {C : Type*} [Category C] {X X' Y Y' : C} (x : X ≅ Y)
    (p₁ p₁' : X' = X) (p₂ p₂' : Y = Y') (p : Y = X)
    (h : eqToHom p₁ ≫ x.hom ≫ eqToHom p₂ = eqToHom p₁' ≫ x.hom ≫ eqToHom p ≫ x.hom ≫ eqToHom p₂') :
    x.hom = eqToHom p.symm := by
  refine eq_eqToHom_of_idem x p ?_
  have := congrArg (fun t => eqToHom p₁.symm ≫ t ≫ eqToHom p₂.symm) h
  simpa using this

/-- **The interchanger with an identity on the left is an identity**: a consequence of the
composition axiom and invertibility. -/
theorem interchange_id_left (β : g ⟶ g') :
    (interchange (𝟙 f) β).hom = eqToHom (by
      rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]) := by
  have h := interchange_comp_left (𝟙 f) (𝟙 f) β
  rw [interchange_congr_left (Category.id_comp (𝟙 f)) β,
    whiskerLeft_of_eq_id (id_whiskerRight f g), whiskerRight_of_eq_id (id_whiskerRight f g')] at h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  exact eq_eqToHom_of_idem' _ _ _ _ _ _ h

/-- **The interchanger with an identity on the right is an identity.** -/
theorem interchange_id_right (α : f ⟶ f') :
    (interchange α (𝟙 g)).hom = eqToHom (by
      rw [whiskerLeft_id, whiskerLeft_id, Category.id_comp, Category.comp_id]) := by
  have h := interchange_comp_right α (𝟙 g) (𝟙 g)
  rw [interchange_congr_right α (Category.id_comp (𝟙 g)),
    whiskerRight_of_eq_id (whiskerLeft_id f' g), whiskerLeft_of_eq_id (whiskerLeft_id f g)] at h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  exact eq_eqToHom_of_idem' _ _ _ _ _ _ h

end Interchanger

end GrayCategory

/-! ## Strict 2-categories as Gray categories -/

/-- The hom categories of `thinBicategory`: a morphism between two 1-morphisms is an equality. -/
abbrev thinHom (C : Type u) [Category.{v} C] (X Y : C) : Category.{0} (X ⟶ Y) where
  Hom f g := PLift (f = g)
  id _ := ⟨rfl⟩
  comp p q := ⟨p.down.trans q.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The isomorphism of `thinHom` given by an equality. -/
abbrev thinIso {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y} (p : f = g) :
    @Iso _ (thinHom C X Y) f g :=
  @Iso.mk _ (thinHom C X Y) f g ⟨p⟩ ⟨p.symm⟩ rfl rfl

/-- A category as a 2-category whose 2-morphisms are equalities. -/
abbrev thinBicategory (C : Type u) [Category.{v} C] : Bicategory.{0, v} C where
  homCategory := thinHom C
  whiskerLeft f _ _ η := ⟨congrArg (f ≫ ·) η.down⟩
  whiskerRight η h := ⟨congrArg (· ≫ h) η.down⟩
  associator f g h := thinIso (Category.assoc f g h)
  leftUnitor f := thinIso (Category.id_comp f)
  rightUnitor f := thinIso (Category.comp_id f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := rfl
  comp_whiskerLeft _ _ _ _ _ := rfl
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := rfl
  whiskerRight_comp _ _ _ := rfl
  whisker_assoc _ _ _ _ _ := rfl
  whisker_exchange _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

theorem thinBicategory_strict (C : Type u) [Category.{v} C] :
    @Bicategory.Strict C (thinBicategory C) :=
  @Bicategory.Strict.mk C (thinBicategory C) Category.id_comp Category.comp_id Category.assoc
    (fun _ => Iso.ext (PLift.ext rfl)) (fun _ => Iso.ext (PLift.ext rfl))
    (fun _ _ _ => Iso.ext (PLift.ext rfl))

/-- A strict 2-category, as a Gray category whose 3-cells are equalities of 2-cells. -/
def StrictGray (B : Type u) := B

namespace StrictGray

variable {B : Type u} [Bicategory.{w₂, v} B] [Bicategory.Strict B]

section Laws

open Bicategory

variable {a b c d : B}

theorem comp_whiskerLeft' (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    (f ≫ g) ◁ η = eqToHom (Strict.assoc f g h) ≫ f ◁ g ◁ η ≫ eqToHom (Strict.assoc f g h').symm := by
  simp [Bicategory.comp_whiskerLeft, Strict.associator_eqToIso]

theorem id_whiskerLeft' {f g : a ⟶ b} (η : f ⟶ g) :
    𝟙 a ◁ η = eqToHom (Strict.id_comp f) ≫ η ≫ eqToHom (Strict.id_comp g).symm := by
  simp [Bicategory.id_whiskerLeft, Strict.leftUnitor_eqToIso]

theorem whiskerRight_id' {f g : a ⟶ b} (η : f ⟶ g) :
    η ▷ 𝟙 b = eqToHom (Strict.comp_id f) ≫ η ≫ eqToHom (Strict.comp_id g).symm := by
  simp [Bicategory.whiskerRight_id, Strict.rightUnitor_eqToIso]

theorem whiskerRight_comp' {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    η ▷ (g ≫ h) = eqToHom (Strict.assoc f g h).symm ≫ η ▷ g ▷ h ≫ eqToHom (Strict.assoc f' g h) := by
  simp [Bicategory.whiskerRight_comp, Strict.associator_eqToIso]

theorem whisker_assoc' (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    (f ◁ η) ▷ h = eqToHom (Strict.assoc f g h) ≫ f ◁ η ▷ h ≫ eqToHom (Strict.assoc f g' h).symm := by
  simp [Bicategory.whisker_assoc, Strict.associator_eqToIso]

end Laws

instance : Category.{v} (StrictGray B) := inferInstanceAs (Category B)

/-- The Gray structure of a strict 2-category: 3-cells are equalities, and the interchanger is
the identity given by the interchange law. -/
instance : GrayCategory.{0, w₂, v} (StrictGray B) where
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
  id_whiskerLeft η := id_whiskerLeft' (B := B) η
  comp_whiskerLeft f g _ _ η := comp_whiskerLeft' (B := B) f g η
  whiskerRight_id η := whiskerRight_id' (B := B) η
  whiskerRight_comp η g h := whiskerRight_comp' (B := B) η g h
  whisker_assoc f _ _ η h := whisker_assoc' (B := B) f η h
  id_whiskerLeft₃ := by intros; rfl
  comp_whiskerLeft₃ := by intros; rfl
  whiskerRight₃_id := by intros; rfl
  whiskerRight₃_comp := by intros; rfl
  whisker_assoc₃ := by intros; rfl
  interchange {a _ c} _ _ _ _ α β := @thinIso (a ⟶ c) (Bicategory.homCategory (B := B) a c) _ _ _ _
    (Bicategory.whisker_exchange (B := B) α β).symm
  interchange_naturality_left := by intros; rfl
  interchange_naturality_right := by intros; rfl
  interchange_comp_left := by intros; rfl
  interchange_comp_right := by intros; rfl
  whiskerLeft₃_interchange := by intros; rfl
  interchange_whiskerRight_left := by intros; rfl
  whiskerRight₃_interchange := by intros; rfl

/-- **The interchanger of a strict 2-category is an identity**: the 3-cell given by the
interchange law. -/
theorem interchange_hom {a b c : StrictGray B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f')
    (β : g ⟶ g') :
    (GrayCategory.interchange α β).hom =
      eqToHom (by exact (Bicategory.whisker_exchange (B := B) α β).symm) := rfl

end StrictGray

end Diagram.Internal.Eval
