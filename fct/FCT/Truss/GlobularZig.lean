module

public import FCT.Truss.ZIterFaces
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Globular zigzag maps

A zigzag map is **globular** (Reutter–Vicary, *High-level methods for homotopy construction in
associative n-categories*, arXiv:1902.03831; HRV `:565`) when all its regular slices are
identities: each regular level `r_i` of the target is labelled by the same object as the regular
level `r_(fʳ i)` of the source, and the regular slice is the identity there (as `eqToHom`).
Globular maps contain the identities and are closed under composition, so they form a wide
subcategory of `Zig C` (`docs/ReferenceResults.md` row `ZZ4`).  Over the identification of
zigzag maps with labelled bordisms (`Zig.homEquiv`), they are the labelled bordisms whose
regular cross labels are identities.

## Main declarations

* `Zig.Hom.IsGlobular f`, `isGlobular_id`, `IsGlobular.comp`.
* `Zig.globularMaps C : MorphismProperty (Zig C)`, multiplicative.
* **`Zig.Glob C`**, the wide subcategory of globular maps, with its inclusion `Zig.Glob.incl`.
* `Zig.Hom.IsGlobular.face_obj_eq`, `IsGlobular.face_map`: a globular map has equal end labels and
  is sent to an identity by the face functors `Zig.face ε`.
* Checks: identities, and `regularStepZ` is not globular.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u₁ v₁

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

namespace Hom

variable {X Y Z : Zig C}

/-- A zigzag map is **globular** if every regular slice is an identity. -/
def IsGlobular (f : X ⟶ Y) : Prop :=
  ∀ i, ∃ e : X.reg (fr f i) = Y.reg i, rslice f i = eqToHom e

theorem isGlobular_id (X : Zig C) : IsGlobular (𝟙 X) := fun i =>
  ⟨congrArg X.reg (fr_id X i), rslice_id X i⟩

theorem IsGlobular.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsGlobular f) (hg : IsGlobular g) :
    IsGlobular (f ≫ g) := fun i => by
  obtain ⟨e₁, h₁⟩ := hf (fr g i)
  obtain ⟨e₂, h₂⟩ := hg i
  refine ⟨(congrArg X.reg (fr_comp f g i)).trans (e₁.trans e₂), ?_⟩
  rw [rslice_comp, h₁, h₂, eqToHom_trans, eqToHom_trans]

/-- The labels of a globular map agree at the ends. -/
theorem IsGlobular.face_obj_eq {f : X ⟶ Y} (hf : IsGlobular f) (ε : Bool) :
    (face ε).obj X = (face ε).obj Y := by
  obtain ⟨e, -⟩ := hf (endIdx Y.len ε)
  rw [fr_endIdx] at e
  exact e

/-- **The face functors send globular maps to identities.** -/
theorem IsGlobular.face_map {f : X ⟶ Y} (hf : IsGlobular f) (ε : Bool) :
    (face ε).map f = eqToHom (hf.face_obj_eq ε) := by
  obtain ⟨e, h⟩ := hf (endIdx Y.len ε)
  change eqToHom _ ≫ rslice f _ = _
  rw [h, eqToHom_trans]
  rfl

end Hom

/-- The globular zigzag maps. -/
def globularMaps (C : Type u₁) [Category.{v₁} C] : MorphismProperty (Zig C) :=
  fun _ _ f => Hom.IsGlobular f

instance (C : Type u₁) [Category.{v₁} C] : (globularMaps C).IsMultiplicative where
  id_mem X := Hom.isGlobular_id X
  comp_mem _ _ hf hg := Hom.IsGlobular.comp hf hg

/-- **The category of zigzags and globular zigzag maps**, a wide subcategory of `Zig C`. -/
abbrev Glob (C : Type u₁) [Category.{v₁} C] := WideSubcategory (globularMaps C)

/-- The inclusion of globular maps into all zigzag maps. -/
noncomputable abbrev Glob.incl (C : Type u₁) [Category.{v₁} C] : Glob C ⥤ Zig C :=
  wideSubcategoryInclusion _

/-! ### Checks -/

example (X : Zig C) : Hom.IsGlobular (𝟙 X) := Hom.isGlobular_id X

/-- The regular step `0 ⟶ 1` (a zigzag map of length-zero zigzags with a nonidentity regular
slice) is not globular. -/
example : ¬ Hom.IsGlobular regularStepZ := fun h => by
  obtain ⟨e, -⟩ := h 0
  change (0 : Fin 2) = 1 at e
  exact absurd e (by decide)

end Zig

end FCT.Truss
