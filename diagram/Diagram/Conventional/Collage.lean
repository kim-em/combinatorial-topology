module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The collage bicategory of a left action

A left action of a monoidal category `C` on a category `D` is the same thing as a bicategory with
two objects `act` and `mod`, with

* `act ⟶ act` the monoidal category `C` (composition `c ≫ c' = c ⊗ c'`),
* `act ⟶ mod` the category `D` (composition `c ≫ d = c ⊙ₗ d`),
* `mod ⟶ mod` trivial and `mod ⟶ act` empty.

Under this reading `c ⊴ₗ g` is left whiskering, `φ ⊵ₗ d` is right whiskering, `αₗ` is the
associator and `λₗ` is the left unitor (C0 notes §3, criterion 2).  We build this bicategory
(`Collage C D`) as an honest instance of Mathlib's `Bicategory`, so that Mathlib's `bicategory`
coherence tactic (`BicategoryLike.eval` and `pureCoherence`) applies to it *unchanged*: no
evaluation lemma is re-proved.  The tactic layer (`Diagram.Tactic.ActionCoherence`) translates a
goal in `D` into the collage, where the translation is definitionally the identity on morphisms
(`Collage.down₂ (translate e) ≡ e`), runs `bicategory`, and transports the proof back.

Universe levels: all 1-cells live in `Type (max u₁ u₂)` and all 2-cells in `Type (max v₁ v₂)`;
`C` and `D` are lifted with `ULift`.
-/

@[expose] public section

namespace Diagram.Conventional

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ v₂ u₁ u₂ u v w u'

/-- The two objects of the collage bicategory of a left action of `C` on `D`. -/
@[nolint unusedArguments]
inductive Collage (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalLeftAction C D] : Type
  /-- The object whose endomorphisms are `C`. -/
  | act
  /-- The object such that `act ⟶ mod` is `D`. -/
  | mod

namespace Collage

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

/-- A category with its objects and morphisms lifted to higher universes. -/
@[reducible] def liftCat (X : Type u) [Category.{v} X] :
    Category.{max v w} (ULift.{u'} X) where
  Hom a b := ULift.{w} (a.down ⟶ b.down)
  id a := ⟨𝟙 a.down⟩
  comp f g := ⟨f.down ≫ g.down⟩

/-- The trivial category on one object. -/
@[reducible] def unitCat : Category.{w} PUnit.{u + 1} where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The empty category. -/
@[reducible] def emptyCat : Category.{w} PEmpty.{u + 1} where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

variable (C D) in
/-- The 1-cells of the collage. -/
def Hom : Collage C D → Collage C D → Type (max u₁ u₂)
  | act, act => ULift.{u₂} C
  | act, mod => ULift.{u₁} D
  | mod, mod => PUnit
  | mod, act => PEmpty

/-- The category of 1-cells between two objects of the collage. -/
@[reducible] def homCat : ∀ a b : Collage C D, Category.{max v₁ v₂} (Hom C D a b)
  | act, act => liftCat C
  | act, mod => liftCat D
  | mod, mod => unitCat
  | mod, act => emptyCat

/-- Composition of 1-cells: `c ≫ c' = c ⊗ c'` and `c ≫ d = c ⊙ₗ d`. -/
def comp : ∀ {a b c : Collage C D}, Hom C D a b → Hom C D b c → Hom C D a c
  | act, act, act, f, g => ⟨(ULift.down f : C) ⊗ (ULift.down g : C)⟩
  | act, act, mod, f, g => ⟨(ULift.down f : C) ⊙ₗ (ULift.down g : D)⟩
  | act, mod, mod, f, _ => f
  | mod, mod, mod, _, _ => ⟨⟩
  | act, mod, act, _, g => PEmpty.elim g
  | mod, act, _, f, _ => PEmpty.elim f
  | mod, mod, act, _, g => PEmpty.elim g

/-- Identity 1-cells. -/
def id : ∀ a : Collage C D, Hom C D a a
  | act => ⟨𝟙_ C⟩
  | mod => ⟨⟩

/-- The 1-categorical structure (a local instance; globally it comes from `bicategory`). -/
@[reducible] def catStruct : CategoryStruct (Collage C D) where
  Hom := Hom C D
  id := id
  comp := comp

attribute [local instance] catStruct

/-- The hom-categories, stated on `a ⟶ b`. -/
@[reducible] def homCategory (a b : Collage C D) : Category.{max v₁ v₂} (a ⟶ b) := homCat a b

attribute [local instance] homCategory

/-- An object of `C`, as a 1-cell `act ⟶ act`. -/
def ofC (c : C) : (act : Collage C D) ⟶ act := ULift.up c

/-- An object of `D`, as a 1-cell `act ⟶ mod`. -/
def ofD (d : D) : (act : Collage C D) ⟶ mod := ULift.up d

/-- The object of `C` underlying a 1-cell `act ⟶ act`. -/
def objC (x : (act : Collage C D) ⟶ act) : C := ULift.down x

/-- The object of `D` underlying a 1-cell `act ⟶ mod`. -/
def objD (x : (act : Collage C D) ⟶ mod) : D := ULift.down x

/-- A morphism of `C` as a 2-cell. -/
def homC {x y : (act : Collage C D) ⟶ act} (φ : objC x ⟶ objC y) : x ⟶ y := ULift.up φ

/-- A morphism of `D` as a 2-cell. -/
def homD {x y : (act : Collage C D) ⟶ mod} (g : objD x ⟶ objD y) : x ⟶ y := ULift.up g

/-- The morphism of `C` underlying a 2-cell. -/
def downC {x y : (act : Collage C D) ⟶ act} (η : x ⟶ y) : objC x ⟶ objC y := ULift.down η

/-- The morphism of `D` underlying a 2-cell. -/
def downD {x y : (act : Collage C D) ⟶ mod} (η : x ⟶ y) : objD x ⟶ objD y := ULift.down η

/-- The unique 2-cell between 1-cells `mod ⟶ mod`. -/
def homU (x y : (mod : Collage C D) ⟶ mod) : x ⟶ y := PUnit.unit

theorem ext_C {x y : (act : Collage C D) ⟶ act} {η θ : x ⟶ y} (h : downC η = downC θ) :
    η = θ := congrArg ULift.up h

theorem ext_D {x y : (act : Collage C D) ⟶ mod} {η θ : x ⟶ y} (h : downD η = downD θ) :
    η = θ := congrArg ULift.up h

theorem ext_U {x y : (mod : Collage C D) ⟶ mod} (η θ : x ⟶ y) : η = θ := rfl

@[simp] theorem downC_homC {x y : (act : Collage C D) ⟶ act} (φ : objC x ⟶ objC y) :
    downC (homC φ) = φ := rfl
@[simp] theorem downD_homD {x y : (act : Collage C D) ⟶ mod} (g : objD x ⟶ objD y) :
    downD (homD g) = g := rfl
@[simp] theorem downC_comp {x y z : (act : Collage C D) ⟶ act} (η : x ⟶ y) (θ : y ⟶ z) :
    downC (η ≫ θ) = downC η ≫ downC θ := rfl
@[simp] theorem downD_comp {x y z : (act : Collage C D) ⟶ mod} (η : x ⟶ y) (θ : y ⟶ z) :
    downD (η ≫ θ) = downD η ≫ downD θ := rfl
@[simp] theorem downC_id (x : (act : Collage C D) ⟶ act) : downC (𝟙 x) = 𝟙 (objC x) := rfl
@[simp] theorem downD_id (x : (act : Collage C D) ⟶ mod) : downD (𝟙 x) = 𝟙 (objD x) := rfl

/-- Left whiskering: `c ◁ φ` in `C` and `c ⊴ₗ g` in `D`. -/
def whiskerLeft : ∀ {a b c : Collage C D} (f : a ⟶ b) {g h : b ⟶ c} (_ : g ⟶ h),
    (f ≫ g ⟶ f ≫ h)
  | act, act, act, f, _, _, η => homC (objC f ◁ downC η)
  | act, act, mod, f, _, _, η => homD (objC f ⊴ₗ downD η)
  | act, mod, mod, f, _, _, _ => 𝟙 f
  | mod, mod, mod, _, _, _, _ => homU _ _
  | act, mod, act, _, g, _, _ => PEmpty.elim g
  | mod, act, _, f, _, _, _ => PEmpty.elim f
  | mod, mod, act, _, g, _, _ => PEmpty.elim g

/-- Right whiskering: `φ ▷ c` in `C` and `φ ⊵ₗ d` in `D`. -/
def whiskerRight : ∀ {a b c : Collage C D} {f g : a ⟶ b} (_ : f ⟶ g) (h : b ⟶ c),
    (f ≫ h ⟶ g ≫ h)
  | act, act, act, _, _, η, h => homC (downC η ▷ objC h)
  | act, act, mod, _, _, η, h => homD (downC η ⊵ₗ objD h)
  | act, mod, mod, _, _, η, _ => homD (downD η)
  | mod, mod, mod, _, _, _, _ => homU _ _
  | act, mod, act, _, _, _, h => PEmpty.elim h
  | mod, act, _, f, _, _, _ => PEmpty.elim f
  | mod, mod, act, _, _, _, h => PEmpty.elim h

/-- Lift an isomorphism of `C` to the collage. -/
def isoC {x y : (act : Collage C D) ⟶ act} (i : objC x ≅ objC y) : x ≅ y where
  hom := homC i.hom
  inv := homC i.inv
  hom_inv_id := congrArg ULift.up i.hom_inv_id
  inv_hom_id := congrArg ULift.up i.inv_hom_id

/-- Lift an isomorphism of `D` to the collage. -/
def isoD {x y : (act : Collage C D) ⟶ mod} (i : objD x ≅ objD y) : x ≅ y where
  hom := homD i.hom
  inv := homD i.inv
  hom_inv_id := congrArg ULift.up i.hom_inv_id
  inv_hom_id := congrArg ULift.up i.inv_hom_id

/-- The trivial isomorphism between 1-cells `mod ⟶ mod`. -/
def isoU (x y : (mod : Collage C D) ⟶ mod) : x ≅ y where
  hom := homU _ _
  inv := homU _ _
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The associator: `α_` in `C` and `αₗ` in `D`. -/
def associator : ∀ {a b c d : Collage C D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    (f ≫ g) ≫ h ≅ f ≫ g ≫ h
  | act, act, act, act, f, g, h =>
      isoC (α_ (objC f) (objC g) (objC h))
  | act, act, act, mod, f, g, h =>
      isoD (αₗ (objC f) (objC g) (objD h))
  | act, act, mod, mod, _, _, _ => isoD (Iso.refl _)
  | act, mod, mod, mod, _, _, _ => isoD (Iso.refl _)
  | mod, mod, mod, mod, _, _, _ => isoU _ _
  | act, act, mod, act, _, _, h => PEmpty.elim h
  | act, mod, act, _, _, g, _ => PEmpty.elim g
  | act, mod, mod, act, _, _, h => PEmpty.elim h
  | mod, act, _, _, f, _, _ => PEmpty.elim f
  | mod, mod, act, _, _, g, _ => PEmpty.elim g
  | mod, mod, mod, act, _, _, h => PEmpty.elim h

/-- The left unitor: `λ_` in `C` and `λₗ` in `D`. -/
def leftUnitor : ∀ {a b : Collage C D} (f : a ⟶ b), 𝟙 a ≫ f ≅ f
  | act, act, f => isoC (λ_ (objC f))
  | act, mod, f => isoD (λₗ (objD f))
  | mod, mod, _ => isoU _ _
  | mod, act, f => PEmpty.elim f

/-- The right unitor: `ρ_` in `C`, the identity in `D`. -/
def rightUnitor : ∀ {a b : Collage C D} (f : a ⟶ b), f ≫ 𝟙 b ≅ f
  | act, act, f => isoC (ρ_ (objC f))
  | act, mod, _ => isoD (Iso.refl _)
  | mod, mod, _ => isoU _ _
  | mod, act, f => PEmpty.elim f

open Lean Meta Elab Tactic in
/-- Case-split every object, 1-cell and 2-cell variable of the collage (for the bicategory laws). -/
meta partial def splitAll (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfD d.type
    if ty.isAppOf ``Collage || ty.isAppOf ``PEmpty then
      let r ← observing? (g.cases d.fvarId)
      if let some subgoals := r then
        return (← subgoals.toList.mapM fun s => splitAll s.mvarId).flatten
  return [g]

open Lean Elab Tactic in
/-- `collage_split` runs `splitAll` on the main goal. -/
elab "collage_split" : tactic => do
  replaceMainGoal (← splitAll (← getMainGoal))

/-- Close a law of the collage after splitting. -/
macro "collage_law" : tactic => `(tactic| (
  intros
  collage_split
  all_goals first
    | rfl
    | exact ext_U _ _
    | ((first | apply ext_C | apply ext_D)
       dsimp only [whiskerLeft, whiskerRight, associator, leftUnitor, rightUnitor, isoC, isoD,
         isoU, Iso.refl, downC, downD, homC, homD, objC, objD, CategoryStruct.comp,
         CategoryStruct.id, comp, id]
       simp [objC, objD, ofC, ofD, MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.action_exchange,
         MonoidalLeftAction.tensor_actionHomRight, MonoidalLeftAction.unit_actionHomRight,
         MonoidalLeftAction.actionHomLeft_action, MonoidalLeftAction.comp_actionHomLeft,
         whisker_exchange, MonoidalCategory.pentagon])))

instance bicategory : Bicategory.{max v₁ v₂, max u₁ u₂} (Collage C D) where
  toCategoryStruct := catStruct
  homCategory := homCategory
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  whiskerLeft_id := by collage_law
  whiskerLeft_comp := by collage_law
  id_whiskerLeft := by collage_law
  comp_whiskerLeft := by collage_law
  id_whiskerRight := by collage_law
  comp_whiskerRight := by collage_law
  whiskerRight_id := by collage_law
  whiskerRight_comp := by collage_law
  whisker_assoc := by collage_law
  whisker_exchange := by collage_law
  pentagon := by collage_law
  triangle := by collage_law

end Collage

/-! ### Interface used by the translation into the collage

These are stated with the hom-categories of the `Bicategory` instance (not the local
`homCategory`), so that they are syntactically what Mathlib's `bicategory` expects. -/

namespace Collage

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

/-- An atom of `C` (a morphism between the underlying objects), as a 2-cell of the collage. -/
def atomC {x y : (act : Collage C D) ⟶ act} (φ : objC x ⟶ objC y) : x ⟶ y := homC φ

/-- An atom of `D`, as a 2-cell of the collage. -/
def atomD {x y : (act : Collage C D) ⟶ mod} (g : objD x ⟶ objD y) : x ⟶ y := homD g

/-- Transport an equation of 2-cells `act ⟶ mod` back to `D`. -/
theorem eqD {x y : (act : Collage C D) ⟶ mod} {η θ : x ⟶ y} (h : η = θ) :
    downD η = downD θ := congrArg downD h

/-- Transport an equation of 2-cells `act ⟶ act` back to `C`. -/
theorem eqC {x y : (act : Collage C D) ⟶ act} {η θ : x ⟶ y} (h : η = θ) :
    downC η = downC θ := congrArg downC h

end Collage

end Diagram.Conventional
