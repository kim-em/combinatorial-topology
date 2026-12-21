module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Free (internal) signatures and their interpretation (PLAN §8.1, internal mode)

An internal template instantiates a *finite presentation*: generating objects, generating
morphisms with ordered typed ports, and relations given as pairs of **parallel** free terms.
Parallelism is enforced by the type `Free.Hom S src tgt`, so an ill-typed relation is rejected
by Lean's kernel, not by a side check.

A *model* of a signature in a monoidal category `C` assigns objects and morphisms; `Free.Hom.interp`
evaluates free terms, and preserves identities, composition and tensor by definition
(`interp_id`, `interp_comp`, `interp_tensor`).  A model *satisfies* a relation if both sides have
the same interpretation; nothing is assumed (no generated axioms): satisfaction is a theorem the
user proves, typically with the conventional template's laws.

Distinct generators with equal boundaries remain distinct constructors: `Free.Hom` is the free
*syntax* (no quotient), and `Rel.Holds` is the only way an equation enters.
-/

@[expose] public section

namespace Diagram.Theory.Template

open CategoryTheory MonoidalCategory

universe u v w

/-- A finite typed signature: generating objects, generating morphisms and their ports. -/
structure Signature where
  /-- Generating objects (colours of strands). -/
  Obj : Type
  /-- Generating morphisms (boxes). -/
  Gen : Type
  /-- Ordered input ports. -/
  src : Gen → List Obj
  /-- Ordered output ports. -/
  tgt : Gen → List Obj

namespace Free

/-- Free monoidal terms over a signature, typed by their boundary words. -/
inductive Hom (S : Signature) : List S.Obj → List S.Obj → Type where
  /-- Identity on a word. -/
  | id (xs : List S.Obj) : Hom S xs xs
  /-- A generator. -/
  | gen (g : S.Gen) : Hom S (S.src g) (S.tgt g)
  /-- Vertical composition. -/
  | comp {xs ys zs : List S.Obj} : Hom S xs ys → Hom S ys zs → Hom S xs zs
  /-- Horizontal juxtaposition. -/
  | tensor {xs ys xs' ys' : List S.Obj} : Hom S xs ys → Hom S xs' ys' → Hom S (xs ++ xs') (ys ++ ys')

@[inherit_doc] scoped infixr:80 " ≫ᶠ " => Hom.comp
@[inherit_doc] scoped infixr:70 " ⊗ᶠ " => Hom.tensor

/-- A relation: two parallel free terms. -/
structure Rel (S : Signature) where
  /-- Source word. -/
  {src : List S.Obj}
  /-- Target word. -/
  {tgt : List S.Obj}
  /-- Left-hand side. -/
  lhs : Hom S src tgt
  /-- Right-hand side. -/
  rhs : Hom S src tgt

/-- A relation from two free terms whose boundaries are equal *by computation* (e.g.
`[a] ++ [a, a]` and `[a, a] ++ [a]`).  The casts are along `rfl`, so they reduce away. -/
def Rel.of {S : Signature} {xs ys xs' ys' : List S.Obj} (lhs : Hom S xs ys) (rhs : Hom S xs' ys')
    (sources_agree : xs' = xs := by rfl) (targets_agree : ys' = ys := by rfl) : Rel S :=
  ⟨lhs, sources_agree ▸ targets_agree ▸ rhs⟩

end Free

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Interpretation of a word: `x₁ ⊗ (x₂ ⊗ … ⊗ 𝟙_)`, with `[x] ↦ x` to avoid a trailing unit. -/
def Free.word {Obj : Type} (obj : Obj → C) : List Obj → C
  | [] => 𝟙_ C
  | [x] => obj x
  | x :: xs => obj x ⊗ Free.word obj xs

@[simp] theorem Free.word_nil {Obj : Type} (obj : Obj → C) : Free.word obj [] = 𝟙_ C := rfl

@[simp] theorem Free.word_singleton {Obj : Type} (obj : Obj → C) (x : Obj) :
    Free.word obj [x] = obj x := rfl

@[simp] theorem Free.word_cons_cons {Obj : Type} (obj : Obj → C) (x y : Obj) (xs : List Obj) :
    Free.word obj (x :: y :: xs) = obj x ⊗ Free.word obj (y :: xs) := rfl

/-- A model of a signature in a monoidal category. -/
structure Signature.Model (S : Signature) (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- Interpretation of generating objects. -/
  obj : S.Obj → C
  /-- Interpretation of generators on the interpreted boundary words. -/
  gen : ∀ g : S.Gen, Free.word obj (S.src g) ⟶ Free.word obj (S.tgt g)

namespace Signature.Model

variable {S : Signature} (M : S.Model C)

/-- The coherence isomorphism `word (xs ++ ys) ≅ word xs ⊗ word ys`. -/
def appendIso {Obj : Type} (obj : Obj → C) : (xs ys : List Obj) →
    Free.word obj (xs ++ ys) ≅ Free.word obj xs ⊗ Free.word obj ys
  | [], _ => (λ_ _).symm
  | [_], [] => (ρ_ _).symm
  | [_], _ :: _ => Iso.refl _
  | x :: x' :: xs, ys =>
    whiskerLeftIso (obj x) (appendIso obj (x' :: xs) ys) ≪≫ (α_ _ _ _).symm

/-- Evaluate a free term in the model. -/
def interp : {xs ys : List S.Obj} → Free.Hom S xs ys → (Free.word M.obj xs ⟶ Free.word M.obj ys)
  | _, _, .id _ => 𝟙 _
  | _, _, .gen g => M.gen g
  | _, _, .comp f g => interp f ≫ interp g
  | _, _, .tensor (xs := xs) (ys := ys) (xs' := xs') (ys' := ys') f g =>
    (appendIso M.obj xs xs').hom ≫ (interp f ⊗ₘ interp g) ≫ (appendIso M.obj ys ys').inv

@[simp] theorem interp_id (xs : List S.Obj) : M.interp (.id xs) = 𝟙 _ := rfl

@[simp] theorem interp_gen (g : S.Gen) : M.interp (.gen g) = M.gen g := rfl

@[simp] theorem interp_comp {xs ys zs : List S.Obj} (f : Free.Hom S xs ys) (g : Free.Hom S ys zs) :
    M.interp (.comp f g) = M.interp f ≫ M.interp g := rfl

@[simp] theorem interp_tensor {xs ys xs' ys' : List S.Obj} (f : Free.Hom S xs ys)
    (g : Free.Hom S xs' ys') :
    M.interp (.tensor f g) =
      (appendIso M.obj xs xs').hom ≫ (M.interp f ⊗ₘ M.interp g) ≫ (appendIso M.obj ys ys').inv :=
  rfl

/-- A model satisfies a relation if both sides are interpreted equally. -/
def Holds (r : Free.Rel S) : Prop := M.interp r.lhs = M.interp r.rhs

/-- Substitution: equal interpretations are preserved by composition on either side. -/
theorem interp_comp_congr {xs ys zs : List S.Obj} {f f' : Free.Hom S xs ys}
    {g g' : Free.Hom S ys zs} (hf : M.interp f = M.interp f') (hg : M.interp g = M.interp g') :
    M.interp (.comp f g) = M.interp (.comp f' g') := by
  simp [hf, hg]

/-- Substitution under tensor. -/
theorem interp_tensor_congr {xs ys xs' ys' : List S.Obj} {f f' : Free.Hom S xs ys}
    {g g' : Free.Hom S xs' ys'} (hf : M.interp f = M.interp f') (hg : M.interp g = M.interp g') :
    M.interp (.tensor f g) = M.interp (.tensor f' g') := by
  simp [hf, hg]

end Signature.Model

end Diagram.Theory.Template
