module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Typed diagrams for morphisms over a left action `C ⥤ D ⥤ D`

Mathlib's `monoidal`/`bicategory` recognisers do not see `MonoidalLeftAction`: in `D` (which need
not be monoidal) `f ⊵ₗ d`, `c ⊴ₗ g` and `αₗ` are opaque atoms.  This file gives a small typed
syntax for morphisms of `D` with separate `C`- and `D`-sorts, with a denotation into the actual
category, a verified normaliser into paths of layers, and the moves used by the action tactics:

* `Layer d d'` : an atom `g : d ⟶ d'` of `D`, or a scalar `φ ⊵ₗ d` with `φ : c ⟶ c'` in `C`,
  under a stack of `c ⊴ₗ -`;
* `Term d d'` : the tree read from an expression (`≫`, `𝟙`, `c ⊴ₗ -`, layers);
* `Path d d'` : a composable list of layers.

`Term.denote_toPath` is the reification theorem: the meta-level reifier produces `t : Term d d'`
with `t.denote ≡ e` definitionally, and `t.toPath.denote = t.denote` is proved here once and for
all.  `Path.denote_congr_mid` is the one-hole-context congruence for paths, `Path.under_congr` the
congruence for `c ⊴ₗ -`, and `Layer.exchange`/`Layer.exchange'` the interchange of a scalar with
a layer acting on the `D`-strand (`action_exchange`).
-/

@[expose] public section

namespace Diagram.Conventional.Action

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

variable (C) in
/-- One layer of a morphism of `D` over the action of `C`. -/
inductive Layer : D → D → Type (max u₁ u₂ v₁ v₂)
  /-- An opaque morphism of `D`. -/
  | atom {d d' : D} (g : d ⟶ d') : Layer d d'
  /-- A morphism of `C` acting on a fixed object of `D`: `φ ⊵ₗ d`. -/
  | scalar {c c' : C} (φ : c ⟶ c') (d : D) : Layer (c ⊙ₗ d) (c' ⊙ₗ d)
  /-- A layer under the action of an object of `C`: `c ⊴ₗ ℓ`. -/
  | under (c : C) {d d' : D} (ℓ : Layer d d') : Layer (c ⊙ₗ d) (c ⊙ₗ d')

namespace Layer

/-- The denotation of a layer. -/
def denote : {d d' : D} → Layer C d d' → (d ⟶ d')
  | _, _, atom g => g
  | _, _, scalar φ d => φ ⊵ₗ d
  | _, _, under c ℓ => c ⊴ₗ ℓ.denote

end Layer

variable (C) in
/-- A composable list of layers. -/
inductive Path : D → D → Type (max u₁ u₂ v₁ v₂)
  | nil (d : D) : Path d d
  | cons {d₁ d₂ d₃ : D} (ℓ : Layer C d₁ d₂) (p : Path d₂ d₃) : Path d₁ d₃

namespace Path

/-- The denotation of a path, without a trailing identity. -/
def denote : {d d' : D} → Path C d d' → (d ⟶ d')
  | _, _, nil d => 𝟙 d
  | _, _, cons ℓ (nil _) => ℓ.denote
  | _, _, cons ℓ p => ℓ.denote ≫ p.denote

@[simp] theorem denote_nil (d : D) : (nil (C := C) d).denote = 𝟙 d := rfl

@[simp] theorem denote_cons {d₁ d₂ d₃ : D} (ℓ : Layer C d₁ d₂) (p : Path C d₂ d₃) :
    (cons ℓ p).denote = ℓ.denote ≫ p.denote := by
  cases p with
  | nil => simp [denote]
  | cons => rfl

/-- Concatenation of paths. -/
def append : {d₁ d₂ d₃ : D} → Path C d₁ d₂ → Path C d₂ d₃ → Path C d₁ d₃
  | _, _, _, nil _, q => q
  | _, _, _, cons ℓ p, q => cons ℓ (p.append q)

@[simp] theorem denote_append {d₁ d₂ d₃ : D} (p : Path C d₁ d₂) (q : Path C d₂ d₃) :
    (p.append q).denote = p.denote ≫ q.denote := by
  induction p with
  | nil => simp [append]
  | cons ℓ p ih => simp [append, ih]

/-- Put every layer of a path under `c ⊴ₗ -`. -/
def under (c : C) : {d d' : D} → Path C d d' → Path C (c ⊙ₗ d) (c ⊙ₗ d')
  | _, _, nil d => nil (c ⊙ₗ d)
  | _, _, cons ℓ p => cons (.under c ℓ) (p.under c)

@[simp] theorem denote_under (c : C) {d d' : D} (p : Path C d d') :
    (p.under c).denote = c ⊴ₗ p.denote := by
  induction p with
  | nil => simp [under]
  | cons ℓ p ih => simp [under, ih, Layer.denote]

/-- Congruence in a one-hole context `p ++ □ ++ r`. -/
theorem denote_congr_mid {d₀ d₁ d₂ d₃ : D} (p : Path C d₀ d₁) {q q' : Path C d₁ d₂}
    (r : Path C d₂ d₃) (h : q.denote = q'.denote) :
    (p.append (q.append r)).denote = (p.append (q'.append r)).denote := by
  simp [h]

/-- Congruence under `c ⊴ₗ -`. -/
theorem under_congr (c : C) {d d' : D} {p q : Path C d d'} (h : p.denote = q.denote) :
    (p.under c).denote = (q.under c).denote := by
  simp [h]

/-- Transport an equation of denotations along an equation of morphisms. -/
theorem congr_of_eq {d d' : D} {p q : Path C d d'} {f g : d ⟶ d'}
    (hp : p.denote = f) (hq : q.denote = g) (h : f = g) : p.denote = q.denote := by
  rw [hp, hq, h]

end Path

namespace Layer

/-- Interchange: a layer on the `D`-strand followed by a scalar equals the scalar followed by the
layer. (`action_exchange`) -/
theorem exchange {c c' : C} {d d' : D} (ℓ : Layer C d d') (φ : c ⟶ c') :
    (Path.cons (under c ℓ) (Path.cons (scalar φ d') (Path.nil _))).denote =
      (Path.cons (scalar φ d) (Path.cons (under c' ℓ) (Path.nil _))).denote := by
  simp [denote, action_exchange]

/-- Interchange, read from right to left. -/
theorem exchange' {c c' : C} {d d' : D} (ℓ : Layer C d d') (φ : c ⟶ c') :
    (Path.cons (scalar φ d) (Path.cons (under c' ℓ) (Path.nil _))).denote =
      (Path.cons (under c ℓ) (Path.cons (scalar φ d') (Path.nil _))).denote :=
  (exchange ℓ φ).symm

/-- Two scalars acting on the same object of `D` compose. (`comp_actionHomLeft`) -/
theorem scalar_merge {c c' c'' : C} (φ : c ⟶ c') (ψ : c' ⟶ c'') (d : D) :
    (Path.cons (scalar φ d) (Path.cons (scalar ψ d) (Path.nil _))).denote =
      (Path.cons (scalar (φ ≫ ψ) d) (Path.nil (C := C) _)).denote := by
  simp [denote]

/-- Rewriting inside a scalar. -/
theorem scalar_congr {c c' : C} {φ ψ : c ⟶ c'} (d : D) (h : φ = ψ) :
    (Path.cons (scalar φ d) (Path.nil (C := C) _)).denote =
      (Path.cons (scalar ψ d) (Path.nil (C := C) _)).denote := by
  rw [h]

end Layer

variable (C) in
/-- Terms read from expressions. -/
inductive Term : D → D → Type (max u₁ u₂ v₁ v₂)
  | layer {d d' : D} (ℓ : Layer C d d') : Term d d'
  | id (d : D) : Term d d
  | comp {d₁ d₂ d₃ : D} (s : Term d₁ d₂) (t : Term d₂ d₃) : Term d₁ d₃
  | under (c : C) {d d' : D} (t : Term d d') : Term (c ⊙ₗ d) (c ⊙ₗ d')

namespace Term

/-- The denotation of a term. -/
def denote : {d d' : D} → Term C d d' → (d ⟶ d')
  | _, _, layer ℓ => ℓ.denote
  | _, _, id d => 𝟙 d
  | _, _, comp s t => s.denote ≫ t.denote
  | _, _, under c t => c ⊴ₗ t.denote

/-- Flatten a term into a path of layers. -/
def toPath : {d d' : D} → Term C d d' → Path C d d'
  | _, _, layer ℓ => .cons ℓ (.nil _)
  | _, _, id d => .nil d
  | _, _, comp s t => s.toPath.append t.toPath
  | _, _, under c t => t.toPath.under c

/-- **Reification theorem**: flattening preserves the denotation. -/
theorem denote_toPath {d d' : D} (t : Term C d d') : t.toPath.denote = t.denote := by
  induction t with
  | layer ℓ => simp [toPath, denote]
  | id d => simp [toPath, denote]
  | comp s t ihs iht => simp [toPath, denote, ihs, iht]
  | under c t ih => simp [toPath, denote, ih]

end Term

end Diagram.Conventional.Action
