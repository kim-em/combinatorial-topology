module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Algebra.Ring.Int.Units

/-!
# HRV normality versus identity-collapse normality (one level)

A one-level zigzag in a category `C` (HRV `definition:zigzag`, `2205.08952/arxiv.tex:485`) with
the conventions of `docs/Conventions.md` §4. Two notions of "redundant level":

* an **iso level**: both legs are isomorphisms. HRV normalisation deletes exactly the iso levels
  (bottom of `Deg(T)`, `arxiv.tex:992`, degeneracies at depth 0 being the isomorphisms);
* an **identity level**: both legs are identities (`eqToHom`). The identity-collapse normal form
  (Dorn's collapse normal form; W `Truss/Normalization`'s trivially labelled singulars) deletes
  exactly these.

`IsHRVNormal → IsIdNormal` always (`IsHRVNormal.isIdNormal`); the converse holds when every
isomorphism is an `eqToHom` (`IsIdNormal.isHRVNormal`). The two standard ways this hypothesis
fails both give a separation, with the smallest possible zigzag (one cospan):

* `walkingIso_separation`: the walking isomorphism (`Codiscrete Bool`, non-skeletal, no
  nontrivial automorphisms), cospan `0 → 1 ← 0`;
* `units_separation`: the one-object groupoid of `ℤˣ` (skeletal, a nontrivial automorphism
  `-1`), cospans `∗ -1→ ∗ ←-1 ∗` and `∗ -1→ ∗ ←1 ∗`.

In each case the HRV normal form is the length-0 zigzag and the identity-collapse normal form is
the length-1 zigzag itself, so the two normal forms differ in length (and so are not isomorphic
in any category of zigzags with a length functor to `Δ₊`). For `∗ -1→ ∗ ←1 ∗` the degeneracy
from the length-0 zigzag needs a **nonidentity regular slice** (`units_needs_regular_slice`):
in RV's maps (identity regular slices, `1902.03831` Def `zigzagmap`) the level cannot be
removed at all.
-/

@[expose] public section

namespace Diagram.Theory.Comparison

open CategoryTheory

universe v u

/-- A one-level zigzag `r 0 → s 0 ← r 1 → ⋯ ← r len` in `C`. -/
structure Zigzag (C : Type u) [Category.{v} C] where
  len : ℕ
  reg : Fin (len + 1) → C
  sing : Fin len → C
  legL : ∀ i : Fin len, reg i.castSucc ⟶ sing i
  legR : ∀ i : Fin len, reg i.succ ⟶ sing i

namespace Zigzag

variable {C : Type u} [Category.{v} C]

/-- Both legs of level `i` are isomorphisms (deleted by HRV normalisation). -/
def IsIsoLevel (Z : Zigzag C) (i : Fin Z.len) : Prop := IsIso (Z.legL i) ∧ IsIso (Z.legR i)

/-- Both legs of level `i` are identities (deleted by identity collapse). -/
def IsIdLevel (Z : Zigzag C) (i : Fin Z.len) : Prop :=
  ∃ (h₁ : Z.reg i.castSucc = Z.sing i) (h₂ : Z.reg i.succ = Z.sing i),
    Z.legL i = eqToHom h₁ ∧ Z.legR i = eqToHom h₂

/-- HRV-normal: no iso level. -/
def IsHRVNormal (Z : Zigzag C) : Prop := ∀ i, ¬ Z.IsIsoLevel i

/-- Identity-collapse normal: no identity level. -/
def IsIdNormal (Z : Zigzag C) : Prop := ∀ i, ¬ Z.IsIdLevel i

theorem IsIdLevel.isIsoLevel {Z : Zigzag C} {i : Fin Z.len} (h : Z.IsIdLevel i) :
    Z.IsIsoLevel i := by
  obtain ⟨h₁, h₂, e₁, e₂⟩ := h
  exact ⟨e₁ ▸ inferInstance, e₂ ▸ inferInstance⟩

theorem IsHRVNormal.isIdNormal {Z : Zigzag C} (h : Z.IsHRVNormal) : Z.IsIdNormal :=
  fun i hi => h i hi.isIsoLevel

/-- Every isomorphism of `C` is an `eqToHom` (skeletal with no nontrivial automorphisms). -/
def IsoIsEqToHom (C : Type u) [Category.{v} C] : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), IsIso f → ∃ h : X = Y, f = eqToHom h

theorem IsIdNormal.isHRVNormal (hC : IsoIsEqToHom C) {Z : Zigzag C} (h : Z.IsIdNormal) :
    Z.IsHRVNormal := by
  intro i ⟨hl, hr⟩
  obtain ⟨h₁, e₁⟩ := hC _ hl
  obtain ⟨h₂, e₂⟩ := hC _ hr
  exact h i ⟨h₁, h₂, e₁, e₂⟩

/-- The length-0 zigzag at `X`. -/
def point (X : C) : Zigzag C where
  len := 0
  reg := fun _ => X
  sing := Fin.elim0
  legL := fun i => i.elim0
  legR := fun i => i.elim0

/-- The one-cospan zigzag `X -f→ Y ←g- W`. -/
def cospan {X Y W : C} (f : X ⟶ Y) (g : W ⟶ Y) : Zigzag C where
  len := 1
  reg := Fin.cons X fun _ => W
  sing := fun _ => Y
  legL := fun ⟨0, _⟩ => f
  legR := fun ⟨0, _⟩ => g

/-- The data of a zigzag map `point X' → cospan f g` (`fˢ : Fin 0 → Fin 1`, empty fibre over the
singular height, HRV `sq_empty`): regular slices `a, b` with `a ≫ f = b ≫ g`. When `a` and `b`
are isomorphisms this is the one-level degeneracy deleting the cospan (a simple degeneracy
followed by a parallel one with iso slices). -/
structure DeleteLevel {X Y W : C} (X' : C) (f : X ⟶ Y) (g : W ⟶ Y) where
  a : X' ⟶ X
  b : X' ⟶ W
  sq : a ≫ f = b ≫ g
  isIso_a : IsIso a
  isIso_b : IsIso b

end Zigzag

open Zigzag

/-! ### Walking isomorphism -/

/-- The walking isomorphism `0 ≅ 1`. -/
abbrev WIso := Codiscrete Bool

/-- `0 → 1 ← 0` in the walking isomorphism. -/
def wisoZ : Zigzag WIso := cospan (X := ⟨false⟩) (Y := ⟨true⟩) (W := ⟨false⟩) () ()

instance {X Y : WIso} (f : X ⟶ Y) : IsIso f := ⟨⟨(), rfl, rfl⟩⟩

theorem wiso_not_isoIsEqToHom : ¬ IsoIsEqToHom WIso := by
  intro h
  obtain ⟨e, -⟩ := h (X := ⟨false⟩) (Y := ⟨true⟩) () inferInstance
  exact Bool.false_ne_true (congrArg Codiscrete.as e)

theorem walkingIso_separation :
    wisoZ.IsIdNormal ∧ ¬ wisoZ.IsHRVNormal ∧ wisoZ.len = 1 ∧ (point (C := WIso) ⟨false⟩).len = 0 ∧
      (point (C := WIso) ⟨false⟩).IsHRVNormal ∧ Nonempty (DeleteLevel (C := WIso) (X := ⟨false⟩) (Y := ⟨true⟩) (W := ⟨false⟩) ⟨false⟩ () ()) := by
  refine ⟨?_, ?_, rfl, rfl, fun i => i.elim0, ⟨⟨(), (), rfl, inferInstance, inferInstance⟩⟩⟩
  · rintro i ⟨h₁, -⟩
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    exact Bool.false_ne_true (congrArg Codiscrete.as h₁)
  · intro h
    exact h ⟨0, Nat.one_pos⟩ ⟨inferInstance, inferInstance⟩

/-! ### A nontrivial automorphism: the one-object groupoid of `ℤˣ` -/

/-- One object, morphisms `ℤˣ = {1, -1}`. -/
abbrev UZ := SingleObj ℤˣ

/-- The object. -/
abbrev st : UZ := SingleObj.star ℤˣ

/-- The nontrivial automorphism `-1`. -/
def m1 : st ⟶ st := (-1 : ℤˣ)

theorem m1_ne_id : m1 ≠ 𝟙 st := by
  rw [SingleObj.id_as_one]; show (-1 : ℤˣ) ≠ 1; decide

/-- `∗ -1→ ∗ ←-1 ∗`. -/
def unitsZ₁ : Zigzag UZ := cospan m1 m1

/-- `∗ -1→ ∗ ←1 ∗`. -/
def unitsZ₂ : Zigzag UZ := cospan m1 (𝟙 st)

theorem units_not_isoIsEqToHom : ¬ IsoIsEqToHom UZ := by
  intro h
  obtain ⟨_, e⟩ := h m1 inferInstance
  exact m1_ne_id (e.trans (eqToHom_refl _ _))

theorem units_separation :
    unitsZ₁.IsIdNormal ∧ ¬ unitsZ₁.IsHRVNormal ∧ unitsZ₂.IsIdNormal ∧ ¬ unitsZ₂.IsHRVNormal ∧
      Nonempty (DeleteLevel st m1 m1) ∧ Nonempty (DeleteLevel st m1 (𝟙 st)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨⟨𝟙 _, 𝟙 _, rfl, inferInstance, inferInstance⟩⟩,
    ⟨⟨𝟙 _, m1, by simp, inferInstance, inferInstance⟩⟩⟩
  · rintro i ⟨h₁, -, e, -⟩
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    exact m1_ne_id (e.trans (eqToHom_refl _ _))
  · intro h; exact h ⟨0, Nat.one_pos⟩ ⟨inferInstance, inferInstance⟩
  · rintro i ⟨h₁, -, e, -⟩
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    exact m1_ne_id (e.trans (eqToHom_refl _ _))
  · intro h; exact h ⟨0, Nat.one_pos⟩ ⟨inferInstance, inferInstance⟩

/-- For `∗ -1→ ∗ ←1 ∗`, a level deletion with identity regular slices (an RV-style map) does not
exist: the empty-fibre triangle would force `-1 = 1`. -/
theorem units_needs_regular_slice : ¬ (𝟙 st ≫ m1 = 𝟙 st ≫ 𝟙 st) := by
  simpa using m1_ne_id

end Diagram.Theory.Comparison
