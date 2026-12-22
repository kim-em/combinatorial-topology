module

public import FCT.Truss.Bordism
public import Mathlib.Order.Category.PartOrd

/-!
# 1-truss bundles and towers

A *1-truss bundle* over a poset `B` (Dorn–Douglas, *Framed combinatorial topology*, Def. 2.1.74;
`docs/ReferenceResults.md` row `U1`) is a monotone map `p : E → B` of
posets whose point fibres are 1-trusses and whose arrow fibres are bordisms.  This file states the
definition in its **total-poset form**, with fibres the subtypes `{e // p e = x}` carrying the
restricted face order, and builds the first examples.

* `OneTrussStr.ofOrderIso`, `IsBordism.comap`: transport of the 1-truss and bordism axioms along
  order isomorphisms of face orders.
* `Bundle B E`: the bundle axioms.
* `Collage.bundle`: the collage of a bordism of coordinate 1-trusses is a bundle over the
  two-element chain `Fin 2`.  This is the prototype *tower over a two-element base*.
* `Tower n B`: an `n`-truss bundle over `B`, recursively a 1-truss bundle `E → B` followed by an
  `n`-truss bundle over `E` (DD's upper truncation, Constr. 2.3.42), so that no mutual or
  package recursion is needed; `Tower.top` is its total poset.
* `LTower n B C`: a tower with a `C`-labelling of its top total poset, preserved strictly.

## Universes and variance

`Tower n B : Type (u + 1)` for `B : PartOrd.{u}`; total posets stay in `Type u`.  Labels
`C : Type u₁` with `[Category.{v₁} C]` are independent of `u`.  The face order of every total
poset runs from generic to special, so a labelling `E ⥤ C` sends an arrow `a ⊴ b` to a map from
the label of the generic element to that of the special one.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v w u' v' u₁ v₁

/-! ### Transport along order isomorphisms -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {T' : Type u'} [PartialOrder T']

/-- Transport a 1-truss structure along an isomorphism of face orders. -/
def ofOrderIso (X : OneTrussStr T) (e : T' ≃o T) : OneTrussStr T' :=
  have hcov : ∀ a b : T', @CovBy T' (@LinearOrder.lift' T' T X.frame e e.injective).toLT a b ↔
      @CovBy T X.frame.toLT (e a) (e b) := by
    intro a b
    constructor
    · rintro ⟨hab, h⟩
      refine ⟨hab, fun c hac hcb => h (c := e.symm c) ?_ ?_⟩
      · show @LT.lt T X.frame.toLT (e a) (e (e.symm c))
        rw [e.apply_symm_apply]; exact hac
      · show @LT.lt T X.frame.toLT (e (e.symm c)) (e b)
        rw [e.apply_symm_apply]; exact hcb
    · rintro ⟨hab, h⟩
      exact ⟨hab, fun c hac hcb => h hac hcb⟩
  { frame := @LinearOrder.lift' T' T X.frame e e.injective
    dim := fun a => X.dim (e a)
    finite := by have := X.finite; exact Finite.of_equiv T e.toEquiv.symm
    nonempty := by obtain ⟨a⟩ := X.nonempty; exact ⟨e.symm a⟩
    dim_of_lt := fun a b h => X.dim_of_lt (e.lt_iff_lt.2 h)
    lt_or_gt_iff := by
      intro a b
      rw [hcov, hcov, ← X.lt_or_gt_iff, e.lt_iff_lt, e.lt_iff_lt] }

@[simp] lemma ofOrderIso_dim (X : OneTrussStr T) (e : T' ≃o T) (a : T') :
    (X.ofOrderIso e).dim a = X.dim (e a) := rfl

lemma ofOrderIso_fLT (X : OneTrussStr T) (e : T' ≃o T) {a b : T'} :
    (X.ofOrderIso e).FLT a b ↔ X.FLT (e a) (e b) := Iff.rfl

end OneTrussStr

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {T' : Type u'} [PartialOrder T'] {S' : Type v'} [PartialOrder S']
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

/-- The bordism axioms are invariant under equivalence of relations. -/
lemma congr {R' : T → S → Prop} (h : IsBordism X Y R) (hR : ∀ a b, R a b ↔ R' a b) :
    IsBordism X Y R' := by
  have : R = R' := funext fun a => funext fun b => propext (hR a b)
  exact this ▸ h

/-- Transport a bordism along order isomorphisms of source and target. -/
lemma comap (h : IsBordism X Y R) (eT : T' ≃o T) (eS : S' ≃o S) :
    IsBordism (X.ofOrderIso eT) (Y.ofOrderIso eS) (fun a b => R (eT a) (eS b)) where
  nonempty := by
    obtain ⟨a, b, hab⟩ := h.nonempty
    exact ⟨eT.symm a, eS.symm b, by simpa using hab⟩
  mono := fun a a' b b' ha hb hab => h.mono (eT.monotone ha) (eS.monotone hb) hab
  sing_exists := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := h.sing_exists (eT a) ha
    exact ⟨eS.symm b, by simpa using hb, by simpa using hab⟩
  sing_unique := fun a b b' hb hb' h1 h2 ha =>
    eS.injective (h.sing_unique (eT a) (eS b) (eS b') hb hb' h1 h2 ha)
  reg_exists := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := h.reg_exists (eS b) hb
    exact ⟨eT.symm a, by simpa using ha, by simpa using hab⟩
  reg_unique := fun a a' b ha ha' h1 h2 hb =>
    eT.injective (h.reg_unique (eT a) (eT a') (eS b) ha ha' h1 h2 hb)
  bimono := fun _ _ _ _ haa hbb h1 h2 => h.bimono haa hbb h1 h2

end IsBordism

/-! ### Bundles -/

/-- A **1-truss bundle** over a poset `B` in total-poset form (DD Def. 2.1.74): a monotone
projection from the total poset `E`, a 1-truss structure on every point fibre (with the
restricted face order), and the bordism condition on every arrow fibre.  For `x = y` the arrow
condition says that the restricted face order is the identity bordism. -/
structure Bundle (B : Type w) [PartialOrder B] (E : Type u) [PartialOrder E] where
  /-- The projection. -/
  proj : E →o B
  /-- The 1-truss structure of each point fibre. -/
  fibre : ∀ x : B, OneTrussStr {e : E // proj e = x}
  /-- Each arrow fibre is a bordism. -/
  arrow : ∀ ⦃x y : B⦄, x ≤ y → IsBordism (fibre x) (fibre y) (fun a b => a.1 ≤ b.1)

namespace Bundle

variable {B : Type w} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

/-- The dimension of an element of the total poset, read in its fibre. -/
def dim (e : E) : Fin 2 := (p.fibre (p.proj e)).dim ⟨e, rfl⟩

/-- The arrow-fibre bordism over `x ≤ y`. -/
noncomputable def arrowBordism {x y : B} (h : x ≤ y) : Bordism (p.fibre x) (p.fibre y) :=
  Bordism.ofIsBordism (p.arrow h)

end Bundle

/-! ### The collage of a coordinate bordism is a bundle over the two-element chain -/

namespace Collage

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} (B : Bordism X Y)

/-- The fibre of the collage over `0` is the source. -/
def fibreZero : {x : Collage B // proj B x = 0} ≃o T where
  toFun := fun x => match x with
    | ⟨Sum.inl a, _⟩ => a
    | ⟨Sum.inr _, h⟩ => absurd h (show (1 : Fin 2) ≠ 0 by decide)
  invFun := fun a => ⟨Sum.inl a, rfl⟩
  left_inv := by
    rintro ⟨a | b, h⟩
    · rfl
    · exact absurd h (show (1 : Fin 2) ≠ 0 by decide)
  right_inv := fun _ => rfl
  map_rel_iff' := by
    rintro ⟨a | b, ha⟩ ⟨a' | b', hb⟩
    · exact Iff.rfl
    · exact absurd hb (show (1 : Fin 2) ≠ 0 by decide)
    · exact absurd ha (show (1 : Fin 2) ≠ 0 by decide)
    · exact absurd ha (show (1 : Fin 2) ≠ 0 by decide)

/-- The fibre of the collage over `1` is the target. -/
def fibreOne : {x : Collage B // proj B x = 1} ≃o S where
  toFun := fun x => match x with
    | ⟨Sum.inl _, h⟩ => absurd h (show (0 : Fin 2) ≠ 1 by decide)
    | ⟨Sum.inr b, _⟩ => b
  invFun := fun b => ⟨Sum.inr b, rfl⟩
  left_inv := by
    rintro ⟨a | b, h⟩
    · exact absurd h (show (0 : Fin 2) ≠ 1 by decide)
    · rfl
  right_inv := fun _ => rfl
  map_rel_iff' := by
    rintro ⟨a | b, ha⟩ ⟨a' | b', hb⟩
    · exact absurd ha (show (0 : Fin 2) ≠ 1 by decide)
    · exact absurd ha (show (0 : Fin 2) ≠ 1 by decide)
    · exact absurd hb (show (0 : Fin 2) ≠ 1 by decide)
    · exact Iff.rfl

end Collage

namespace Coord

variable {n m : ℕ} [NeZero n] [NeZero m] {d e : Fin 2}

/-- The fibre structures of the collage of a coordinate bordism. -/
def collageFibre (B : Bordism (str n d) (str m e)) :
    ∀ x : Fin 2, OneTrussStr {c : Collage B // Collage.proj B c = x}
  | ⟨0, _⟩ => (str n d).ofOrderIso (Collage.fibreZero B)
  | ⟨1, _⟩ => (str m e).ofOrderIso (Collage.fibreOne B)

/-- **The collage of a bordism of coordinate 1-trusses is a 1-truss bundle over the two-element
chain** (DD Obs. 2.1.100 at the base `[1]`, totalization direction). -/
def collageBundle (B : Bordism (str n d) (str m e)) : Bundle (Fin 2) (Collage B) where
  proj := Collage.proj B
  fibre := collageFibre B
  arrow := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    change x ≤ y at hxy
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · refine (isBordism_le.comap (Collage.fibreZero B) (Collage.fibreZero B)).congr ?_
        intro a b
        exact (Collage.fibreZero B).le_iff_le
      · refine (B.isBordism.comap (Collage.fibreZero B) (Collage.fibreOne B)).congr ?_
        rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
        · exact absurd hb (show (0 : Fin 2) ≠ 1 by decide)
        · exact Iff.rfl
        · exact absurd ha (show (1 : Fin 2) ≠ 0 by decide)
        · exact absurd ha (show (1 : Fin 2) ≠ 0 by decide)
    · obtain rfl : y = 1 := by omega
      refine (isBordism_le.comap (Collage.fibreOne B) (Collage.fibreOne B)).congr ?_
      intro a b
      exact (Collage.fibreOne B).le_iff_le

end Coord

/-! ### Towers -/

/-- An **`n`-truss bundle** (a *tower*) over `B`: for `n = 0` nothing, and for `n + 1` a
1-truss bundle `E → B` together with an `n`-truss bundle over `E` (DD Def. 2.3.27, organized by
upper truncation, Constr. 2.3.42). -/
def Tower : ℕ → PartOrd.{u} → Type (u + 1)
  | 0, _ => PUnit
  | n + 1, B => Σ E : PartOrd.{u}, Bundle B E × Tower n E

namespace Tower

/-- The total poset of a tower: the base for `n = 0`, otherwise the total poset of the upper
part. -/
def top : {n : ℕ} → {B : PartOrd.{u}} → Tower n B → PartOrd.{u}
  | 0, B, _ => B
  | _ + 1, _, ⟨_, _, t⟩ => top t

/-- A tower of height one is a single bundle. -/
def ofBundle {B E : PartOrd.{u}} (p : Bundle B E) : Tower 1 B := ⟨E, p, PUnit.unit⟩

@[simp] lemma top_ofBundle {B E : PartOrd.{u}} (p : Bundle B E) : (ofBundle p).top = E := rfl

end Tower

/-- A **`C`-labelled tower**: a tower with a labelling of its top total poset (DD Def. 2.3.31).
Labels are kept as functors, so maps of labelled towers will be required to preserve them
strictly, `L = q ⋙ L'`. -/
structure LTower (n : ℕ) (B : PartOrd.{u}) (C : Type u₁) [Category.{v₁} C] where
  /-- The underlying tower. -/
  tower : Tower n B
  /-- The labelling of the top total poset. -/
  label : tower.top ⥤ C

/-! ### Checks: a tower over a two-element base with a nonidentity regular slice -/

section Checks

open Coord

/-- The bordism of a point appearing, as a tower of height one over the two-element chain. -/
def pointAppearsTower : Tower 1 (PartOrd.of (Fin 2)) :=
  Tower.ofBundle (B := PartOrd.of (Fin 2)) (E := PartOrd.of (Collage pointAppears))
    (collageBundle pointAppears)

/-- The total poset of `pointAppearsTower` has four elements. -/
example : Fintype.card (Collage pointAppears) = 4 := rfl

/-- The identity bordism of the trivial open 1-truss as a tower over the two-element chain,
labelled in the walking arrow `Fin 2` by `0` over `0` and `1` over `1`.  Its regular slice is the
nonidentity arrow `0 ⟶ 1`, so it is a labelled bordism with a nonidentity regular map (compare
`regularStep`). -/
def regularStepTower : LTower 1 (PartOrd.of (Fin 2)) (Fin 2) where
  tower := Tower.ofBundle (B := PartOrd.of (Fin 2)) (E := PartOrd.of (Collage (idBordism 1 1)))
    (collageBundle (idBordism 1 1))
  label := stepLabel (idBordism 1 1)

/-- Each fibre of the collage bundle of `pointAppears` has the expected size. -/
example : (collageBundle pointAppears).dim (Collage.inl _ ⟨0⟩) = 1 ∧
    (collageBundle pointAppears).dim (Collage.inr _ ⟨1⟩) = 0 := ⟨rfl, rfl⟩

end Checks

end FCT.Truss
