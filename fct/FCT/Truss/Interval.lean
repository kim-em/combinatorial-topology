module

public import Mathlib.Order.Cover
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite ordered intervals (1-trusses)

A *1-truss* is the combinatorial shape of a finitely subdivided interval (Dorn–Douglas,
*Framed combinatorial topology*, arXiv:2112.14700, Def. 2.9 `defn:1-trusses`; see
`docs/ReferenceResults.md`, rows `I1`–`I6`).

## Conventions (see `docs/ReferenceResults.md` §"W1 interface decisions")

* **Face order.** The carrier `T` carries its *face order* `⊴` as its `PartialOrder` instance, so
  that `T ⥤ C` (via `Preorder.smallCategory`) is a labelling with no further packaging.  The
  arrow goes from the generic to the special element: `a < b` only for `a` regular (an open
  interval) and `b` singular (a point in its closure).  This is the DD entrance direction.
* **Dimension.** `dim : T → Fin 2`, with `0` singular and `1` regular.  `dim` is antitone for
  `⊴` and *strictly* so: `a < b` forces `dim a = 1` and `dim b = 0` (the strictness that DD's
  printed definition leaves implicit; `ReferenceResults.md` row `I1`).
* **Frame order.** The left-to-right order `≼` is bundled data, a `LinearOrder T` stored as a
  field and never an instance, so it cannot clash with the face order.  Write `X.FLT`, `X.FLE`,
  `X.FCov` for its strict order, order and covering relation.
* **Universes.** `T : Type u` is arbitrary.  The coordinate model `Coord n d` lives in `Type`.

## Main declarations

* `OneTrussStr T`: the intrinsic axioms on a face poset `T`.
* `Coord n d`: the coordinate 1-truss with `n` elements, the first of dimension `d`;
  `Coord.str` proves it satisfies the intrinsic axioms.
* `OneTrussStr.lt_iff`, `OneTrussStr.le_iff`: the face order of any 1-truss is recovered from its
  frame order and dimension map (the key half of "intrinsic ⇔ coordinate").
* `OneTrussStr.ofFrame`: conversely, a finite nonempty linear order with an alternating dimension
  map is a 1-truss (on the synonym `OfFrame`).
* `OneTrussStr.Hom`, `Hom.IsSingular`, `Hom.IsRegular`: 1-truss maps (DD Def. 2.15–2.16).
* `OneTrussStr.dual`: duality `T† = (Tᵒᵈ, 1 - dim, ≼)` (DD Constr. 2.26).
-/

@[expose] public section

namespace FCT.Truss

universe u v

/-- The intrinsic 1-truss axioms on a type whose `PartialOrder` instance is the face order.

* `dim_of_lt`: the strict face relation only goes from a regular to a singular element;
* `lt_or_gt_iff`: two elements are strictly face-comparable exactly when one covers the other in
  the frame order.

Finiteness and nonemptiness are part of the structure (DD Def. 2.9). -/
structure OneTrussStr (T : Type u) [PartialOrder T] where
  /-- The frame order `≼`, stored as data and never as an instance. -/
  frame : LinearOrder T
  /-- The dimension map: `0` singular, `1` regular. -/
  dim : T → Fin 2
  finite : Finite T
  nonempty : Nonempty T
  dim_of_lt : ∀ ⦃a b : T⦄, a < b → dim a = 1 ∧ dim b = 0
  lt_or_gt_iff : ∀ a b : T,
    (a < b ∨ b < a) ↔ (@CovBy T frame.toLT a b ∨ @CovBy T frame.toLT b a)

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-- The strict frame order `a ≺ b`. -/
def FLT (a b : T) : Prop := @LT.lt T X.frame.toLT a b

/-- The frame order `a ≼ b`. -/
def FLE (a b : T) : Prop := @LE.le T X.frame.toLE a b

/-- The frame covering relation: `b` is the frame successor of `a`. -/
def FCov (a b : T) : Prop := @CovBy T X.frame.toLT a b

/-- Frame adjacency: one element covers the other in the frame order. -/
def FAdj (a b : T) : Prop := X.FCov a b ∨ X.FCov b a

/-- Singular elements (points). -/
def IsSing (a : T) : Prop := X.dim a = 0

/-- Regular elements (open intervals). -/
def IsReg (a : T) : Prop := X.dim a = 1

lemma fAdj_comm {a b : T} : X.FAdj a b ↔ X.FAdj b a := Or.comm

lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | i, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

lemma lt_or_gt_iff_fAdj (a b : T) : (a < b ∨ b < a) ↔ X.FAdj a b := X.lt_or_gt_iff a b

/-- Frame-adjacent elements have different dimensions: dimensions alternate along `≼`. -/
lemma dim_ne_of_fAdj {a b : T} (h : X.FAdj a b) : X.dim a ≠ X.dim b := by
  rcases (X.lt_or_gt_iff_fAdj a b).2 h with h | h
  · have := X.dim_of_lt h; rw [this.1, this.2]; decide
  · have := X.dim_of_lt h; rw [this.1, this.2]; decide

/-- **The face order is recovered from the frame order and the dimension map** (strict form):
`a ◁ b` iff `a` and `b` are frame-adjacent and `a` is regular. -/
theorem lt_iff {a b : T} : a < b ↔ X.FAdj a b ∧ X.dim a = 1 := by
  constructor
  · intro h
    exact ⟨(X.lt_or_gt_iff_fAdj a b).1 (Or.inl h), (X.dim_of_lt h).1⟩
  · rintro ⟨hadj, hd⟩
    rcases (X.lt_or_gt_iff_fAdj a b).2 hadj with h | h
    · exact h
    · have := (X.dim_of_lt h).2
      rw [hd] at this
      exact absurd this (by decide)

/-- **The face order is recovered from the frame order and the dimension map.** -/
theorem le_iff {a b : T} : a ≤ b ↔ a = b ∨ (X.FAdj a b ∧ X.dim a = 1) := by
  rw [le_iff_eq_or_lt, X.lt_iff]

/-- Singular elements are maximal for the face order. -/
lemma eq_of_le_of_dim_eq_zero {a b : T} (h : a ≤ b) (ha : X.dim a = 0) : a = b := by
  rcases (X.le_iff).1 h with h | ⟨_, h⟩
  · exact h
  · rw [ha] at h; exact absurd h (by decide)

/-- Regular elements are minimal for the face order. -/
lemma eq_of_le_of_dim_eq_one {a b : T} (h : a ≤ b) (hb : X.dim b = 1) : a = b := by
  rcases lt_or_eq_of_le h with h | h
  · have := (X.dim_of_lt h).2; rw [hb] at this; exact absurd this (by decide)
  · exact h

/-! ### Maps of 1-trusses -/

variable {S : Type v} [PartialOrder S]

/-- A *1-truss map* (DD Def. 2.15): monotone for both the face and the frame orders.  No
dimension condition is imposed. -/
structure Hom (X : OneTrussStr T) (Y : OneTrussStr S) where
  /-- The underlying function. -/
  toFun : T → S
  face_mono : Monotone toFun
  frame_mono : ∀ ⦃a b : T⦄, X.FLE a b → Y.FLE (toFun a) (toFun b)

variable {X} {Y : OneTrussStr S}

/-- A map is *singular* if it sends singular elements to singular elements (DD Def. 2.16). -/
def Hom.IsSingular (F : Hom X Y) : Prop := ∀ a, X.dim a = 0 → Y.dim (F.toFun a) = 0

/-- A map is *regular* if it sends regular elements to regular elements (DD Def. 2.16). -/
def Hom.IsRegular (F : Hom X Y) : Prop := ∀ a, X.dim a = 1 → Y.dim (F.toFun a) = 1

/-- A map is *balanced* if it is singular and regular. -/
def Hom.IsBalanced (F : Hom X Y) : Prop := F.IsSingular ∧ F.IsRegular

/-- The identity map. -/
def Hom.id (X : OneTrussStr T) : Hom X X where
  toFun := fun a => a
  face_mono := fun _ _ h => h
  frame_mono := fun _ _ h => h

/-! ### Duality -/

variable (X)

/-- The dual 1-truss `T† = (Tᵒᵈ, 1 - dim, ≼)` (DD Constr. 2.26): reverse the face order, swap
singular and regular, keep the frame order. -/
def dual : OneTrussStr Tᵒᵈ where
  frame := X.frame
  dim := fun a => 1 - X.dim (OrderDual.ofDual a)
  finite := X.finite
  nonempty := X.nonempty
  dim_of_lt := by
    intro a b h
    have := X.dim_of_lt (a := OrderDual.ofDual b) (b := OrderDual.ofDual a) h
    rw [this.1, this.2]
    exact ⟨rfl, rfl⟩
  lt_or_gt_iff := by
    intro a b
    have := X.lt_or_gt_iff (OrderDual.ofDual a) (OrderDual.ofDual b)
    exact or_comm.trans this

@[simp] lemma dual_dim (a : Tᵒᵈ) : X.dual.dim a = 1 - X.dim (OrderDual.ofDual a) := rfl

end OneTrussStr

/-! ### Building a 1-truss from a frame order and an alternating dimension map -/

/-- A type synonym carrying the face order generated by a frame order and a dimension map. -/
def OfFrame (T : Type u) (_dim : T → Fin 2) : Type u := T

namespace OfFrame

variable {T : Type u} [LinearOrder T] {dim : T → Fin 2}

/-- Frame adjacency in the underlying linear order. -/
def Adj (a b : T) : Prop := a ⋖ b ∨ b ⋖ a

/-- The face order generated by `≼` and `dim`: `a ⊴ b` iff `a = b` or `a` is regular and
frame-adjacent to `b`.  It is a partial order once `dim` alternates. -/
def le (dim : T → Fin 2) (a b : T) : Prop := a = b ∨ (Adj a b ∧ dim a = 1)

/-- The face partial order, for an alternating dimension map. -/
@[instance_reducible]
def partialOrder (halt : ∀ ⦃a b : T⦄, a ⋖ b → dim a ≠ dim b) : PartialOrder (OfFrame T dim) where
  le := le (T := T) dim
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    rintro a b c (rfl | ⟨hab, ha⟩) (rfl | ⟨hbc, hb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hbc, hb⟩
    · exact Or.inr ⟨hab, ha⟩
    · exfalso
      rcases hab with h | h
      · exact halt h (ha.trans hb.symm)
      · exact halt h (hb.trans ha.symm)
  le_antisymm := by
    rintro a b (rfl | ⟨hab, ha⟩) (h | ⟨_, hb⟩)
    · rfl
    · rfl
    · exact h.symm
    · exfalso
      rcases hab with h | h
      · exact halt h (ha.trans hb.symm)
      · exact halt h (hb.trans ha.symm)

end OfFrame

namespace OneTrussStr

variable {T : Type u} [LinearOrder T] [Finite T] [Nonempty T] {dim : T → Fin 2}

/-- **A finite nonempty linear order with an alternating dimension map is a 1-truss**, with face
order `OfFrame.le`.  Together with `OneTrussStr.le_iff` this is the "frame order plus dimension
determines the 1-truss" half of the intrinsic/coordinate comparison. -/
def ofFrame (halt : ∀ ⦃a b : T⦄, a ⋖ b → dim a ≠ dim b) :
    @OneTrussStr (OfFrame T dim) (OfFrame.partialOrder halt) :=
  letI := OfFrame.partialOrder halt
  have hlt : ∀ a b : OfFrame T dim, a < b ↔ (OfFrame.Adj (T := T) a b ∧ dim a = 1) := by
    intro a b
    rw [lt_iff_le_and_ne]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
    · rintro ⟨hadj, hd⟩
      refine ⟨Or.inr ⟨hadj, hd⟩, ?_⟩
      rintro rfl
      rcases hadj with h | h <;> exact h.lt.ne rfl
  { frame := (inferInstance : LinearOrder T)
    dim := dim
    finite := ‹Finite T›
    nonempty := ‹Nonempty T›
    dim_of_lt := by
      intro a b h
      obtain ⟨hadj, hd⟩ := (hlt a b).1 h
      refine ⟨hd, ?_⟩
      have hne : dim a ≠ dim b := by
        rcases hadj with h | h
        · exact halt h
        · exact fun e => halt h e.symm
      rcases fin2_eq_zero_or_one (dim b) with h0 | h1
      · exact h0
      · exact absurd (hd.trans h1.symm) hne
    lt_or_gt_iff := by
      intro a b
      rw [hlt, hlt]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact h
        · exact h.symm
      · intro hadj
        have hne : dim a ≠ dim b := by
          rcases hadj with h | h
          · exact halt h
          · exact fun e => halt h e.symm
        rcases fin2_eq_zero_or_one (dim a) with ha | ha
        · right
          refine ⟨hadj.symm, ?_⟩
          rcases fin2_eq_zero_or_one (dim b) with hb | hb
          · exact absurd (ha.trans hb.symm) hne
          · exact hb
        · exact Or.inl ⟨hadj, ha⟩ }

end OneTrussStr

/-! ### The coordinate model -/

/-- The carrier of the coordinate 1-truss `𝕋(n, d)`: `n` elements in frame order, the first of
dimension `d`, dimensions alternating.  The trivial open and closed 1-trusses are `Coord 1 1` and
`Coord 1 0`; the open 1-truss of length `k` (with `k` singular heights) is `Coord (2 * k + 1) 1`. -/
@[ext]
structure Coord (n : ℕ) (d : Fin 2) : Type where
  /-- The frame position. -/
  idx : Fin n
deriving DecidableEq

namespace Coord

variable {n : ℕ} {d : Fin 2}

/-- `Coord n d ≃ Fin n` by frame position. -/
def equivFin : Coord n d ≃ Fin n where
  toFun := idx
  invFun := mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype (Coord n d) := Fintype.ofEquiv _ equivFin.symm

instance [NeZero n] : Nonempty (Coord n d) := ⟨⟨0⟩⟩

/-- An element is regular when `d + idx` is odd. -/
def IsReg (a : Coord n d) : Prop := (d.val + a.idx.val) % 2 = 1

instance (a : Coord n d) : Decidable a.IsReg := inferInstanceAs (Decidable (_ = _))

/-- The dimension of an element: `(d + idx) mod 2`. -/
def dim (a : Coord n d) : Fin 2 := ⟨(d.val + a.idx.val) % 2, Nat.mod_lt _ (by decide)⟩

lemma dim_eq_one_iff (a : Coord n d) : a.dim = 1 ↔ a.IsReg := by
  simp only [dim, IsReg, Fin.ext_iff, Fin.val_one]

lemma dim_eq_zero_iff (a : Coord n d) : a.dim = 0 ↔ (d.val + a.idx.val) % 2 = 0 := by
  simp only [dim, Fin.ext_iff, Fin.val_zero]

/-- Frame adjacency of positions. -/
def Adj (a b : Coord n d) : Prop := a.idx.val + 1 = b.idx.val ∨ b.idx.val + 1 = a.idx.val

instance (a b : Coord n d) : Decidable (Adj a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- The coordinate face order: `a ⊴ b` iff `a = b`, or `a` is regular and adjacent to `b`. -/
protected def le (a b : Coord n d) : Prop := a = b ∨ (a.IsReg ∧ Adj a b)

instance : PartialOrder (Coord n d) where
  le := Coord.le
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    rintro a b c (rfl | ⟨ha, hab⟩) (rfl | ⟨hb, hbc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, hbc⟩
    · exact Or.inr ⟨ha, hab⟩
    · exfalso; unfold IsReg at ha hb; unfold Adj at hab; omega
  le_antisymm := by
    rintro a b (rfl | ⟨ha, hab⟩) (h | ⟨hb, _⟩)
    · rfl
    · rfl
    · exact h.symm
    · exfalso; unfold IsReg at ha hb; unfold Adj at hab; omega

instance : DecidableRel (α := Coord n d) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (a = b ∨ (a.IsReg ∧ Adj a b)))

lemma le_def {a b : Coord n d} : a ≤ b ↔ a = b ∨ (a.IsReg ∧ Adj a b) := Iff.rfl

lemma lt_iff {a b : Coord n d} : a < b ↔ a.IsReg ∧ Adj a b := by
  rw [lt_iff_le_and_ne, le_def]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact absurd h hne
    · exact h
  · rintro ⟨ha, hab⟩
    refine ⟨Or.inr ⟨ha, hab⟩, ?_⟩
    rintro rfl
    unfold Adj at hab; omega

instance : DecidableRel (α := Coord n d) (· < ·) :=
  fun a b => decidable_of_iff (a.IsReg ∧ Adj a b) lt_iff.symm

/-- The frame order of the coordinate model: the order of positions. -/
@[instance_reducible]
def frame : LinearOrder (Coord n d) := LinearOrder.lift' idx (fun _ _ h => Coord.ext h)

lemma frame_covBy_iff {a b : Coord n d} :
    @CovBy _ (frame (n := n) (d := d)).toLT a b ↔ a.idx.val + 1 = b.idx.val := by
  constructor
  · rintro ⟨hab, h⟩
    change a.idx < b.idx at hab
    rw [Fin.lt_def] at hab
    by_contra hne
    exact h (c := ⟨⟨a.idx.val + 1, by omega⟩⟩)
      (show a.idx < _ by rw [Fin.lt_def]; simp)
      (show (⟨a.idx.val + 1, _⟩ : Fin n) < b.idx by rw [Fin.lt_def]; simp only; omega)
  · intro h
    refine ⟨show a.idx < b.idx by rw [Fin.lt_def]; omega, fun c hac hcb => ?_⟩
    change a.idx < c.idx at hac
    change c.idx < b.idx at hcb
    rw [Fin.lt_def] at hac hcb
    omega

/-- **The coordinate model satisfies the intrinsic 1-truss axioms.** -/
def str (n : ℕ) [NeZero n] (d : Fin 2) : OneTrussStr (Coord n d) where
  frame := frame
  dim := dim
  finite := inferInstance
  nonempty := inferInstance
  dim_of_lt := by
    intro a b h
    rw [lt_iff] at h
    obtain ⟨ha, hab⟩ := h
    refine ⟨(dim_eq_one_iff a).2 ha, ?_⟩
    rw [dim_eq_zero_iff]
    unfold IsReg at ha; unfold Adj at hab; omega
  lt_or_gt_iff := by
    intro a b
    rw [lt_iff, lt_iff, frame_covBy_iff, frame_covBy_iff]
    unfold IsReg Adj
    omega

@[simp] lemma str_dim [NeZero n] (a : Coord n d) : (str n d).dim a = a.dim := rfl

lemma str_fLT [NeZero n] {a b : Coord n d} : (str n d).FLT a b ↔ a.idx.val < b.idx.val :=
  Iff.rfl

lemma str_fLE [NeZero n] {a b : Coord n d} : (str n d).FLE a b ↔ a.idx.val ≤ b.idx.val :=
  Iff.rfl

instance [NeZero n] (a b : Coord n d) : Decidable ((str n d).FLT a b) :=
  inferInstanceAs (Decidable (a.idx.val < b.idx.val))

instance [NeZero n] (a b : Coord n d) : Decidable ((str n d).FLE a b) :=
  inferInstanceAs (Decidable (a.idx.val ≤ b.idx.val))

/-- The open coordinate 1-truss of length `k`: `2k+1` elements `r₀ ≺ s₀ ≺ r₁ ≺ ⋯ ≺ r_k`. -/
abbrev Open (k : ℕ) : Type := Coord (2 * k + 1) 1

/-- The closed coordinate 1-truss with `k` regular elements: `s₀ ≺ r₀ ≺ ⋯ ≺ s_k`. -/
abbrev Closed (k : ℕ) : Type := Coord (2 * k + 1) 0

/-- The `i`-th regular element `r_i` of an open 1-truss, `i ≤ k`. -/
def Open.reg {k : ℕ} (i : Fin (k + 1)) : Open k := ⟨⟨2 * i.val, by omega⟩⟩

/-- The `j`-th singular element `s_j` of an open 1-truss, `j < k`. -/
def Open.sing {k : ℕ} (j : Fin k) : Open k := ⟨⟨2 * j.val + 1, by omega⟩⟩

lemma Open.reg_dim {k : ℕ} (i : Fin (k + 1)) : (Open.reg i).dim = 1 := by
  rw [dim_eq_one_iff]; unfold IsReg Open.reg; simp only; omega

lemma Open.sing_dim {k : ℕ} (j : Fin k) : (Open.sing j).dim = 0 := by
  rw [dim_eq_zero_iff]; unfold Open.sing; simp only; omega

/-- The defining incidences of an open 1-truss: `r_j ◁ s_j ▷ r_(j+1)`. -/
lemma Open.reg_lt_sing {k : ℕ} (j : Fin k) :
    Open.reg j.castSucc < Open.sing j ∧ Open.reg j.succ < Open.sing j := by
  refine ⟨lt_iff.2 ⟨?_, ?_⟩, lt_iff.2 ⟨?_, ?_⟩⟩
  · show (1 + 2 * j.val) % 2 = 1
    omega
  · show 2 * j.val + 1 = 2 * j.val + 1 ∨ _
    exact Or.inl rfl
  · show (1 + 2 * (j.val + 1)) % 2 = 1
    omega
  · show _ ∨ 2 * j.val + 1 + 1 = 2 * (j.val + 1)
    exact Or.inr (by omega)

end Coord

/-! ### Checks -/

section Checks

open Coord

/-- The trivial open 1-truss has one regular element, the trivial closed one one singular
element. -/
example : (⟨0⟩ : Coord 1 1).dim = 1 ∧ (⟨0⟩ : Coord 1 0).dim = 0 := ⟨rfl, rfl⟩

/-- In `𝕋(3, 1) = r₀ ≺ s₀ ≺ r₁` the face order has exactly the strict relations `r₀ ◁ s₀` and
`r₁ ◁ s₀`. -/
example : ∀ a b : Coord 3 1, a < b ↔
    (a.idx.val = 0 ∧ b.idx.val = 1) ∨ (a.idx.val = 2 ∧ b.idx.val = 1) := by
  decide

/-- Duality exchanges the trivial open and trivial closed 1-trusses. -/
example : (str 1 1).dual.dim (OrderDual.toDual ⟨0⟩) = (str 1 0).dim ⟨0⟩ := rfl

/-- The map `𝕋(3, 1) → 𝕋(1, 1)` sending everything to the regular element is a regular map that
is not singular. -/
def collapseOpen : OneTrussStr.Hom (str 3 1) (str 1 1) where
  toFun := fun _ => ⟨0⟩
  face_mono := fun _ _ _ => le_rfl
  frame_mono := fun _ _ _ => le_refl (α := ℕ) _

example : collapseOpen.IsRegular ∧ ¬ collapseOpen.IsSingular := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  have := h ⟨1⟩ rfl
  exact absurd this (by decide)

/-- The map `𝕋(3, 0) → 𝕋(1, 0)` sending everything to the point is singular and not regular. -/
def collapseClosed : OneTrussStr.Hom (str 3 0) (str 1 0) where
  toFun := fun _ => ⟨0⟩
  face_mono := fun _ _ _ => le_rfl
  frame_mono := fun _ _ _ => le_refl (α := ℕ) _

example : collapseClosed.IsSingular ∧ ¬ collapseClosed.IsRegular := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  have := h ⟨1⟩ rfl
  exact absurd this (by decide)

end Checks

end FCT.Truss
