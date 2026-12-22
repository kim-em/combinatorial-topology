module

public import FCT.Truss.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Hom.Set

/-!
# Classification of 1-trusses

Every 1-truss `T` is isomorphic to the coordinate 1-truss `𝕋(#T, d)`, where `d` is the dimension
of its frame-first element, and the isomorphism is unique
(`docs/ReferenceResults.md` row `IV4`; DD Term. 2.1.23 and Rmk. 2.1.21, Wei
`Truss/OneTruss/TrussIso.lean:375` `truss_classification`, Wei
`Truss/TransferThesis/IntrinsicInterval.lean:89` `existsUnique_coordinates`).  Together with
`Coord.str` this is the equivalence of the intrinsic axioms with the coordinate model.

The proof is independent of Wei's: sort the frame order (`Fintype.orderIsoFinOfCardEq`),
show by induction along frame successors that dimensions alternate
(`OneTrussStr.dim_ne_of_fAdj`), and recover the face order on both sides from frame adjacency
and dimension (`OneTrussStr.le_iff`, `Coord.le_def`).

* `OneTrussStr.Iso X Y`: isomorphisms of 1-trusses, preserving face order, frame order and
  dimension.
* `OneTrussStr.classify X : X.Iso (Coord.str X.card X.initDim)`.
* `OneTrussStr.Iso.ext'`: isomorphisms of 1-trusses are unique (`Subsingleton (X.Iso Y)`).
* `Coord.eq_of_iso`: two coordinate 1-trusses are isomorphic only if their parameters agree.
-/

@[expose] public section

namespace FCT.Truss

universe u v

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-- The carrier with the frame order as its instance. -/
@[nolint unusedArguments]
def Fr (_X : OneTrussStr T) : Type u := T

instance : LinearOrder X.Fr := X.frame

/-- The identity, from the face-ordered carrier to the frame-ordered one. -/
def toFr : T ≃ X.Fr := Equiv.refl _

lemma fCov_iff {a b : T} : X.FCov a b ↔ X.toFr a ⋖ X.toFr b := Iff.rfl

lemma fLE_iff {a b : T} : X.FLE a b ↔ X.toFr a ≤ X.toFr b := Iff.rfl

noncomputable instance : Fintype X.Fr := @Fintype.ofFinite _ X.finite

/-- The number of elements. -/
noncomputable def card : ℕ := Fintype.card X.Fr

lemma card_pos : 0 < X.card := Fintype.card_pos_iff.2 X.nonempty

instance : NeZero X.card := ⟨X.card_pos.ne'⟩

/-- The frame position of an element. -/
noncomputable def pos : X.Fr ≃o Fin X.card := (Fintype.orderIsoFinOfCardEq X.Fr rfl).symm

/-- The dimension of the frame-first element. -/
noncomputable def initDim : Fin 2 := X.dim (X.toFr.symm (X.pos.symm ⟨0, X.card_pos⟩))

/-- **Dimensions alternate**: the element at frame position `i` has dimension
`(initDim + i) mod 2`. -/
lemma dim_pos_symm (i : Fin X.card) :
    (X.dim (X.toFr.symm (X.pos.symm i))).val = (X.initDim.val + i.val) % 2 := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp only [Nat.add_zero, initDim]; exact (Nat.mod_eq_of_lt (Fin.is_lt _)).symm
  | succ i ih =>
    have hcov : X.FAdj (X.toFr.symm (X.pos.symm ⟨i, by omega⟩))
        (X.toFr.symm (X.pos.symm ⟨i + 1, hi⟩)) := by
      left
      rw [fCov_iff]
      change X.pos.symm ⟨i, by omega⟩ ⋖ X.pos.symm ⟨i + 1, hi⟩
      rw [apply_covBy_apply_iff, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    have hne := X.dim_ne_of_fAdj hcov
    have h1 := ih (by omega)
    have h2 := (X.dim (X.toFr.symm (X.pos.symm ⟨i + 1, hi⟩))).isLt
    have h3 := X.initDim.isLt
    rw [Ne, Fin.ext_iff, h1] at hne
    simp only at hne ⊢
    omega

/-- The coordinate of an element. -/
noncomputable def coord (a : T) : Coord X.card X.initDim := ⟨X.pos (X.toFr a)⟩

lemma coord_dim (a : T) : (X.coord a).dim = X.dim a := by
  have := X.dim_pos_symm (X.pos (X.toFr a))
  simp only [OrderIso.symm_apply_apply, Equiv.symm_apply_apply] at this
  exact Fin.ext this.symm

lemma coord_adj_iff {a b : T} : Coord.Adj (X.coord a) (X.coord b) ↔ X.FAdj a b := by
  unfold Coord.Adj FAdj
  rw [fCov_iff, fCov_iff, ← apply_covBy_apply_iff X.pos, ← apply_covBy_apply_iff X.pos,
    Fin.covBy_iff, Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Nat.covBy_iff_add_one_eq]
  rfl

lemma coord_injective : Function.Injective X.coord := by
  intro a b h
  have := congrArg Coord.idx h
  exact X.toFr.injective (X.pos.injective this)

lemma coord_surjective : Function.Surjective X.coord := by
  intro c
  exact ⟨X.toFr.symm (X.pos.symm c.idx), by simp [coord]⟩

lemma coord_le_iff {a b : T} : X.coord a ≤ X.coord b ↔ a ≤ b := by
  rw [Coord.le_def, X.le_iff, ← Coord.dim_eq_one_iff, coord_dim, coord_adj_iff,
    X.coord_injective.eq_iff]
  exact or_congr_right and_comm

lemma coord_fLE_iff [NeZero X.card] {a b : T} :
    (Coord.str X.card X.initDim).FLE (X.coord a) (X.coord b) ↔ X.FLE a b := by
  rw [Coord.str_fLE, fLE_iff, ← X.pos.le_iff_le]
  rfl

variable {S : Type v} [PartialOrder S]

/-- An **isomorphism of 1-trusses**: a bijection preserving and reflecting the face and frame
orders and preserving dimension (a balanced isomorphism, DD Rmk. 2.1.21). -/
structure Iso (X : OneTrussStr T) (Y : OneTrussStr S) where
  /-- The isomorphism of face orders. -/
  toOrderIso : T ≃o S
  frame_iff : ∀ a b, Y.FLE (toOrderIso a) (toOrderIso b) ↔ X.FLE a b
  dim_eq : ∀ a, Y.dim (toOrderIso a) = X.dim a

/-- **Classification of 1-trusses**: every 1-truss is isomorphic to the coordinate 1-truss with
the same number of elements and the same initial dimension. -/
noncomputable def classify : X.Iso (Coord.str X.card X.initDim) where
  toOrderIso :=
    { toEquiv := Equiv.ofBijective X.coord ⟨X.coord_injective, X.coord_surjective⟩
      map_rel_iff' := X.coord_le_iff }
  frame_iff := fun _ _ => X.coord_fLE_iff
  dim_eq := X.coord_dim

variable {X} {Y : OneTrussStr S}

/-- The frame-order isomorphism underlying an isomorphism of 1-trusses. -/
def Iso.frameIso (f : X.Iso Y) : X.Fr ≃o Y.Fr where
  toEquiv := X.toFr.symm.trans (f.toOrderIso.toEquiv.trans Y.toFr)
  map_rel_iff' := (f.frame_iff _ _)

/-- **Isomorphisms of 1-trusses are unique**: an isomorphism is determined by the frame orders,
and order isomorphisms of finite linear orders are unique. -/
theorem Iso.ext' (f g : X.Iso Y) : f = g := by
  have hfr : f.frameIso = g.frameIso := Subsingleton.elim _ _
  have hfun : ∀ a, f.toOrderIso a = g.toOrderIso a := fun a =>
    congrArg (fun e : X.Fr ≃o Y.Fr => e (X.toFr a)) hfr
  cases f with
  | mk f hf df =>
  cases g with
  | mk g hg dg =>
  have : f = g := OrderIso.ext (funext hfun)
  subst this
  rfl

instance : Subsingleton (X.Iso Y) := ⟨Iso.ext'⟩

/-- The inverse isomorphism. -/
def Iso.symm (f : X.Iso Y) : Y.Iso X where
  toOrderIso := f.toOrderIso.symm
  frame_iff := fun a b => by
    rw [← f.frame_iff, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  dim_eq := fun a => by rw [← f.dim_eq, OrderIso.apply_symm_apply]

/-- Composition of isomorphisms. -/
def Iso.trans {R : Type*} [PartialOrder R] {Z : OneTrussStr R} (f : X.Iso Y) (g : Y.Iso Z) :
    X.Iso Z where
  toOrderIso := f.toOrderIso.trans g.toOrderIso
  frame_iff := fun a b => (g.frame_iff _ _).trans (f.frame_iff a b)
  dim_eq := fun a => (g.dim_eq _).trans (f.dim_eq a)

end OneTrussStr

namespace Coord

/-- **Rigidity of the coordinate model**: coordinate 1-trusses are isomorphic only if their
parameters agree. -/
theorem eq_of_iso {n m : ℕ} [NeZero n] [NeZero m] {d e : Fin 2}
    (f : (str n d).Iso (str m e)) : n = m ∧ d = e := by
  have hnm : n = m := by
    simpa [Fintype.card_fin] using
      Fintype.card_congr (equivFin.symm.trans (f.toOrderIso.toEquiv.trans equivFin))
  subst hnm
  refine ⟨rfl, ?_⟩
  -- the frame isomorphism is the identity on positions, so `⟨0⟩ ↦ ⟨0⟩`
  let p : Fin n ≃o Fin n :=
    { toEquiv := equivFin.symm.trans (f.toOrderIso.toEquiv.trans equivFin)
      map_rel_iff' := fun {a b} => (f.frame_iff ⟨a⟩ ⟨b⟩) }
  have hp : p = OrderIso.refl _ := Subsingleton.elim _ _
  have h0 : (f.toOrderIso ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩).idx =
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ :=
    congrArg (fun q : Fin n ≃o Fin n => q ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) hp
  have hd := f.dim_eq ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  rw [str_dim, str_dim] at hd
  have hd' := congrArg Fin.val hd
  simp only [dim, h0] at hd'
  have := d.isLt; have := e.isLt
  exact Fin.ext (by omega)

end Coord

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-- **Intrinsic ⇔ coordinate.**  A 1-truss is isomorphic to the coordinate 1-truss `𝕋(n, d)`
exactly when `n` is its number of elements and `d` the dimension of its frame-first element; the
isomorphism is then unique (`Iso.ext'`). -/
theorem nonempty_iso_coord_iff (n : ℕ) [NeZero n] (d : Fin 2) :
    Nonempty (X.Iso (Coord.str n d)) ↔ n = X.card ∧ d = X.initDim := by
  constructor
  · rintro ⟨f⟩
    exact Coord.eq_of_iso (f.symm.trans X.classify)
  · rintro ⟨rfl, rfl⟩
    exact ⟨X.classify⟩

end OneTrussStr

end FCT.Truss
