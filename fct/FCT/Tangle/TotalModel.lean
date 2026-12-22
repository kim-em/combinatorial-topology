module

public import FCT.Tangle.Splice
public import FCT.Truss.SnocClassifier

/-!
# Decidable models of totalised towers

The top total poset of a totalised tower `LSTower.unLast A` is the Grothendieck poset of the
zigzags labelling `A`: a cell is a cell `x` of `A` with a position `a` in the open 1-truss
`Open (A.label.obj x).len`, and `⟨x, a⟩ ≤ ⟨y, b⟩` when `x ≤ y` and the singular map of
`A.label.map (x ≤ y)` relates `a` to `b` (`LSTower.unLast_le_iff`, through `Zig.Hom.rel_iff`).
That relation is arithmetic in the values of the singular map (`Coord.openRel_iff_nat`).

This file turns finite data into an order isomorphism of the total poset with a decidable
partial order on `Fin N`, one level at a time, so that geometric certificates (ray certificates at
apices, `STower.standardSpherePair_of_isRayCert_orderIso`) can be checked by `decide`.

* `Tab N T`: `Fin N` ordered by a Boolean table `T : ℕ → ℕ → Bool`, with decidable `≤` and `<`.
  It is a partial order once `T` is one (`Tab.IsPoset`).
* `TotalModel P N T`: an equivalence `P ≃ Fin N` along which the order of `P` is `T`.  It makes
  `T` a partial order (`TotalModel.isPoset`) and gives `P ≃o Tab N T` (`TotalModel.orderIso`).
  A table can be replaced by an extensionally equal one (`TotalModel.congr`), for instance a
  precomputed one.
* Flattening `Σ i < Nb, Fin (w i)` into `Fin (Flat.off w 0 Nb)` with the computable decoding
  `Flat.dec` (`Flat.dec_off`).
* **`TotalModel.unLast`**: a model of `A.top`, the lengths `m` of the labelling zigzags and a
  table `σ` of the values of their singular maps give a model of `(unLast A).top`, with table
  `TotalModel.stepTab`.  The cell `⟨x, a⟩` sits at `off (e x) + a` (`TotalModel.unLast_equiv`),
  and decodes to `(e x, a)` (`TotalModel.dec_unLast_equiv`).
* `TotalModel.point`: the model of the one-point base.

The singular maps that occur in fixed-boundary towers mostly land in zigzags of length at most
one, where they are forced (`Zig.Hom.fs_val_of_len_le_one`), or are identities
(`Zig.Hom.fs_id_val`, `Zig.Hom.fs_eqToHom_val`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

universe u₁ v₁

/-! ### Tables -/

/-- `Fin N` ordered by the Boolean table `T`. -/
def Tab (N : ℕ) (_T : ℕ → ℕ → Bool) : Type := Fin N

namespace Tab

variable {N : ℕ} {T : ℕ → ℕ → Bool}

/-- The underlying position. -/
def val (a : Tab N T) : ℕ := Fin.val (n := N) a

instance : LE (Tab N T) := ⟨fun a b => T a.val b.val = true⟩

lemma le_def (a b : Tab N T) : a ≤ b ↔ T a.val b.val = true := Iff.rfl

instance decLE : DecidableRel (α := Tab N T) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (T a.val b.val = true))

instance : DecidableEq (Tab N T) := inferInstanceAs (DecidableEq (Fin N))

instance : Fintype (Tab N T) := inferInstanceAs (Fintype (Fin N))

/-- The position `a < N` as an element of the table. -/
def mk (a : Fin N) : Tab N T := a

/-- A table is a **partial order** on `Fin N`. -/
class IsPoset (N : ℕ) (T : ℕ → ℕ → Bool) : Prop where
  refl : ∀ a : Fin N, T a a = true
  trans : ∀ a b c : Fin N, T a b = true → T b c = true → T a c = true
  antisymm : ∀ a b : Fin N, T a b = true → T b a = true → a = b

instance [IsPoset N T] : PartialOrder (Tab N T) where
  le_refl a := IsPoset.refl (T := T) (a : Fin N)
  le_trans a b c := IsPoset.trans (T := T) (a : Fin N) b c
  le_antisymm a b := IsPoset.antisymm (T := T) (a : Fin N) b

instance decLT [IsPoset N T] : DecidableRel (α := Tab N T) (· < ·) := fun a b =>
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

end Tab

/-! ### Models of posets -/

/-- A **model** of a poset `P` on the table `T`: an equivalence `P ≃ Fin N` along which the order
of `P` is read off `T`. -/
structure TotalModel (P : Type*) [PartialOrder P] (N : ℕ) (T : ℕ → ℕ → Bool) where
  /-- The positions of the elements. -/
  equiv : P ≃ Fin N
  /-- The order is the table. -/
  le_iff : ∀ p q, p ≤ q ↔ T (equiv p) (equiv q) = true

namespace TotalModel

variable {P : Type*} [PartialOrder P] {N : ℕ} {T : ℕ → ℕ → Bool}

/-- The table of a model is a partial order. -/
theorem isPoset (M : TotalModel P N T) : Tab.IsPoset N T where
  refl a := by
    rw [← M.equiv.apply_symm_apply a, ← M.le_iff]
  trans a b c hab hbc := by
    rw [← M.equiv.apply_symm_apply a, ← M.equiv.apply_symm_apply b, ← M.le_iff] at hab
    rw [← M.equiv.apply_symm_apply b, ← M.equiv.apply_symm_apply c, ← M.le_iff] at hbc
    rw [← M.equiv.apply_symm_apply a, ← M.equiv.apply_symm_apply c, ← M.le_iff]
    exact hab.trans hbc
  antisymm a b hab hba := by
    rw [← M.equiv.apply_symm_apply a, ← M.equiv.apply_symm_apply b, ← M.le_iff] at hab hba
    rw [← M.equiv.apply_symm_apply a, ← M.equiv.apply_symm_apply b, le_antisymm hab hba]

/-- **The order isomorphism of a model**, `P ≃o Tab N T`. -/
def orderIso (M : TotalModel P N T) [Tab.IsPoset N T] : P ≃o Tab N T where
  toEquiv := M.equiv
  map_rel_iff' {p q} := (M.le_iff p q).symm

@[simp] lemma orderIso_apply (M : TotalModel P N T) [Tab.IsPoset N T] (p : P) :
    (M.orderIso p : Fin N) = M.equiv p := rfl

/-- Replace the table of a model by an extensionally equal one. -/
def congr (M : TotalModel P N T) {T' : ℕ → ℕ → Bool}
    (h : ∀ a b : Fin N, T a b = T' a b) : TotalModel P N T' where
  equiv := M.equiv
  le_iff p q := (M.le_iff p q).trans (by rw [h])

/-- Transport a model along an order isomorphism. -/
def ofOrderIso {Q : Type*} [PartialOrder Q] (M : TotalModel P N T) (e : Q ≃o P) :
    TotalModel Q N T where
  equiv := e.toEquiv.trans M.equiv
  le_iff p q := e.le_iff_le.symm.trans (M.le_iff (e p) (e q))

/-- The model of a one-point poset. -/
def point (P : Type*) [PartialOrder P] [Unique P] : TotalModel P 1 (fun _ _ => true) where
  equiv := Equiv.ofUnique P (Fin 1)
  le_iff p q := by simp [Subsingleton.elim p q]

end TotalModel

/-! ### Flattening sums of fibres -/

namespace Flat

/-- The offset of block `s + k`, counted from block `s`. -/
def off (w : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => w s + off w (s + 1) k

/-- **Decoding a flat position** `a`, from block `i`, with `f` blocks to go: the block and the
position in it. -/
def dec (w : ℕ → ℕ) (i a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (i, a)
  | f + 1 => if a < w i then (i, a) else dec w (i + 1) (a - w i) f

/-- **Decoding inverts encoding.** -/
theorem dec_off (w : ℕ → ℕ) : ∀ (k s f j : ℕ), k ≤ f → j < w (s + k) →
    dec w s (off w s k + j) f = (s + k, j)
  | 0, s, 0, j, _, _ => by simp [dec, off]
  | 0, s, f + 1, j, _, hj => by
    simp only [Nat.add_zero] at hj ⊢
    simp [dec, off, hj]
  | k + 1, s, f + 1, j, hk, hj => by
    have ih := dec_off w k (s + 1) f j (by omega) (by rwa [show s + 1 + k = s + (k + 1) by omega])
    rw [show s + 1 + k = s + (k + 1) by omega] at ih
    rw [show off w s (k + 1) + j = w s + (off w (s + 1) k + j) by simp only [off]; omega]
    simp only [dec]
    split_ifs with h
    · omega
    · rw [show w s + (off w (s + 1) k + j) - w s = off w (s + 1) k + j by omega, ih]

lemma off_succ_right (w : ℕ → ℕ) : ∀ s k, off w s (k + 1) = off w s k + w (s + k)
  | s, 0 => by simp [off]
  | s, k + 1 => by
    rw [off, off_succ_right w (s + 1) k, off, show s + 1 + k = s + (k + 1) by omega]; omega

lemma off_mono (w : ℕ → ℕ) (s : ℕ) {k k' : ℕ} (h : k ≤ k') : off w s k ≤ off w s k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [off_succ_right]; omega

lemma add_lt_off (w : ℕ → ℕ) {i Nb j : ℕ} (hi : i < Nb) (hj : j < w i) :
    off w 0 i + j < off w 0 Nb := by
  have := off_mono w 0 (show i + 1 ≤ Nb from hi)
  rw [off_succ_right, Nat.zero_add] at this
  omega

lemma exists_of_lt_off (w : ℕ → ℕ) : ∀ (Nb a : ℕ), a < off w 0 Nb →
    ∃ i j, i < Nb ∧ j < w i ∧ a = off w 0 i + j
  | 0, a, h => by simp [off] at h
  | Nb + 1, a, h => by
    rw [off_succ_right, Nat.zero_add] at h
    by_cases ha : a < off w 0 Nb
    · obtain ⟨i, j, hi, hj, rfl⟩ := exists_of_lt_off w Nb a ha
      exact ⟨i, j, by omega, hj, rfl⟩
    · exact ⟨Nb, a - off w 0 Nb, by omega, by omega, by omega⟩

/-- The flattening equivalence `Σ i < Nb, Fin (w i) ≃ Fin (off w 0 Nb)`, `⟨i, j⟩ ↦ off i + j`. -/
noncomputable def equiv (w : ℕ → ℕ) (Nb : ℕ) :
    (Σ i : Fin Nb, Fin (w i)) ≃ Fin (off w 0 Nb) :=
  Equiv.ofBijective (fun p => ⟨off w 0 p.1 + p.2, add_lt_off w p.1.isLt p.2.isLt⟩) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have h' : off w 0 i + j = off w 0 i' + j' := congrArg Fin.val h
      have e := dec_off w i 0 Nb j (by omega) (by simp)
      have e' := dec_off w i' 0 Nb j' (by omega) (by simp)
      rw [h', e'] at e
      simp only [Nat.zero_add, Prod.mk.injEq] at e
      obtain ⟨hi, hj⟩ := e
      obtain rfl : i = i' := Fin.ext hi.symm
      obtain rfl : j = j' := Fin.ext hj.symm
      rfl
    · intro a
      obtain ⟨i, j, hi, hj, ha⟩ := exists_of_lt_off w Nb a a.isLt
      exact ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, Fin.ext ha.symm⟩

@[simp] lemma equiv_val (w : ℕ → ℕ) (Nb : ℕ) (p : Σ i : Fin Nb, Fin (w i)) :
    (equiv w Nb p : ℕ) = off w 0 p.1 + p.2 := rfl

lemma dec_equiv (w : ℕ → ℕ) (Nb : ℕ) (p : Σ i : Fin Nb, Fin (w i)) :
    dec w 0 (equiv w Nb p) Nb = ((p.1 : ℕ), (p.2 : ℕ)) := by
  rw [equiv_val, dec_off w p.1 0 Nb p.2 (by omega) (by simp), Nat.zero_add]

end Flat

/-! ### The relation of an open bordism in natural numbers -/

namespace Coord

/-- The lower bound of `lo`, for a table `g` of singular values. -/
def loN (g : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a % 2 = 1 then 2 * g (a / 2) + 1 else if a = 0 then 0 else 2 * g (a / 2 - 1) + 1

/-- The upper bound of `hi`, for a table `g` of singular values. -/
def hiN (g : ℕ → ℕ) (k l a : ℕ) : ℕ :=
  if a % 2 = 1 then 2 * g (a / 2) + 1 else if a = 2 * k then 2 * l else 2 * g (a / 2) + 1

/-- The relation of `openBordism g` as a Boolean function of positions. -/
def openRelN (g : ℕ → ℕ) (k l a b : ℕ) : Bool := Nat.ble (loN g a) b && Nat.ble b (hiN g k l a)

/-- **The relation of an open bordism is arithmetic** in the values of its singular map. -/
theorem openRel_iff_nat {k l : ℕ} (f : Fin k →o Fin l) (g : ℕ → ℕ)
    (hg : ∀ j (hj : j < k), (f ⟨j, hj⟩).val = g j) {k' l' : ℕ} (hk : k = k') (hl : l = l')
    (a : Open k) (b : Open l) :
    openRel f a b ↔ openRelN g k' l' a.idx.val b.idx.val = true := by
  subst hk hl
  have ha := a.idx.isLt
  have hext : ∀ j, j < k → extMap f j = g j := fun j hj => by simp [extMap, hj, hg j hj]
  have hlo : lo f a.idx.val = loN g a.idx.val := by
    unfold lo loN
    split_ifs with h1 h2 <;> first | rfl | rw [hext _ (by omega)]
  have hhi : hi f a.idx.val = hiN g k l a.idx.val := by
    unfold hi hiN
    split_ifs with h1 h2 <;> first | rfl | rw [hext _ (by omega)]
  simp only [openRel, openRelN, hlo, hhi, Bool.and_eq_true, Nat.ble_eq]

end Coord

/-! ### Singular maps that are forced -/

namespace Zig.Hom

variable {C : Type u₁} [Category.{v₁} C]

/-- Into a zigzag of length at most one, the singular map is constantly `0`. -/
lemma fs_val_of_len_le_one {X Y : Zig C} (f : X ⟶ Y) (hY : Y.len ≤ 1) (j : Fin X.len) :
    (fs f j).val = 0 := by
  have := (fs f j).isLt; omega

/-- The singular map of an identity is the identity. -/
lemma fs_id_val (X : Zig C) (j : Fin X.len) : (fs (𝟙 X) j).val = j.val := by
  rw [fs_id]; rfl

/-- The singular map of an `eqToHom` is the identity on values. -/
lemma fs_eqToHom_val {X Y : Zig C} (h : X = Y) (j : Fin X.len) :
    (fs (eqToHom h) j).val = j.val := by
  subst h; exact fs_id_val X j

end Zig.Hom

/-! ### Models of totalisations -/

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **The order of a totalisation**: `⟨x, a⟩ ≤ ⟨y, b⟩` iff `x ≤ y` and the open bordism of the
singular map of `A.label.map (x ≤ y)` relates `a` to `b`. -/
theorem unLast_le_iff (A : LSTower B n (Zig C)) {x y : A.top} (a : Open (A.label.obj x).len)
    (b : Open (A.label.obj y).len) :
    (Bundle.Total.mk x a : (unLast A).top) ≤ Bundle.Total.mk y b ↔
      ∃ h : x ≤ y, openRel (Zig.Hom.fs (A.label.map (homOfLE h))) a b :=
  exists_congr fun _ => Zig.Hom.rel_iff _ _ _

end LSTower

namespace TotalModel

open LSTower

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- The widths of the fibres: an open 1-truss of length `m i` has `2 m i + 1` positions. -/
def widths (m : ℕ → ℕ) (i : ℕ) : ℕ := 2 * m i + 1

/-- **The table of a totalisation**: decode both positions into a base position and a fibre
position, compare the base positions in `Tb`, and the fibre positions by the open bordism of the
singular values `σ`. -/
def stepTab (Nb : ℕ) (Tb : ℕ → ℕ → Bool) (m : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : Bool :=
  let p := Flat.dec (widths m) 0 a Nb
  let q := Flat.dec (widths m) 0 b Nb
  Tb p.1 q.1 && openRelN (σ p.1 q.1) (m p.1) (m q.1) p.2 q.2

variable (A : LSTower B n (Zig C)) {Nb : ℕ} {Tb : ℕ → ℕ → Bool} (M : TotalModel A.top Nb Tb)
  (m : ℕ → ℕ) (hm : ∀ x, (A.label.obj x).len = m (M.equiv x)) (σ : ℕ → ℕ → ℕ → ℕ)
  (hσ : ∀ x y (h : x ≤ y) (j : ℕ) (hj : j < (A.label.obj x).len),
    (Zig.Hom.fs (A.label.map (homOfLE h)) ⟨j, hj⟩).val = σ (M.equiv x) (M.equiv y) j)

/-- The cells of a totalisation as pairs of a base position and a fibre position. -/
def sigmaEquiv : (unLast A).top ≃ Σ i : Fin Nb, Fin (widths m i) :=
  ({ toFun := fun p => ⟨p.base, p.pt⟩
     invFun := fun q => ⟨q.1, q.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } : (unLast A).top ≃ Σ x : A.top, Open (A.label.obj x).len).trans <|
    (Equiv.sigmaCongrRight fun _ => Coord.equivFin).trans <|
      Equiv.sigmaCongr M.equiv fun x => finCongr (by rw [widths, hm])

lemma sigmaEquiv_apply (x : A.top) (a : Open (A.label.obj x).len) :
    sigmaEquiv A M m hm (Bundle.Total.mk x a) =
      ⟨M.equiv x, Fin.cast (by rw [widths, hm]) a.idx⟩ := rfl

lemma dec_sigmaEquiv (p : (unLast A).top) :
    Flat.dec (widths m) 0 (((sigmaEquiv A M m hm).trans (Flat.equiv (widths m) Nb)) p) Nb =
      ((M.equiv p.base : ℕ), p.pt.idx.val) :=
  Flat.dec_equiv _ _ _

include hσ in
/-- **A model of a totalisation**, from a model of the base, the lengths and the singular
values. -/
noncomputable def unLast : TotalModel (unLast A).top (Flat.off (widths m) 0 Nb)
    (stepTab Nb Tb m σ) where
  equiv := (sigmaEquiv A M m hm).trans (Flat.equiv (widths m) Nb)
  le_iff := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    refine (unLast_le_iff A a b).trans ?_
    have hx := dec_sigmaEquiv A M m hm ⟨x, a⟩
    have hy := dec_sigmaEquiv A M m hm ⟨y, b⟩
    unfold stepTab
    rw [hx, hy]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h, hr⟩
      refine ⟨(M.le_iff x y).1 h, ?_⟩
      exact (openRel_iff_nat _ _ (fun j hj => hσ x y h j hj) (hm x) (hm y) a b).1 hr
    · rintro ⟨h, hr⟩
      have h' := (M.le_iff x y).2 h
      exact ⟨h', (openRel_iff_nat _ _ (fun j hj => hσ x y h' j hj) (hm x) (hm y) a b).2 hr⟩

/-- The position of a cell of the totalisation. -/
lemma unLast_equiv (x : A.top) (a : Open (A.label.obj x).len) :
    ((unLast A M m hm σ hσ).equiv (Bundle.Total.mk x a) : ℕ) =
      Flat.off (widths m) 0 (M.equiv x) + a.idx.val := rfl

/-- **The position of a cell decodes** to its base position and its fibre position. -/
lemma dec_unLast_equiv (x : A.top) (a : Open (A.label.obj x).len) :
    Flat.dec (widths m) 0 ((unLast A M m hm σ hσ).equiv (Bundle.Total.mk x a)) Nb =
      ((M.equiv x : ℕ), a.idx.val) :=
  dec_sigmaEquiv A M m hm _

end TotalModel

/-! ### Checks -/

section Checks

/-- The table of a point. -/
example : Tab.IsPoset 1 (fun _ _ => true) := (TotalModel.point PUnit.{1}).isPoset

/-- Decoding the flattening of blocks of widths `1, 3, 1`. -/
example : Flat.dec (fun i => [1, 3, 1].getD i 0) 0 3 3 = (1, 2) := by decide

/-- The open bordism of the map `Fin 0 → Fin 1` relates the only position to all three. -/
example : (List.range 3).all (Coord.openRelN (fun _ => 0) 0 1 0) = true := by decide

end Checks

end FCT.Truss
