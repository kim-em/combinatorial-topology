module

public import FCT.Tangle.Recognition
public import FCT.Tangle.Gaunt
public import FCT.Geometry.TangleLinks
public import FCT.Geometry.UnitTower

/-!
# Normal globular singularities are double cones on their boundary (Wei Prop 4.23)

A normal, boundary-globular singularity `R` of height `n + 1` over a point is, up to labelled
isomorphism, the double-cone tower of a boundary condition `Boundary.step B s t`, and its source and
target are the towers of `s` and `t` (`LSTower.reconstruction`, TT `reconstruction`).

The proof follows W.
* Normal boundary-globular towers are boundary raw globular (Lemma 4.15), so `R` is specified
  (`Zig.Spec.boundaryRawGlobular_iff_exists_tot`).  Over the point, every specification with
  Boolean labels is that of an iterated boundary condition (`Zig.Boundary.exists_specification`,
  TT `raw_iff_tower`), so `R` is the tower of an object `X` of `Ends s t`.
* The apex of the singularity is a top cell, singular at every level, and marked, because an
  unmarked cell has full transverse dimension.  A specified tower with such a cell whose label is
  terminal has a terminal classifier (`Zig.Spec.nonempty_isTerminal_of_apex`).  This is read top
  layer first: the top layer of the apex is the singular top of a zigzag of length one with a
  terminal apex label, so the zigzag is the cone (`Zig.eq_cone_of_apex`), which is terminal in
  `Ends a b`; recurse.  W reads the same apex through a cell model of the double cone
  (`DoubleConeCells`); the top-first recursion needs no cell model.
* So `X` is the iterated double cone, by gauntness.

W states the conclusion as equalities of strict coordinate towers; natively it is a labelled
isomorphism (`LSTower.Isom`), as in Prop 4.22.

## Main declarations

* `LSTower.Isom.exists_apex`, `Zig.Spec.nonempty_isTerminal_of_apex`.
* `Zig.Spec.Pres.changeHeight`, **`Zig.Boundary.exists_specification`**,
  **`Zig.Boundary.exists_isom_tower`**.
* `Zig.Boundary.tower_eq_doubleCone_of_apex`, `LSTower.reconstruction_of_raw`,
  **`LSTower.reconstruction`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Limits

namespace LSTower

variable {E : PartOrd.{0}} {N : ℕ} {C : Type*} [Category C]

/-- **Isomorphisms carry singular top cells**: a top cell of `A`, singular at every level, goes
to a top cell of `A'`, singular at every level, with the same label. -/
theorem Isom.exists_apex {A A' : LSTower E N C} (h : Isom A A') (x : A.top) (ht : IsTop x)
    (hz : ∀ j, A.tower.dimSig x j = 0) :
    ∃ y : A'.top, IsTop y ∧ (∀ j, A'.tower.dimSig y j = 0) ∧ A'.label.obj y = A.label.obj x := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hcd, hdc⟩ := hc
  have hx : d.toFun (c.toFun x) = x :=
    DFunLike.congr_fun (congrArg Coarsening.toFun hcd) x
  refine ⟨c.toFun x, fun b => ?_, fun j => ?_, Functor.congr_obj c.label x⟩
  · have hb : c.toFun (d.toFun b) = b := DFunLike.congr_fun (congrArg Coarsening.toFun hdc) b
    rw [← hb]
    exact c.toFun.monotone (ht _)
  · have := d.dimSig_le (c.toFun x) j
    rw [hx, hz j] at this
    exact le_antisymm this (Fin.zero_le _)

end LSTower

namespace Zig

namespace Spec

open LSTower Coord

lemma _root_.FCT.Truss.Coord.Open.odd_of_dim_eq_zero {k : ℕ} (q : Open k)
    (h : (str (2 * k + 1) 1).dim q = 0) : q.idx.val % 2 = 1 := by
  rw [str_dim, dim_eq_zero_iff] at h
  simp only [Fin.val_one] at h
  omega

/-- **A singular top cell with a terminal label has a terminal classifier**, read top layer
first: the top layer of the cell is the singular top of a zigzag of length one whose apex label
is terminal, so the zigzag is the cone, which is terminal in `Ends a b`. -/
theorem nonempty_isTerminal_of_apex : ∀ {n : ℕ} {C D : Cat.{0, 0}} (K : Spec n C D)
    (F : pointPoset.{0} ⥤ D) (x : (tot K F).top), IsTop x →
    (∀ j, (tot K F).tower.dimSig x j = 0) → Nonempty (IsTerminal ((tot K F).label.obj x)) →
    Nonempty (IsTerminal (F.obj PUnit.unit))
  | _, _, _, .done _, _, _, _, _, h => h
  | _, _, _, .step a b K, F, x, ht, hz, ⟨hV⟩ => by
    let T := tot K F
    let x' : Bundle.Total ((((T.label ⋙ Ends.forget a b) ⋙ Zig.incl) ⋙ LTBord.forget)) := x
    have hle : ∀ c : Open (T.label.obj x'.base).zig.len, c ≤ x'.pt := fun c => by
      obtain ⟨h, hr⟩ := ht ⟨x'.base, c⟩
      exact (Bundle.map_rel_refl _ _ h _ _).1 hr
    have hzt := hz (Fin.last _)
    change Fin.snoc (α := fun _ => Fin 2) (T.tower.dimSig x'.base) (Bundle.dim _ x') (Fin.last _) = 0 at hzt
    rw [Fin.snoc_last] at hzt
    have hodd : x'.pt.idx.val % 2 = 1 := Open.odd_of_dim_eq_zero _ hzt
    let Y : Ends a b := T.label.obj x'.base
    let q : Open Y.zig.len := x'.pt
    have hlen : Y.zig.len = 1 := Boundary.len_eq_one_of_top hle hodd
    have hV' : IsTerminal (Y.zig.label.obj q) := hV
    have hY : Y = cone a b hV' := eq_cone_of_apex hV' Y hlen fun j => by
      have hq : q = Open.sing j := by
        rw [Open.ext_iff', Open.sing_val]
        have := j.isLt
        have := q.idx.isLt
        change q.idx.val % 2 = 1 at hodd
        omega
      exact congrArg Y.zig.label.obj hq.symm
    have hYt : IsTerminal Y := hY ▸ isTerminalCone a b hV'
    refine nonempty_isTerminal_of_apex K F x'.base (fun w => ?_) (fun j => ?_) ⟨hYt⟩
    · obtain ⟨h, -⟩ := ht ⟨w, Open.reg 0⟩
      exact h
    · have h := hz j.castSucc
      change Fin.snoc (α := fun _ => Fin 2) (T.tower.dimSig x'.base) (Bundle.dim _ x') j.castSucc = 0
        at h
      rwa [Fin.snoc_castSucc] at h

/-- Change the height of a specified classifier along an equality. -/
def Pres.changeHeight {E : PartOrd.{0}} {m n : ℕ} {C : Cat.{0, 0}} (h : m = n) (R : Pres E m C) :
    Pres E n C :=
  ⟨R.1, Spec.changeHeight h R.2.1, R.2.2⟩

lemma Pres.changeHeight_changeHeight {E : PartOrd.{0}} {m n : ℕ} {C : Cat.{0, 0}} (h : m = n)
    (h' : n = m) (R : Pres E m C) : (R.changeHeight h).changeHeight h' = R := by
  subst h; rfl

end Spec

namespace Boundary

open LSTower

/-- **Boolean specifications over the point are iterated boundary conditions** (TT
`raw_iff_tower`, its first step): every specified Boolean classifier over the point is the
specification of an iterated boundary condition `B` at an object `X`. -/
theorem exists_specification : ∀ {n : ℕ} (R : Spec.Pres pointPoset.{0} n (Cat.of Bool)),
    ∃ (D : Cat.{0, 0}) (B : Boundary n D) (X : D),
      R = ⟨D, specification B, (Functor.const _).obj X⟩
  | 0, ⟨_, .done _, F⟩ => ⟨_, .point, F.obj PUnit.unit, by rw [← functor_point_eq F]; rfl⟩
  | n + 1, R => by
    obtain ⟨D', K, s, t, F, he⟩ := Spec.exists_snoc (R.changeHeight (Nat.add_comm n 1))
    obtain ⟨D'', B, Y, hB⟩ :=
      exists_specification (⟨D', K, (Functor.const _).obj s⟩ : Spec.Pres _ n _)
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hB
    have hK : K = specification B := congrArg Sigma.fst (eq_of_heq h2)
    subst hK
    refine ⟨_, .step B s t, F.obj PUnit.unit, ?_⟩
    rw [← Spec.Pres.changeHeight_changeHeight (Nat.add_comm n 1) (Nat.add_comm 1 n) R, he,
      ← functor_point_eq F]
    rfl

/-- **Boundary-raw-globular Boolean towers over the point are towers of iterated boundary
conditions** (TT `raw_iff_tower`), up to isomorphism. -/
theorem exists_isom_tower {n : ℕ} (A : LSTower pointPoset.{0} n Bool) (hA : A.tower.IsFibOpen)
    (hr : A.BoundaryRawGlobular hA) :
    ∃ (D : Cat.{0, 0}) (B : Boundary n D) (X : D), Isom (tower B X) A := by
  obtain ⟨D, K, F, h⟩ := Spec.exists_tot_of_boundaryRawGlobular (C := Cat.of Bool) isConn_pointPoset A hA hr
  obtain ⟨D', B, X, he⟩ := exists_specification ⟨D, K, F⟩
  refine ⟨D', B, X, ?_⟩
  change Isom (Spec.Pres.tot ⟨D', specification B, (Functor.const _).obj X⟩) A
  rw [← he]
  exact h

/-- **A marked apex recognises the double cone** (TT `tower_eq_doubleCone_of_apex`): if the tower
of `X` has a marked top cell, singular at every level, then `X` is the iterated double cone. -/
theorem tower_eq_doubleCone_of_apex {n : ℕ} {D : Cat.{0, 0}} (B : Boundary n D) (X : D)
    (x : (tower B X).top) (ht : IsTop x) (hz : ∀ j, (tower B X).tower.dimSig x j = 0)
    (hm : (tower B X).label.obj x = true) : X = (terminal B).1 := by
  obtain ⟨hX⟩ := Spec.nonempty_isTerminal_of_apex (specification B) _ x ht hz
    ⟨hm ▸ isTerminalTrue⟩
  have := Boundary.gaunt B
  exact Gaunt.eq (hX.uniqueUpToIso (terminal B).2)

end Boundary

end Zig

namespace LSTower

open Zig Boundary

/-- **Reconstruction from the raw conditions** (TT `of_raw_marked_apex`): a boundary-raw-globular
Boolean tower over the point with a marked top cell, singular at every level, is the double-cone
tower of a boundary condition `Boundary.step B s t`, whose source and target are the towers of `s`
and `t`, up to isomorphism. -/
theorem reconstruction_of_raw {n : ℕ} (R : LSTower pointPoset.{0} (n + 1) Bool)
    (hR : R.tower.IsFibOpen) (hr : R.BoundaryRawGlobular hR)
    (hv : ∃ x : R.top, IsTop x ∧ R.label.obj x = true ∧ ∀ j, R.tower.dimSig x j = 0) :
    ∃ (D : Cat.{0, 0}) (B : Boundary n D) (s t : D),
      Isom ((source (R.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hR)).castHeight
        (Nat.zero_add n)) (Zig.Boundary.tower B s) ∧
      Isom ((target (R.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hR)).castHeight
        (Nat.zero_add n)) (Zig.Boundary.tower B t) ∧
      Isom R (doubleCone (.step B s t)) := by
  obtain ⟨D, B', X, hX⟩ := exists_isom_tower R hR hr
  cases B' with
  | step B s t =>
    obtain ⟨x, ht, hm, hz⟩ := hv
    obtain ⟨y, hy₁, hy₂, hy₃⟩ := hX.symm.exists_apex x ht hz
    have hd := tower_eq_doubleCone_of_apex (.step B s t) X y hy₁ hy₂ (hy₃.trans hm)
    obtain ⟨-, hs, ht⟩ := (objects_iff B s t (R.castHeight (Nat.add_comm n 1))
      (IsFibOpen.castHeight (Nat.add_comm n 1) hR)).2
      ⟨X, Isom.castHeight _ hX, fun Y hY => tower_injective (.step B s t)
        (isom_of_castHeight _ (hY.trans (Isom.castHeight _ hX).symm))⟩
    refine ⟨_, B, s, t, hs, ht, ?_⟩
    rw [doubleCone, ← hd]
    exact hX.symm

/-- **Wei Prop 4.23** (TT `reconstruction`): a normal, boundary-globular `m`-singularity `R` of
height `n + 1` over the point is the double-cone tower of a boundary condition
`Boundary.step B s t`, whose source and target are the towers of `s` and `t`, up to isomorphism.
The apex of the singularity is marked, because an unmarked cell has full transverse dimension. -/
theorem reconstruction {n m : ℕ} (R : LSTower pointPoset.{0} (n + 1) Bool)
    (hR : R.tower.IsFibOpen) (hsing : R.IsSingularity m) (hn : R.IsNormal)
    (hb : R.BoundaryGlobular hR) :
    ∃ (D : Cat.{0, 0}) (B : Boundary n D) (s t : D),
      Isom ((source (R.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hR)).castHeight
        (Nat.zero_add n)) (Zig.Boundary.tower B s) ∧
      Isom ((target (R.castHeight (Nat.add_comm n 1)) (IsFibOpen.castHeight _ hR)).castHeight
        (Nat.zero_add n)) (Zig.Boundary.tower B t) ∧
      Isom R (doubleCone (.step B s t)) := by
  refine reconstruction_of_raw R hR (boundaryRawGlobular_of_boundaryGlobular hR hn hb) ?_
  obtain ⟨-, x, ht, hz, hd⟩ := hsing
  refine ⟨x, ht, ?_, hz⟩
  cases h : R.label.obj x with
  | true => rfl
  | false =>
    have := R.totalDim_tdimSig_of_unmarked h
    omega

end LSTower

end FCT.Truss
