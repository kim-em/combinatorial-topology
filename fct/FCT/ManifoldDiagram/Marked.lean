module

public import FCT.ManifoldDiagram.Basic
public import FCT.Geometry.ReducedCMD
public import FCT.Tangle.LowDimSingularities

/-!
# Marked towers: combinatorial manifold diagrams against Wei's tangles

We compare MD's combinatorial manifold diagrams (MD arXiv:2208.13758, Defn. 2.2.10) with Wei's
`IsCMDmn` for a single marked subset, through the connected component splitting of the Boolean
labels.

* `LSTower.ConeCrit.dimSig_le`: at a conical cell `x`, every cell below `x` with the label of `x`
  has dimension signature at most the transverse signature of `x`.
* **`LSTower.isCombMDiag_ccs_iff`**: for a fibrewise-open normal tower with poset labels, the
  component splitting is a combinatorial manifold diagram iff the cone criterion holds at every
  cell.
* `LSTower.coneCrit_of_unmarked`: over a subsingleton base, unmarked cells are conical.
* **`LSTower.coneCrit_of_isCMDmn`**: over a subsingleton base, in an `(m, n)`-CMD a marked cell of
  total transverse dimension `m` is conical.  So **`LSTower.isCombMDiag_ccs_of_isCMDmn`**: a
  fibrewise-open normal `(m, n)`-CMD over a point whose marked cells all have total transverse
  dimension `m` splits into a combinatorial manifold diagram.
* **`not_coneCrit_planar_cap`, `not_coneCrit_planar_cup`**: the cap and the cup are Wei tangles
  (`isTangle_planar_cap`, `isTangle_planar_cup`), but with the Boolean labels their component
  splittings are not combinatorial manifold diagrams: at the apex an arc cell lies in the stratum
  of the apex, and an arc cell has a regular direction while the apex has none.  In MD the
  singular point has to be its own stratum.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁

namespace STower

variable {B : PartOrd.{u}} [Subsingleton B]

/-- Over a subsingleton base, comparable cells singular at every level are equal. -/
theorem eq_of_le_of_dimSig_eq_zero : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) {y z : F},
    y ≤ z → (∀ i, T.dimSig y i = 0) → (∀ i, T.dimSig z i = 0) → y = z
  | 0, _, .base, y, z, _, _, _ => Subsingleton.elim y z
  | _ + 1, _, .snoc T p, y, z, h, hy, hz => by
    have hp : p.proj y = p.proj z := eq_of_le_of_dimSig_eq_zero T (p.proj.monotone h)
      (fun i => by have := hy i.castSucc; rwa [dimSig_snoc, Fin.snoc_castSucc] at this)
      (fun i => by have := hz i.castSucc; rwa [dimSig_snoc, Fin.snoc_castSucc] at this)
    have hl := hy (Fin.last _)
    rw [dimSig_snoc, Fin.snoc_last] at hl
    exact Bundle.eq_of_le_of_proj_eq_of_dim_eq_zero p h hp hl

end STower

lemma eq_zero_of_totalDim_eq_zero {n : ℕ} {s : Fin n → Fin 2} (h : totalDim s = 0) (i : Fin n) :
    s i = 0 :=
  Fin.ext ((Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i))

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ}

/-- **At a conical cell, cells below it in its stratum are no more regular.** -/
theorem ConeCrit.dimSig_le {C : Type u₁} [Category C] {A : LSTower B n C} {x : A.top}
    (h : A.ConeCrit x) {y : A.top} (hy : y ≤ x) (hl : A.label.obj y = A.label.obj x) :
    A.tower.dimSig y ≤ A.tdimSig x := by
  let L := A.localBraceOver x _ rfl
  let y' : L.top := ⟨y, hy⟩
  have e : L.nf.map.toFun y' = L.nf.map.toFun (A.apex x) := by
    refine h.2 _ ?_
    have e1 := label_obj_eq L.nf.map y'
    have e2 := label_obj_eq L.nf.map (A.apex x)
    rw [e1, e2]
    exact hl
  have := L.nf.map.dimSig_le y'
  rw [e, show L.tower.dimSig y' = A.tower.dimSig y from
    STower.dimSig_localBraceOver _ _ _ _ _] at this
  exact this

/-- The cone criterion only depends on the label functor up to equality. -/
lemma coneCrit_congr {C : Type u₁} [Category C] {T : PartOrd.{u}} {S : STower B n T}
    {L L' : T ⥤ C} (h : L = L') (x : T) :
    ConeCrit (⟨T, S, L⟩ : LSTower B n C) x ↔ ConeCrit (⟨T, S, L'⟩ : LSTower B n C) x := by
  subst h; rfl

lemma isNormal_congr {C : Type u₁} [Category C] {T : PartOrd.{u}} {S : STower B n T}
    {L L' : T ⥤ C} (h : L = L') :
    IsNormal (⟨T, S, L⟩ : LSTower B n C) ↔ IsNormal (⟨T, S, L'⟩ : LSTower B n C) := by
  subst h; rfl

variable {P : Type u₁} [PartialOrder P]

/-- The cone criterion is invariant under component splitting. -/
theorem coneCrit_ccs_iff (A : LSTower B n P) (x : A.top) : A.ccs.ConeCrit x ↔ A.ConeCrit x := by
  have h1 := coneCrit_relabel_iff (A := A.ccs) (π := Comp.lbl A.labelHom) x
    ((isCompRefining_ccs A).localBraceOver x _ rfl)
  have h2 : (A.ccs.relabel (Comp.lbl A.labelHom)).ConeCrit x ↔ A.ConeCrit x :=
    coneCrit_congr (T := A.top) (S := A.tower) (StratCoarsening.functor_ext fun _ => rfl) x
  exact h1.symm.trans h2

/-- **The component splitting is a combinatorial manifold diagram iff the cone criterion holds
everywhere**, for fibrewise-open normal towers. -/
theorem isCombMDiag_ccs_iff (A : LSTower B n P) (hA : A.tower.IsFibOpen) (hN : A.IsNormal) :
    A.ccs.IsCombMDiag ↔ ∀ x, A.ConeCrit x := by
  have hN' : A.ccs.IsNormal := IsNormal.of_relabel (π := Comp.lbl A.labelHom)
    ((isNormal_congr (StratCoarsening.functor_ext fun _ => rfl)).1 hN)
  refine ⟨fun h x => (A.coneCrit_ccs_iff x).1 ((A.ccs.isCombConicalAt_iff hA x).1 (h.2.2.2 x)),
    fun h => ⟨A.isStrat_ccs, hA, hN', fun x => ?_⟩⟩
  exact (A.ccs.isCombConicalAt_iff hA x).2 ((A.coneCrit_ccs_iff x).2 (h x))

/-! ### Boolean labels over a point -/

variable [Subsingleton B]

/-- **Unmarked cells are conical** over a subsingleton base. -/
theorem coneCrit_of_unmarked (A : LSTower B n Bool) {x : A.top} (hx : A.label.obj x = false) :
    A.ConeCrit x := by
  have hR := A.isTop_collapse_localBrace_of_unmarked rfl hx
  rw [coneCrit_iff_of_isTop A x hR]
  have : Subsingleton (Set.Iic (A.tower.proj x)) := inferInstance
  refine ⟨?_, fun _ _ => Subsingleton.elim (α := Set.Iic (A.tower.proj x)) _ _⟩
  convert isTransversal_one n using 1
  exact STower.dimSig_unit n _

/-- **In an `(m, n)`-CMD over a point, marked cells of total transverse dimension `m` are
conical**: the reduced brace is an `(0, n - m)`-CMD whose marked cells are singular at every
level, so they all equal its apex. -/
theorem coneCrit_of_isCMDmn {m : ℕ} {A : LSTower B n Bool} (hA : A.IsCMDmn m) {x : A.top}
    (hx : totalDim (A.tdimSig x) = m) : A.ConeCrit x := by
  cases hlx : A.label.obj x with
  | false => exact A.coneCrit_of_unmarked hlx
  | true =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + m + 1 := ⟨n - m - 1, by have := hA.1; omega⟩
    obtain ⟨U, c, hc, -, hU, htop, hsig, hlab⟩ := exists_reducedBrace_isCMDmn hA x hx
    refine ⟨hA.2.1 x, fun y hy => hc.injective ?_⟩
    have hyl : (U.shift m).label.obj (c.toFun y) = true := by
      rw [label_obj_eq, hy]
      exact (label_obj_eq (A.localBraceOver x _ rfl).nf.map (A.apex x)).trans hlx
    have h0 := eq_zero_of_totalDim_eq_zero
      (Nat.le_zero.1 ((hU.2.2 _ hyl).trans (Nat.sub_self m).le))
    exact STower.eq_of_le_of_dimSig_eq_zero U.tower (htop _)
      (fun i => le_antisymm ((U.dimSig_le_tdimSig _ i).trans (h0 i).le) (Fin.zero_le _)) hsig

/-- **A fibrewise-open normal `(m, n)`-CMD over a point whose marked cells all have total
transverse dimension `m` splits into a combinatorial manifold diagram.** -/
theorem isCombMDiag_ccs_of_isCMDmn {m : ℕ} {A : LSTower B n Bool} (hA : A.tower.IsFibOpen)
    (hN : A.IsNormal) (hC : A.IsCMDmn m)
    (hreg : ∀ x, A.label.obj x = true → totalDim (A.tdimSig x) = m) : A.ccs.IsCombMDiag :=
  (A.isCombMDiag_ccs_iff hA hN).2 fun x => by
    cases hlx : A.label.obj x with
    | false => exact A.coneCrit_of_unmarked hlx
    | true => exact coneCrit_of_isCMDmn hC (hreg x hlx)

end LSTower

/-! ### The cap and the cup -/

namespace Torus

open Coord Zig LSTower

/-- The apex of a planar double cone. -/
noncomputable abbrev planarApex (j k : ℕ) : (planar (planarCone j k)).top :=
  ⟨⟨PUnit.unit, Open.sing (0 : Fin 1)⟩, Open.sing (0 : Fin 1)⟩

/-- At the apex of a normal planar double cone, a marked cell with a regular direction rules out
the cone criterion. -/
theorem not_coneCrit_planarApex {j k : ℕ} (hj : j % 2 = 0) (hk : k % 2 = 0)
    (y : (planar (planarCone j k)).top)
    (hl : (planar (planarCone j k)).label.obj y = (planar (planarCone j k)).label.obj
      (planarApex j k))
    (hd : 0 < totalDim ((planar (planarCone j k)).tower.dimSig y)) :
    ¬ (planar (planarCone j k)).ConeCrit (planarApex j k) := fun h => by
  have hT := (apex_planarCone j k).1
  have := totalDim_mono (h.dimSig_le (hT y) hl)
  rw [tdimSig_eq_of_isNormal _ (isNormal_planarCone hj hk) hT,
    show totalDim ((planar (planarCone j k)).tower.dimSig (planarApex j k)) = 0 by
      simp [totalDim, (apex_planarCone j k).2]] at this
  omega

/-- **The Boolean cap is not conical at its apex.** -/
theorem not_coneCrit_planar_cap : ¬ (planar capPiece).ConeCrit (planarApex 2 0) := by
  set y := capModel9.orderIso.symm (Tab.mk ⟨1, by decide⟩)
  have hy : capTower.label.obj y = true := by
    rw [cap_hMe, OrderIso.apply_symm_apply]; decide
  have hx : capTower.label.obj (planarApex 2 0) = true := by
    by_contra hx
    have := capTower.label_eq_false_of_le ((apex_planarCone 2 0).1 y) (Bool.eq_false_iff.2 hx)
    rw [hy] at this
    exact Bool.noConfusion this
  refine not_coneCrit_planarApex rfl rfl y (hy.trans hx.symm) ?_
  have := cap_hD y
  rw [OrderIso.apply_symm_apply] at this
  change 0 < totalDim (capTower.tower.dimSig y)
  rw [this]
  decide

/-- **The Boolean cup is not conical at its apex.** -/
theorem not_coneCrit_planar_cup : ¬ (planar cupPiece).ConeCrit (planarApex 0 2) := by
  set y := cupModel9.orderIso.symm (Tab.mk ⟨5, by decide⟩)
  have hy : cupTower.label.obj y = true := by
    rw [cup_hMe, OrderIso.apply_symm_apply]; decide
  have hx : cupTower.label.obj (planarApex 0 2) = true := by
    by_contra hx
    have := cupTower.label_eq_false_of_le ((apex_planarCone 0 2).1 y) (Bool.eq_false_iff.2 hx)
    rw [hy] at this
    exact Bool.noConfusion this
  refine not_coneCrit_planarApex rfl rfl y (hy.trans hx.symm) ?_
  have := cup_hD y
  rw [OrderIso.apply_symm_apply] at this
  change 0 < totalDim (cupTower.tower.dimSig y)
  rw [this]
  decide

/-- **The cap is a Wei tangle whose component splitting is not a combinatorial manifold
diagram.** -/
theorem not_isCombMDiag_ccs_planar_cap :
    (planar capPiece).IsTangle 1 ∧ ¬ (planar capPiece).ccs.IsCombMDiag := by
  refine ⟨isTangle_planar_cap, fun h => not_coneCrit_planar_cap ?_⟩
  exact (isCombMDiag_ccs_iff _ (Boundary.isFibOpen_tower (intervals 2 0) capPiece)
    (isNormal_planarCone rfl rfl)).1 h _

/-- **The cup is a Wei tangle whose component splitting is not a combinatorial manifold
diagram.** -/
theorem not_isCombMDiag_ccs_planar_cup :
    (planar cupPiece).IsTangle 1 ∧ ¬ (planar cupPiece).ccs.IsCombMDiag := by
  refine ⟨isTangle_planar_cup, fun h => not_coneCrit_planar_cup ?_⟩
  exact (isCombMDiag_ccs_iff _ (Boundary.isFibOpen_tower (intervals 0 2) cupPiece)
    (isNormal_planarCone rfl rfl)).1 h _

end Torus

end FCT.Truss
