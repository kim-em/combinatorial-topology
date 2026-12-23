module

public import FCT.ManifoldDiagram.TransverseStrata
public import FCT.Geometry.MarkedPair

/-!
# Combinatorial transversality and tangle trusses (MD arXiv:2208.13758, §3.1)

MD Defn. 3.1.18 calls a stratified open `n`-truss `(T, Q ⊆ Tₙ)` *combinatorially `m`-dim
`k`-transversal at `x`* (`k ≤ m < n`) if the normalised stratified neighbourhood of `x` is
`O𝕋ᵏ × (C, D)`, for an open cone `(n - k)`-truss `C` and a subposet `D` of its top poset that
contains the cone point `⊤`, with `D \ ⊤` an `(m - k - 1)`-sphere.  An `m`-tangle `n`-truss
(MD Defn. 3.1.22) is a normalised stratified open `n`-truss that is combinatorially `m`-dim
transversal.  Here the marked subposet is the set of cells labelled `true` of a Boolean-labelled
tower (labels are monotone, so it is closed upwards, i.e. a closed subposet, MD Rmk. 3.1.16).

* `IsPosetSphere P r`: the realization of the order complex of `P` is homeomorphic to the
  boundary of the `r`-cube, so `P` is an `(r - 1)`-sphere (MD Term. 3.1.17; `r = 0` is the empty
  sphere).
* `LSTower.IsMarkedCone C r`: `C` is an open cone truss (fibrewise open, with a top cell singular
  at every level, MD Defn. 2.2.4) whose cone point is marked, and whose other marked cells form an
  `(r - 1)`-sphere.
* **`LSTower.IsCombTransvAt m A x k`** (MD Defn. 3.1.18), read on the normal form of the local
  brace; **`isCombTransvAt_iff_of_isTop`**: any terminal coarsening of the local brace may be
  used, in particular the normal form of the stratified neighbourhood (MD's `NF(T^{≤x}, f^{≤x})`,
  **`isCombTransvAt_iff_stratNbhd`**).
* **`IsCombTransvAt.tdimSig`**: the transverse signature at a `k`-transversal point is transversal
  of total dimension `k`, so `k` is determined (`IsCombTransvAt.unique`, MD Notn. 3.1.20).
* `LSTower.IsCombTransv m A`: combinatorially `m`-dim transversal at every marked cell (MD Notn.
  3.1.20 reads Defn. 3.1.18 on marked cells only; an unmarked apex cannot lie in `D`).
* **`LSTower.IsTangleTruss m A`** (MD Defn. 3.1.22), `isNormal_ccs_iff` (normality of the
  stratified truss is normality of the Boolean one).
* **`IsTangleTruss.isCMDmn`**: tangle trusses are Wei `(m, n)`-combinatorial manifold diagrams.
* **`IsTangleTruss.isCombMDiag_tstr`** (MD Thm. 3.1.32, "Tangles refine to manifold diagrams",
  combinatorially, with MD Defn. 3.1.31): over a point, the transversal stratification of an
  `m`-tangle `n`-truss is a combinatorial manifold diagram.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory FCT.Geometry

universe u

/-- **A poset is an `(r - 1)`-sphere** (MD Term. 3.1.17): the realization of its
order complex is homeomorphic to the boundary of the `r`-cube (sup norm).  For `r = 0` this is
the empty sphere. -/
def IsPosetSphere (P : Type*) [PartialOrder P] (r : ℕ) : Prop :=
  Nonempty (OrdReal P ≃ₜ diskBoundary r)

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ}

/-! ### Signatures of shifted cones -/

/-- **The apex of `O𝕋ᵏ × C`**: if `u` is singular at every level of `U`, its signature in the
`k`-fold shift is regular exactly at the bottom `k` levels, so it is transversal of total
dimension `k`. -/
theorem isTransversal_dimSig_shift {C : Type*} [Category C] {j : ℕ} (k : ℕ)
    (U : LSTower B (j + 1) C) (u : U.top) (hu0 : ∀ i, U.tower.dimSig u i = 0) :
    IsTransversal ((U.shift k).tower.dimSig u) ∧ totalDim ((U.shift k).tower.dimSig u) = k := by
  have hval : ∀ i : Fin (j + k + 1),
      (U.shift k).tower.dimSig u i = if (i : ℕ) < k then 1 else 0 := by
    intro i
    split_ifs with hi
    · exact STower.dimSig_shift_lt _ k u i hi
    · have := STower.dimSig_shift_add U.tower k u ⟨i - k, by omega⟩
      rw [show (⟨k + (i - k : ℕ), by omega⟩ : Fin (j + k + 1)) = i from
        Fin.ext (by simp; omega)] at this
      exact this.trans (hu0 _)
  have htot : totalDim ((U.shift k).tower.dimSig u) = k := by
    rw [totalDim, Finset.sum_congr rfl fun i _ => congrArg Fin.val (hval i)]
    simp only [apply_ite, Fin.val_one, Fin.val_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Fin.card_filter_val_lt]
    omega
  refine ⟨fun i => ?_, htot⟩
  rw [htot, hval i]
  split_ifs <;> rfl

/-! ### Combinatorial transversality -/

/-- Transport a labelled tower along an equality of heights. -/
def castH {C : Type*} [Category C] {a b : ℕ} (h : a = b) (A : LSTower B a C) : LSTower B b C :=
  h ▸ A

/-- **A marked open cone truss** (MD Defn. 3.1.18, the pair `(C, D)`): `C` is fibrewise open
with a top cell `t` singular at every level (an open cone truss, MD Defn. 2.2.4), `t` is marked,
and the marked cells other than `t` form an `(r - 1)`-sphere. -/
def IsMarkedCone {j : ℕ} (C : LSTower B (j + 1) Bool) (r : ℕ) : Prop :=
  C.tower.IsFibOpen ∧ ∃ t, IsTop t ∧ (∀ i, C.tower.dimSig t i = 0) ∧ C.label.obj t = true ∧
    IsPosetSphere {y : C.top // C.label.obj y = true ∧ y ≠ t} r

/-- **Combinatorial `m`-dim `k`-transversality at `x`** (MD Defn. 3.1.18): `k ≤ m`, and the normal
form of the local brace of `x` is isomorphic to `O𝕋ᵏ × (C, D)`, the `k`-fold shift of a marked
open cone truss whose marked cells other than the cone point form an `(m - k - 1)`-sphere. -/
def IsCombTransvAt (m : ℕ) (A : LSTower B n Bool) (x : A.top) (k : ℕ) : Prop :=
  k ≤ m ∧ ∃ (j : ℕ) (h : j + k + 1 = n)
    (C : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (j + 1) Bool),
    C.IsMarkedCone (m - k) ∧
      ∃ c : Coarsening (A.localBraceOver x _ rfl).nf.tgt (castH h (C.shift k)), c.IsIso

/-- Composites of isomorphisms are isomorphisms. -/
lemma Coarsening.IsIso.trans {C : Type*} [Category C] {A D W : LSTower B n C}
    {c : Coarsening A D} {d : Coarsening D W} (hc : c.IsIso) (hd : d.IsIso) : (c.comp d).IsIso := by
  obtain ⟨c', hc1, -⟩ := hc
  obtain ⟨d', hd1, -⟩ := hd
  refine Coarsening.isIso_of_comp_eq_id (d := d'.comp c') (Coarsening.ext fun a => ?_)
  have e1 := congrArg (fun k : Coarsening A A => k.toFun a) hc1
  have e2 := congrArg (fun k : Coarsening D D => k.toFun (c.toFun a)) hd1
  simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at e1 e2 ⊢
  rw [e2, e1]

/-- **Combinatorial transversality can be read in any terminal coarsening of the local brace.** -/
theorem isCombTransvAt_iff_of_isTop {m k : ℕ} (A : LSTower B n Bool) (x : A.top)
    {R : Out (A.localBraceOver x _ rfl)} (hR : IsTop R) :
    A.IsCombTransvAt m x k ↔ k ≤ m ∧ ∃ (j : ℕ) (h : j + k + 1 = n)
      (C : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (j + 1) Bool),
      C.IsMarkedCone (m - k) ∧ ∃ c : Coarsening R.tgt (castH h (C.shift k)), c.IsIso := by
  set L := A.localBraceOver x _ rfl
  obtain ⟨e, ⟨-, he⟩, -⟩ := existsUnique_iso_of_isTop hR (isTop_nf L)
  obtain ⟨e', ⟨-, he'⟩, -⟩ := existsUnique_iso_of_isTop (isTop_nf L) hR
  refine and_congr Iff.rfl ⟨fun ⟨j, h, C, hC, c, hc⟩ => ⟨j, h, C, hC, e.comp c, he.trans hc⟩,
    fun ⟨j, h, C, hC, c, hc⟩ => ⟨j, h, C, hC, e'.comp c, he'.trans hc⟩⟩

/-- **The condition on the normalised stratified neighbourhood** (MD's `NF(T^{≤x}, f^{≤x})`): the
normal form of the component splitting of the local brace, read with Boolean labels again, may be
used in place of the normal form of the local brace. -/
theorem isCombTransvAt_iff_stratNbhd {m k : ℕ} (A : LSTower B n Bool) (x : A.top) :
    A.IsCombTransvAt m x k ↔ k ≤ m ∧ ∃ (j : ℕ) (h : j + k + 1 = n)
      (C : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (j + 1) Bool),
      C.IsMarkedCone (m - k) ∧
        ∃ c : Coarsening ((A.stratNbhd x).nf.tgt.relabel
          (Comp.lbl (A.localBraceOver x _ rfl).labelHom)) (castH h (C.shift k)), c.IsIso := by
  set L := A.localBraceOver x _ rfl
  set S := A.stratNbhd x
  have hR := isTop_relabel (isCompRefining_ccs L) (isTop_nf S)
  let i : Coarsening L (S.relabel (Comp.lbl L.labelHom)) :=
    Coarsening.ofLabel L.top L.tower (StratCoarsening.functor_ext fun _ => rfl)
  let i' : Coarsening (S.relabel (Comp.lbl L.labelHom)) L :=
    Coarsening.ofLabel L.top L.tower (StratCoarsening.functor_ext fun _ => rfl)
  exact A.isCombTransvAt_iff_of_isTop (m := m) (k := k) x (isTop_precomp i i' (fun _ => rfl) hR)

/-- **The transverse signature at a combinatorially `k`-transversal point** is transversal, of
total dimension `k`. -/
theorem IsCombTransvAt.tdimSig {m k : ℕ} {A : LSTower B n Bool} {x : A.top}
    (h : A.IsCombTransvAt m x k) :
    IsTransversal (A.tdimSig x) ∧ totalDim (A.tdimSig x) = k := by
  obtain ⟨-, j, rfl, C, ⟨-, t, ht, ht0, -, -⟩, c, hc⟩ := h
  let L := A.localBraceOver x _ rfl
  have h1 : c.toFun (L.nf.map.toFun (A.apex x)) = t :=
    le_antisymm (ht _) (c.isTop_map (L.nf.map.isTop_map (t := A.apex x) fun e => e.2) t)
  have h2 := hc.dimSig_eq (L.nf.map.toFun (A.apex x))
  rw [h1] at h2
  have hsig : A.tdimSig x = (C.shift k).tower.dimSig t := h2.symm
  rw [hsig]
  exact isTransversal_dimSig_shift k C t ht0

/-- **The transversal dimension is well defined** (MD Notn. 3.1.20): a point is
combinatorially `k`-transversal for at most one `k`. -/
theorem IsCombTransvAt.unique {m k k' : ℕ} {A : LSTower B n Bool} {x : A.top}
    (h : A.IsCombTransvAt m x k) (h' : A.IsCombTransvAt m x k') : k = k' :=
  h.tdimSig.2.symm.trans h'.tdimSig.2

/-- **Combinatorial `m`-dim transversality** (MD Defn. 3.1.18 with Notn. 3.1.20): every marked
cell is combinatorially `m`-dim `k`-transversal for some `k`. -/
def IsCombTransv (m : ℕ) (A : LSTower B n Bool) : Prop :=
  ∀ x, A.label.obj x = true → ∃ k, A.IsCombTransvAt m x k

/-- **An `m`-tangle `n`-truss** (MD Defn. 3.1.22): `m < n`, and a normalised open Boolean-labelled
`n`-truss that is combinatorially `m`-dim transversal. -/
def IsTangleTruss (m : ℕ) (A : LSTower B n Bool) : Prop :=
  m < n ∧ A.tower.IsFibOpen ∧ A.IsNormal ∧ A.IsCombTransv m

/-- **The stratified truss of a poset labelling is normal iff the labelling is**: normality of the
component splitting (MD's normalised *stratified* truss) is normality of the labelled tower. -/
theorem isNormal_ccs_iff {P : Type*} [PartialOrder P] (A : LSTower B n P) :
    A.ccs.IsNormal ↔ A.IsNormal := by
  have h := isNormal_relabel_iff (isCompRefining_ccs A)
  rw [relabel_ccs] at h
  exact h.symm

/-- **Tangle trusses are Wei combinatorial manifold diagrams**: an `m`-tangle `n`-truss has
transversal transverse signatures, and its marked cells have total transverse dimension at most
`m`. -/
theorem IsTangleTruss.isCMDmn {m : ℕ} {A : LSTower B n Bool} (h : A.IsTangleTruss m) :
    A.IsCMDmn m := by
  refine ⟨h.1, fun x => ?_, fun x hx => ?_⟩
  · cases hx : A.label.obj x
    · exact A.isTransversal_tdimSig_of_unmarked hx
    · obtain ⟨k, hk⟩ := h.2.2.2 x hx
      exact hk.tdimSig.1
  · obtain ⟨k, hk⟩ := h.2.2.2 x hx
    rw [hk.tdimSig.2]
    exact hk.1

/-- **Tangle trusses refine to combinatorial manifold diagrams** (MD Thm. 3.1.32,
combinatorially): over a point, the transversal stratification of an
`m`-tangle `n`-truss is a combinatorial manifold diagram. -/
theorem IsTangleTruss.isCombMDiag_tstr [Subsingleton B] {m : ℕ} {A : LSTower B n Bool}
    (h : A.IsTangleTruss m) : A.tstr.IsCombMDiag :=
  LSTower.isCombMDiag_tstr h.2.1 h.2.2.1 h.isCMDmn.2.1

end LSTower

end FCT.Truss
