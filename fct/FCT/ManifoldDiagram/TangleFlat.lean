module

public import FCT.ManifoldDiagram.TorusTangleTruss

/-!
# MD tangle trusses with standard link pairs are Wei tangles (MD arXiv:2208.13758, §3.1)

`TangleSphere` shows that a normal fibrewise-open Wei tangle over a finite point is an MD tangle
truss (MD Defn. 3.1.22).  This file proves the converse under an extra hypothesis, which is
stated explicitly and is **not** proved.

MD's combinatorial transversality (MD Defn. 3.1.18) asks that the marked cells of the normalised
neighbourhood of a marked cell `x`, other than the cone point, form an `(m - k - 1)`-sphere `S`
(`k` the total transverse dimension of `x`).  Wei's flatness asks, through the normalised link
test (`LSTower.NormalisedLinkTest`, Wei Prop. 3.28), that `S`, read in the cubical completion,
spans the marked part of a **standard** `(n - k, m - k)` sphere pair in the lower link of the
apex.  A sphere in a sphere need not be standard (knotted spheres), so "poset sphere ⇒ standard
sphere pair" is not a theorem; it is recorded here as a named hypothesis:

* `FCT.Geometry.SpherePairStandard X S r s`: if the poset `S` is an `(s - 1)`-sphere, then
  `(X, spanned S)` is a standard `(r, s)` sphere pair.  This is a `Prop`-valued definition, used
  only as a hypothesis; no axiom is introduced.
* `LSTower.StandardLinkPairAt A m x`: `SpherePairStandard` for the normalised link pair of `x`
  (the lower link of the apex of the normal form of the local brace, with its marked cells), and
  `LSTower.HasStandardLinkPairs A m`: this at every marked cell (the standard PL pair hypothesis
  of the F8 plan).

Results:

* **`LSTower.IsCombTransvAt.isPosetSphere_nf`**: at a combinatorially `k`-transversal cell the
  marked cells of the normal form of the local brace other than the apex form an
  `(m - k - 1)`-sphere (read back from the model `O𝕋ᵏ × (C, D)`); `isPosetSphere_nfMarkedLink`:
  the same in the completion.
* **`LSTower.IsCombTransvAt.normalisedLinkTest`**: with the standard link pair hypothesis at
  `x`, a `k`-transversal cell passes Wei's normalised link test.
* **`LSTower.IsTangleTruss.isTangle`**: an MD `m`-tangle truss over a finite point with standard
  link pairs is a Wei `m`-tangle; `IsTangle.hasStandardLinkPairs`: a fibrewise-open Wei tangle
  has standard link pairs (the hypothesis holds for every Wei tangle).
* **`LSTower.isTangle_iff_isTangleTruss`**: a normal fibrewise-open Boolean tower over a finite
  point is a Wei `m`-tangle iff it is an MD `m`-tangle truss with standard link pairs;
  `isTangle_iff_isTangleTruss_nf`: the same for the normal form of any fibrewise-open tower.
* **`LSTower.IsCombTransvAt.standardLinkPairAt_iff_cone`**: the hypothesis can be checked on the
  model marked cone `(C, D)` alone, as `SpherePairStandard` for the lower link of the cone point
  of `C` with the marked cells of `C`; `IsTangleTruss.isTangle_of_cones`: the converse
  implication with the hypothesis on the cones.
* `Torus.hasStandardLinkPairs_movie`: the hypothesis is not vacuous; the torus movie, an MD
  `2`-tangle `3`-truss, satisfies it (it is a Wei tangle).

`TangleFlatLow` proves the hypothesis whenever `m - k ≤ 1`, so that for `m ≤ 1` it can be
dropped (`LSTower.isTangle_iff_isTangleTruss_of_le_one`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P]

/-- **The standard PL pair hypothesis** for a set `S` of vertices inside `X`, in dimensions
`(r, s)`: if `S` is an `(s - 1)`-sphere (MD Term. 3.1.17), then `(X, spanned S)` is a standard
`(r, s)` sphere pair.  A sphere in a sphere need not be standard (knotted spheres), so this is not
a theorem; it is used only as an explicit hypothesis. -/
def SpherePairStandard (X : Set (OrdReal P)) (S : Set P) (r s : ℕ) : Prop :=
  FCT.Truss.IsPosetSphere S s → StandardSpherePair X (spanned S) r s

end FCT.Geometry

namespace FCT.Truss.LSTower

open CategoryTheory FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ}

/-! ### The explicit hypothesis -/

/-- **The standard PL pair hypothesis at `x`** (explicit hypothesis, not a theorem): if the
marked link of `x` in the completion of the normal form of its local brace
(`LSTower.nfMarkedLink`) is an `(m - k - 1)`-sphere, `k` the total transverse dimension of `x`,
then it spans the marked part of a standard `(n - k, m - k)` sphere pair in the lower link of the
apex.  The conclusion is Wei's normalised link test (`LSTower.NormalisedLinkTest`). -/
def StandardLinkPairAt (A : LSTower B n Bool) (m : ℕ) (x : A.top) : Prop :=
  SpherePairStandard
    (spanned (Iio ((A.localBraceOver x _ rfl).nf.tgt.tower.completion.incl (A.nfApex x))))
    (A.nfMarkedLink x) (n - totalDim (A.tdimSig x)) (m - totalDim (A.tdimSig x))

/-- **Standard link pairs** (explicit hypothesis, not a theorem): the standard PL pair
hypothesis `StandardLinkPairAt` at every marked cell. -/
def HasStandardLinkPairs (A : LSTower B n Bool) (m : ℕ) : Prop :=
  ∀ x, A.label.obj x = true → A.StandardLinkPairAt m x

/-- **The standard PL pair hypothesis on a model cone** (explicit hypothesis, not a theorem): for
the cone point `t` of a marked cone `(C, D)` of height `j + 1`, if the marked cells below `t` form
an `(r - 1)`-sphere, they span the marked part of a standard `(j + 1, r)` sphere pair in the lower
link of `t`. -/
def HasStandardConeLink {B' : PartOrd.{u}} {j : ℕ} (C : LSTower B' (j + 1) Bool) (r : ℕ) :
    Prop :=
  ∀ t : C.top, IsTop t → SpherePairStandard (spanned (Iio t)) (marked C.label ∩ Iio t) (j + 1) r

/-! ### The sphere condition, read back from the model -/

/-- An isomorphism of Boolean-labelled towers, as an order isomorphism of the marked cells other
than a given cell and its image. -/
noncomputable def Coarsening.IsIso.markedOrderIso {A D : LSTower B n Bool}
    {c : Coarsening A D} (hc : c.IsIso) (a : A.top) :
    {y : A.top // A.label.obj y = true ∧ y ≠ a} ≃o
      {z : D.top // D.label.obj z = true ∧ z ≠ c.toFun a} :=
  { toEquiv := hc.orderIso.toEquiv.subtypeEquiv fun y => by
      change _ ↔ D.label.obj (c.toFun y) = true ∧ c.toFun y ≠ c.toFun a
      rw [c.label_obj]
      refine and_congr Iff.rfl (not_congr ⟨fun e => by rw [e], fun e => ?_⟩)
      exact hc.orderIso.injective e
    map_rel_iff' := hc.orderIso.le_iff_le }

/-- **The sphere condition on the normal form** (MD Defn. 3.1.18, read back from the model): at a
combinatorially `m`-dim `k`-transversal cell `x`, the marked cells of the normal form of the local
brace other than the apex form an `(m - k - 1)`-sphere.  The iso onto `O𝕋ᵏ × (C, D)` sends the
apex to the cone point and keeps labels. -/
theorem IsCombTransvAt.isPosetSphere_nf {m k : ℕ} {A : LSTower B n Bool} {x : A.top}
    (h : A.IsCombTransvAt m x k) :
    IsPosetSphere {y : (A.localBraceOver x _ rfl).nf.tgt.top //
        (A.localBraceOver x _ rfl).nf.tgt.label.obj y = true ∧ y ≠ A.nfApex x} (m - k) := by
  obtain ⟨-, j, rfl, C, ⟨-, t, ht, -, -, hS⟩, c, hc⟩ := h
  let L := A.localBraceOver x _ rfl
  have h1 : c.toFun (A.nfApex x) = t :=
    le_antisymm (ht _) (c.isTop_map (L.nf.map.isTop_map (t := A.apex x) fun e => e.2) t)
  have e := hc.markedOrderIso (A.nfApex x)
  rw [h1] at e
  exact hS.congr e.symm

/-- **The sphere condition in the completion**: at a combinatorially `k`-transversal cell `x`,
the marked link `nfMarkedLink A x` is an `(m - k - 1)`-sphere. -/
theorem IsCombTransvAt.isPosetSphere_nfMarkedLink {m k : ℕ} {A : LSTower B n Bool} {x : A.top}
    (h : A.IsCombTransvAt m x k) : IsPosetSphere (A.nfMarkedLink x) (m - k) :=
  h.isPosetSphere_nf.congr (A.nfMarkedLinkIso x)

/-- **Transversal cells with a standard link pair pass the normalised link test**: at a
combinatorially `k`-transversal cell `x`, the standard PL pair hypothesis makes the marked link a
standard `(n - k, m - k)` sphere pair in the lower link of the apex. -/
theorem IsCombTransvAt.normalisedLinkTest {m k : ℕ} {A : LSTower B n Bool} {x : A.top}
    (h : A.IsCombTransvAt m x k) (hst : A.StandardLinkPairAt m x) : A.NormalisedLinkTest m x := by
  have hS := h.isPosetSphere_nfMarkedLink
  rw [← h.tdimSig.2] at hS
  exact hst hS

/-- The marked cells other than a top cell are the marked cells below it. -/
def markedBelowIso {B' : PartOrd.{u}} {j : ℕ} (C : LSTower B' j Bool) {t : C.top} (ht : IsTop t) :
    {z : C.top // C.label.obj z = true ∧ z ≠ t} ≃o ↥(marked C.label ∩ Iio t) :=
  { toEquiv := Equiv.subtypeEquivRight fun z =>
      and_congr Iff.rfl ⟨fun hz => lt_of_le_of_ne (ht z) hz, ne_of_lt⟩
    map_rel_iff' := Iff.rfl }

/-- **The standard PL pair hypothesis can be checked on the model cone**: for an iso `c` of the
normal form of the local brace of `x` onto `O𝕋ᵏ × C`, `k` the total transverse dimension of `x`,
with `t` the cone point of `C`, the hypothesis at `x` is the hypothesis for the lower link of `t`
with the marked cells of `C`. -/
theorem standardLinkPairAt_iff_cone [Finite B] {m k j : ℕ} (A : LSTower B (j + k + 1) Bool)
    (hA : A.tower.IsFibOpen) {x : A.top} (hk : totalDim (A.tdimSig x) = k)
    (C : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (j + 1) Bool) {t : C.top} (ht : IsTop t)
    {c : Coarsening (A.localBraceOver x _ rfl).nf.tgt (C.shift k)} (hc : c.IsIso) :
    A.StandardLinkPairAt m x ↔
      SpherePairStandard (spanned (Iio t)) (marked C.label ∩ Iio t) (j + 1) (m - k) := by
  let L := A.localBraceOver x _ rfl
  have h1 : c.toFun (A.nfApex x) = t :=
    le_antisymm (ht _) (c.isTop_map (L.nf.map.isTop_map (t := A.apex x) fun e => e.2) t)
  have hlink := A.normalisedLinkTest_iff_reducedLink hA (m := m) x hk C hc
  rw [h1] at hlink
  have e := hc.markedOrderIso (A.nfApex x)
  rw [h1] at e
  have hsph : IsPosetSphere (A.nfMarkedLink x) (m - k) ↔
      IsPosetSphere ↥(marked C.label ∩ Iio t) (m - k) :=
    ⟨fun h => h.congr (((A.nfMarkedLinkIso x).symm.trans e).trans (C.markedBelowIso ht)),
      fun h => h.congr (((A.nfMarkedLinkIso x).symm.trans e).trans (C.markedBelowIso ht)).symm⟩
  unfold StandardLinkPairAt SpherePairStandard
  have hlink' : StandardSpherePair
      (spanned (Iio (L.nf.tgt.tower.completion.incl (A.nfApex x)))) (spanned (A.nfMarkedLink x))
      (j + k + 1 - totalDim (A.tdimSig x)) (m - totalDim (A.tdimSig x)) ↔
      StandardSpherePair (spanned (Iio t)) (spanned (marked C.label ∩ Iio t)) (j + 1) (m - k) :=
    hlink
  rw [hk] at hlink' ⊢
  exact imp_congr hsph hlink'

/-! ### Tangle trusses and Wei tangles -/

variable [Finite B] [Subsingleton B]

/-- **MD tangle trusses with standard link pairs are Wei tangles**: over a finite point, an
`m`-tangle `n`-truss (MD Defn. 3.1.22) satisfying the standard PL pair hypothesis at its marked
cells is a Wei `m`-tangle (Wei Def. 3.26).  The sphere condition of MD transversality, carried
back to the completion, feeds the hypothesis, and Wei Prop. 3.28 (`isTangle_of_normalisedLinks`)
gives flatness. -/
theorem IsTangleTruss.isTangle {m : ℕ} {A : LSTower B n Bool} (h : A.IsTangleTruss m)
    (hst : A.HasStandardLinkPairs m) : A.IsTangle m :=
  A.isTangle_of_normalisedLinks h.2.1 h.isCMDmn fun x hx => by
    obtain ⟨k, hk⟩ := h.2.2.2 x hx
    exact hk.normalisedLinkTest (hst x hx)

/-- **Wei tangles have standard link pairs**: the standard PL pair hypothesis holds at every
marked cell of a fibrewise-open Wei tangle over a finite point (its conclusion, the normalised
link test, holds by Wei Prop. 3.28). -/
theorem IsTangle.hasStandardLinkPairs {m : ℕ} {A : LSTower B n Bool} (hO : A.tower.IsFibOpen)
    (h : A.IsTangle m) : A.HasStandardLinkPairs m :=
  fun _ hx _ => A.normalisedLinkTest_of_isTangle hO h hx

/-- **Wei tangles are exactly the MD tangle trusses with standard link pairs**: a normal
fibrewise-open Boolean tower over a finite point is a Wei `m`-tangle iff it is an MD `m`-tangle
truss satisfying the standard PL pair hypothesis at its marked cells. -/
theorem isTangle_iff_isTangleTruss {m : ℕ} {A : LSTower B n Bool} (hO : A.tower.IsFibOpen)
    (hN : A.IsNormal) : A.IsTangle m ↔ A.IsTangleTruss m ∧ A.HasStandardLinkPairs m :=
  ⟨fun h => ⟨h.isTangleTruss hO hN, h.hasStandardLinkPairs hO⟩, fun h => h.1.isTangle h.2⟩

/-- **The same for normal forms**: a fibrewise-open Boolean tower over a finite point is a Wei
`m`-tangle iff its normal form is an MD `m`-tangle truss with standard link pairs. -/
theorem isTangle_iff_isTangleTruss_nf {m : ℕ} {A : LSTower B n Bool} (hO : A.tower.IsFibOpen) :
    A.IsTangle m ↔ A.nf.tgt.IsTangleTruss m ∧ A.nf.tgt.HasStandardLinkPairs m := by
  rw [Coarsening.isTangle_iff A.nf.map (A.nf.map.isEP_of_isFibOpen hO) m]
  exact isTangle_iff_isTangleTruss (A.nf.map.isCoarsening.isFibOpen hO)
    (isNormal_tgt_of_isTop A.isTop_nf)

/-- **MD tangle trusses whose model cones satisfy the standard PL pair hypothesis are Wei
tangles**: over a finite point, let `A` be normal and fibrewise open, `m < n`, and suppose every
marked cell has a model `O𝕋ᵏ × (C, D)` of its normalised neighbourhood (MD Defn. 3.1.18) whose
marked cone satisfies `HasStandardConeLink`.  Then `A` is a Wei `m`-tangle. -/
theorem isTangle_of_standardCones {m : ℕ} {A : LSTower B n Bool} (hm : m < n)
    (hO : A.tower.IsFibOpen) (hN : A.IsNormal)
    (h : ∀ x, A.label.obj x = true → ∃ k ≤ m, ∃ (j : ℕ) (h : j + k + 1 = n)
      (C : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (j + 1) Bool),
      C.IsMarkedCone (m - k) ∧ C.HasStandardConeLink (m - k) ∧
        ∃ c : Coarsening (A.localBraceOver x _ rfl).nf.tgt (castH h (C.shift k)), c.IsIso) :
    A.IsTangle m := by
  have hT : A.IsTangleTruss m := ⟨hm, hO, hN, fun x hx => by
    obtain ⟨k, hkm, j, h, C, hC, -, c, hc⟩ := h x hx
    exact ⟨k, hkm, j, h, C, hC, c, hc⟩⟩
  refine hT.isTangle fun x hx => ?_
  obtain ⟨k, hkm, j, rfl, C, hC, hstd, c, hc⟩ := h x hx
  have hk := (show A.IsCombTransvAt m x k from ⟨hkm, j, rfl, C, hC, c, hc⟩).tdimSig.2
  obtain ⟨-, t, ht, -, -, -⟩ := hC
  exact (standardLinkPairAt_iff_cone A hO hk C ht hc).2 (hstd t ht)

end FCT.Truss.LSTower

namespace FCT.Truss.Torus

open LSTower

/-- **The standard PL pair hypothesis holds for the torus movie**: the MD `2`-tangle `3`-truss
`movie` has standard link pairs at its marked cells, so `IsTangleTruss.isTangle` applies to it
(nonvacuity of the hypothesis; it follows from `Torus.isTangle_movie`). -/
theorem hasStandardLinkPairs_movie : movie.HasStandardLinkPairs 2 :=
  isTangle_movie.hasStandardLinkPairs isFibOpen_movie

end FCT.Truss.Torus
