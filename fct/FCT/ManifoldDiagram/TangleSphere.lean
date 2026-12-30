module

public import FCT.ManifoldDiagram.CapTangle
public import FCT.Geometry.TangleLinks
public import FCT.Geometry.LinkSphere
public import FCT.Geometry.MarkedManifold

/-!
# Wei tangles are MD tangle trusses (MD arXiv:2208.13758, Defn. 3.1.22)

MD's combinatorial transversality (MD Defn. 3.1.18) asks, at a marked cell `x` of total
transverse dimension `k`, that the marked cells of the normalised neighbourhood other than the cone
point form an `(m - k - 1)`-sphere.  Wei's tangles (`LSTower.IsTangle`) pass the normalised link
test (`LSTower.normalisedLinkTest_of_isTangle`, Wei Prop. 3.28): the lower link of the apex of the
normal form of the local brace, with its marked cells, is a standard `(n - k, m - k)` sphere pair.
The marked part of a standard sphere pair is a sphere, so every Wei tangle over a point is
combinatorially transversal, and a normal one is an MD tangle truss.  This is one direction of
the comparison of MD tangle trusses with Wei tangles; it needs no hypothesis on PL pairs, since
Wei's flatness already gives standard sphere pairs.  The converse (MD tangle truss ⇒ Wei tangle)
is `TangleFlat`, under an explicit standard PL pair hypothesis.

* `FCT.Geometry.norm_planeIncl`: the inclusion of the first `s` coordinates keeps the sup norm.
* `LSTower.nfMarkedLink`, `nfMarkedLinkIso`: the marked cells of the normal form of the local
  brace other than the apex, read in the completion.
* **`FCT.Geometry.StandardSpherePair.isPosetSphere`**: if the span of a set `S` of vertices is the
  marked part of a standard `(r, s)` sphere pair, `S` is an `(s - 1)`-sphere (MD Term. 3.1.17).
* **`LSTower.IsTangle.isCombTransv`**: a fibrewise-open Wei `m`-tangle over a finite point is
  combinatorially `m`-dim transversal at every marked cell (MD Defn. 3.1.18, Notn. 3.1.20).
* **`LSTower.IsTangle.isTangleTruss`**: a normal fibrewise-open Wei `m`-tangle over a finite point
  is an `m`-tangle truss (MD Defn. 3.1.22); `IsTangle.isTangleTruss_nf`: the normal form of any
  fibrewise-open Wei tangle is one.
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### The marked part of a standard sphere pair -/

section Plane

variable {r s : ℕ}

/-- **The inclusion of the first `s` coordinates keeps the sup norm.** -/
theorem norm_planeIncl (h : s ≤ r) (x : Fin s → ℝ) : ‖(planeIncl x : Fin r → ℝ)‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  · unfold planeIncl
    split_ifs
    · exact norm_le_pi_norm x _
    · rw [norm_zero]; exact norm_nonneg x
  · have e : (planeIncl x : Fin r → ℝ) (Fin.castLE h j) = x j := by
      simp [planeIncl]
    rw [← e]
    exact norm_le_pi_norm (planeIncl x : Fin r → ℝ) _

end Plane

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]

open OrdReal in
/-- **The marked part of a standard sphere pair is a sphere**: if the span of a set `S` of
vertices, inside `X`, is the marked part of a standard `(r, s)` sphere pair on `X` with `s ≤ r`,
then the order complex of `S` realises the boundary of the `s`-cube. -/
theorem StandardSpherePair.isPosetSphere {X : Set (OrdReal P)} {S : Set P} {r s : ℕ}
    (hsr : s ≤ r) (hSX : spanned S ⊆ X) (h : StandardSpherePair X (spanned S) r s) :
    FCT.Truss.IsPosetSphere S s := by
  obtain ⟨φ, -, hm⟩ := h
  let ι := map (linkIncl S)
  have hιX : ∀ y : OrdReal S, ι y ∈ X := fun y => hSX (map_linkIncl_mem y)
  -- the image of a point of `S` lies in the coordinate plane
  have hplane : ∀ y : OrdReal S, (φ ⟨ι y, hιX y⟩ : Fin r → ℝ) ∈ coordinatePlane r s := fun y =>
    (hm ⟨ι y, hιX y⟩).1 (map_linkIncl_mem y)
  have hnorm : ∀ y : OrdReal S,
      ‖planeProj hsr (φ ⟨ι y, hιX y⟩ : Fin r → ℝ)‖ = 1 := fun y => by
    rw [← norm_planeIncl hsr, planeIncl_planeProj hsr (hplane y)]
    exact mem_sphere_zero_iff_norm.1 (φ ⟨ι y, hιX y⟩).2
  let Ψ : OrdReal S → diskBoundary s := fun y =>
    ⟨planeProj hsr (φ ⟨ι y, hιX y⟩ : Fin r → ℝ), mem_sphere_zero_iff_norm.2 (hnorm y)⟩
  have hΨc : Continuous Ψ := by
    refine Continuous.subtype_mk ((continuous_planeProj hsr).comp
      (continuous_subtypeVal.comp (φ.continuous.comp ?_))) _
    exact (ι.continuous).subtype_mk _
  have hinj : Function.Injective Ψ := fun y y' e => by
    have e1 := congrArg (fun v : diskBoundary s => (planeIncl v.1 : Fin r → ℝ)) e
    simp only [Ψ, planeIncl_planeProj hsr (hplane _)] at e1
    have e2 := φ.injective (Subtype.ext e1)
    exact injective_map_linkIncl (congrArg Subtype.val e2)
  have hsurj : Function.Surjective Ψ := fun w => by
    have hw : (planeIncl w.1 : Fin r → ℝ) ∈ diskBoundary r := by
      rw [diskBoundary, mem_sphere_zero_iff_norm, norm_planeIncl hsr]
      exact mem_sphere_zero_iff_norm.1 w.2
    set x := φ.symm ⟨planeIncl w.1, hw⟩
    have hx : (x : OrdReal P) ∈ spanned S := by
      rw [hm x, Homeomorph.apply_symm_apply]
      exact planeIncl_mem_coordinatePlane w.1
    obtain ⟨y, hy⟩ := exists_map_linkIncl_eq hx
    refine ⟨y, Subtype.ext ?_⟩
    have hxy : (⟨ι y, hιX y⟩ : X) = x := Subtype.ext hy
    change planeProj hsr (φ ⟨ι y, hιX y⟩ : Fin r → ℝ) = w.1
    rw [hxy, Homeomorph.apply_symm_apply]
    exact planeProj_planeIncl hsr w.1
  exact ⟨hΨc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)⟩

end FCT.Geometry

namespace FCT.Truss.LSTower

open CategoryTheory FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

omit [Finite B] [Subsingleton B] in
/-- **The marked link of a cell, read in the completion**: the cells `incl y` of the completion
of the normal form `N` of the local brace of `x` with `y` marked and `incl y` below the image of
the apex.  Its span is the marked part of the normalised link pair (`NormalisedLinkTest`). -/
noncomputable def nfMarkedLink (A : LSTower B n Bool) (x : A.top) :
    Set (A.localBraceOver x _ rfl).nf.tgt.tower.completion.top :=
  (A.localBraceOver x _ rfl).nf.tgt.tower.completion.incl ''
      marked (A.localBraceOver x _ rfl).nf.tgt.label ∩
    Iio ((A.localBraceOver x _ rfl).nf.tgt.tower.completion.incl (A.nfApex x))

omit [Finite B] [Subsingleton B] in
/-- **The marked cells of the normal form other than the apex are the marked link in the
completion**: `y ↦ incl y` is an order isomorphism onto `nfMarkedLink A x`, with inverse the
retraction of the completion. -/
noncomputable def nfMarkedLinkIso (A : LSTower B n Bool) (x : A.top) :
    {y : (A.localBraceOver x _ rfl).nf.tgt.top //
        (A.localBraceOver x _ rfl).nf.tgt.label.obj y = true ∧ y ≠ A.nfApex x} ≃o
      A.nfMarkedLink x := by
  set N := (A.localBraceOver x _ rfl).nf.tgt
  set t := A.nfApex x
  set c := N.tower.completion
  have ht : IsTop t := (A.localBraceOver x _ rfl).nf.map.isTop_map (t := A.apex x) fun e => e.2
  have hmem : ∀ y : N.top, N.label.obj y = true → y ≠ t → c.incl y ∈ A.nfMarkedLink x :=
    fun y hy hyt =>
      ⟨⟨y, hy, rfl⟩, lt_of_le_of_ne (c.incl.monotone (ht y)) fun e => hyt (c.incl_injective e)⟩
  exact
    { toFun := fun y => ⟨c.incl y.1, hmem y.1 y.2.1 y.2.2⟩
      invFun := fun z => ⟨c.retr z.1, by
        obtain ⟨⟨y, hy, hyz⟩, hlt⟩ := z.2
        rw [← hyz, c.retr_incl]
        refine ⟨hy, fun hyt => ?_⟩
        rw [hyt] at hyz
        exact hlt.ne hyz.symm⟩
      left_inv := fun y => Subtype.ext (c.retr_incl y.1)
      right_inv := fun z => by
        obtain ⟨⟨y, hy, hyz⟩, hlt⟩ := z.2
        refine Subtype.ext ?_
        change c.incl (c.retr z.1) = z.1
        rw [← hyz, c.retr_incl]
      map_rel_iff' := fun {y y'} => c.incl_le_iff }

/-- **The marked cells of the normalised neighbourhood other than the apex** form an
`(m - k - 1)`-sphere at every marked cell of a fibrewise-open Wei tangle, `k` the total
transverse dimension. -/
theorem IsTangle.isPosetSphere_nf {A : LSTower B n Bool} (hO : A.tower.IsFibOpen) {m : ℕ}
    (h : A.IsTangle m) {x : A.top} (hx : A.label.obj x = true) :
    IsPosetSphere {y : (A.localBraceOver x _ rfl).nf.tgt.top //
        (A.localBraceOver x _ rfl).nf.tgt.label.obj y = true ∧ y ≠ A.nfApex x}
      (m - totalDim (A.tdimSig x)) := by
  classical
  set c := (A.localBraceOver x _ rfl).nf.tgt.tower.completion
  have := c.tower.finite_top
  let _ : Fintype c.top := Fintype.ofFinite _
  have hlink := A.normalisedLinkTest_of_isTangle hO h (x := x) hx
  have hkm : totalDim (A.tdimSig x) ≤ m := h.1.2.2 x hx
  have hmn : m < n := h.1.1
  have hS : IsPosetSphere (A.nfMarkedLink x) (m - totalDim (A.tdimSig x)) :=
    StandardSpherePair.isPosetSphere (by omega)
      (fun _ hz => hz.trans inter_subset_right) hlink
  exact hS.congr (A.nfMarkedLinkIso x).symm

/-- **Wei tangles are combinatorially transversal** (MD Defn. 3.1.18 with Notn. 3.1.20): every
marked cell of a fibrewise-open Wei `m`-tangle over a finite point is combinatorially `m`-dim
`k`-transversal, `k` its total transverse dimension. -/
theorem IsTangle.isCombTransv {A : LSTower B n Bool} (hO : A.tower.IsFibOpen) {m : ℕ}
    (h : A.IsTangle m) : A.IsCombTransv m := fun x hx =>
  ⟨_, A.isCombTransvAt_of_isTop hO x hx (isTop_nf _) (h.1.2.2 x hx)
    ((h.1.2.2 x hx).trans_lt h.1.1) (h.1.2.1 x) rfl (h.isPosetSphere_nf hO hx)⟩

/-- **Normal Wei tangles are MD tangle trusses** (MD Defn. 3.1.22): a normal fibrewise-open Wei
`m`-tangle over a finite point is an `m`-tangle truss. -/
theorem IsTangle.isTangleTruss {A : LSTower B n Bool} (hO : A.tower.IsFibOpen) (hN : A.IsNormal)
    {m : ℕ} (h : A.IsTangle m) : A.IsTangleTruss m :=
  ⟨h.1.1, hO, hN, h.isCombTransv hO⟩

/-- **The normal form of a Wei tangle is an MD tangle truss**: the normal form of a
fibrewise-open Wei `m`-tangle over a finite point is an `m`-tangle truss. -/
theorem IsTangle.isTangleTruss_nf {A : LSTower B n Bool} (hO : A.tower.IsFibOpen) {m : ℕ}
    (h : A.IsTangle m) : A.nf.tgt.IsTangleTruss m := by
  have hO' : A.nf.tgt.tower.IsFibOpen := A.nf.map.isCoarsening.isFibOpen hO
  refine IsTangle.isTangleTruss hO' (isNormal_tgt_of_isTop A.isTop_nf) ?_
  exact (Coarsening.isTangle_iff A.nf.map (A.nf.map.isEP_of_isFibOpen hO) m).1 h

end FCT.Truss.LSTower
