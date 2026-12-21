module

public import FCT.Geometry.TangleLinks
public import FCT.Geometry.ReducedCMD

/-!
# Reduced braces of tangles are singularities (Wei Prop 3.33, singularity clause)

Let `A` be a fibrewise open `(m, n + k + 1)`-tangle over a one-point base, and `x` a cell whose
transverse signature has total dimension `k`.  The normal form `N` of the local brace of `x` is
isomorphic to `U.shift k` with `U` a normal `(m − k)`-CMD (`LSTower.exists_reducedBrace_isCMDmn`).
Then `U` is an `(m − k)`-singularity (`LSTower.exists_reducedBrace_isSingularity`).

Everything is read through the link test of Prop 3.12 (`LSTower.isTangle_iff_links`), so no
geometry beyond it enters.

* The lower link of an old cell in the completion of a fibrewise open tower is the poset of old
  cells below it, so the link test at `x` depends only on `Iio x` with its marks
  (`STower.link_iff_of_orderIso`).
* So the local brace of a tangle is a tangle (`LSTower.IsTangle.localBraceOver`): the cells
  below a cell of the brace are those below it in `A`, with the same signature.  Tangles pass to
  `N` and to `U.shift k` by Prop 3.29 (`LSTower.Coarsening.isTangle_iff`).
* The `k`-fold shift has the same total poset and labels as `U`, and adds `k` regular entries to
  every signature (`STower.totalDim_dimSig_shift`).  So the link pairs agree, with `k` fewer
  dimensions in `U` (`LSTower.IsTangle.of_shift`).  Fibrewise openness passes from the shift to
  `U` (`STower.IsFibOpen.of_shift`).
* The apex of `U` is a top cell, singular at every level, of total transverse dimension
  `k − k = 0`.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry

namespace FCT.Truss

namespace STower

universe u

variable {B : PartOrd.{u}}

/-- A bundle underneath a fibrewise open tower leaves the tower above fibrewise open. -/
theorem IsFibOpen.of_cons {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}}
    {T : STower E n F} (h : (cons p T).IsFibOpen) : T.IsFibOpen := by
  induction T with
  | base => trivial
  | snoc T q ih => exact ⟨ih h.1, h.2⟩

/-- The tower above the bottom `k` levels of a fibrewise open `k`-fold shift is fibrewise
open. -/
theorem IsFibOpen.of_shift {n : ℕ} {F : PartOrd.{u}} {T : STower B (n + 1) F} :
    (k : ℕ) → (T.shift k).IsFibOpen → T.IsFibOpen
  | 0, h => h
  | k + 1, h => IsFibOpen.of_shift k (IsFibOpen.of_cons (Bundle.unit B) h)

/-- **The `k`-fold shift adds `k` to the total dimension of every signature.** -/
theorem totalDim_dimSig_shift {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) (k : ℕ) (y : F) :
    totalDim ((T.shift k).dimSig y) = k + totalDim (T.dimSig y) := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    change totalDim ((STower.cons (Bundle.unit B) (T.shift k)).dimSig y) = _
    rw [dimSig_cons, totalDim_cons, ih]
    change ((1 : Fin 2) : ℕ) + _ = _
    simp only [Fin.isValue, Fin.val_one]
    omega

open STower.Completion

/-- **The link test at an old cell depends only on the cells below it.**  For fibrewise open
towers `T`, `T'` and an order isomorphism `e` of `Iio x` onto `Iio x'` matching `Q` with `Q'`,
the lower link pair of `i x` in the completion of `T` is a standard `(r, s)` pair exactly when
that of `i x'` in the completion of `T'` is. -/
theorem link_iff_of_orderIso {n n' : ℕ} {B' F F' : PartOrd.{u}} (T : STower B n F)
    (hT : T.IsFibOpen) (T' : STower B' n' F') (hT' : T'.IsFibOpen) [Finite B] [Finite B']
    {Q : Set F} {Q' : Set F'} {x : F} {x' : F'} (e : Set.Iio x ≃o Set.Iio x')
    (hQ : ∀ s : Set.Iio x, s.1 ∈ Q ↔ (e s).1 ∈ Q') {r s : ℕ} :
    StandardSpherePair (spanned (Iio (T.completion.incl x)))
        (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x))) r s ↔
      StandardSpherePair (spanned (Iio (T'.completion.incl x')))
        (spanned (T'.completion.incl '' Q' ∩ Iio (T'.completion.incl x'))) r s := by
  classical
  have := T.finite_top
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  have := T'.completion.tower.finite_top
  let := Fintype.ofFinite T'.completion.top
  let := Fintype.ofFinite (Set.Iio x)
  let ι' : Set.Iio x ↪o T'.completion.top := e.toOrderEmbedding.trans (T'.inclBelow x')
  have h1 : Iio (T.completion.incl x) = range (T.inclBelow x) :=
    Set.ext fun p => (T.mem_range_inclBelow_iff hT x p).symm
  have h2 : Iio (T'.completion.incl x') = range ι' := by
    ext p
    rw [mem_Iio, ← T'.mem_range_inclBelow_iff hT' x' p]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e.symm s, by simp [ι']⟩
    · rintro ⟨s, rfl⟩
      exact ⟨e s, rfl⟩
  rw [h1, h2]
  refine standardSpherePair_spanned_range_iff _ _ ?_
  ext s
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨w, hw, hws⟩
    obtain rfl := T.completion.incl_injective hws
    exact ⟨(e s).1, (hQ s).1 hw, rfl⟩
  · rintro ⟨w, hw, hws⟩
    obtain rfl := T'.completion.incl_injective hws
    exact ⟨s.1, (hQ s).2 hw, rfl⟩

end STower

namespace LSTower

open STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

/-- The cells below a cell of the local brace are the cells below it in the tower. -/
def iioLocalBraceIso {F : PartOrd.{u}} {x : F} (y : Set.Iic x) :
    Set.Iio y ≃o Set.Iio y.1 where
  toFun s := ⟨s.1.1, s.2⟩
  invFun s := ⟨⟨s.1, s.2.le.trans y.2⟩, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **The local brace of a tangle is a tangle.** -/
theorem IsTangle.localBraceOver (A : LSTower B (n + 1) Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (h : A.IsTangle m) (x : A.top) : (A.localBraceOver x _ rfl).IsTangle m := by
  set Lb := A.localBraceOver x _ rfl
  have hLb : Lb.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have := A.tower.finite_top
  have : Finite Lb.top := Lb.tower.finite_top
  have : Subsingleton (Set.Iic (A.tower.proj x)) := inferInstance
  have hlinks := (A.isTangle_iff_links hA h.1).1 h
  refine (Lb.isTangle_iff_links hLb (h.1.localBraceOver x)).2 fun y hy => ?_
  have e : Lb.tower.completion.tower.dimSig (Lb.tower.completion.incl y) =
      A.tower.completion.tower.dimSig (A.tower.completion.incl y.1) := by
    rw [STower.completion_dimSig_incl, STower.completion_dimSig_incl]
    exact STower.dimSig_localBraceOver _ _ _ _ _
  obtain ⟨hd, hl⟩ := hlinks y.1 hy
  rw [e]
  exact ⟨hd, (STower.link_iff_of_orderIso Lb.tower hLb A.tower hA (iioLocalBraceIso y)
    fun _ => Iff.rfl).2 hl⟩

/-- **A shifted tangle is a tangle `k` dimensions down.**  If the `k`-fold shift of `U` is a
fibrewise open `(m, n + k + 1)`-tangle and `U` is an `(m − k)`-CMD, then `U` is an
`(m − k, n + 1)`-tangle. -/
theorem IsTangle.of_shift {k : ℕ} {U : LSTower B (n + 1) Bool} (hS : (U.shift k).tower.IsFibOpen)
    {m : ℕ} (h : (U.shift k).IsTangle m) (hU : U.IsCMDmn (m - k)) : U.IsTangle (m - k) := by
  have hUo : U.tower.IsFibOpen := STower.IsFibOpen.of_shift k hS
  have : Finite U.top := U.tower.finite_top
  have hlinks := ((U.shift k).isTangle_iff_links hS h.1).1 h
  refine (U.isTangle_iff_links hUo hU).2 fun u hu => ?_
  obtain ⟨hd, hl⟩ := hlinks u hu
  have e : totalDim ((U.shift k).tower.completion.tower.dimSig
      ((U.shift k).tower.completion.incl u)) =
      k + totalDim (U.tower.completion.tower.dimSig (U.tower.completion.incl u)) :=
    (congrArg totalDim (STower.completion_dimSig_incl (U.tower.shift k) u)).trans
      ((STower.totalDim_dimSig_shift U.tower k u).trans (by rw [STower.completion_dimSig_incl]))
  rw [e] at hd hl
  refine ⟨by omega, ?_⟩
  have hl' := (STower.link_iff_of_orderIso (U.shift k).tower hS U.tower hUo (OrderIso.refl _)
    fun _ => Iff.rfl).1 hl
  rwa [show n + k + 1 - (k + totalDim (U.tower.completion.tower.dimSig
      (U.tower.completion.incl u))) = n + 1 - totalDim (U.tower.completion.tower.dimSig
      (U.tower.completion.incl u)) by omega, Nat.sub_add_eq] at hl'

/-- **The reduced brace of a tangle is a singularity** (Wei Prop 3.33, marked half, with the
singularity clause; TT `LocalNormalForms.local_normal_forms`).  At a cell `x` of a fibrewise open
`(m, n + k + 1)`-tangle over a one-point base whose transverse signature has total dimension `k`,
the normal form of the local brace is isomorphic to the `k`-fold shift of a normal
`(m − k)`-singularity `U` over the same base, whose apex is a top cell, singular at every level,
with the label of `x`. -/
theorem exists_reducedBrace_isSingularity {m k : ℕ} {A : LSTower B (n + k + 1) Bool}
    (hA : A.tower.IsFibOpen) (hT : A.IsTangle m) (x : A.top) (hk : totalDim (A.tdimSig x) = k) :
    ∃ (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (n + 1) Bool)
      (c : Coarsening (A.localBraceOver x _ rfl).nf.tgt (U.shift k)),
      c.IsIso ∧ U.IsNormal ∧ U.IsSingularity (m - k) ∧
      IsTop (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) ∧
      (∀ i, U.tower.dimSig (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) i = 0) ∧
      U.label.obj (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) =
        A.label.obj x := by
  obtain ⟨U, c, hc, hU, hcmd, htop, hsig, hlab⟩ := exists_reducedBrace_isCMDmn hT.1 x hk
  have : Subsingleton (Set.Iic (A.tower.proj x)) := inferInstance
  have : Finite (Set.Iic (A.tower.proj x)) := inferInstance
  have hLb : (A.localBraceOver x _ rfl).tower.IsFibOpen :=
    A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hN : (A.localBraceOver x _ rfl).nf.tgt.tower.IsFibOpen :=
    (A.localBraceOver x _ rfl).nf.map.isCoarsening.isFibOpen hLb
  have hS : (U.shift k).tower.IsFibOpen := c.isCoarsening.isFibOpen hN
  have hTN : (A.localBraceOver x _ rfl).nf.tgt.IsTangle m :=
    (Coarsening.isTangle_iff (A.localBraceOver x _ rfl).nf.map
      ((A.localBraceOver x _ rfl).nf.map.isEP_of_isFibOpen hLb) m).1
      (IsTangle.localBraceOver A hA hT x)
  have hTS : (U.shift k).IsTangle m :=
    (Coarsening.isTangle_iff c (c.isEP_of_isFibOpen hN) m).1 hTN
  refine ⟨U, c, hc, hU, ⟨IsTangle.of_shift hS hTS hcmd, _, htop, hsig, ?_⟩, htop, hsig, hlab⟩
  have h1 : (U.shift k).tdimSig (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) =
      A.tdimSig x := by
    rw [c.tdimSig_map]
    exact ((A.localBraceOver x _ rfl).nf.map.tdimSig_map (A.apex x)).trans
      (tdimSig_localBraceOver A x (A.apex x))
  have h2 := tdimSig_shift k U _ (h1 ▸ hT.1.2.1 x)
  rw [h1, hk] at h2
  omega

end LSTower

end FCT.Truss
