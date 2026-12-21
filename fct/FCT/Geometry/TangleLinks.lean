module

public import FCT.Geometry.LocalFlatness
public import FCT.Geometry.StarTransport
public import FCT.Geometry.ReducedBrace

/-!
# A CMD is a tangle exactly when its normalised links are standard (Wei Prop 3.28)

Let `A` be a fibrewise open `(m, n)`-CMD over a one-point base.  At a marked cell `x`, write
`N` for the chosen normal form of the local brace of `x`, `t` for the image of the apex in `N`,
and `k` for the total transverse dimension of `x` (the total dimension of `t`).  If the lower link
of `t` in the completion of `N`, with the cells of the marked set of `N`, is a standard
`(n − k, m − k)` sphere pair at every marked `x`, then `A` is a tangle
(`LSTower.isTangle_of_normalisedLinks`).

The proof transfers flatness in three steps.

* In the completion of `N` the marked set is flat along the stratum of `t`, by the sufficiency
  half of Prop 3.12 (`STower.locallyFlatAt_stratumImage_of_link`).  `N` is fibrewise open since it
  is a coarsening of the local brace, and the local brace of an open tower is open
  (`STower.isFibOpen_localBraceOver`).
* Flatness descends along the coarsening from the local brace to `N`, which is endpoint
  preserving since the local brace is open, by Lemma 3.10 applied one stratum at a time
  (`STower.locallyFlatAt_stratumImage_of_isEPCoarsening`).
* The open star of the apex in the completion of the local brace and the open star of `x` in the
  completion of `A` have the same lower link (both are the old cells below `x`, with the same
  marks) and upper links that are spheres of the same dimension (Prop 3.7).  So they are PL
  homeomorphic by a map carrying dual cell to dual cell and marks to marks, and flatness along one
  dual cell is flatness along the other (`FCT.Geometry.locallyFlatAt_dualCell_of`).

The normalised link test can be read in any labelled copy of the normal form
(`LSTower.normalisedLinkTest_iff_of_orderIso`, by
`FCT.Geometry.standardSpherePair_spanned_range_iff`), in particular in the reduced brace `U` of `LSTower.exists_reducedBrace`, where it is the lower link
of the apex of `U` (`LSTower.normalisedLinkTest_iff_reducedLink`, Wei
`reduced_standardSpherePair_iff`).  So standard reduced links make a CMD a tangle
(`LSTower.isTangle_of_reducedLinks`).

This is the "standard links ⇒ tangle" half of Wei's Prop 3.28 (`tangle_iff_normalised_links`,
`tangle_iff_reduced_links`, with the link test `NormalisedLinkTest`; statements only).  The lower
links are the same posets in the local brace, its normal form and its reduction, so no suspension
of sphere pairs enters.

Conversely, a tangle passes the normalised link test at every marked cell
(`LSTower.normalisedLinkTest_of_isTangle`).  The star transport is an equivalence
(`LSTower.locallyFlatAt_stratumImage_localBrace_iff`), and Lemma 3.10 carries flatness at a
point of the stratum of the apex to flatness at a point of the stratum of `t` in the normal form.
Flatness at one point of a stratum gives the standard lower link
(`STower.link_of_locallyFlatAt_mem_stratumImage`), since the push map of the open star moves that
point to the vertex.  So Prop 3.28 holds as an equivalence (`LSTower.isTangle_iff_normalisedLinks`,
`LSTower.isTangle_iff_reducedLinks`), and the reduced link is standard in every relabelling of the
normal form (`LSTower.reducedLink_of_isTangle`).
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry

namespace FCT.Truss

namespace Bundle

variable {B : Type*} [PartialOrder B] {E : Type*} [PartialOrder E] (p : Bundle B E) (x : E)

/-- **Restrictions of open fibres are open**: the column of `x` in an open fibre is open, since
the frame neighbours of a singular element lie below it in the face order. -/
theorem restrict_fibre_isOpen (y : Set.Iic (p.proj x)) (h : (p.fibre y.1).IsOpen) :
    ((p.restrict x).fibre y).IsOpen := by
  intro a ha
  set X := p.fibre y.1
  have ha' : X.dim (p.restrictEmb x y a) = 0 := ha
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := h _ ha'
  have mk : ∀ c : {e : E // p.proj e = y.1}, c < p.restrictEmb x y a →
      ∃ d, p.restrictEmb x y d = c := fun c hc =>
    ⟨⟨⟨c.1, (show c.1 ≤ a.1.1 from le_of_lt hc).trans a.1.2⟩, Subtype.ext c.2⟩, rfl⟩
  constructor
  · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' hb
    obtain ⟨d, rfl⟩ := mk c (X.lt_of_fAdj_of_dim_eq_zero (Or.inl hc) ha')
    exact ⟨d, X.fLT_of_fCov hc⟩
  · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT hb'
    obtain ⟨d, rfl⟩ := mk c (X.lt_of_fAdj_of_dim_eq_zero (Or.inr hc) ha')
    exact ⟨d, X.fLT_of_fCov hc⟩

end Bundle

namespace STower

universe u

variable {B : PartOrd.{u}}

/-- **Local braces of fibrewise open towers are fibrewise open.** -/
theorem isFibOpen_localBraceOver {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibOpen)
    (x : F) (b : B) (hb : T.proj x = b) : (T.localBraceOver x b hb).IsFibOpen := by
  induction T generalizing b with
  | base => cases hb; trivial
  | snoc T p ih =>
    exact ⟨ih hT.1 (p.proj x) b hb, fun y => p.restrict_fibre_isOpen x y (hT.2 y.1)⟩

/-- **Old cells keep their dimension signature in the completion.** -/
theorem completion_dimSig_incl {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) :
    T.completion.tower.dimSig (T.completion.incl x) = T.dimSig x := by
  induction T with
  | base => exact funext fun i => i.elim0
  | snoc T p ih =>
    rw [dimSig_snoc]
    have key : ∀ y (h : p.proj x = y), (p.fibre y).dim ⟨x, h⟩ = p.dim x := by rintro _ rfl; rfl
    exact congrArg₂ (Fin.snoc (α := fun _ => Fin 2)) (ih (p.proj x)) (key _ _)

open STower.Completion

/-- In the completion of a fibrewise open tower, the cells of the image of an upper set `Q` form a
set that is upward closed below any old cell. -/
lemma mem_incl_image_of_le {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibOpen)
    {Q : Set F} (hQ : IsUpperSet Q) (x : F) :
    ∀ y y', y ≤ y' → y' < T.completion.incl x → y ∈ T.completion.incl '' Q →
      y' ∈ T.completion.incl '' Q := by
  rintro _ y' hyy' hy'z ⟨v, hv, rfl⟩
  obtain ⟨w, rfl⟩ := T.isLowerSet_range_completion_incl hT hy'z.le (mem_range_self x)
  exact ⟨w, hQ (T.completion.incl_le_iff.1 hyy') hv, rfl⟩

/-- The old cells below `x`, as cells of the completion. -/
noncomputable def inclBelow {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) :
    Set.Iio x ↪o T.completion.top :=
  OrderEmbedding.ofMapLEIff (fun s => T.completion.incl s.1) fun _ _ =>
    T.completion.incl_le_iff

lemma mem_range_inclBelow_iff {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibOpen)
    (x : F) (p : T.completion.top) :
    p ∈ range (T.inclBelow x) ↔ p < T.completion.incl x := by
  constructor
  · rintro ⟨s, rfl⟩
    exact lt_of_le_of_ne (T.completion.incl_le_iff.2 s.2.le)
      (T.completion.incl_injective.ne s.2.ne)
  · intro hp
    obtain ⟨w, rfl⟩ := T.isLowerSet_range_completion_incl hT hp.le (mem_range_self x)
    refine ⟨⟨w, lt_of_le_of_ne (T.completion.incl_le_iff.1 hp.le) ?_⟩, rfl⟩
    rintro rfl
    exact lt_irrefl _ hp

end STower

namespace LSTower

open STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

/-- The old cells below `x`, as cells of the completion of the local brace of `x`. -/
noncomputable def inclBelowBrace (A : LSTower B n Bool) (x : A.top) :
    Set.Iio x ↪o (A.localBraceOver x _ rfl).tower.completion.top :=
  OrderEmbedding.ofMapLEIff
    (fun s => (A.localBraceOver x _ rfl).tower.completion.incl ⟨s.1, s.2.le⟩) fun _ _ =>
    (A.localBraceOver x _ rfl).tower.completion.incl_le_iff

/-- **Flatness along the stratum of a cell is flatness along the stratum of its apex in the local
brace**, at a marked cell.  The open stars of the two have the same lower link and spherical upper
links of the same dimension (`FCT.Geometry.locallyFlatAt_dualCell_iff`). -/
theorem locallyFlatAt_stratumImage_localBrace_iff (A : LSTower B n Bool)
    (hA : A.tower.IsFibOpen) {x : A.top} (hx : x ∈ marked A.label) {r s : ℕ} :
    (∀ p ∈ (A.localBraceOver x _ rfl).tower.completion.stratumImage (A.apex x),
      LocallyFlatAt (A.localBraceOver x _ rfl).tower.completion.oldPart
        ((A.localBraceOver x _ rfl).tower.completion.markedImage
          (marked (A.localBraceOver x _ rfl).label)) p r s) ↔
    ∀ p ∈ A.tower.completion.stratumImage x,
      LocallyFlatAt A.tower.completion.oldPart
        (A.tower.completion.markedImage (marked A.label)) p r s := by
  classical
  set Lb := A.localBraceOver x _ rfl
  have hLb : Lb.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have := A.tower.completion.tower.finite_top
  let := Fintype.ofFinite A.tower.completion.top
  have := Lb.tower.completion.tower.finite_top
  let := Fintype.ofFinite Lb.tower.completion.top
  have := A.tower.finite_top
  let := Fintype.ofFinite (Set.Iio x)
  have hι : ∀ p, p ∈ range (A.inclBelowBrace x) ↔ p < Lb.tower.completion.incl (A.apex x) := by
    intro p
    rw [← Lb.tower.mem_range_inclBelow_iff hLb (A.apex x) p]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨⟨s.1, s.2.le⟩, s.2⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨s.1.1, s.2⟩, rfl⟩
  have hι' := A.tower.mem_range_inclBelow_iff hA x
  have hKK : A.inclBelowBrace x ⁻¹' (Lb.tower.completion.incl '' marked Lb.label) =
      A.tower.inclBelow x ⁻¹' (A.tower.completion.incl '' marked A.label) := by
    ext s
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨w, hw, hws⟩
      obtain rfl := Lb.tower.completion.incl_injective hws
      exact ⟨s.1, hw, rfl⟩
    · rintro ⟨w, hw, hws⟩
      obtain rfl := A.tower.completion.incl_injective hws
      exact ⟨⟨s.1, s.2.le⟩, hw, rfl⟩
  have e : Lb.tower.completion.tower.dimSig (Lb.tower.completion.incl (A.apex x)) =
      A.tower.dimSig x :=
    (STower.completion_dimSig_incl _ _).trans (STower.dimSig_localBraceOver _ _ _ _ _)
  have hup := Lb.tower.completion_standardSpherePair (Lb.tower.completion.incl (A.apex x))
  rw [e] at hup
  have hup' := A.tower.completion_standardSpherePair (A.tower.completion.incl x)
  rw [STower.completion_dimSig_incl] at hup'
  exact locallyFlatAt_dualCell_iff hι hι' (Lb.tower.isLowerSet_range_completion_incl hLb)
    (mem_range_self _) (A.tower.isLowerSet_range_completion_incl hA) (mem_range_self _)
    (mem_image_of_mem _ (show A.apex x ∈ marked Lb.label from hx)) (mem_image_of_mem _ hx)
    (Lb.tower.mem_incl_image_of_le hLb (isUpperSet_marked _) _)
    (A.tower.mem_incl_image_of_le hA (isUpperSet_marked _) _) hKK hup hup'

/-- **Flatness along the stratum of a cell from flatness along the stratum of its apex in the
local brace**, at a marked cell (`LSTower.locallyFlatAt_stratumImage_localBrace_iff`). -/
theorem locallyFlatAt_stratumImage_of_localBrace (A : LSTower B n Bool) (hA : A.tower.IsFibOpen)
    {x : A.top} (hx : x ∈ marked A.label) {r s : ℕ}
    (h : ∀ p ∈ (A.localBraceOver x _ rfl).tower.completion.stratumImage (A.apex x),
      LocallyFlatAt (A.localBraceOver x _ rfl).tower.completion.oldPart
        ((A.localBraceOver x _ rfl).tower.completion.markedImage
          (marked (A.localBraceOver x _ rfl).label)) p r s) :
    ∀ p ∈ A.tower.completion.stratumImage x,
      LocallyFlatAt A.tower.completion.oldPart
        (A.tower.completion.markedImage (marked A.label)) p r s :=
  (A.locallyFlatAt_stratumImage_localBrace_iff hA hx).1 h

/-- The image of the apex of `x` in the chosen normal form of its local brace. -/
noncomputable def nfApex (A : LSTower B n Bool) (x : A.top) :
    (A.localBraceOver x _ rfl).nf.tgt.top :=
  (A.localBraceOver x _ rfl).nf.map.toFun (A.apex x)

/-- **The normalised link test at `x`** (Wei `NormalisedLinkTest`): in the completion of the
normal form `N` of the local brace of `x`, the lower link of the apex, with the cells of the
marked set of `N`, is a standard `(n − k, m − k)` sphere pair, where `k` is the total transverse
dimension of `x`. -/
def NormalisedLinkTest (A : LSTower B n Bool) (m : ℕ) (x : A.top) : Prop :=
  StandardSpherePair
    (spanned (Iio ((A.localBraceOver x _ rfl).nf.tgt.tower.completion.incl (A.nfApex x))))
    (spanned ((A.localBraceOver x _ rfl).nf.tgt.tower.completion.incl ''
        marked (A.localBraceOver x _ rfl).nf.tgt.label ∩
      Iio ((A.localBraceOver x _ rfl).nf.tgt.tower.completion.incl (A.nfApex x))))
    (n - totalDim (A.tdimSig x)) (m - totalDim (A.tdimSig x))

/-- **A CMD passing the normalised link test at its marked cells is a tangle** (Wei Prop 3.28,
sufficiency).  For a fibrewise open `(m, n)`-CMD over a one-point base, standard normalised links
at the marked cells make the realised marked set locally flat in dimensions `(n, m)`. -/
theorem isTangle_of_normalisedLinks (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m) (h : ∀ x ∈ marked A.label, A.NormalisedLinkTest m x) :
    A.IsTangle m := by
  refine ⟨hcmd, fun p hp => ?_⟩
  obtain ⟨x, hx, hpx⟩ := hp
  refine A.locallyFlatAt_stratumImage_of_localBrace hA hx ?_ p hpx.symm
  set Lb := A.localBraceOver x _ rfl
  set R := Lb.nf
  have hLb : Lb.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hEP : Lb.tower.IsEPCoarsening R.tgt.tower R.map.toFun := R.map.isEP_of_isFibOpen hLb
  have hm : marked Lb.label = R.map.toFun ⁻¹' marked R.tgt.label := by
    ext w
    change Lb.label.obj w = true ↔ R.tgt.label.obj (R.map.toFun w) = true
    rw [R.map.label_obj]
  rw [hm]
  refine STower.locallyFlatAt_stratumImage_of_isEPCoarsening hEP _ (A.apex x) ?_
  have hN : R.tgt.tower.IsFibOpen := R.map.isCoarsening.isFibOpen hLb
  have e : R.tgt.tower.completion.tower.dimSig (R.tgt.tower.completion.incl (A.nfApex x)) =
      A.tdimSig x :=
    STower.completion_dimSig_incl _ _
  have ht : A.nfApex x ∈ marked R.tgt.label := (R.map.label_obj _).trans hx
  intro p hp
  refine STower.locallyFlatAt_stratumImage_of_link R.tgt.tower hN (isUpperSet_marked _) ht
    (by rw [e]; exact hcmd.2.2 x hx) ?_ hp
  rw [e]
  exact h x hx

/-- **A tangle passes the normalised link test at its marked cells** (Wei Prop 3.28, necessity).
Flatness along the stratum of `x` is flatness along the stratum of the apex in the local brace;
Lemma 3.10 carries a point of that stratum to a point of the stratum of `t` in the normal form,
where flatness at one point gives the standard lower link
(`STower.link_of_locallyFlatAt_mem_stratumImage`). -/
theorem normalisedLinkTest_of_isTangle (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (h : A.IsTangle m) {x : A.top} (hx : x ∈ marked A.label) : A.NormalisedLinkTest m x := by
  set Lb := A.localBraceOver x _ rfl
  set R := Lb.nf
  have hLb : Lb.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hEP : Lb.tower.IsEPCoarsening R.tgt.tower R.map.toFun := R.map.isEP_of_isFibOpen hLb
  have hm : marked Lb.label = R.map.toFun ⁻¹' marked R.tgt.label := by
    ext w
    change Lb.label.obj w = true ↔ R.tgt.label.obj (R.map.toFun w) = true
    rw [R.map.label_obj]
  have hflatA : ∀ p ∈ A.tower.completion.stratumImage x,
      LocallyFlatAt A.tower.completion.oldPart
        (A.tower.completion.markedImage (marked A.label)) p n m :=
    fun p hp => h.2 p ⟨x, hx, hp.symm⟩
  have hflatLb := (A.locallyFlatAt_stratumImage_localBrace_iff hA hx).2 hflatA
  obtain ⟨H, hstr, -, hflat⟩ := STower.exists_locallyFlatAt_iff_of_isEPCoarsening hEP
  have hp0 := vertex_mem_dualCell (Lb.tower.completion.incl (A.apex x))
  have h1 := (hflat (marked R.tgt.label) _ n m).1 (by rw [← hm]; exact hflatLb _ hp0)
  have hN : R.tgt.tower.IsFibOpen := R.map.isCoarsening.isFibOpen hLb
  have e : R.tgt.tower.completion.tower.dimSig (R.tgt.tower.completion.incl (A.nfApex x)) =
      A.tdimSig x :=
    STower.completion_dimSig_incl _ _
  have ht : A.nfApex x ∈ marked R.tgt.label := (R.map.label_obj _).trans hx
  obtain ⟨-, hl⟩ := STower.link_of_locallyFlatAt_mem_stratumImage R.tgt.tower hN
    (isUpperSet_marked _) ht (hstr _ hp0) h1
  rw [e] at hl
  exact hl

/-- **Wei Prop 3.28** (`tangle_iff_normalised_links`): a fibrewise open `(m, n)`-CMD over a
one-point base is a tangle exactly when it passes the normalised link test at every marked
cell. -/
theorem isTangle_iff_normalisedLinks (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m) :
    A.IsTangle m ↔ ∀ x ∈ marked A.label, A.NormalisedLinkTest m x :=
  ⟨fun h _ hx => A.normalisedLinkTest_of_isTangle hA h hx,
    A.isTangle_of_normalisedLinks hA hcmd⟩

/-! ### Reduced links -/

omit [Finite B] [Subsingleton B] in
/-- An isomorphism of labelled towers as an order isomorphism of top total posets. -/
noncomputable def Coarsening.IsIso.orderIso {C : Type*} [Category C] {A D : LSTower B n C}
    {c : Coarsening A D} (hc : c.IsIso) : A.top ≃o D.top :=
  OrderIso.ofHomInv c.toFun hc.choose.toFun
    (OrderHom.ext _ _ (funext fun b =>
      DFunLike.congr_fun (congrArg Coarsening.toFun hc.choose_spec.2) b))
    (OrderHom.ext _ _ (funext fun a =>
      DFunLike.congr_fun (congrArg Coarsening.toFun hc.choose_spec.1) a))

omit [Finite B] [Subsingleton B] in
@[simp] lemma Coarsening.IsIso.orderIso_apply {C : Type*} [Category C] {A D : LSTower B n C}
    {c : Coarsening A D} (hc : c.IsIso) (a : A.top) : hc.orderIso a = c.toFun a := rfl

omit [Subsingleton B] in
/-- **The normalised link test can be read in any relabelling of the normal form.**  If `e`
identifies the normal form of the local brace of `x` with a poset `Y` carrying a set `M`
corresponding to the marked cells, the normalised link pair of `x` is a standard pair exactly when
the lower link of `e t` in `Y` with the cells of `M` is. -/
theorem normalisedLinkTest_iff_of_orderIso (A : LSTower B n Bool) (hA : A.tower.IsFibOpen)
    {m : ℕ} (x : A.top) {Y : Type*} [PartialOrder Y] [Finite Y]
    (e : (A.localBraceOver x _ rfl).nf.tgt.top ≃o Y) {M : Set Y}
    (hM : ∀ a, a ∈ marked (A.localBraceOver x _ rfl).nf.tgt.label ↔ e a ∈ M) :
    A.NormalisedLinkTest m x ↔
      StandardSpherePair (spanned (Iio (e (A.nfApex x)))) (spanned (M ∩ Iio (e (A.nfApex x))))
        (n - totalDim (A.tdimSig x)) (m - totalDim (A.tdimSig x)) := by
  classical
  let N := (A.localBraceOver x _ rfl).nf.tgt
  let t := A.nfApex x
  have hN : N.tower.IsFibOpen :=
    (A.localBraceOver x _ rfl).nf.map.isCoarsening.isFibOpen
      (A.tower.isFibOpen_localBraceOver hA x _ rfl)
  have := N.tower.completion.tower.finite_top
  let := Fintype.ofFinite N.tower.completion.top
  have := N.tower.finite_top
  let := Fintype.ofFinite (Set.Iio t)
  let := Fintype.ofFinite Y
  let ι' : Set.Iio t ↪o Y := (OrderEmbedding.subtype _).trans e.toOrderEmbedding
  have h1 : Iio (N.tower.completion.incl t) = range (N.tower.inclBelow t) :=
    Set.ext fun p => (N.tower.mem_range_inclBelow_iff hN t p).symm
  have h2 : Iio (e t) = range ι' := by
    ext y
    refine ⟨fun hy => ⟨⟨e.symm y, ?_⟩, ?_⟩, ?_⟩
    · change e.symm y < t
      rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hy
    · change e (e.symm y) = y
      exact e.apply_symm_apply y
    · rintro ⟨s, rfl⟩
      exact e.lt_iff_lt.2 s.2
  unfold NormalisedLinkTest
  change StandardSpherePair (spanned (Iio (N.tower.completion.incl t)))
    (spanned (N.tower.completion.incl '' marked N.label ∩ Iio (N.tower.completion.incl t))) _ _ ↔ _
  rw [h1, h2]
  refine standardSpherePair_spanned_range_iff _ _ ?_
  ext s
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨w, hw, hws⟩
    obtain rfl := N.tower.completion.incl_injective hws
    exact (hM _).1 hw
  · intro hs
    exact ⟨s.1, (hM _).2 hs, rfl⟩

omit [Subsingleton B] in
/-- **Normalised links are reduced links** (Wei `reduced_standardSpherePair_iff`).  For an
isomorphism `c` of the normal form of the local brace of `x` onto a `k`-fold shift `U.shift k`
(as given by `LSTower.exists_reducedBrace`, with `k` the total transverse dimension of `x`), the
normalised link pair of `x` is a standard `(n + 1, m − k)` pair exactly when the lower link of the
apex `c t` of `U`, with the marked cells of `U`, is. -/
theorem normalisedLinkTest_iff_reducedLink {k : ℕ} (A : LSTower B (n + k + 1) Bool)
    (hA : A.tower.IsFibOpen) {m : ℕ} (x : A.top) (hk : totalDim (A.tdimSig x) = k)
    (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (n + 1) Bool)
    {c : Coarsening (A.localBraceOver x _ rfl).nf.tgt (U.shift k)} (hc : c.IsIso) :
    A.NormalisedLinkTest m x ↔
      StandardSpherePair (spanned (Iio (c.toFun (A.nfApex x))))
        (spanned (marked U.label ∩ Iio (c.toFun (A.nfApex x)))) (n + 1) (m - k) := by
  have : Finite (U.shift k).top := U.tower.finite_top
  have h := A.normalisedLinkTest_iff_of_orderIso hA (m := m) x hc.orderIso
    (M := marked U.label) fun a => by
      change _ = true ↔ U.label.obj (c.toFun a) = true
      rw [show U.label.obj (c.toFun a) = (U.shift k).label.obj (c.toFun a) from rfl,
        c.label_obj]
  rw [h, hk, show n + k + 1 - k = n + 1 by omega]
  rfl

/-- **A CMD with standard reduced links at its marked cells is a tangle** (Wei Prop 3.28,
sufficiency, `tangle_iff_reduced_links`).  At each marked cell `x` the hypothesis asks for a
labelled tower `U` whose top total poset is identified with the normal form of the local brace of
`x` (for instance the reduced brace of `LSTower.exists_reducedBrace`, through
`Coarsening.IsIso.orderIso`), such that the lower link of the apex in `U` with the marked cells
of `U` is a standard `(n − k, m − k)` pair, `k` the total transverse dimension of `x`. -/
theorem isTangle_of_reducedLinks (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m)
    (h : ∀ x ∈ marked A.label,
      ∃ (j : ℕ) (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) j Bool)
      (e : (A.localBraceOver x _ rfl).nf.tgt.top ≃o U.top),
      (∀ a, U.label.obj (e a) = (A.localBraceOver x _ rfl).nf.tgt.label.obj a) ∧
      StandardSpherePair (spanned (Iio (e (A.nfApex x))))
        (spanned (marked U.label ∩ Iio (e (A.nfApex x))))
        (n - totalDim (A.tdimSig x)) (m - totalDim (A.tdimSig x))) :
    A.IsTangle m := by
  refine A.isTangle_of_normalisedLinks hA hcmd fun x hx => ?_
  obtain ⟨j, U, e, he, hU⟩ := h x hx
  have := U.tower.finite_top
  refine (A.normalisedLinkTest_iff_of_orderIso hA x e (M := marked U.label) fun a => ?_).2 hU
  change _ = true ↔ U.label.obj (e a) = true
  rw [he]


/-- **A tangle has standard reduced links** (Wei Prop 3.28, necessity, `tangle_iff_reduced_links`):
for every labelled tower `U` whose top total poset is identified with the normal form of the local
brace of a marked cell `x`, keeping labels, the lower link of the apex in `U` with the marked cells
of `U` is a standard `(n − k, m − k)` pair. -/
theorem reducedLink_of_isTangle (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (h : A.IsTangle m) {x : A.top} (hx : x ∈ marked A.label) {j : ℕ}
    (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) j Bool)
    (e : (A.localBraceOver x _ rfl).nf.tgt.top ≃o U.top)
    (he : ∀ a, U.label.obj (e a) = (A.localBraceOver x _ rfl).nf.tgt.label.obj a) :
    StandardSpherePair (spanned (Iio (e (A.nfApex x))))
      (spanned (marked U.label ∩ Iio (e (A.nfApex x))))
      (n - totalDim (A.tdimSig x)) (m - totalDim (A.tdimSig x)) := by
  have := U.tower.finite_top
  refine (A.normalisedLinkTest_iff_of_orderIso hA x e (M := marked U.label) fun a => ?_).1
    (A.normalisedLinkTest_of_isTangle hA h hx)
  change _ = true ↔ U.label.obj (e a) = true
  rw [he]

/-- **Wei Prop 3.28 with reduced links** (`tangle_iff_reduced_links`): a fibrewise open
`(m, n)`-CMD over a one-point base is a tangle exactly when each marked cell has a relabelling of
the normal form of its local brace in which the lower link of the apex is standard.  By
`LSTower.reducedLink_of_isTangle` the link is then standard in every such relabelling, in
particular in the reduced brace of `LSTower.exists_reducedBrace`. -/
theorem isTangle_iff_reducedLinks (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m) :
    A.IsTangle m ↔ ∀ x ∈ marked A.label,
      ∃ (j : ℕ) (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) j Bool)
      (e : (A.localBraceOver x _ rfl).nf.tgt.top ≃o U.top),
      (∀ a, U.label.obj (e a) = (A.localBraceOver x _ rfl).nf.tgt.label.obj a) ∧
      StandardSpherePair (spanned (Iio (e (A.nfApex x))))
        (spanned (marked U.label ∩ Iio (e (A.nfApex x))))
        (n - totalDim (A.tdimSig x)) (m - totalDim (A.tdimSig x)) :=
  ⟨fun h _ hx => ⟨_, _, OrderIso.refl _, fun _ => rfl,
    A.reducedLink_of_isTangle hA h hx _ (OrderIso.refl _) fun _ => rfl⟩,
    A.isTangle_of_reducedLinks hA hcmd⟩

end LSTower

end FCT.Truss
