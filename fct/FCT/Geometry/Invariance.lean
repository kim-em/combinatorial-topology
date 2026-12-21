module

public import FCT.Geometry.Realisation
public import FCT.Truss.TowerCoarsening
public import FCT.Geometry.CompletionCoarsening
public import TauCeti.Topology.PL.Map

/-!
# Invariance of the realisation under coarsening (Wei Lemma 3.10, conditional)

Wei's transfer thesis, Lemma 3.10; `docs/ReferenceResults.md` row GE1.  A strict
label-preserving coarsening `q : F →o F'` of towers, together with completions `c` of `T` and
`c'` of `S`, should give a bi-PL homeomorphism of the realisations `|Δ c.top| ≅ |Δ c'.top|`.
This homeomorphism carries strata and marks.  It restricts to a bi-PL homeomorphism of the old
parts, which carries stratum images to stratum images and marked images to marked images.  Two
completions of one tower are the special case `q = id`.

This file proves the **transport half**, everything that follows once the completed cell map and
its PL realisation are given.  It also proves the combinatorial input for the cubical completions.
The geometric input remains, isolated as a statement with its consumer:

* `CoarseningExtends c c' q Fm`: a completed cell map `Fm : c.top →o c'.top` that is a coarsening
  of the completed towers and is compatible with `i`, `r` and `q`.  For the cubical completions
  and an endpoint-preserving coarsening `q` this is **proved** (`exists_coarseningExtends`), via
  the fibrewise completion of 1-truss coarsenings (`FCT.Geometry.CompletionCoarsening`).
  Endpoint preservation is needed: the singular end of `s ≺ r` can coarsen onto the open `r`.
* `ClosedCoarseningRealised`: every coarsening of fibrewise closed towers over a finite base is
  realised by a stratum-carrying bi-PL homeomorphism of order-complex realisations (Wei's
  `closed_tower`, whose single-layer step is `lift_pl`).  This is the geometric input.  It needs
  common subdivisions of order complexes and PL lifting through one closed 1-truss layer, which
  Tau Ceti does not yet provide.  Consumers: `realisation_invariance_of`,
  `STower.realisation_invariance`.

## Main declarations

* `FCT.Geometry.coords`, `IsPLOnCells` (PL in ambient coordinates on a set of points,
  following Tau Ceti's `PLHomeomorphic` convention), `IsPLHomeo`, `CarriesCells`, `RealisedBy`.
* `image_cellsOf_preimage`: a cell-carrying bijection sends `cellsOf (Fm⁻¹ A)` onto `cellsOf A`.
* **`transport`**: for completions with a compatible cell map `Fm` and a homeomorphism realising
  it, `H` carries the extended marked images, and restricts to a homeomorphism of the old parts
  that carries stratum images and marked images, PL whenever `H` is.  `transport_label` covers a
  strict label-preserving map of Boolean labellings.
* `realisation_invariance_of`: Lemma 3.10 for any completions, assuming both inputs.
* `exists_coarseningExtends`: the combinatorial input for `STower.completion`, together with
  endpoint preservation of the completed cell map.
* **`STower.realisation_invariance`**: Lemma 3.10 for the cubical completions of an
  endpoint-preserving coarsening, assuming only `ClosedCoarseningRealised`.
-/

@[expose] public section

open Set Topology CategoryTheory

namespace FCT.Geometry

variable {P P' : Type*} [PartialOrder P] [PartialOrder P']

/-- The barycentric coordinates of a point of `|Δ P|`, in the ambient space `P → ℝ`. -/
def coords (x : OrdReal P) : P → ℝ := ⇑x.val

/-- `H` is **piecewise linear on `S`**: on the coordinate image of `S` it agrees with an ambient
map `P → ℝ` to `P' → ℝ` that is PL there (Tau Ceti `IsPLOn`). -/
def IsPLOnCells (H : OrdReal P → OrdReal P') (S : Set (OrdReal P)) : Prop :=
  ∃ f : (P → ℝ) → (P' → ℝ), TauCeti.IsPLOn f (coords '' S) ∧ ∀ x ∈ S, f (coords x) = coords (H x)

lemma IsPLOnCells.mono {H : OrdReal P → OrdReal P'} {S S' : Set (OrdReal P)}
    (h : IsPLOnCells H S) (hS : S' ⊆ S) : IsPLOnCells H S' :=
  let ⟨f, hf, hfH⟩ := h
  ⟨f, hf.mono (image_mono hS), fun x hx => hfH x (hS hx)⟩

/-- A **bi-PL homeomorphism** of realisations. -/
def IsPLHomeo (H : OrdReal P ≃ₜ OrdReal P') : Prop :=
  IsPLOnCells H univ ∧ IsPLOnCells H.symm univ

/-- `H` **carries cells along** `Fm`: it maps the dual cell of `z` into the dual cell of `Fm z`. -/
def CarriesCells (Fm : P → P') (H : OrdReal P → OrdReal P') : Prop :=
  ∀ x, OrdReal.leastVertex (H x) = Fm (OrdReal.leastVertex x)

/-- `H` **realises** the cell map `Fm`: a bi-PL homeomorphism carrying cells along `Fm`. -/
def RealisedBy (Fm : P → P') (H : OrdReal P ≃ₜ OrdReal P') : Prop :=
  IsPLHomeo H ∧ CarriesCells Fm H

/-- The identity realises the identity cell map. -/
lemma realisedBy_refl : RealisedBy id (Homeomorph.refl (OrdReal P)) :=
  ⟨⟨⟨id, TauCeti.isPLOn_id _, fun _ _ => rfl⟩, ⟨id, TauCeti.isPLOn_id _, fun _ _ => rfl⟩⟩,
    fun _ => rfl⟩

lemma CarriesCells.mapsTo {Fm : P → P'} {H : OrdReal P → OrdReal P'} (hH : CarriesCells Fm H)
    (z : P) : MapsTo H (dualCell z) (dualCell (Fm z)) :=
  fun x hx => (hH x).trans (congrArg Fm hx)

lemma CarriesCells.preimage_cellsOf {Fm : P → P'} {H : OrdReal P → OrdReal P'}
    (hH : CarriesCells Fm H) (A : Set P') : H ⁻¹' cellsOf A = cellsOf (Fm ⁻¹' A) := by
  ext x
  simp [hH x]

/-- A cell-carrying bijection sends the cells of `Fm⁻¹ A` onto the cells of `A`. -/
lemma image_cellsOf_preimage {Fm : P → P'} (H : OrdReal P ≃ₜ OrdReal P') (hH : CarriesCells Fm H)
    (A : Set P') : H '' cellsOf (Fm ⁻¹' A) = cellsOf A := by
  rw [← hH.preimage_cellsOf, image_preimage_eq _ H.surjective]

end FCT.Geometry

namespace FCT.Truss.STower.Completion

open FCT.Geometry

universe u

variable {B : PartOrd.{u}} {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {S : STower B n F'}

/-- **Isolated input (combinatorial)**: the coarsening `q` extends to the completions.  There is
a completed cell map that is a coarsening of the completed towers, sends old cells to old cells
along `q`, commutes with the retractions, and sends no new cell to an old one. -/
def CoarseningExtends (c : T.Completion) (c' : S.Completion) (q : F →o F') (Fm : c.top →o c'.top) :
    Prop :=
  c.tower.IsCoarsening c'.tower Fm ∧ (∀ x, Fm (c.incl x) = c'.incl (q x)) ∧
    (∀ z, c'.retr (Fm z) = q (c.retr z)) ∧ Fm ⁻¹' range c'.incl = range c.incl

/-- **Endpoint-preserving coarsenings extend to the cubical completions**, discharging
`CoarseningExtends` for `STower.completion`: the completed cell map is itself an endpoint-preserving
coarsening of the completed towers. -/
theorem exists_coarseningExtends : {n : ℕ} → {F F' : PartOrd.{u}} → {T : STower B n F} →
    {S : STower B n F'} → {q : F →o F'} → T.IsEPCoarsening S q →
    ∃ Fm, CoarseningExtends T.completion S.completion q Fm ∧
      T.completion.tower.IsEPCoarsening S.completion.tower Fm
  | 0, _, _, base, base, q, h => by
    subst h
    exact ⟨OrderHom.id, ⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩, rfl⟩
  | _ + 1, _, _, snoc T p, snoc S p', _, h => by
    obtain ⟨a, ha, c, rfl, hcc, hce⟩ := h
    obtain ⟨Fa, ⟨-, hi, hr, hA⟩, hEP⟩ := exists_coarseningExtends ha
    have hc : ∀ x, (c.fib x).IsEPC := fun x => ⟨hcc x, hce x⟩
    let pl := c.pull T.completion.retr S.completion.retr Fa hr
    have hpl := c.pull_fib_isEPC hc T.completion.retr S.completion.retr Fa hr
    have hEP' : (snoc T p).completion.tower.IsEPCoarsening (snoc S p').completion.tower
        (pl.cplFun hpl) :=
      ⟨Fa, hEP, pl.cpl hpl, rfl, pl.cpl_isCoarsening hpl, fun x => (pl.cpl_fib_isEPC hpl x).2⟩
    refine ⟨pl.cplFun hpl, ⟨hEP'.isCoarsening, fun x => ?_, fun z => ?_, ?_⟩, hEP'⟩
    · change pl.cplFun hpl ((p.pullback _).cplIncl _) = (p'.pullback _).cplIncl _
      rw [pl.cplFun_cplIncl hpl]
      congr 1
      apply Subtype.ext
      change (Fa (T.completion.incl (p.proj x)), c.toFun x) =
        (S.completion.incl (p'.proj (c.toFun x)), c.toFun x)
      rw [hi, c.proj_toFun]
    · change ((p'.pullback _).cplRetr (pl.cplFun hpl z)).1.2 = c.toFun ((p.pullback _).cplRetr z).1.2
      exact congrArg (fun g => g.1.2) (pl.cplRetr_cplFun hpl (z : (p.pullback _).CplTot))
    · refine Set.ext fun (z : (p.pullback T.completion.retr).CplTot) => ?_
      change pl.cplFun hpl z ∈ Set.range (p'.stageIncl _ _ S.completion.retr_incl) ↔
        z ∈ Set.range (p.stageIncl _ _ T.completion.retr_incl)
      rw [Bundle.mem_range_stageIncl_iff, Bundle.mem_range_stageIncl_iff]
      constructor
      · rintro ⟨g', hg', hy'⟩
        obtain ⟨g, rfl⟩ : z ∈ Set.range (p.pullback _).cplIncl := by
          rw [← pl.cplFun_preimage_range hpl]; exact ⟨g', hg'.symm⟩
        rw [pl.cplFun_cplIncl hpl] at hg'
        obtain rfl := Bundle.cplIncl_injective hg'
        refine ⟨g, rfl, ?_⟩
        rw [← hA]
        exact hy'
      · rintro ⟨g, rfl, hy⟩
        refine ⟨_, pl.cplFun_cplIncl hpl g, ?_⟩
        change Fa g.1.1 ∈ Set.range S.completion.incl
        rw [← Set.mem_preimage, hA]
        exact hy

/-- **Isolated input (geometric)**: every coarsening of fibrewise closed towers over a finite
base is realised by a cell-carrying bi-PL homeomorphism (Wei's `closed_tower`). -/
def ClosedCoarseningRealised : Prop :=
  ∀ {B : PartOrd.{u}} [Finite B] {n : ℕ} {D D' : PartOrd.{u}} (U : STower B n D)
    (U' : STower B n D') (Fm : D →o D'), U.IsFibClosed → U'.IsFibClosed →
    U.IsCoarsening U' Fm → ∃ H : OrdReal D ≃ₜ OrdReal D', RealisedBy Fm H

variable {c : T.Completion} {c' : S.Completion} {q : F →o F'} {Fm : c.top → c'.top}

lemma oldPart_eq_cellsOf_preimage (hA : Fm ⁻¹' range c'.incl = range c.incl) :
    c.oldPart = cellsOf (Fm ⁻¹' range c'.incl) := by
  rw [hA]; rfl

lemma markedImage_eq_cellsOf_preimage (hi : ∀ x, Fm (c.incl x) = c'.incl (q x))
    (hA : Fm ⁻¹' range c'.incl = range c.incl) (Q : Set F') :
    c.markedImage (q ⁻¹' Q) = cellsOf (Fm ⁻¹' (c'.incl '' Q)) := by
  unfold markedImage
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨q x, hx, (hi x).symm⟩
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨x, rfl⟩ : z ∈ range c.incl := hA ▸ (⟨y, hzy⟩ : Fm z ∈ range c'.incl)
    refine ⟨x, ?_, rfl⟩
    have : y = q x := c'.incl_injective (hzy.trans (hi x))
    exact show q x ∈ Q from this ▸ hy

lemma extMarkedImage_eq_cellsOf_preimage (hr : ∀ z, c'.retr (Fm z) = q (c.retr z)) (Q : Set F') :
    c.extMarkedImage (q ⁻¹' Q) = cellsOf (Fm ⁻¹' (c'.retr ⁻¹' Q)) := by
  unfold extMarkedImage
  congr 1
  ext z
  simp [hr]

/-- The identity extends the identity coarsening of a completion to itself. -/
lemma coarseningExtends_refl (c : T.Completion) :
    CoarseningExtends c c OrderHom.id OrderHom.id :=
  ⟨STower.IsCoarsening.id _, fun _ => rfl, fun _ => rfl, rfl⟩

/-- **Transport along a realised cell map.**  Let `Fm : c.top → c'.top` send old cells to old
cells along `q`, commute with the retractions, and send no new cell to an old one.  Let
`H : |Δ c.top| ≃ₜ |Δ c'.top|` carry cells along `Fm`.  Then `H` maps the extended marked image
of `q⁻¹ Q` onto that of `Q`, for every `Q`.  It also restricts to a homeomorphism `h` of the old
parts that agrees with `H`, sends the stratum image of `x` into that of `q x`, and maps the marked
image of `q⁻¹ Q` onto that of `Q`.  If `H` is bi-PL, so is `h`, with the same ambient maps. -/
theorem transport (hi : ∀ x, Fm (c.incl x) = c'.incl (q x))
    (hr : ∀ z, c'.retr (Fm z) = q (c.retr z)) (hA : Fm ⁻¹' range c'.incl = range c.incl)
    (H : c.space ≃ₜ c'.space) (hH : CarriesCells Fm H) :
    (∀ Q : Set F', H '' c.extMarkedImage (q ⁻¹' Q) = c'.extMarkedImage Q) ∧
    ∃ h : c.oldPart ≃ₜ c'.oldPart, (∀ x, (h x : c'.space) = H x) ∧
      (∀ x, MapsTo H (c.stratumImage x) (c'.stratumImage (q x))) ∧
      (∀ Q : Set F', h '' ((↑) ⁻¹' c.markedImage (q ⁻¹' Q)) = (↑) ⁻¹' c'.markedImage Q) ∧
      (IsPLHomeo H → IsPLOnCells H c.oldPart ∧ IsPLOnCells H.symm c'.oldPart) := by
  have hold : H '' c.oldPart = c'.oldPart := by
    rw [oldPart_eq_cellsOf_preimage hA, image_cellsOf_preimage H hH]; rfl
  let h : c.oldPart ≃ₜ c'.oldPart := (H.image c.oldPart).trans (Homeomorph.setCongr hold)
  have hh (x : c.oldPart) : (h x : c'.space) = H x := rfl
  refine ⟨fun Q => ?_, h, hh, fun x => ?_, fun Q => ?_, fun hPL => ⟨hPL.1.mono (subset_univ _),
    hPL.2.mono (subset_univ _)⟩⟩
  · rw [extMarkedImage_eq_cellsOf_preimage hr, image_cellsOf_preimage H hH]; rfl
  · have := hH.mapsTo (c.incl x)
    rwa [hi x] at this
  · have hM := markedImage_eq_cellsOf_preimage hi hA Q
    have himg : H '' c.markedImage (q ⁻¹' Q) = c'.markedImage Q := by
      rw [hM, image_cellsOf_preimage H hH]; rfl
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (h x : c'.space) ∈ c'.markedImage Q
      rw [hh, ← himg]
      exact mem_image_of_mem _ hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := himg.symm ▸ hy
      have hxo : x ∈ c.oldPart := c.markedImage_subset_oldPart _ hx
      refine ⟨⟨x, hxo⟩, hx, Subtype.ext ?_⟩
      rw [hh]
      exact hxy

/-- The Boolean form of `transport`: for a strict label-preserving map `q` of Boolean labellings,
`q ⋙ L' = L`, the marked images and the extended marked images correspond. -/
theorem transport_label (hi : ∀ x, Fm (c.incl x) = c'.incl (q x))
    (hr : ∀ z, c'.retr (Fm z) = q (c.retr z)) (hA : Fm ⁻¹' range c'.incl = range c.incl)
    (H : c.space ≃ₜ c'.space) (hH : CarriesCells Fm H) {L : F ⥤ Bool} {L' : F' ⥤ Bool}
    (hL : q.monotone.functor ⋙ L' = L) :
    H '' c.extMarkedImage (marked L) = c'.extMarkedImage (marked L') ∧
    H '' c.markedImage (marked L) = c'.markedImage (marked L') := by
  have hm : marked L = q ⁻¹' marked L' := by rw [← hL]; rfl
  refine ⟨hm ▸ (transport hi hr hA H hH).1 _, ?_⟩
  rw [hm, markedImage_eq_cellsOf_preimage hi hA, image_cellsOf_preimage H hH]
  rfl

/-- **Wei's Lemma 3.10, conditional on the two isolated inputs.**  Suppose `q` is a coarsening of
`T` to `S`, the completions are fibrewise closed, the base is finite, and `q` extends to the
completions (`CoarseningExtends`).  Then there is a bi-PL homeomorphism of realisations that
realises the completed cell map and carries every extended marked image.  It also restricts to a
bi-PL homeomorphism of the old parts carrying stratum images and marked images.  Two
completions of one tower are the case `q = id`. -/
theorem realisation_invariance_of (hreal : ClosedCoarseningRealised.{u}) [Finite B]
    (hc : c.tower.IsFibClosed) (hc' : c'.tower.IsFibClosed) {Fm : c.top →o c'.top}
    (hext : CoarseningExtends c c' q Fm) :
    ∃ H : c.space ≃ₜ c'.space, RealisedBy Fm H ∧
      (∀ Q : Set F', H '' c.extMarkedImage (q ⁻¹' Q) = c'.extMarkedImage Q) ∧
      ∃ h : c.oldPart ≃ₜ c'.oldPart, (∀ x, (h x : c'.space) = H x) ∧
        IsPLOnCells H c.oldPart ∧ IsPLOnCells H.symm c'.oldPart ∧
        (∀ x, MapsTo H (c.stratumImage x) (c'.stratumImage (q x))) ∧
        (∀ Q : Set F', h '' ((↑) ⁻¹' c.markedImage (q ⁻¹' Q)) = (↑) ⁻¹' c'.markedImage Q) := by
  obtain ⟨hco, hi, hr, hA⟩ := hext
  obtain ⟨H, hPL, hH⟩ := hreal c.tower c'.tower Fm hc hc' hco
  obtain ⟨hextm, h, hh, hstr, hmark, hpl⟩ := transport hi hr hA H hH
  exact ⟨H, ⟨hPL, hH⟩, hextm, h, hh, (hpl hPL).1, (hpl hPL).2, hstr, hmark⟩

end FCT.Truss.STower.Completion

namespace FCT.Truss.STower

open FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {S : STower B n F'}

/-- **Wei's Lemma 3.10 for the cubical completions, conditional only on the geometric input.**
An endpoint-preserving coarsening `q` of towers over a finite base gives a bi-PL homeomorphism of
the realisations of the completions.  It realises the completed cell map, carries every extended
marked image, and restricts to a bi-PL homeomorphism of the old parts carrying stratum images
along `q` and marked images. -/
theorem realisation_invariance (hreal : ClosedCoarseningRealised.{u}) [Finite B] {q : F →o F'}
    (hq : T.IsEPCoarsening S q) :
    ∃ Fm : T.completion.top →o S.completion.top,
    ∃ H : T.completion.space ≃ₜ S.completion.space, RealisedBy Fm H ∧
      (∀ Q : Set F', H '' T.completion.extMarkedImage (q ⁻¹' Q) =
        S.completion.extMarkedImage Q) ∧
      ∃ h : T.completion.oldPart ≃ₜ S.completion.oldPart,
        (∀ x, (h x : S.completion.space) = H x) ∧
        IsPLOnCells H T.completion.oldPart ∧ IsPLOnCells H.symm S.completion.oldPart ∧
        (∀ x, Set.MapsTo H (T.completion.stratumImage x) (S.completion.stratumImage (q x))) ∧
        (∀ Q : Set F', h '' ((↑) ⁻¹' T.completion.markedImage (q ⁻¹' Q)) =
          (↑) ⁻¹' S.completion.markedImage Q) := by
  obtain ⟨Fm, hext, -⟩ := exists_coarseningExtends hq
  exact ⟨Fm, realisation_invariance_of hreal T.completion_isFibClosed S.completion_isFibClosed
    hext⟩

end FCT.Truss.STower
