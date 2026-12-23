module

public import FCT.Geometry.EuclideanPair
public import FCT.Geometry.Tangle
public import FCT.Tangle.Globular

/-!
# The framing-existence conjecture (Wei's thesis Conj 5.36)

Wei's open problem (TT `FramingExistence.lean`, `HasNormalizedFraming`, `Conjecture`,
`iff_of_pair_equiv`; statements only): every compact, properly locally flat PL submanifold of the
cube should be the realised marked set of a normal, boundary-globular tangle.  It is a framed
counterpart, for manifold diagrams, of the book's result that piecewise linear stratifications are flat
framed (DD Prop 5.7).

* `LSTower.NormalizedFraming A m M`: `A` is a fibrewise open, normal, boundary-globular `m`-tangle
  over the point, and a PL chart of the realisation of its cubical completion onto the closed cube
  carries the realised marked set exactly onto `M` (W `NormalizedFraming`).
* `LSTower.HasNormalizedFraming n m M` (W `HasNormalizedFraming`) and the conjecture
  `LSTower.FramingExistence : Prop` (W `Conjecture`).
* `LSTower.hasNormalizedFraming_iff_of_plPairEquiv` (W `iff_of_pair_equiv`): having a framing
  depends only on the bi-PL type of the marked cube.

The cube here is the sup-norm cube `[-1, 1]ⁿ` (`closedDisk n`) with boundary `diskBoundary n`;
W uses `[0, 1]ⁿ` with its frontier.  The two are affinely equivalent.  W's `m = 0` case
(`zero_dimensional`) is `LSTower.framingExistence_zero` (FCT/Tangle/PointFraming.lean).

Row GE19 of `docs/ReferenceResults.md`.
-/

@[expose] public section

namespace FCT.Truss.LSTower

open Set FCT.Geometry STower STower.Completion

variable {n m : ℕ}

/-- A **normalised framing** of `M ⊆ ℝⁿ` by a Boolean tower `A` of height `n` over the point
(W `NormalizedFraming`): `A` is fibrewise open, an `m`-tangle, normal and boundary globular, and
some PL chart of the realisation of its cubical completion onto the closed cube carries the
realised marked set exactly onto `M`. -/
structure NormalizedFraming (A : LSTower pointPoset.{0} n Bool) (m : ℕ) (M : Set (Fin n → ℝ)) :
    Prop where
  isFibOpen : A.tower.IsFibOpen
  isTangle : A.IsTangle m
  isNormal : A.IsNormal
  boundaryGlobular : A.BoundaryGlobular isFibOpen
  chart : ∃ φ : (univ : Set A.tower.completion.space) ≃ₜ closedDisk n,
    IsPLChart univ (closedDisk n) φ ∧ ∀ x : (univ : Set A.tower.completion.space),
      (x : A.tower.completion.space) ∈ A.tower.completion.extMarkedImage (marked A.label) ↔
        (φ x : Fin n → ℝ) ∈ M

/-- `M ⊆ ℝⁿ` **has a normalised framing** of dimension `m` (W `HasNormalizedFraming`). -/
def HasNormalizedFraming (n m : ℕ) (M : Set (Fin n → ℝ)) : Prop :=
  ∃ A : LSTower pointPoset.{0} n Bool, A.NormalizedFraming m M

/-- **Wei's thesis Conjecture 5.36, framing existence** (W `FramingExistence.Conjecture`): every
compact `M` of dimension `m < n` with proper flat charts in the closed cube, its boundary being
`M ∩ ∂[-1, 1]ⁿ`, has a normalised framing.  Open; the GE19 register entry. -/
def FramingExistence : Prop :=
  ∀ (n m : ℕ) (M bM : Set (Fin n → ℝ)), m < n → IsCompact M →
    EProperFlatCharts (closedDisk n) M (diskBoundary n) bM n m → HasNormalizedFraming n m M

/-- A framing transports along a bi-PL homeomorphism of marked cubes. -/
theorem NormalizedFraming.of_plPairEquiv {A : LSTower pointPoset.{0} n Bool}
    {M M' : Set (Fin n → ℝ)} (hA : A.NormalizedFraming m M)
    (h : PLPairEquiv (closedDisk n) M (closedDisk n) M') : A.NormalizedFraming m M' := by
  obtain ⟨φ, hφ, hm⟩ := hA.chart
  obtain ⟨e, he, he'⟩ := h
  exact { hA with chart := ⟨φ.trans e, hφ.trans_isPLEquiv he, fun x => (hm x).trans (he' (φ x))⟩ }

/-- **Framing existence depends only on the bi-PL type of the marked cube** (W
`iff_of_pair_equiv`). -/
theorem hasNormalizedFraming_iff_of_plPairEquiv {M M' : Set (Fin n → ℝ)}
    (h : PLPairEquiv (closedDisk n) M (closedDisk n) M') :
    HasNormalizedFraming n m M ↔ HasNormalizedFraming n m M' :=
  ⟨fun ⟨A, hA⟩ => ⟨A, hA.of_plPairEquiv h⟩, fun ⟨A, hA⟩ => ⟨A, hA.of_plPairEquiv h.symm⟩⟩

end FCT.Truss.LSTower
