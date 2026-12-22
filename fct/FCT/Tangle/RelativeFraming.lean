module

public import FCT.Geometry.CollarModel
public import FCT.Geometry.CompletionFaces
public import FCT.Tangle.FramingExistence
public import FCT.Tangle.Recognition
public import FCT.Tangle.RawGlobular

/-!
# Relative framings with prescribed boundary charts (Wei's thesis Def 6.1, Conj 6.4)

Wei's Morse replacement conjecture (Conj 6.4) is stated for *relatively framed* singularities:
normalised framings whose restriction to the completed boundary is prescribed (TT
`RelativeFraming.lean`: `EndIdentification`, `BoundaryData`, `Data`, `marked_wall_pointwise`,
`fixed_end_object`; statements only).  Let `T` be a Boolean tower of height `1 + n` over the point.
Its completed boundary consists of the two end faces, over the source and the target, and the
lateral wall (`FCT.Geometry.CompletionFaces`).  The prescribed data are:

* two side towers, the towers `K.tower a`, `K.tower b` of objects `a`, `b` of an iterated
  fixed-boundary category (`sideTower K a b`), with normalised framings in two source pieces
  `A`, `B` of a collar model;
* `BoundaryData K a b T D`: the source and target of `T` are the two side towers, up to
  isomorphism, and are identified with the two end faces by PL charts carrying the marks and the
  seams (`EndIdentification`), and a PL chart `D × [0, 1] ≅` the lateral wall;
* `RelativeFraming P collar sides M`: a normalised framing of `T` in the target region of the
  collar whose chart restricts on each end face to the side framing followed by the collar's face
  chart, and on the wall to the collar's wall chart.

Framings here carry their chart as data: `NormalizedFramingOn T m X M` is the data version of
`LSTower.NormalizedFraming` with an arbitrary ambient set `X`, and
`normalizedFraming_iff_nonempty` relates the two for the cube.  As for `IsTangle`, framings are
read on the intrinsic cubical completion (W quantifies over completions), and W's equality of side
towers is natively an isomorphism, as in `Zig.Boundary.objects_iff`.

* `RelativeFraming.marked_wall_pointwise` (W `marked_wall_pointwise`): the collar's wall chart
  reads the marking on the lateral wall.
* `RelativeFraming.fixed_end_object` (W `fixed_end_object`): the framed tower is the tower of a
  unique object of `Ends a b`.
-/

@[expose] public section

namespace FCT.Truss.LSTower

open Set CategoryTheory FCT.Geometry STower STower.Completion

variable {n m : ℕ}

/-! ### Framings with chart data -/

section Framing

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A **normalised framing** of `M ⊆ X` with its chart (W `NormalizedFraming`, with an arbitrary
ambient set `X`): `T` is a fibrewise open, normal, boundary-globular `m`-tangle over the point, and
`chart` is a PL chart of the realisation of its completion onto `X` carrying the realised marked
set exactly onto `M`. -/
structure NormalizedFramingOn (T : LSTower pointPoset.{0} n Bool) (m : ℕ) (X M : Set E) where
  isFibOpen : T.tower.IsFibOpen
  isTangle : T.IsTangle m
  isNormal : T.IsNormal
  boundaryGlobular : T.BoundaryGlobular isFibOpen
  /-- The chart. -/
  chart : (univ : Set T.tower.completion.space) ≃ₜ X
  isPLChart : IsPLChart univ X chart
  marks : ∀ x : (univ : Set T.tower.completion.space),
    (x : T.tower.completion.space) ∈ T.tower.completion.extMarkedImage (marked T.label) ↔
      (chart x : E) ∈ M

/-- For the cube, a normalised framing is a normalised framing with a chosen chart. -/
theorem normalizedFraming_iff_nonempty {T : LSTower pointPoset.{0} n Bool} {M : Set (Fin n → ℝ)} :
    T.NormalizedFraming m M ↔ Nonempty (T.NormalizedFramingOn m (closedDisk n) M) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, φ, hφ, hm⟩
    exact ⟨⟨h₁, h₂, h₃, h₄, φ, hφ, hm⟩⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄, φ, hφ, hm⟩⟩
    exact ⟨h₁, h₂, h₃, h₄, ⟨φ, hφ, hm⟩⟩

end Framing

/-! ### Side towers and end identifications -/

/-- The value at an end: `x` at the lower end, `y` at the upper end. -/
def select {α : Sort*} (x y : α) : FrameEnd → α
  | .lower => x
  | .upper => y

/-- The two **side towers** prescribed by objects `a`, `b` of an iterated fixed-boundary
category: the tower of `a` at the source and of `b` at the target (W `sideTower`). -/
noncomputable def sideTower {D : Cat.{0, 0}} (K : Zig.Boundary n D) (a b : D) (e : FrameEnd) :
    LSTower pointPoset.{0} n Bool :=
  select (Zig.Boundary.tower K a) (Zig.Boundary.tower K b) e

/-- The chart of the selected face of a collar model: the first face at the source, the last face
at the target (W `targetEnd`). -/
def _root_.FCT.Geometry.CollarModel.faceChart {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {N bN A B D : Set E} {Nc bNc A₀ W B₁ : Set F} (K : CollarModel N bN A B D Nc bNc A₀ W B₁) :
    (e : FrameEnd) → PLHomeo (select A B e) (select A₀ B₁ e)
  | .lower => K.firstChart
  | .upper => K.lastChart

/-- An **end identification** (W `EndIdentification`): a bi-PL homeomorphism from the realisation
of the completion of a side tower `S` onto the `e`-end face of the completion of `T`, carrying the
realised marked set onto the marked end face, the new part onto the seam with the lateral wall, and
the marked boundary onto the marked seam. -/
structure EndIdentification (T : LSTower pointPoset.{0} (1 + n) Bool) (e : FrameEnd)
    (S : LSTower pointPoset.{0} n Bool) where
  /-- The chart. -/
  chart : (univ : Set S.tower.completion.space) ≃ₜ T.endFace e
  isPLRealEquiv : IsPLRealEquiv chart
  marked : ∀ x : (univ : Set S.tower.completion.space),
    (x : S.tower.completion.space) ∈ S.tower.completion.extMarkedImage (marked S.label) ↔
      (chart x : T.tower.completion.space) ∈ T.markedEndFace e
  seam : ∀ x : (univ : Set S.tower.completion.space),
    (x : S.tower.completion.space) ∈ spanned (range S.tower.completion.incl)ᶜ ↔
      (chart x : T.tower.completion.space) ∈ T.endFace e ∩ T.lateralWall
  marked_seam : ∀ x : (univ : Set S.tower.completion.space),
    (x : S.tower.completion.space) ∈ S.markedBoundary ↔
      (chart x : T.tower.completion.space) ∈ T.markedEndFace e ∩ T.markedWall

/-! ### Boundary data and relative framings -/

section Data

variable {D : Cat.{0, 0}} (K : Zig.Boundary n D) (a b : D)
  {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- **Fixed boundary data** for a relative framing of `T` (W `BoundaryData`): the source and
target of `T` are the side towers of `a` and `b`, the two end faces are identified with the
realisations of their completions, and the lateral wall is identified with `Dw × [0, 1]`. -/
structure BoundaryData (T : LSTower pointPoset.{0} (1 + n) Bool) (Dw : Set E) where
  isFibOpen : T.tower.IsFibOpen
  literal_source : Isom ((source T isFibOpen).castHeight (Nat.zero_add n)) (Zig.Boundary.tower K a)
  literal_target : Isom ((target T isFibOpen).castHeight (Nat.zero_add n)) (Zig.Boundary.tower K b)
  /-- The identifications of the two end faces. -/
  endChart : ∀ e, EndIdentification T e (sideTower K a b e)
  /-- The chart of the lateral wall. -/
  wallChart : (Dw ×ˢ Icc (0 : ℝ) 1) ≃ₜ T.lateralWall
  isPLChart_wall : IsPLChart T.lateralWall (Dw ×ˢ Icc (0 : ℝ) 1) wallChart.symm

variable {K a b} {T : LSTower pointPoset.{0} (1 + n) Bool}
  {N bN A B Dw : Set E} {Nc bNc A₀ W B₁ : Set F} {Mark₀ Mark₁ : Set E}

/-- A **relative framing** (W `RelativeFraming.Data`): a normalised `(m + 1)`-framing of `M` in the
target region `Nc` of the collar whose chart agrees, on each end face, with the side framing
followed by the collar's face chart, and on the lateral wall with the collar's wall chart. -/
structure RelativeFraming (P : BoundaryData K a b T Dw)
    (collar : CollarModel N bN A B Dw Nc bNc A₀ W B₁)
    (sides : ∀ e, (sideTower K a b e).NormalizedFramingOn m (select A B e) (select Mark₀ Mark₁ e))
    (M : Set F) extends T.NormalizedFramingOn (m + 1) Nc M where
  end_agreement : ∀ e (x : (univ : Set (sideTower K a b e).tower.completion.space)),
    (chart ⟨(P.endChart e).chart x, mem_univ _⟩ : F) =
      ((collar.faceChart e).homeo ((sides e).chart x) : F)
  wall_agreement : ∀ q : Dw ×ˢ Icc (0 : ℝ) 1,
    (chart ⟨P.wallChart q, mem_univ _⟩ : F) = (collar.wallChart.homeo q : F)

variable {P : BoundaryData K a b T Dw} {collar : CollarModel N bN A B Dw Nc bNc A₀ W B₁}
  {sides : ∀ e, (sideTower K a b e).NormalizedFramingOn m (select A B e) (select Mark₀ Mark₁ e)}
  {M : Set F}

/-- **The collar's wall chart reads the marking on the lateral wall** (W
`marked_wall_pointwise`). -/
theorem RelativeFraming.marked_wall_pointwise (H : RelativeFraming P collar sides M)
    (q : Dw ×ˢ Icc (0 : ℝ) 1) :
    (P.wallChart q : T.tower.completion.space) ∈ T.markedWall ↔
      (collar.wallChart.homeo q : F) ∈ M := by
  have hm := H.marks ⟨P.wallChart q, mem_univ _⟩
  rw [H.wall_agreement q] at hm
  refine Iff.trans ?_ hm
  rw [extMarkedImage, cellsOf_eq_spanned (T.tower.completion.isUpperSet_retr_preimage
    (isUpperSet_marked _)), LSTower.markedWall, spanned_inter]
  exact and_iff_left (P.wallChart q).2

/-- **The framed tower is the tower of a unique object of `Ends a b`** (W `fixed_end_object`), up to
isomorphism: it is boundary raw globular (Lemma 4.15) with the prescribed source and target. -/
theorem RelativeFraming.fixed_end_object (H : RelativeFraming P collar sides M) :
    ∃! X : Zig.Ends a b,
      Isom ((Zig.Boundary.tower (.step K a b) X).castHeight (Nat.add_comm n 1)) T :=
  (Zig.Boundary.objects_iff K a b T P.isFibOpen).1
    ⟨boundaryRawGlobular_of_boundaryGlobular P.isFibOpen H.isNormal H.boundaryGlobular,
      P.literal_source, P.literal_target⟩

end Data

end FCT.Truss.LSTower
