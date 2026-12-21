module

public import FCT.Geometry.AmbientDisk
public import FCT.Geometry.Tangle

/-!
# The boundary of a completion and the proper marked pair

Wei's transfer thesis, Prop 3.34 (`compact_proper_tangle`, `open_complement`, statements only);
`docs/ReferenceResults.md` row GE10.  In the realisation of a completion `(D, i, r)` the
**new part** is the set of cells of the new cells `(range i)ᶜ` (`Completion.newPart`).  It is the
complement of the old part (`oldPart_eq_diff_newPart`, Wei `open_complement`), and when the
completion is open (`range i` a lower set) it is the realisation of the full subcomplex on the new
cells (`newPart_eq_spanned`), so it is closed.

For a closed marking `Q`, the realised marked set `M = cells (r⁻¹ Q)` meets the new part in its
boundary `∂M = M ∩ newPart`, and `M \ ∂M` is the marked image of `Q`
(`extMarkedImage_diff_inter_newPart`).  `completion_properSets` collects these clauses of
`compact_proper_tangle` for a fibrewise open tower over a one-point base, with the ambient cube of
`STower.exists_closedDisk`: `M \ ∂M = cells (i Q)`, `M` is compact and the closure of the marked
image, and there is a PL chart of the realisation onto the closed cube carrying the old part, which
is the complement of the new part, onto the open cube.

**Proper flat charts** (`LSTower.properFlatCharts_of_hasBoundaryCharts`, the chart clause of
`compact_proper_tangle`).  For an `m`-tangle `A` whose tower is fibrewise open over a one-point
base, `(|Δ D|, M, newPart, ∂M)` has `ProperFlatCharts` in dimensions `(n, m)`, given half-cube
charts at the points of `∂M` (`Completion.HasBoundaryCharts`, the statement of Wei's
`compact_boundary_point`).  The interior points of `M` are the points of the marked image, where
the flat charts in the open old part (`IsFlatMarked`) are flat charts in the whole realisation
(`LocallyFlatAt.of_inter_isOpen`, with `ChartAt.congr_marked`: only the marks inside the chart
domain matter).
-/

@[expose] public section

open Set Topology

namespace FCT.Geometry

/-- A chart of a pair only sees the marked set inside the chart domain. -/
lemma ChartAt.congr_marked {P : Type*} [PartialOrder P] {X A A' : Set (OrdReal P)}
    (hA : A ∩ X = A' ∩ X) {p : OrdReal P} {r s : ℕ} {Z : Set (Fin r → ℝ)}
    (h : ChartAt X A p Z s) : ChartAt X A' p Z s := by
  obtain ⟨U, hU, hp, φ, hφ, h0, hm⟩ := h
  refine ⟨U, hU, hp, φ, hφ, h0, fun x => ?_⟩
  rw [← hm x]
  have hx : (x : OrdReal P) ∈ X := x.2.1
  constructor
  · intro h'
    exact ((Set.ext_iff.1 hA x).2 ⟨h', hx⟩).1
  · intro h'
    exact ((Set.ext_iff.1 hA x).1 ⟨h', hx⟩).1

end FCT.Geometry

namespace FCT.Truss.STower

open FCT.Geometry

universe u

variable {B : PartOrd.{u}} {n : ℕ} {F : PartOrd.{u}} {T : STower B n F}

namespace Completion

variable (c : T.Completion)

/-- The **new part** of the realisation of a completion: the cells of the new cells. -/
noncomputable def newPart : Set c.space := cellsOf (range c.incl)ᶜ

/-- **The old part is the complement of the new part** (Wei `open_complement`). -/
theorem oldPart_eq_diff_newPart : c.oldPart = univ \ c.newPart := by
  rw [newPart, cellsOf_compl, oldPart, sdiff_compl, univ_inter]

lemma compl_newPart : c.newPartᶜ = c.oldPart := by
  rw [oldPart_eq_diff_newPart, compl_eq_univ_sdiff]

/-- For an open completion the new part is the realisation of the full subcomplex on the new
cells. -/
lemma newPart_eq_spanned (hlow : IsLowerSet (range c.incl)) :
    c.newPart = spanned (range c.incl)ᶜ :=
  cellsOf_eq_spanned hlow.compl

/-- **Half-cube charts at the boundary** of the realised marked set `M = cells (r⁻¹ Q)` in
dimensions `(r, s)` (Wei `compact_boundary_point`): at every point of `M ∩ newPart`, `0 < s` and
`M` has a chart onto the half cube. -/
def HasBoundaryCharts (Q : Set F) (r s : ℕ) : Prop :=
  ∀ p ∈ c.extMarkedImage Q ∩ c.newPart, 0 < s ∧ ChartAt univ (c.extMarkedImage Q) p (halfDisk r) s

lemma isClosed_newPart (hlow : IsLowerSet (range c.incl)) : IsClosed c.newPart :=
  isClosed_cellsOf hlow.compl

/-- **Removing the boundary of the realised marked set leaves the marked image.** -/
theorem extMarkedImage_diff_inter_newPart (Q : Set F) :
    c.extMarkedImage Q \ (c.extMarkedImage Q ∩ c.newPart) = c.markedImage Q := by
  rw [sdiff_self_inter, sdiff_eq, compl_newPart, extMarkedImage_inter_oldPart]

end Completion

open Completion

/-- **The set clauses of Wei Prop 3.34** (`compact_proper_tangle`).  For a fibrewise open tower
over a one-point base and a closed marking `Q`, with `M` the realised marked set and `∂M` its
intersection with the new part: `M \ ∂M` is the marked image, `M` is compact and is the closure of
the marked image, the old part is the complement of the new part, and the realisation is a closed
PL cube with the old part as its interior. -/
theorem completion_properSets [Finite B] [Subsingleton B] [Nonempty B] (hT : T.IsFibOpen)
    {Q : Set F} (hQ : IsUpperSet Q) :
    T.completion.extMarkedImage Q \ (T.completion.extMarkedImage Q ∩ T.completion.newPart) =
        T.completion.markedImage Q ∧
      IsCompact (T.completion.extMarkedImage Q) ∧
      closure (T.completion.markedImage Q) = T.completion.extMarkedImage Q ∧
      T.completion.oldPart = univ \ T.completion.newPart ∧
      IsClosed T.completion.newPart ∧
      ∃ φ : (univ : Set T.completion.space) ≃ₜ closedDisk n, IsPLChart univ (closedDisk n) φ ∧
        ∀ x : (univ : Set T.completion.space),
          (x : T.completion.space) ∈ T.completion.oldPart ↔ (φ x : Fin n → ℝ) ∈ openDisk n := by
  have := T.completion.tower.finite_top
  exact ⟨extMarkedImage_diff_inter_newPart _ Q, isCompact_extMarkedImage (c := T.completion) hQ,
    closure_markedImage (c := T.completion) hQ, oldPart_eq_diff_newPart _,
    isClosed_newPart _ (T.isLowerSet_range_completion_incl hT), exists_closedDisk T hT⟩

end FCT.Truss.STower

namespace FCT.Truss.LSTower

open FCT.Geometry STower STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ}

/-- **The chart clause of Wei Prop 3.34** (`compact_proper_tangle`).  Let `A` be an `m`-tangle whose
tower is fibrewise open, with `M` the realised marked set of its completion and `∂M` the part of
`M` in the new part.  Given half-cube charts at `∂M`, the pair has proper flat charts in the closed
cube in dimensions `(n, m)`. -/
theorem properFlatCharts_of_hasBoundaryCharts {A : LSTower B n Bool} {m : ℕ} (ht : A.IsTangle m)
    (hT : A.tower.IsFibOpen)
    (hb : A.tower.completion.HasBoundaryCharts (marked A.label) n m) :
    ProperFlatCharts univ (A.tower.completion.extMarkedImage (marked A.label))
      A.tower.completion.newPart
      (A.tower.completion.extMarkedImage (marked A.label) ∩ A.tower.completion.newPart) n m := by
  set c := A.tower.completion
  set Q := marked A.label
  have hO : IsOpen c.oldPart := isOpen_oldPart (c := c) (A.tower.isLowerSet_range_completion_incl hT)
  refine ⟨ht.1.1, subset_univ _, rfl, fun ⟨p, hp⟩ => (hb p hp).1, fun p hp => ?_,
    fun p hp => (hb p hp).2⟩
  rw [extMarkedImage_diff_inter_newPart] at hp
  have h := ht.2 p hp
  rw [← univ_inter c.oldPart] at h
  refine LocallyFlatAt.of_inter_isOpen hO (ChartAt.congr_marked ?_ h)
  rw [univ_inter, ← extMarkedImage_inter_oldPart, inter_assoc, inter_self]

end FCT.Truss.LSTower
