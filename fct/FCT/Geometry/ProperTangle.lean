module

public import FCT.Geometry.AmbientDisk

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
-/

@[expose] public section

namespace FCT.Truss.STower

open Set Topology FCT.Geometry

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
