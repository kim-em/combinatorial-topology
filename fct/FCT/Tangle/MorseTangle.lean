module

public import FCT.Geometry.CollarModel
public import FCT.Geometry.CompletionFaces
public import FCT.Geometry.Tangle
public import FCT.Tangle.Globular

/-!
# Equatorial and Morse singularities, and Morse tangles (Wei's thesis Def 5.15–5.18)

The target of Wei's Morse replacement conjecture (Conj 6.4) is a **Morse tangle**: a tangle whose
normalised local braces at the marked cells of total transverse dimension zero are equatorial or
Morse singularities (TT `SingularityCuts.lean`: `BoundaryComparison`, `Equatorial`,
`HandleCollar`, `Morse`, `MorseTangle`, `Morse.incoming_empty`, `Morse.outgoing_empty`;
statements only).  Both kinds are read on the compact marked boundary of the completion
(`LSTower.markedBoundary`), cut by the two marked end faces:

* `LSTower.BoundaryComparison A Y A₀ B₁`: a PL chart of the marked boundary onto `Y` carrying the
  incoming marked end face onto `A₀` and the outgoing one onto `B₁`.
* `LSTower.Equatorial A m`: a boundary-globular `m`-singularity whose marked boundary is the
  boundary of `[-1, 1]ᵐ⁻¹ × [0, 1]`, cut into its two horizontal faces.
* `HandleCollar m i F`: a collar model of the standard handle `[-1, 1]ⁱ × [-1, 1]ᵐ⁻ⁱ`, cut into
  its attaching and outgoing faces, in a real normed space `F`; and `LSTower.Morse A m i`: an
  `m`-singularity whose marked boundary is the boundary of such a collar, cut in the same way.
* `LSTower.MorseTangle A m`: an `m`-tangle whose normalised local brace at every marked cell of
  total transverse dimension zero (Wei's local degree) is equatorial or Morse of some index.

An index-zero Morse singularity has no incoming marked end, and one of top index has no outgoing
marked end (`LSTower.Morse.markedEndFace_lower_eq_empty`, `markedEndFace_upper_eq_empty`).

As for `IsTangle`, completions are the intrinsic ones (W quantifies over completions), and the
normalised local brace lives over the one-point poset `Iic (proj x)` (W's `norm` is over the
point).  W's towers are open by construction; natively the equatorial clause asks for a fibrewise
open boundary-globular tower.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry

universe u

/-- The boundary of the `0`-cube is empty. -/
lemma FCT.Geometry.diskBoundary_zero : diskBoundary 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hx' : dist x 0 = 1 := hx
  rw [Subsingleton.elim x 0, dist_self] at hx'
  exact zero_ne_one hx'

namespace FCT.Truss.LSTower

open STower STower.Completion

variable {B : PartOrd.{u}} {N : ℕ}

/-- The marked end faces lie in the marked boundary. -/
lemma markedEndFace_subset_markedBoundary (A : LSTower B N Bool) (hN : 0 < N) (e : FrameEnd) :
    A.markedEndFace e ⊆ A.markedBoundary := by
  refine spanned_mono (inter_subset_inter_right _ fun z hz => ?_)
  rw [A.tower.compl_range_incl hN]
  rcases e with _ | _
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hz)

/-- A **boundary comparison** (W `BoundaryComparison`): a PL chart of the marked boundary onto `Y`
carrying the incoming and outgoing marked end faces onto `A₀` and `B₁`. -/
structure BoundaryComparison (A : LSTower B N Bool) {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (Y A₀ B₁ : Set F) where
  /-- The chart. -/
  chart : A.markedBoundary ≃ₜ Y
  isPLChart : IsPLChart A.markedBoundary Y chart
  incoming : ∀ x : A.markedBoundary,
    (x : A.tower.completion.space) ∈ A.markedEndFace .lower ↔ (chart x : F) ∈ A₀
  outgoing : ∀ x : A.markedBoundary,
    (x : A.tower.completion.space) ∈ A.markedEndFace .upper ↔ (chart x : F) ∈ B₁

/-- An **equatorial singularity** (W `Equatorial`): a fibrewise open, boundary-globular
`m`-singularity, `0 < m`, whose marked boundary is the boundary of `[-1, 1]ᵐ⁻¹ × [0, 1]` with the
incoming and outgoing ends on its bottom and top faces. -/
def Equatorial (A : LSTower B N Bool) (m : ℕ) : Prop :=
  0 < m ∧ A.IsSingularity m ∧ (∃ hA : A.tower.IsFibOpen, A.BoundaryGlobular hA) ∧
    Nonempty (A.BoundaryComparison (frontier (closedDisk (m - 1) ×ˢ Icc (0 : ℝ) 1))
      (closedDisk (m - 1) ×ˢ ({0} : Set ℝ)) (closedDisk (m - 1) ×ˢ ({1} : Set ℝ)))

end LSTower

/-- A **collar model of the standard handle** of index `i` in dimension `m` (W `HandleCollar`): a
collar model of `[-1, 1]ⁱ × [-1, 1]ᵐ⁻ⁱ` whose boundary is cut into the attaching face and the
outgoing face along their corner. -/
structure HandleCollar (m i : ℕ) (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    where
  region : Set F
  boundary : Set F
  incoming : Set F
  wall : Set F
  outgoing : Set F
  /-- The collar model. -/
  model : CollarModel (handle i (m - i)) (attachingFace i (m - i) ∪ outgoingFace i (m - i))
    (attachingFace i (m - i)) (outgoingFace i (m - i)) (diskBoundary i ×ˢ diskBoundary (m - i))
    region boundary incoming wall outgoing

namespace LSTower

open STower STower.Completion

variable {B : PartOrd.{u}} {N : ℕ}

/-- A **Morse singularity** of index `i` (W `Morse`): an `m`-singularity, `0 < m`, `i ≤ m`, whose
marked boundary is the boundary of a collar model of the standard handle of index `i`, with the
incoming and outgoing marked end faces on the attaching and outgoing faces. -/
def Morse (A : LSTower B N Bool) (m i : ℕ) : Prop :=
  0 < m ∧ i ≤ m ∧ A.IsSingularity m ∧
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (H : HandleCollar m i F),
      Nonempty (A.BoundaryComparison H.boundary H.incoming H.outgoing)

/-- **An index-zero Morse singularity has no incoming marked end** (W `Morse.incoming_empty`). -/
theorem Morse.markedEndFace_lower_eq_empty {A : LSTower B N Bool} {m : ℕ} (hN : 0 < N)
    (h : A.Morse m 0) : A.markedEndFace .lower = ∅ := by
  obtain ⟨-, -, -, F, _, _, H, ⟨c⟩⟩ := h
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hb := A.markedEndFace_subset_markedBoundary hN .lower hx
  have hz := H.model.firstChart.homeo.symm ⟨c.chart ⟨x, hb⟩, (c.incoming ⟨x, hb⟩).1 hx⟩
  have h1 := hz.2.1
  rw [diskBoundary_zero] at h1
  exact h1

/-- **A Morse singularity of top index has no outgoing marked end** (W `Morse.outgoing_empty`). -/
theorem Morse.markedEndFace_upper_eq_empty {A : LSTower B N Bool} {m : ℕ} (hN : 0 < N)
    (h : A.Morse m m) : A.markedEndFace .upper = ∅ := by
  obtain ⟨-, -, -, F, _, _, H, ⟨c⟩⟩ := h
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hb := A.markedEndFace_subset_markedBoundary hN .upper hx
  have hz := H.model.lastChart.homeo.symm ⟨c.chart ⟨x, hb⟩, (c.outgoing ⟨x, hb⟩).1 hx⟩
  have key : ∀ {k : ℕ} (y : Fin k → ℝ), k = 0 → y ∉ diskBoundary k := by
    rintro k y rfl
    rw [diskBoundary_zero]
    exact id
  exact key _ (Nat.sub_self m) hz.2.2

/-- A **Morse tangle** (W `MorseTangle`): an `m`-tangle whose normalised local brace at every
marked cell of total transverse dimension zero is an equatorial singularity or a Morse singularity
of some index. -/
def MorseTangle (A : LSTower B N Bool) (m : ℕ) : Prop :=
  A.IsTangle m ∧ ∀ x : A.top, A.label.obj x = true → totalDim (A.tdimSig x) = 0 →
    (A.localBraceOver x _ rfl).nf.tgt.Equatorial m ∨
      ∃ i, (A.localBraceOver x _ rfl).nf.tgt.Morse m i

end FCT.Truss.LSTower
