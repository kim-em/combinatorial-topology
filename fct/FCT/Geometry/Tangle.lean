module

public import FCT.Geometry.FlatMarking
public import FCT.Geometry.CMD

/-!
# Tangles and their invariance under coarsening (Wei Def 3.26, Prop 3.29)

Wei's tangles (TT `TangleCriterion.lean`, `IsTangle`, `IsSingularity`, `IsIsotopy`,
`tangle_coarsening_iff`; statements only): a combinatorial manifold diagram whose realised marked
set is locally flat in the old part of a completion.

* `LSTower.IsTangle A m`: `A` is an `(m, n)`-CMD and the realised marked set of its labelling is
  flat in dimensions `(n, m)` in the cubical completion.
* `LSTower.IsSingularity A m`: a tangle with a top cell that is singular at every level and has total
  transverse dimension zero; `LSTower.IsIsotopy A m`: a tangle with `1 ≤ m` whose marked cells
  have a transverse direction.
* **`LSTower.Coarsening.isTangle_iff`**: for a labelled coarsening that is endpoint-preserving,
  over a finite base, `A` is a tangle exactly when its coarsening is (Wei's Prop 3.29,
  `tangle_coarsening_iff`): the CMD half is `Coarsening.isCMDmn_iff`, the flat half
  `STower.isFlatMarked_label_iff`.
-/

@[expose] public section

namespace FCT.Truss.LSTower

open CategoryTheory FCT.Truss.STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ}

/-- A **tangle** (Wei Def 3.26): an `(m, n)`-CMD whose realised marked set is flat in dimensions
`(n, m)` in the old part of the cubical completion. -/
def IsTangle (A : LSTower B n Bool) (m : ℕ) : Prop :=
  A.IsCMDmn m ∧ A.tower.completion.IsFlatMarked (marked A.label) n m

/-- A **singularity**: a tangle with a top cell, singular at every level, whose total transverse
dimension is zero (Wei `IsSingularity`). -/
def IsSingularity (A : LSTower B n Bool) (m : ℕ) : Prop :=
  A.IsTangle m ∧ ∃ x : A.top, IsTop x ∧ (∀ j, A.tower.dimSig x j = 0) ∧ totalDim (A.tdimSig x) = 0

/-- An **isotopy**: a tangle with `1 ≤ m` whose marked cells have at least one transverse
direction (Wei `IsIsotopy`). -/
def IsIsotopy (A : LSTower B n Bool) (m : ℕ) : Prop :=
  A.IsTangle m ∧ 1 ≤ m ∧ ∀ x, A.label.obj x = true → 1 ≤ totalDim (A.tdimSig x)

/-- **Tangles are invariant under endpoint-preserving labelled coarsenings** over a finite base
(Wei Prop 3.29, `tangle_coarsening_iff`). -/
theorem Coarsening.isTangle_iff [Finite B] {A D : LSTower B n Bool} (c : Coarsening A D)
    (hc : A.tower.IsEPCoarsening D.tower c.toFun) (m : ℕ) : A.IsTangle m ↔ D.IsTangle m :=
  and_congr c.isCMDmn_iff (STower.isFlatMarked_label_iff hc c.label n m)

end FCT.Truss.LSTower
