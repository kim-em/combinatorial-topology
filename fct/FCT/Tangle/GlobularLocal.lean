module

public import FCT.Tangle.GlobularCoarsening
public import FCT.Tangle.RawGlobular

/-!
# Full raw globularity of normal globular towers (Wei's thesis Thm 4.31)

A tower is **raw globular at level `n + 1`** if over every arrow between cells of level `n + 1`
that are regular in their fibres, the upper `k` levels are an identity, with no normal form taken
(TT `GlobularInvariance.RawAt`).  This is the raw form of `GlobularAt`, at all regular arrows
rather than only along end sections (`BoundaryRawAt`).  Normal globular towers are raw globular
(TT `GlobularInvariance.rawAt_of_normal`): the cells regular in their fibres form a down-closed
subposet, its inclusion is lower open, and the normal upper part pulled back to it is locally
trivial everywhere, so its pullbacks along arrows are normal.

## Main declarations

* `LSTower.RawAt`, `LSTower.RawGlobular`.
* **`LSTower.rawAt_of_globularAt`**, `rawGlobular_of_globular` (TT `rawAt_of_normal`,
  `raw_of_normal`), and the converses `globularAt_of_rawAt`, `globular_of_rawGlobular`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace LSTower

variable {C : Type*} [Category C] {B : PartOrd.{u}}

/-- **Raw globularity at level `n + 1`** (TT `GlobularInvariance.RawAt`): over every arrow
between cells of level `n + 1` that are regular in their fibres, the upper `k` levels are an
identity. -/
def RawAt (n k : ℕ) (A : LSTower B (n + 1 + k) C) : Prop :=
  ∀ {x y : STower.midTop k A.tower}, (levelBundle n k A).dim x = 1 →
    (levelBundle n k A).dim y = 1 → ∀ h : x ≤ y, (upperPart k A).LocallyRawTrivial h

/-- **Raw globular** (TT `GlobularInvariance.Raw`): raw globular at every positive level. -/
def RawGlobular {N : ℕ} (A : LSTower B N C) : Prop :=
  ∀ n k (h : N = n + 1 + k), RawAt n k (A.castHeight h)

/-- Raw globularity at a level implies globularity there. -/
theorem globularAt_of_rawAt {n k : ℕ} {A : LSTower B (n + 1 + k) C} (hr : RawAt n k A) :
    GlobularAt n k A := fun hx hy h => (hr hx hy h).locallyTrivial

/-- Raw globular towers are globular. -/
theorem globular_of_rawGlobular {N : ℕ} {A : LSTower B N C} (hr : A.RawGlobular) : A.Globular :=
  fun n k h => globularAt_of_rawAt (hr n k h)

/-- The poset of cells of a bundle that are regular in their fibres. -/
abbrev regularCells {E F : PartOrd.{u}} (p : Bundle E F) : PartOrd.{u} :=
  PartOrd.of {z : F // p.dim z = 1}

/-- The inclusion of the regular cells. -/
def regularIncl {E F : PartOrd.{u}} (p : Bundle E F) : regularCells p →o F :=
  ⟨Subtype.val, fun _ _ h => h⟩

/-- **The regular cells are down-closed**, so their inclusion is lower open. -/
lemma isLowerOpen_regularIncl {E F : PartOrd.{u}} (p : Bundle E F) :
    IsLowerOpen (regularIncl p) := fun z w hw =>
  ⟨⟨w, p.dim_eq_one_of_le hw z.2⟩, hw, rfl⟩

/-- **Normal globular towers are raw globular at each level** (TT
`GlobularInvariance.rawAt_of_normal`). -/
theorem rawAt_of_globularAt {n k : ℕ} {A : LSTower B (n + 1 + k) C} (hn : A.IsNormal)
    (hg : GlobularAt n k A) : RawAt n k A := by
  intro x y hx hy h
  let σ := regularIncl (levelBundle n k A)
  have := isNormal_pull_of_locallyTrivial (isLowerOpen_regularIncl (levelBundle n k A))
    (hn.upperPart (k := k)) (fun {a b} h => hg a.2 b.2 (σ.monotone h))
    (arrowMap (show (⟨x, hx⟩ : regularCells _) ≤ ⟨y, hy⟩ from h))
  rw [← arrowMap_comp] at this
  exact (locallyTrivial_iff_locallyRawTrivial_of_isNormal this).1 (hg hx hy h)

/-- **Normal globular towers are raw globular** (TT `GlobularInvariance.raw_of_normal`). -/
theorem rawGlobular_of_globular {N : ℕ} {A : LSTower B N C} (hn : A.IsNormal)
    (hg : A.Globular) : A.RawGlobular := fun n k h =>
  rawAt_of_globularAt (by subst h; exact hn) (hg n k h)

end LSTower

end FCT.Truss
