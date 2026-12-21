module

public import FCT.Geometry.ClosedCone
public import FCT.Geometry.ClosedRealisation
public import FCT.Geometry.ClosedCells
public import FCT.Geometry.TangleLinks
public import FCT.Geometry.UnitTower

/-!
# The realisation of a completion is a closed cube

Wei's transfer thesis, Prop 3.34, first step (`compact_ambient_cube`, statement only);
`docs/ReferenceResults.md` row GE10.  Let `T` be a fibrewise open tower of height `n` over a
one-point base.  The realisation `|Δ D|` of its cubical completion `(D, i, r)` is a closed PL
`n`-cube whose interior is the old part `cells (range i)` (`STower.exists_closedDisk`).

* For the unit tower (`STower.unit`, one regular point in every fibre) the only old cell `i b` is
  the least element of the completion, since `i (r w) ≤ w` for every `w`.  Its dual cell is the old
  part, its closed dual cell is everything, and its upper link is a PL `(n-1)`-sphere by the sphere
  clause of Prop 3.7 (`completion_standardSpherePair`), so the closed cone chart
  (`exists_isPLChart_univ_of_isBot`) charts the whole realisation (`unit_exists_closedDisk`).
* Every tower coarsens onto the unit tower by its projection (`isCoarsening_proj`), and for a
  fibrewise open tower this coarsening preserves endpoints.  Lemma 3.10
  (`exists_realisation_invariance`) gives a bi-PL homeomorphism of the realisations carrying old
  parts, so the chart pulls back.
-/

@[expose] public section

namespace FCT.Truss.STower

open Set Topology FCT.Geometry STower.Completion

universe u

variable {B : PartOrd.{u}}

/-- The old cell of the completion of the unit tower over a one-point base is its least
element. -/
lemma unit_isBot_incl [Subsingleton B] (n : ℕ) (b : B) :
    IsBot ((unit B n).completion.incl b) := fun w => by
  have h := (unit B n).completion.incl_retr_le w
  rwa [Subsingleton.elim ((unit B n).completion.retr w) b] at h

/-- The old part of the completion of the unit tower over a one-point base is the dual cell of
its old cell. -/
lemma unit_oldPart [Subsingleton B] (n : ℕ) (b : B) :
    (unit B n).completion.oldPart = dualCell ((unit B n).completion.incl b) := by
  ext x
  change OrdReal.leastVertex x ∈ range _ ↔ OrdReal.leastVertex x = _
  refine ⟨?_, fun h => ⟨b, h.symm⟩⟩
  rintro ⟨b', hb'⟩
  rw [← hb', Subsingleton.elim b' b]

/-- **The completed unit tower is a closed cube** with interior its old part. -/
theorem unit_exists_closedDisk [Finite B] [Subsingleton B] (n : ℕ) (b : B) :
    ∃ φ : (univ : Set (unit B n).completion.space) ≃ₜ closedDisk n,
      IsPLChart univ (closedDisk n) φ ∧
      ∀ x : (univ : Set (unit B n).completion.space),
        (x : (unit B n).completion.space) ∈ (unit B n).completion.oldPart ↔
          (φ x : Fin n → ℝ) ∈ openDisk n := by
  classical
  have := (unit B n).completion.tower.finite_top
  let := Fintype.ofFinite (unit B n).completion.top
  have hup := completion_standardSpherePair (unit B n) ((unit B n).completion.incl b)
  have hdim : totalDim ((unit B n).completion.tower.dimSig ((unit B n).completion.incl b)) = n := by
    rw [completion_dimSig_incl, dimSig_unit]
    simp [totalDim]
  rw [hdim] at hup
  rw [unit_oldPart n b]
  exact exists_isPLChart_univ_of_isBot (unit_isBot_incl n b) hup

/-- **Wei Prop 3.34, the ambient cube** (`compact_ambient_cube`).  The realisation of the cubical
completion of a fibrewise open tower over a one-point base is a closed PL `n`-cube, and the chart
carries the old part exactly onto the open cube. -/
theorem exists_closedDisk [Finite B] [Subsingleton B] [Nonempty B] {n : ℕ} {F : PartOrd.{u}}
    (T : STower B n F) (hT : T.IsFibOpen) :
    ∃ φ : (univ : Set T.completion.space) ≃ₜ closedDisk n, IsPLChart univ (closedDisk n) φ ∧
      ∀ x : (univ : Set T.completion.space),
        (x : T.completion.space) ∈ T.completion.oldPart ↔ (φ x : Fin n → ℝ) ∈ openDisk n := by
  obtain ⟨b⟩ := ‹Nonempty B›
  have hq : T.IsEPCoarsening (unit B n) T.proj :=
    (isCoarsening_proj T).isEPCoarsening_of_isFibOpen hT
  obtain ⟨-, H, ⟨⟨hH, hH'⟩, -⟩, -, h, hhH, -, -, -, -⟩ := exists_realisation_invariance hq
  obtain ⟨φ, hφ, hφo⟩ := unit_exists_closedDisk n b
  have hS : (univ : Set (unit B n).completion.space) = H.symm ⁻¹' univ := preimage_univ.symm
  have hold (x : T.completion.space) :
      x ∈ T.completion.oldPart ↔ H x ∈ (unit B n).completion.oldPart := by
    refine ⟨fun hx => hhH ⟨x, hx⟩ ▸ (h ⟨x, hx⟩).2, fun hx => ?_⟩
    have e : H (h.symm ⟨H x, hx⟩ : T.completion.space) = H x := by
      rw [← hhH, Homeomorph.apply_symm_apply]
    rw [← H.injective e]
    exact (h.symm _).2
  refine ⟨(H.symm.sets hS).symm.trans φ,
    hφ.of_preimage H.symm hS hH' (by simpa using hH), fun x => ?_⟩
  rw [hold]
  exact hφo ((H.symm.sets hS).symm x)

end FCT.Truss.STower
