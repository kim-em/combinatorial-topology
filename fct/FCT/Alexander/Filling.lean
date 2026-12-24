module

public import FCT.Alexander.ConeExtension

/-!
# PL ball fillings and the ball-filling form of Alexander's theorem

Native statement of the target of PLAN §5.2 W3 (Wei, TT `SurfaceAlexanderInput.BallFilling`,
statement only; `docs/ReferenceResults.md` rows GE22 and AX1–AX10).

* `IsPLBallFilling n S B`: `S` is the frontier of `B ⊆ ℝⁿ`, and a bi-PL homeomorphism of `B` onto
  the closed sup-norm cube `closedDisk n` carries exactly `S` onto the cube boundary
  `diskBoundary n`.
* `BallFilling n`: every subset of `ℝⁿ` bi-PL homeomorphic to `diskBoundary n` has a PL ball
  filling. `BallFilling 3` is the ball-filling form of Alexander's theorem (Alexander 1924): a PL
  2-sphere in `ℝ³` bounds a PL 3-ball. `BallFilling 2` is the PL Jordan–Schoenflies theorem.

Proved here:

* the cube fills its boundary (`isPLBallFilling_closedDisk`);
* the **convex case**: the frontier of a PL convex body (for instance a bounded polyhedron around
  the origin, `isPLConvexBody_setOf_forall_le_one`) is filled by the body, for every bi-PL chart
  of the frontier onto the cube boundary (`IsPLConvexBody.isPLBallFilling`), by the radial
  extension of `FCT.Alexander.ConeExtension`;
* **coordinate transport**: fillings are carried by continuous affine automorphisms of `ℝⁿ`
  (`IsPLBallFilling.image`), and the hypothesis and conclusion of `BallFilling` are invariant
  under them (`PLHomeo.ofContinuousAffineEquiv`).

Wei's `PLHomeomorphism` asks each direction to be affine on the simplices of one finite
triangulation covering the domain. `PLHomeo` asks for an ambient Tau Ceti `IsPLOn` formula. Every
set in the statement is compact, and on compact domains the two notions are expected to agree (Tau
Ceti `IsPLOn.isPiecewiseAffineOn_of_isCompact` and `IsPLOn.exists_isSubdivision_eqOn` give the
main step); that comparison is not formalised here, so the native statement is an analogue of
Wei's, not a checked equivalent.
-/

@[expose] public section

open Set Topology

namespace FCT.Geometry

variable {n : ℕ}

/-! ### Fillings -/

/-- `B` is a **PL ball filling** of `S` in `ℝⁿ`: `S` is the frontier of `B`, and some bi-PL
homeomorphism of `B` onto the closed cube carries exactly `S` onto the cube boundary. -/
def IsPLBallFilling (n : ℕ) (S B : Set (Fin n → ℝ)) : Prop :=
  frontier B = S ∧ ∃ f : PLHomeo B (closedDisk n),
    ∀ x : B, (f.homeo x : Fin n → ℝ) ∈ diskBoundary n ↔ (x : Fin n → ℝ) ∈ S

/-- **Ball filling in `ℝⁿ`** (Wei's `BallFilling` for `n = 3`): every PL `(n-1)`-sphere in `ℝⁿ`,
given as a set bi-PL homeomorphic to the cube boundary, has a PL ball filling. -/
def BallFilling (n : ℕ) : Prop :=
  ∀ ⦃S : Set (Fin n → ℝ)⦄, Nonempty (PLHomeo S (diskBoundary n)) → ∃ B, IsPLBallFilling n S B

theorem IsPLBallFilling.frontier_eq {S B : Set (Fin n → ℝ)} (h : IsPLBallFilling n S B) :
    frontier B = S := h.1

theorem IsPLBallFilling.subset {S B : Set (Fin n → ℝ)} (h : IsPLBallFilling n S B) : S ⊆ B := by
  obtain ⟨f, -⟩ := h.2
  have hB : IsCompact B := by
    have := (isPLConvexBody_closedDisk n).isCompact
    have := isCompact_iff_compactSpace.1 this
    exact isCompact_iff_compactSpace.2 (Homeomorph.compactSpace f.homeo.symm)
  rw [← h.1]
  exact hB.isClosed.frontier_subset

/-- The cube fills its boundary. -/
theorem isPLBallFilling_closedDisk (n : ℕ) :
    IsPLBallFilling n (diskBoundary n) (closedDisk n) :=
  ⟨frontier_closedDisk n, PLHomeo.refl _, fun _ => Iff.rfl⟩

/-- **The convex case.** The frontier of a PL convex body is filled by the body, through the radial
extension of any bi-PL chart of the frontier onto the cube boundary. -/
theorem IsPLConvexBody.isPLBallFilling {C : Set (Fin n → ℝ)} (hC : IsPLConvexBody C)
    (φ : PLHomeo (frontier C) (diskBoundary n)) : IsPLBallFilling n (frontier C) C := by
  rw [← frontier_closedDisk] at φ
  obtain ⟨Φ, hΦ, -, -⟩ := hC.exists_plHomeo (isPLConvexBody_closedDisk n) φ
  refine ⟨rfl, Φ, fun x => ?_⟩
  rw [← frontier_closedDisk]
  exact hΦ x

/-- `BallFilling` holds for every PL sphere that is the frontier of a PL convex body. -/
theorem IsPLConvexBody.exists_isPLBallFilling {C : Set (Fin n → ℝ)} (hC : IsPLConvexBody C)
    (h : Nonempty (PLHomeo (frontier C) (diskBoundary n))) :
    ∃ B, IsPLBallFilling n (frontier C) B :=
  ⟨C, hC.isPLBallFilling h.some⟩

/-! ### Coordinate transport -/

section Transport

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A continuous affine equivalence restricts to a bi-PL homeomorphism of any subset onto its
image. -/
def PLHomeo.ofContinuousAffineEquiv (e : E ≃ᴬ[ℝ] F) (X : Set E) : PLHomeo X (e '' X) :=
  ⟨e.toHomeomorph.image X,
    ⟨⟨e, TauCeti.isPLOn_continuousAffineMap e.toContinuousAffineMap X, fun _ => rfl⟩,
      ⟨e.symm, TauCeti.isPLOn_continuousAffineMap e.symm.toContinuousAffineMap _, fun y => by
        obtain ⟨_, x, hx, rfl⟩ := y
        change e.symm (e x) = ((e.toHomeomorph.image X).symm ⟨e x, x, hx, rfl⟩ : E)
        rw [ContinuousAffineEquiv.symm_apply_apply]
        have := (e.toHomeomorph.image X).symm_apply_apply ⟨x, hx⟩
        exact (congrArg Subtype.val this).symm⟩⟩⟩

@[simp]
theorem PLHomeo.ofContinuousAffineEquiv_apply (e : E ≃ᴬ[ℝ] F) (X : Set E) (x : X) :
    ((PLHomeo.ofContinuousAffineEquiv e X).homeo x : F) = e x := rfl

end Transport

/-- **Coordinate transport.** A continuous affine automorphism of `ℝⁿ` carries fillings to
fillings. -/
theorem IsPLBallFilling.image {S B : Set (Fin n → ℝ)} (h : IsPLBallFilling n S B)
    (e : (Fin n → ℝ) ≃ᴬ[ℝ] (Fin n → ℝ)) : IsPLBallFilling n (e '' S) (e '' B) := by
  obtain ⟨hfr, f, hf⟩ := h
  refine ⟨?_, (PLHomeo.ofContinuousAffineEquiv e B).symm.trans f, fun y => ?_⟩
  · change frontier (e.toHomeomorph '' B) = e.toHomeomorph '' S
    rw [← e.toHomeomorph.image_frontier, hfr]
  · obtain ⟨_, x, hx, rfl⟩ := y
    have hy : (PLHomeo.ofContinuousAffineEquiv e B).homeo.symm ⟨e x, x, hx, rfl⟩ = ⟨x, hx⟩ :=
      (PLHomeo.ofContinuousAffineEquiv e B).homeo.symm_apply_apply ⟨x, hx⟩
    change (f.homeo ((PLHomeo.ofContinuousAffineEquiv e B).homeo.symm ⟨e x, x, hx, rfl⟩) :
      Fin n → ℝ) ∈ diskBoundary n ↔ e x ∈ e '' S
    rw [hy, hf ⟨x, hx⟩]
    exact (e.toHomeomorph.injective.mem_set_image).symm

/-- The hypothesis of `BallFilling` is invariant under affine automorphisms. -/
theorem nonempty_plHomeo_image_iff {S : Set (Fin n → ℝ)} (e : (Fin n → ℝ) ≃ᴬ[ℝ] (Fin n → ℝ))
    {T : Set (Fin n → ℝ)} :
    Nonempty (PLHomeo (e '' S) T) ↔ Nonempty (PLHomeo S T) :=
  ⟨fun ⟨φ⟩ => ⟨(PLHomeo.ofContinuousAffineEquiv e S).trans φ⟩,
    fun ⟨φ⟩ => ⟨(PLHomeo.ofContinuousAffineEquiv e S).symm.trans φ⟩⟩

end FCT.Geometry
