module

public import FCT.Geometry.ClosedLift
public import FCT.Geometry.Invariance
public import FCT.Truss.CoarseningTermination

/-!
# Coarsenings of fibrewise closed towers are realised (Wei Lemma 3.10, unconditional)

Every coarsening of fibrewise closed towers over a finite base is realised by a cell-carrying
bi-PL homeomorphism of order-complex realisations (`closedCoarseningRealised`, Wei's
`closed_tower`, statement only).  This discharges the geometric input `ClosedCoarseningRealised`
of `FCT.Geometry.Invariance`, so Wei's Lemma 3.10 holds for the cubical completions of every
endpoint-preserving coarsening over a finite base (`STower.exists_realisation_invariance`).

The proof is by induction on the tower.  At a step `snoc T p → snoc T' p'` over a lower
coarsening `a` realised by `H₀`, a common subdivision `r : R → E` linearises `H₀`
(`RealisedBy.exists_subdivision`: `A₁ : |Δ R| ≅ |Δ E|` and `H₀ ∘ A₁` are both linear).  Lifting
through the closed layer (`Bundle.exists_lift`) twice, once for the projection `r^* p → p` over
`A₁` and once for `r^* p → p → p'` over `H₀ ∘ A₁`, gives `K₁` and `K₂`; then `K₂ ∘ K₁⁻¹` realises
the top coarsening.
-/

@[expose] public section

open Set Topology FCT.Geometry

namespace FCT.Truss.STower

universe u

variable {B : PartOrd.{u}}

/-- **Coarsenings of fibrewise closed towers are realised** (Wei, `closed_tower`): over a finite
base, a coarsening `Fm` of fibrewise closed towers is realised by a cell-carrying bi-PL
homeomorphism of the realisations of the top total posets. -/
theorem realisedBy_of_isCoarsening [Finite B] : {n : ℕ} → {D D' : PartOrd.{u}} →
    (U : STower B n D) → (U' : STower B n D') → (Fm : D →o D') → U.IsFibClosed →
    U'.IsFibClosed → U.IsCoarsening U' Fm → ∃ H : OrdReal D ≃ₜ OrdReal D', RealisedBy Fm H
  | 0, _, _, base, base, Fm, _, _, h => by
    obtain rfl : Fm = OrderHom.id := h
    exact ⟨Homeomorph.refl _, realisedBy_refl⟩
  | _ + 1, _, _, @snoc _ _ E F T p, @snoc _ _ E' F' T' p', _, hU, hU', h => by
    classical
    obtain ⟨a, ha, c, rfl, hcc⟩ := h
    obtain ⟨H₀, hH₀⟩ := realisedBy_of_isCoarsening T T' a hU.1 hU'.1 ha
    have := T.finite_top
    have := T'.finite_top
    have := (snoc T p).finite_top
    have := (snoc T' p').finite_top
    obtain ⟨R, _, _, r, A₁, a₁, d, hA₁, hA₂, ha₁, hd⟩ := hH₀.exists_subdivision
    let := Fintype.ofFinite (Bundle.PullTotal p r)
    let := Fintype.ofFinite E
    let := Fintype.ofFinite E'
    let := Fintype.ofFinite F
    let := Fintype.ofFinite F'
    have hcP : ∀ x, ((p.pullback r).fibre x).IsClosed := fun x =>
      ((p.fibre (r x)).isClosed_ofOrderIso _).2 (hU.2 (r x))
    obtain ⟨K₁, hK₁, -⟩ := Bundle.exists_lift hcP hU.2 hA₁.2 ha₁
      (Bundle.isCoarsening_pullbackFst p r)
    obtain ⟨K₂, hK₂, -⟩ := Bundle.exists_lift (α := a.comp r) hcP hU'.2 hA₂.2 hd
      ((Bundle.isCoarsening_pullbackFst p r).comp hcc)
    refine ⟨K₁.symm.trans K₂, hK₁.1.symm.trans hK₂.1, fun x => ?_⟩
    have h1 := hK₁.2 (K₁.symm x)
    rw [Homeomorph.apply_symm_apply] at h1
    change OrdReal.leastVertex (K₂ (K₁.symm x)) = c.toFun (OrdReal.leastVertex x)
    rw [h1]
    exact hK₂.2 (K₁.symm x)

/-- **The geometric input of Lemma 3.10 holds**: `ClosedCoarseningRealised`. -/
theorem closedCoarseningRealised : Completion.ClosedCoarseningRealised.{u} :=
  fun U U' Fm hU hU' hco => realisedBy_of_isCoarsening U U' Fm hU hU' hco

variable {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {S : STower B n F'}

/-- **Wei's Lemma 3.10 for the cubical completions** (`docs/ReferenceResults.md` row GE1).  An
endpoint-preserving coarsening `q` of towers over a finite base gives a bi-PL homeomorphism of the
realisations of the completions.  It realises the completed cell map, carries every extended
marked image, and restricts to a bi-PL homeomorphism of the old parts carrying stratum images
along `q` and marked images. -/
theorem exists_realisation_invariance [Finite B] {q : F →o F'} (hq : T.IsEPCoarsening S q) :
    ∃ Fm : T.completion.top →o S.completion.top,
    ∃ H : T.completion.space ≃ₜ S.completion.space, RealisedBy Fm H ∧
      (∀ Q : Set F', H '' T.completion.extMarkedImage (q ⁻¹' Q) =
        S.completion.extMarkedImage Q) ∧
      ∃ h : T.completion.oldPart ≃ₜ S.completion.oldPart,
        (∀ x, (h x : S.completion.space) = H x) ∧
        IsPLOnCells H T.completion.oldPart ∧ IsPLOnCells H.symm S.completion.oldPart ∧
        (∀ x, Set.MapsTo H (T.completion.stratumImage x) (S.completion.stratumImage (q x))) ∧
        (∀ Q : Set F', h '' ((↑) ⁻¹' T.completion.markedImage (q ⁻¹' Q)) =
          (↑) ⁻¹' S.completion.markedImage Q) :=
  realisation_invariance closedCoarseningRealised hq

end FCT.Truss.STower
