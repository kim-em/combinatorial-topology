module

public import FCT.Geometry.ClosedRealisation
public import FCT.Geometry.MarkedPair

/-!
# Local flatness of realised marked sets is invariant under coarsening

The realised marked set of `Q` in a completion `c` is **flat** in dimensions `(r, s)`
(`Completion.IsFlatMarked c Q r s`) when it is locally flat in the old part at each of its
points.  This is the geometric clause of Wei's `IsTangle` (Definition 3.26).  The other clause is
the combinatorial CMD condition, row GE4.

By Lemma 3.10 (`STower.exists_realisation_invariance`), an endpoint-preserving coarsening `q`
gives a homeomorphism of realisations that is PL both ways on the old parts and carries the old
parts and the marked images onto each other.  Local flatness is invariant under such maps
(`FCT.Geometry.locallyFlatAt_iff_of_preimage`).  So the marked set of `q⁻¹ Q` is flat exactly
when the marked set of `Q` is (`STower.isFlatMarked_iff_of_isEPCoarsening`), and in particular
for the Boolean labellings of a strict label-preserving coarsening
(`STower.isFlatMarked_label_iff`).  This is the geometric half of Wei's Prop 3.29
(`tangle_coarsening_iff`).
-/

@[expose] public section

open Set Topology CategoryTheory FCT.Geometry

namespace FCT.Truss.STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ} {F : PartOrd.{u}} {T : STower B n F}

/-- The realised marked set of `Q` is **flat** in dimensions `(r, s)`: locally flat in the old
part at each of its points. -/
def IsFlatMarked (c : T.Completion) (Q : Set F) (r s : ℕ) : Prop :=
  ∀ p ∈ c.markedImage Q, LocallyFlatAt c.oldPart (c.markedImage Q) p r s

end FCT.Truss.STower.Completion

namespace FCT.Truss.STower

open STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F} {S : STower B n F'}

/-- **Flatness of realised marked sets is invariant under coarsening** (the geometric half of
Wei's Prop 3.29).  For an endpoint-preserving coarsening `q` over a finite base, the marked set of
`q⁻¹ Q` is flat in the completion of `T` exactly when the marked set of `Q` is flat in the
completion of `S`. -/
theorem isFlatMarked_iff_of_isEPCoarsening [Finite B] {q : F →o F'} (hq : T.IsEPCoarsening S q)
    (Q : Set F') (r s : ℕ) :
    T.completion.IsFlatMarked (q ⁻¹' Q) r s ↔ S.completion.IsFlatMarked Q r s := by
  obtain ⟨-, H, -, -, h, hh, hpl, hpl', -, hmark⟩ := exists_realisation_invariance hq
  have hX : T.completion.oldPart = H ⁻¹' S.completion.oldPart := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have := (h ⟨x, hx⟩).2
      rwa [hh] at this
    · have he : H (h.symm ⟨H x, hx⟩) = H x := by rw [← hh, h.apply_symm_apply]
      exact H.injective he ▸ (h.symm ⟨H x, hx⟩).2
  have hA : T.completion.markedImage (q ⁻¹' Q) = H ⁻¹' S.completion.markedImage Q := by
    ext x
    have hm := Set.ext_iff.mp (hmark Q)
    constructor
    · intro hx
      have hx' : x ∈ T.completion.oldPart := T.completion.markedImage_subset_oldPart _ hx
      have := (hm (h ⟨x, hx'⟩)).mp ⟨⟨x, hx'⟩, hx, rfl⟩
      rwa [mem_preimage, hh] at this
    · intro hx
      have hx' : x ∈ T.completion.oldPart := by
        rw [hX]; exact S.completion.markedImage_subset_oldPart _ hx
      obtain ⟨y, hy, hye⟩ := (hm (h ⟨x, hx'⟩)).mpr (by rw [mem_preimage, hh]; exact hx)
      rwa [h.injective hye] at hy
  constructor
  · intro hT p hp
    have hp' : H.symm p ∈ T.completion.markedImage (q ⁻¹' Q) := by
      rw [hA, mem_preimage, H.apply_symm_apply]; exact hp
    have := (locallyFlatAt_iff_of_preimage H hX hA hpl hpl').mp (hT _ hp')
    rwa [H.apply_symm_apply] at this
  · intro hS p hp
    refine (locallyFlatAt_iff_of_preimage H hX hA hpl hpl').mpr (hS _ ?_)
    rw [hA] at hp; exact hp

/-- **Flatness of realised Boolean markings is invariant under coarsening.**  For an
endpoint-preserving coarsening `q` over a finite base that carries the Boolean labelling `L` to
`L'` (`q ⋙ L' = L`), the marked set of `L` is flat exactly when that of `L'` is. -/
theorem isFlatMarked_label_iff [Finite B] {q : F →o F'} (hq : T.IsEPCoarsening S q)
    {L : F ⥤ Bool} {L' : F' ⥤ Bool} (hL : q.monotone.functor ⋙ L' = L) (r s : ℕ) :
    T.completion.IsFlatMarked (marked L) r s ↔ S.completion.IsFlatMarked (marked L') r s := by
  have hm : marked L = q ⁻¹' marked L' := by rw [← hL]; rfl
  rw [hm]
  exact isFlatMarked_iff_of_isEPCoarsening hq _ r s

end FCT.Truss.STower
