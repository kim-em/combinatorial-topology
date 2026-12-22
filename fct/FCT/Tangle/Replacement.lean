module

public import FCT.Tangle.RelativeFraming

/-!
# Replacements of relative framings (Wei's thesis Def 6.1)

A **replacement** of a relative framing `H` (`FCT.Tangle.RelativeFraming`) is a relative framing
of the same embedded marking `M`, with the same collar and side framings, on another tower `T'` with
its own boundary data `P'` (TT `Replacement.lean`: `Replacement`, `endPoint`, `wallPoint`,
`replacementComparison` and its lemmas; statements only).  The two charts compose to a bi-PL
homeomorphism of the two realisations, `replacementComparison H G`, which

* carries the realised marked set onto the realised marked set (`replacementComparison_marked`);
* matches the end identifications and the wall charts (`replacementComparison_end`,
  `replacementComparison_wall`);
* is the identity for `H` itself, and is compatible with inverses and composites
  (`replacementComparison_self`, `_symm`, `_trans`);
* identifies the realised new parts and the marked boundaries (`replacementComparison_boundary`,
  `replacementComparison_markedBoundary`), because the new part is covered by the end faces and
  the lateral wall (`LSTower.spanned_compl_range_incl`).

Before it, `RelativeFraming.boundary_determined` (W `boundary_determined`): two relative framings
with the same boundary data agree on the whole realised new part, and in particular on the marked
boundary (`marked_boundary_determined`).
-/

@[expose] public section

namespace FCT.Truss.LSTower

open Set CategoryTheory FCT.Geometry STower STower.Completion

variable {n m : ℕ} {D : Cat.{0, 0}} {K : Zig.Boundary n D} {a b : D}
  {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {T T' T'' : LSTower pointPoset.{0} (1 + n) Bool}
  {N bN A B Dw : Set E} {Nc bNc A₀ W B₁ : Set F} {Mark₀ Mark₁ : Set E}
  {collar : CollarModel N bN A B Dw Nc bNc A₀ W B₁}
  {sides : ∀ e, (sideTower K a b e).NormalizedFramingOn m (select A B e) (select Mark₀ Mark₁ e)}
  {M M' : Set F}

/-! ### Points of the prescribed boundary -/

/-- An end point, presented in the whole realisation (W `endPoint`). -/
def BoundaryData.endPoint (P : BoundaryData K a b T Dw) (e : FrameEnd)
    (x : (univ : Set (sideTower K a b e).tower.completion.space)) :
    (univ : Set T.tower.completion.space) :=
  ⟨(P.endChart e).chart x, mem_univ _⟩

/-- A point of the wall `Dw × [0, 1]`, presented in the whole realisation (W `wallPoint`). -/
def BoundaryData.wallPoint (P : BoundaryData K a b T Dw) (q : Dw ×ˢ Icc (0 : ℝ) 1) :
    (univ : Set T.tower.completion.space) :=
  ⟨P.wallChart q, mem_univ _⟩

/-- Every point of the realised new part is an end point or a wall point. -/
theorem BoundaryData.exists_of_mem_new (P : BoundaryData K a b T Dw)
    {x : (univ : Set T.tower.completion.space)}
    (hx : (x : T.tower.completion.space) ∈ spanned (range T.tower.completion.incl)ᶜ) :
    (∃ e y, P.endPoint e y = x) ∨ ∃ q, P.wallPoint q = x := by
  rw [T.spanned_compl_range_incl (by omega) P.isFibOpen] at hx
  rcases hx with (h | h) | h
  · obtain ⟨y, hy⟩ := (P.endChart .lower).chart.surjective ⟨x, h⟩
    have h' := congrArg Subtype.val hy
    exact Or.inl ⟨.lower, y, Subtype.ext h'⟩
  · obtain ⟨y, hy⟩ := (P.endChart .upper).chart.surjective ⟨x, h⟩
    have h' := congrArg Subtype.val hy
    exact Or.inl ⟨.upper, y, Subtype.ext h'⟩
  · obtain ⟨q, hq⟩ := P.wallChart.surjective ⟨x, h⟩
    have h' := congrArg Subtype.val hq
    exact Or.inr ⟨q, Subtype.ext h'⟩

/-- End points and wall points are new. -/
theorem BoundaryData.endPoint_mem_new (P : BoundaryData K a b T Dw) (e : FrameEnd) (y) :
    ((P.endPoint e y : (univ : Set T.tower.completion.space)) : T.tower.completion.space) ∈
      spanned (range T.tower.completion.incl)ᶜ := by
  rw [T.spanned_compl_range_incl (by omega) P.isFibOpen]
  rcases e with _ | _
  · exact Or.inl (Or.inl ((P.endChart .lower).chart y).2)
  · exact Or.inl (Or.inr ((P.endChart .upper).chart y).2)

theorem BoundaryData.wallPoint_mem_new (P : BoundaryData K a b T Dw) (q) :
    ((P.wallPoint q : (univ : Set T.tower.completion.space)) : T.tower.completion.space) ∈
      spanned (range T.tower.completion.incl)ᶜ := by
  rw [T.spanned_compl_range_incl (by omega) P.isFibOpen]
  exact Or.inr (P.wallChart q).2

variable {P : BoundaryData K a b T Dw} {P' : BoundaryData K a b T' Dw}
  {P'' : BoundaryData K a b T'' Dw}

/-- **Two relative framings with the same boundary data agree on the realised new part** (W
`boundary_determined`). -/
theorem RelativeFraming.boundary_determined (H : RelativeFraming P collar sides M)
    (G : RelativeFraming P collar sides M') (x : (univ : Set T.tower.completion.space))
    (hx : (x : T.tower.completion.space) ∈ spanned (range T.tower.completion.incl)ᶜ) :
    (H.chart x : F) = G.chart x := by
  rcases P.exists_of_mem_new hx with ⟨e, y, rfl⟩ | ⟨q, rfl⟩
  · exact (H.end_agreement e y).trans (G.end_agreement e y).symm
  · exact (H.wall_agreement q).trans (G.wall_agreement q).symm

/-- In particular they agree on the marked boundary (W `marked_boundary_determined`). -/
theorem RelativeFraming.marked_boundary_determined (H : RelativeFraming P collar sides M)
    (G : RelativeFraming P collar sides M') (x : (univ : Set T.tower.completion.space))
    (hx : (x : T.tower.completion.space) ∈ T.markedBoundary) :
    (H.chart x : F) = G.chart x :=
  H.boundary_determined G x (by rw [markedBoundary_eq] at hx; exact hx.2)

/-! ### Replacements -/

/-- A **replacement** of a relative framing `H` with boundary data `P'` (W `Replacement`): a second
relative framing of the same marking, with the same collar and side framings. -/
abbrev Replacement (_H : RelativeFraming P collar sides M) (P' : BoundaryData K a b T' Dw) :=
  RelativeFraming P' collar sides M

/-- **The comparison of a relative framing with a replacement** (W `replacementComparison`): the
chart of `H` followed by the inverse chart of `G`. -/
noncomputable def replacementComparison (H : RelativeFraming P collar sides M) (G : Replacement H P') :
    (univ : Set T.tower.completion.space) ≃ₜ (univ : Set T'.tower.completion.space) :=
  H.chart.trans G.chart.symm

/-- The comparison is bi-PL. -/
theorem isPLRealEquiv_replacementComparison (H : RelativeFraming P collar sides M)
    (G : Replacement H P') : IsPLRealEquiv (replacementComparison H G) :=
  H.isPLChart.trans_symm G.isPLChart

/-- **The comparison carries the realised marked set onto the realised marked set** (W
`replacementComparison_marked`). -/
theorem replacementComparison_marked (H : RelativeFraming P collar sides M) (G : Replacement H P')
    (x : (univ : Set T.tower.completion.space)) :
    (x : T.tower.completion.space) ∈ T.tower.completion.extMarkedImage (marked T.label) ↔
      (replacementComparison H G x : T'.tower.completion.space) ∈
        T'.tower.completion.extMarkedImage (marked T'.label) := by
  have hm := G.marks (G.chart.symm (H.chart x))
  rw [G.chart.apply_symm_apply] at hm
  exact (H.marks x).trans hm.symm

/-- **The comparison matches the end identifications** (W `replacementComparison_end`). -/
theorem replacementComparison_end (H : RelativeFraming P collar sides M) (G : Replacement H P')
    (e : FrameEnd) (y : (univ : Set (sideTower K a b e).tower.completion.space)) :
    replacementComparison H G (P.endPoint e y) = P'.endPoint e y := by
  apply G.chart.injective
  apply Subtype.ext
  change (G.chart (G.chart.symm (H.chart (P.endPoint e y))) : F) = _
  rw [G.chart.apply_symm_apply]
  exact (H.end_agreement e y).trans (G.end_agreement e y).symm

/-- **The comparison matches the wall charts** (W `replacementComparison_wall`). -/
theorem replacementComparison_wall (H : RelativeFraming P collar sides M) (G : Replacement H P')
    (q : Dw ×ˢ Icc (0 : ℝ) 1) :
    replacementComparison H G (P.wallPoint q) = P'.wallPoint q := by
  apply G.chart.injective
  apply Subtype.ext
  change (G.chart (G.chart.symm (H.chart (P.wallPoint q))) : F) = _
  rw [G.chart.apply_symm_apply]
  exact (H.wall_agreement q).trans (G.wall_agreement q).symm

@[simp] theorem replacementComparison_self (H : RelativeFraming P collar sides M) :
    replacementComparison H H = Homeomorph.refl _ :=
  Homeomorph.ext fun x => H.chart.symm_apply_apply x

theorem replacementComparison_symm (H : RelativeFraming P collar sides M) (G : Replacement H P') :
    (replacementComparison H G).symm = replacementComparison G H :=
  Homeomorph.ext fun _ => rfl

theorem replacementComparison_trans (H : RelativeFraming P collar sides M) (G : Replacement H P')
    (Q : Replacement H P'') :
    (replacementComparison H G).trans (replacementComparison G Q) = replacementComparison H Q :=
  Homeomorph.ext fun x => by
    change Q.chart.symm (G.chart (G.chart.symm (H.chart x))) = Q.chart.symm (H.chart x)
    rw [G.chart.apply_symm_apply]

/-- The comparison carries the realised new part into the realised new part. -/
private theorem boundary_forward (H : RelativeFraming P collar sides M) (G : Replacement H P')
    (x : (univ : Set T.tower.completion.space))
    (hx : (x : T.tower.completion.space) ∈ spanned (range T.tower.completion.incl)ᶜ) :
    (replacementComparison H G x : T'.tower.completion.space) ∈
      spanned (range T'.tower.completion.incl)ᶜ := by
  rcases P.exists_of_mem_new hx with ⟨e, y, rfl⟩ | ⟨q, rfl⟩
  · rw [replacementComparison_end]; exact P'.endPoint_mem_new e y
  · rw [replacementComparison_wall]; exact P'.wallPoint_mem_new q

/-- **The comparison identifies the realised new parts** (W `replacementComparison_boundary`). -/
theorem replacementComparison_boundary (H : RelativeFraming P collar sides M)
    (G : Replacement H P') (x : (univ : Set T.tower.completion.space)) :
    (x : T.tower.completion.space) ∈ spanned (range T.tower.completion.incl)ᶜ ↔
      (replacementComparison H G x : T'.tower.completion.space) ∈
        spanned (range T'.tower.completion.incl)ᶜ := by
  refine ⟨boundary_forward H G x, fun hx => ?_⟩
  have h := boundary_forward (P := P') (P' := P) G H _ hx
  rwa [← replacementComparison_symm H G, Homeomorph.symm_apply_apply] at h

/-- **The comparison identifies the marked boundaries** (W
`replacementComparison_marked_boundary`). -/
theorem replacementComparison_markedBoundary (H : RelativeFraming P collar sides M)
    (G : Replacement H P') (x : (univ : Set T.tower.completion.space)) :
    (x : T.tower.completion.space) ∈ T.markedBoundary ↔
      (replacementComparison H G x : T'.tower.completion.space) ∈ T'.markedBoundary := by
  rw [markedBoundary_eq, markedBoundary_eq]
  exact and_congr (replacementComparison_marked H G x) (replacementComparison_boundary H G x)

end FCT.Truss.LSTower
