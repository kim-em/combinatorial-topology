module

public import FCT.Alexander.PetalTouch
public import FCT.Alexander.RimDisk

/-!
# Blocked relaxed thin pieces: flat moves and nested petals

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10). The relaxed petal
induction (`exists_isPLBallFilling_of_petalThin`, `FCT.Alexander.PetalRelax`) leaves the *blocked*
pieces (`PetalThinBlockedAt`): a relaxed thin piece with level data, a petal and a flat cap at the
level of the vertex `p`, in which the planar disk of every circle of the slice meets the piece in
more than its rim. This file splits the blocked case into two named Props and proves the
combinatorial part in between.

* **Flat moves** (`FlatCapMoveAt`, named Prop): a flat cap at the level of `p` that misses `p` is
  moved off the level, keeping all caps flat and the level data `L`, `P` of the slice, with one
  flat level cap fewer, and the piece bounds a ball if the moved piece does. Geometrically, the
  rim of such a cap is a cross polygon of the triangulation using no edge at `p`, so the sheet of
  the piece along the rim is a vertex-free stack on one side; compressing along the level disk of
  that stack at a nearby height off the window replaces the cap by a flat cap off the level.
* **Innermost circles when every flat level cap contains `p`**
  (`exists_free_or_innermost_petal`): then some circle is free (its planar disk meets the piece
  only in its rim), or some *petal* is innermost: no other circle of the slice enters its planar
  disk off its rim. An innermost circle missing `p` cannot be blocked: a flat level cap inside its
  disk would contain `p`. The planar input is `IsPreconnected.subset_of_level_disk`.
* **Nested petals** (`PetalNestedAt`, named Prop): the blocked pieces in which every flat level
  cap contains `p` and some petal is innermost. This is the remaining local gap of the blocked
  case: the planar disk of the petal contains flat caps through `p`, which touch its rim at `p`.
* **The reduction** (`petalThinBlockedAt_of_flatMove_of_nested`): strong induction on the number
  of flat level caps (`flatLevelCaps`) inside the outer induction on `thinPieceCount`: free
  circles are compressed (`exists_petalThin_free_step`), caps missing `p` are moved, and what is
  left is a nested petal.
* **Assembly** (`AlexanderSaddleNestReduction`): the rim-disk case, the touching rim case, and at
  the saddle vertices the flat moves and the nested petals for one radius, with
  `alexanderSaddleRimTouchReduction_of_nestReduction` and `ballFilling_three_of_saddleNestReduction`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-! ### Flat caps at the level of the vertex -/

/-- The caps of `𝓔` lying in the level of `p` (the flat level caps). -/
def flatLevelCaps (𝓔 : Set (Set (Fin 3 → ℝ))) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) :
    Set (Set (Fin 3 → ℝ)) :=
  {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}}

theorem levelCaps_eq_sUnion_flatLevelCaps (𝓔 : Set (Set (Fin 3 → ℝ))) :
    levelCaps 𝓔 ℓ p = ⋃₀ flatLevelCaps 𝓔 ℓ p :=
  rfl

/-- **Flat moves** (named Prop). Every flat cap `E` at the level of `p` with `p ∉ E`, in a relaxed
thin piece `S` with level data `L`, `P`, can be moved off the level: there is a relaxed thin piece
`S'` in the same slab `(a, b)` with the same level data `L`, `P`, fewer flat level caps, and `S`
bounds a PL ball if `S'` does. -/
def FlatCapMoveAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → p ∉ E →
    ∃ (H' : Finset ℝ) (c' d' : ℝ) (S' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' ∧
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L P ∧
      (flatLevelCaps 𝓔' ℓ p).ncard < (flatLevelCaps 𝓔 ℓ p).ncard ∧
      ((∃ B', IsPLBallFilling 3 S' B') → ∃ B, IsPLBallFilling 3 S B)

/-- **Nested petals** (named Prop). The blocked relaxed thin pieces (as in `PetalThinBlockedAt`)
in which, moreover, every flat cap at the level of `p` contains `p`, and some petal `l₀` is
innermost: its planar disk `D` meets every circle of the slice only in the rim of `D`. Since `l₀`
is blocked, `D` contains a flat level cap through `p`. -/
def PetalNestedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    (∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → p ∈ E) →
    (∃ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p}) →
    (∀ l ∈ L ∪ P, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = ℓ p} → chartRim Ψ = polygonSet l → E ∩ S ≠ chartRim Ψ) →
    (∃ l₀ ∈ P, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)),
      D ⊆ {x | ℓ x = ℓ p} ∧ chartRim Ψ = polygonSet l₀ ∧
      ∀ l ∈ L ∪ P, ∀ x ∈ polygonSet l, x ∈ D → x ∈ chartRim Ψ) →
    (∀ H' c' d' S' 𝓔' (L' P' : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' →
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L' P' →
      thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B') →
    ∃ B, IsPLBallFilling 3 S B

/-- The nested-petal Prop holds once Alexander's theorem does. -/
theorem petalNestedAt_of_ballFilling (hB : BallFilling 3) : PetalNestedAt K₀ ℓ p δ :=
  fun _ _ _ _ _ _ _ _ _ hI _ _ _ _ _ _ => hB hI.sphere

/-! ### Innermost circles -/

/-- **A preconnected set of a level meeting a planar disk of that level, and missing its rim, lies
in the disk.** The disk minus its rim is open in the level (`exists_ball_inter_level_subset`). -/
theorem IsPreconnected.subset_of_level_disk (hℓ : ℓ ≠ 0) {r : ℝ} {D E : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hE : IsPreconnected E)
    (hEl : E ⊆ {x | ℓ x = r}) (hrim : Disjoint E (chartRim Ψ)) {x : Fin 3 → ℝ} (hxE : x ∈ E)
    (hxD : x ∈ D) : E ⊆ D := by
  have hDc : IsClosed D := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  have hcl : ∀ y ∈ E, y ∈ D → y ∉ closure (E \ D) := by
    intro y hyE hyD hy
    have hyr : y ∉ chartRim Ψ := fun h => Set.disjoint_left.1 hrim hyE h
    obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset hℓ Ψ hD hyD hyr
    obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.1 hy ε hε
    exact hz.2 (hball ⟨by rw [Metric.mem_ball, dist_comm]; exact hzy, hEl hz.1⟩)
  have hcov : E ⊆ D ∪ closure (E \ D) := fun y hy => by
    by_cases h : y ∈ D
    · exact Or.inl h
    · exact Or.inr (subset_closure ⟨hy, h⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hE D (closure (E \ D)) hDc
      isClosed_closure hcov
      (eq_empty_of_forall_notMem fun y ⟨hyE, hyD, hyc⟩ => hcl y hyE hyD hyc) with h | h
  · exact h
  · exact absurd (h hxE) (hcl x hxE hxD)

/-- **Free or innermost petal.** Let `S` have level data `L`, `P` at the level of `p` with at least
one petal, and suppose every flat cap at that level contains `p`. Then some circle of the slice
has a planar disk meeting `S` exactly in its rim, or some petal `l₀` has a planar disk `D` meeting
every circle of the slice only in the rim of `D`.

Proof: among the circles whose planar disk does not contain `p` off its rim (the petals and the
circles not around `p`), take an innermost one (`exists_innermost_level_touching`). If it is a
petal we are done. Otherwise it misses `p`, so `p` is not in its disk; a point of `S` in the disk
off the rim lies in no other circle (innermost) and is not `p`, so it lies in a flat level cap
`E`. But `E` misses the rim (the circles meet the caps in at most `p`) and is preconnected, so
`E` lies in the disk (`IsPreconnected.subset_of_level_disk`), and so does `p ∈ E`, a
contradiction. So the circle is free. -/
theorem exists_free_or_innermost_petal (hℓ : ℓ ≠ 0) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hcaps : IsPetalCapFamily ℓ H p S 𝓔)
    {L P : Finset (List (Fin 3 → ℝ))} (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P)
    (hP : P.Nonempty) (hall : ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → p ∈ E) :
    (∃ l ∈ L ∪ P, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = ℓ p} ∧ chartRim Ψ = polygonSet l ∧ E ∩ S = chartRim Ψ) ∨
    ∃ l₀ ∈ P, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)),
      D ⊆ {x | ℓ x = ℓ p} ∧ chartRim Ψ = polygonSet l₀ ∧
      ∀ l ∈ L ∪ P, ∀ x ∈ polygonSet l, x ∈ D → x ∈ chartRim Ψ := by
  classical
  have hdisk : ∀ l : (L ∪ P : Finset (List (Fin 3 → ℝ))), ∃ D, (polygonSet l.1 ⊆ D ∧
      D ⊆ {x | ℓ x = ℓ p}) ∧ ∃ Ψ : PLHomeo D (closedDisk 2), chartRim Ψ = polygonSet l.1 := by
    rintro ⟨l, hl⟩
    obtain ⟨-, D, hγD, hDl, Ψ, hΨ⟩ :=
      (hD.simple l hl).exists_isPLDisk_of_level hℓ (hD.polygonSet_subset_level hl)
    refine ⟨D, ⟨hγD, hDl⟩, Ψ, ?_⟩
    ext x
    exact ⟨fun ⟨hx, h⟩ => (hΨ ⟨x, hx⟩).1 h, fun hx => ⟨hγD hx, (hΨ ⟨x, hγD hx⟩).2 hx⟩⟩
  choose D hDD Ψ hΨ using hdisk
  have htouch : ∀ i ∈ (Finset.univ : Finset (L ∪ P : Finset (List (Fin 3 → ℝ)))),
      ∀ j ∈ (Finset.univ : Finset (L ∪ P : Finset (List (Fin 3 → ℝ)))), i ≠ j →
        chartRim (Ψ i) ∩ chartRim (Ψ j) ⊆ {p} := by
    intro i _ j _ hij x ⟨hxi, hxj⟩
    rw [hΨ] at hxi hxj
    exact hD.touch i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) ⟨hxi, hxj⟩
  obtain ⟨l₀, hl₀⟩ := hP
  have hl₀' : l₀ ∈ L ∪ P := Finset.mem_union_right _ hl₀
  have hs : ∃ i ∈ (Finset.univ : Finset (L ∪ P : Finset (List (Fin 3 → ℝ)))),
      p ∈ D i → p ∈ chartRim (Ψ i) :=
    ⟨⟨l₀, hl₀'⟩, Finset.mem_univ _, fun _ => by rw [hΨ]; exact (hD.petals l₀ hl₀).2⟩
  obtain ⟨i, -, hpi, hi⟩ := exists_innermost_level_touching hℓ Finset.univ Ψ
    (fun i _ => (hDD i).2) rfl htouch hs
  -- the innermost property, for the circles themselves
  have hin : ∀ l ∈ L ∪ P, ∀ x ∈ polygonSet l, x ∈ D i → x ∈ chartRim (Ψ i) := by
    intro l hl x hxl hxD
    by_cases hli : (⟨l, hl⟩ : (L ∪ P : Finset (List (Fin 3 → ℝ)))) = i
    · rw [← hli, hΨ]; exact hxl
    · exact hi ⟨l, hl⟩ (Finset.mem_univ _) hli x (by rw [hΨ]; exact hxl) hxD
  by_cases hiP : i.1 ∈ P
  · exact Or.inr ⟨i.1, hiP, D i, Ψ i, (hDD i).2, hΨ i, hin⟩
  -- the innermost circle misses `p`, so it is free
  have hiL : i.1 ∈ L := (Finset.mem_union.1 i.2).resolve_right hiP
  have hpl : p ∉ polygonSet i.1 := (hD.polygons i.1 hiL).2
  have hpD : p ∉ D i := fun h => hpl (hΨ i ▸ hpi h)
  refine Or.inl ⟨i.1, i.2, D i, Ψ i, (hDD i).2, hΨ i, Subset.antisymm ?_ fun x hx =>
    ⟨chartRim_subset _ hx, hD.subset i.1 i.2 (hΨ i ▸ hx)⟩⟩
  rintro x ⟨hxD, hxS⟩
  have hx : x ∈ insert p (levelCaps 𝓔 ℓ p ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) :=
    by rw [hD.slice]; exact Or.inr ⟨hxS, (hDD i).2 hxD⟩
  rcases hx with rfl | hxA | hx | hx
  · exact absurd hxD hpD
  · obtain ⟨E, ⟨hE𝓔, hEl⟩, hxE⟩ := hxA
    obtain ⟨ΨE⟩ := hcaps.disk E hE𝓔
    have hEA : E ⊆ levelCaps 𝓔 ℓ p := fun y hy => ⟨E, ⟨hE𝓔, hEl⟩, hy⟩
    have hErim : Disjoint E (chartRim (Ψ i)) := by
      rw [hΨ]
      refine Set.disjoint_left.2 fun y hyE hyl => hpl ?_
      have hy := hD.inter_caps i.1 i.2 ⟨hyl, hEA hyE⟩
      rw [mem_singleton_iff] at hy
      exact hy ▸ hyl
    have hED := IsPreconnected.subset_of_level_disk hℓ (Ψ i) (hDD i).2
      ΨE.isPreconnected_of_closedDisk hEl hErim hxE hxD
    exact absurd (hED (hall E hE𝓔 hEl)) hpD
  · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
    exact hin l (Finset.mem_union_left _ hl) x hxl hxD
  · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
    exact hin l (Finset.mem_union_right _ hl) x hxl hxD

/-! ### The reduction of the blocked case -/

/-- **The blocked relaxed thin pieces from flat moves and nested petals.** Fix the blocked piece
`S` with level data `L`, `P` and the inductive hypothesis below `thinPieceCount S`. By strong
induction on the number of flat level caps, every relaxed thin piece in the same slab with the same
level data `L`, `P` bounds a ball:
* a free circle is compressed (`exists_petalThin_free_step`), and both pieces have a smaller
  `thinPieceCount`;
* otherwise, without a flat level cap the innermost disk would be free
  (`exists_innermost_vertex_slice_disk`), so there is one; a flat level cap missing `p` is moved
  (`FlatCapMoveAt`), which keeps `L`, `P`, hence `thinPieceCount`;
* otherwise every flat level cap contains `p`, so the innermost circle is a petal
  (`exists_free_or_innermost_petal`), and `PetalNestedAt` applies. -/
theorem petalThinBlockedAt_of_flatMove_of_nested (hℓ : ℓ ≠ 0) (hmove : FlatCapMoveAt K₀ ℓ p δ)
    (hnest : PetalNestedAt K₀ ℓ p δ) : PetalThinBlockedAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD hP _ _ ih
  suffices h : ∀ m : ℕ, ∀ (H' : Finset ℝ) (c' d' : ℝ) (S' : Set (Fin 3 → ℝ))
      (𝓔' : Set (Set (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' →
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L P → (flatLevelCaps 𝓔' ℓ p).ncard = m →
      ∃ B, IsPLBallFilling 3 S' B from h _ H c d S 𝓔 hI hD rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro H' c' d' S' 𝓔' hI' hD' hm
    have hcount : thinPieceCount S' 𝓔' ℓ p = thinPieceCount S 𝓔 ℓ p := by
      rw [thinPieceCount, hD'.levelPieceCount_eq, thinPieceCount, hD.levelPieceCount_eq]
    have ih' : ∀ H'' c'' d'' S'' 𝓔'' (L'' P'' : Finset (List (Fin 3 → ℝ))),
        IsPetalThinInput K₀ ℓ p δ H'' a b c'' d'' S'' 𝓔'' →
        IsVertexLevelData S'' (levelCaps 𝓔'' ℓ p) ℓ p L'' P'' →
        thinPieceCount S'' 𝓔'' ℓ p < thinPieceCount S' 𝓔' ℓ p →
        ∃ B'', IsPLBallFilling 3 S'' B'' :=
      fun H'' c'' d'' S'' 𝓔'' L'' P'' hI'' hD'' hlt =>
        ih H'' c'' d'' S'' 𝓔'' L'' P'' hI'' hD'' (lt_of_lt_of_eq hlt hcount)
    -- a free circle
    by_cases hfr : ∃ l ∈ L ∪ P, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
        E ⊆ {x | ℓ x = ℓ p} ∧ chartRim Ψ = polygonSet l ∧ E ∩ S' = chartRim Ψ
    · obtain ⟨l₀, hl₀, E, Ψ, hE, hrim, hES⟩ := hfr
      obtain ⟨D₁, D₂, 𝓔₁, 𝓔₂, L₁, P₁, L₂, P₂, hI₁, hD₁, hI₂, hD₂, hlt₁, hlt₂, hball⟩ :=
        exists_petalThin_free_step hℓ hI' hD' hl₀ Ψ hE hrim hES
      exact hball (ih' _ _ _ _ _ _ _ hI₁ hD₁ hlt₁) (ih' _ _ _ _ _ _ _ hI₂ hD₂ hlt₂)
    push Not at hfr
    -- a flat level cap missing `p`
    by_cases hmiss : ∃ E ∈ 𝓔', E ⊆ {x | ℓ x = ℓ p} ∧ p ∉ E
    · obtain ⟨E, hE𝓔, hEl, hpE⟩ := hmiss
      obtain ⟨H'', c'', d'', S'', 𝓔'', hI'', hD'', hlt, himp⟩ :=
        hmove H' a b c' d' S' 𝓔' L P hI' hD' E hE𝓔 hEl hpE
      exact himp (ihm _ (lt_of_lt_of_eq hlt hm) H'' c'' d'' S'' 𝓔'' hI'' hD'' rfl)
    push Not at hmiss
    -- there is a flat level cap: otherwise the innermost disk is free
    have hcap : ∃ E ∈ 𝓔', E ⊆ {x | ℓ x = ℓ p} := by
      by_contra hno
      push Not at hno
      have hA : levelCaps 𝓔' ℓ p = ∅ := levelCaps_eq_empty hno
      have hslice0 := hD'.slice
      rw [hA] at hslice0
      obtain ⟨l, hl⟩ := hP
      have hpS : p ∈ S' := hD'.subset l (Finset.mem_union_right _ hl) (hD'.petals l hl).2
      have hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) =
          S' ∩ {x | ℓ x = ℓ p} := by
        rwa [empty_union, insert_eq_of_mem (show p ∈ S' ∩ {x | ℓ x = ℓ p} from ⟨hpS, rfl⟩)]
          at hslice0
      obtain ⟨E, Ψ, hE, hES, l₀, hl₀, hrim⟩ := exists_innermost_vertex_slice_disk hℓ rfl
        hD'.polygons hD'.petals hD'.pairwiseDisjoint hD'.disjoint_petals hD'.petals_inter hslice
        ⟨l, hl⟩
      exact hfr l₀ hl₀ E Ψ hE hrim hES
    -- every flat level cap contains `p`: an innermost petal
    rcases exists_free_or_innermost_petal hℓ hI'.caps hD' hP hmiss with hfree | hin
    · obtain ⟨l, hl, E, Ψ, hE, hrim, hES⟩ := hfree
      exact absurd hES (hfr l hl E Ψ hE hrim)
    · exact hnest H' a b c' d' S' 𝓔' L P hI' hD' hmiss hcap hfr hin ih'

/-! ### Assembly -/

/-- **The nested-petal reduction**: the rim-disk case (`RimDiskFillingZero`), the touching rim case
(`RimTouchFillingZero`), and at every saddle vertex the flat moves and the nested petals, for one
radius. -/
def AlexanderSaddleNestReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, FlatCapMoveAt K₀ ℓ p δ ∧ PetalNestedAt K₀ ℓ p δ

/-- The nested-petal reduction gives the rim-touch reduction. -/
theorem alexanderSaddleRimTouchReduction_of_nestReduction (h : AlexanderSaddleNestReduction) :
    AlexanderSaddleRimTouchReduction :=
  ⟨rimCapFillingZero_of_rimDiskFilling h.1, h.2.1, fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
    obtain ⟨δ, hδ, hm, hn⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
    exact ⟨δ, hδ, petalThinBlockedAt_of_flatMove_of_nested hℓ hm hn⟩⟩

/-- **Alexander's theorem from the nested-petal reduction.** -/
theorem ballFilling_three_of_saddleNestReduction (h : AlexanderSaddleNestReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleRimTouchReduction (alexanderSaddleRimTouchReduction_of_nestReduction h)

end FCT.Geometry
