module

public import FCT.Alexander.CapPushFun
public import FCT.Alexander.SaddleRelax

/-!
# Cone caps in the relaxed petal induction

Step S2 of the saddle vertex model of the native Alexander theorem (PLAN §5.2 W3, step 10),
the cone-cap form of the relaxed petal induction of `FCT.Alexander.PetalRelax`. There, a
compression at the level of the vertex `p` leaves a flat cap at that level, which may block the
next compression (`PetalThinBlockedAt`) and may touch other caps at `p`
(`PetalThinTouchFreeAt`). Here every flat cap at the level of `p` is pushed off the level as soon
as it is there, by the cone-cap push of `FCT.Alexander.CapPush`, so neither case arises.

* **A PL disk minus a point** is preconnected and dense in the disk
  (`isPreconnected_closedDisk_two_sdiff`, `PLHomeo.isPreconnected_puncture_closedDisk`,
  `PLHomeo.subset_closure_puncture_closedDisk`); a PL disk covered by two closed sets meeting on
  it in at most one point lies in one of them (`PLHomeo.subset_or_subset_of_puncture_closedDisk`).
* **Cone cap families** (`IsConeCapFamily`): PL disks of `S` on one side of the level of `p`,
  meeting the level, each other and the flat caps in at most `p`. **Thin pieces with cone caps**
  (`IsConeThinInput`): `IsPetalThinInput` with cone caps in the window `(c, d)`, covered by `|K₀|`
  and the caps of both kinds. Without cone caps they are the relaxed thin pieces.
* **Compression with cone caps** (`IsConeCapFamily.compress`, `IsConeCapFamily.subset_or_subset`,
  **`exists_coneThin_free_step`**): each cone cap meets the rim of the compressing disk in at most
  `p`, so it lies on one side. **The innermost disk** (`exists_coneThin_free_disk`): without flat
  caps at the level, the cone caps only add `p` to the slice.
* **The push step** (**`ConeCapPushAt`**, a named Prop): `PetalCapPushAt` for thin pieces with
  cone caps, the collar also meeting every cone cap in at most `p`. It contains `PetalCapPushAt`
  (`petalCapPushAt_of_coneCapPushAt`) and follows from the collar form `ConeCapCollarAt`
  (`coneCapPushAt_of_collarAt`, as in `FCT.Alexander.CapPushFun`).
  **`IsConeThinInput.exists_push`**: one flat cap at the level becomes a cone cap, with the same
  circles and the same ball-filling question. `PetalCapPushAt` alone does not suffice: its pieces
  are covered by `|K₀|` and flat caps, and after the first push they are not.
* **The induction** (**`exists_isPLBallFilling_of_coneThin`**): from the petal-free Prop
  `ConeThinFreeAt` (no flat cap at the level) and `ConeCapPushAt`. Hence `PetalThinBlockedAt`
  (`petalThinBlockedAt_of_coneThin`), and the thin pieces without caps at the vertex level from
  `ThinPiecePetalFreeAt`, **`ConeCapPetalFreeAt`** (petal-free, at least one cone cap) and
  `ConeCapPushAt` (`alexanderThinOffLevelAt_of_cone`).
* **The bridge** (**`AlexanderSaddleConeReduction`**, **`ballFilling_three_of_saddleConeReduction`**):
  at the saddle vertices, `ThinPieceCoreAt`, `ConeCapPetalFreeAt` and `ConeCapPushAt` (or
  `ConeCapCollarAt`, `ballFilling_three_of_saddleConeCollarReduction`) give Alexander's theorem.
  Neither `PetalThinTouchFreeAt` nor `PetalThinBlockedAt` is used.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### A PL disk minus a point -/

section PuncturedDisk

/-- **The square minus a point is preconnected.** Two corners `κ₁ κ₂` on the edge
`{w 1 = s}` missing the point `z` serve as hubs: every other point sees one of them along a
segment missing `z`. -/
theorem isPreconnected_closedDisk_two_sdiff (z : Fin 2 → ℝ) :
    IsPreconnected (closedDisk 2 \ {z}) := by
  set s : ℝ := if z 1 ≤ 0 then 1 else -1 with hs
  have hzs : z 1 ≠ s := by
    rw [hs]; split_ifs with h
    · linarith
    · push Not at h; linarith
  have hs1 : |s| ≤ 1 := by rw [hs]; split_ifs <;> simp
  set κ₁ : Fin 2 → ℝ := ![-1, s]
  set κ₂ : Fin 2 → ℝ := ![1, s]
  have hmem : ∀ w : Fin 2 → ℝ, |w 0| ≤ 1 → |w 1| ≤ 1 → w ∈ closedDisk 2 := fun w h0 h1 => by
    change w ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using h0
    · simpa [Real.norm_eq_abs] using h1
  have hκ₁ : κ₁ ∈ closedDisk 2 := hmem _ (by simp [κ₁]) (by simpa [κ₁] using hs1)
  have hκ₂ : κ₂ ∈ closedDisk 2 := hmem _ (by simp [κ₂]) (by simpa [κ₂] using hs1)
  have hconv : Convex ℝ (closedDisk 2) := convex_closedBall _ _
  -- the edge misses `z`
  have hedge : segment ℝ κ₁ κ₂ ⊆ closedDisk 2 \ {z} := by
    intro w hw
    refine ⟨hconv.segment_subset hκ₁ hκ₂ hw, fun hwz => hzs ?_⟩
    obtain ⟨a, b, -, -, hab, rfl⟩ := hw
    have := congrFun hwz 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, κ₁, κ₂, Matrix.cons_val_one,
      Matrix.cons_val_zero] at this
    rw [← this]
    linear_combination s * hab
  -- every point sees one of the corners
  have hsee : ∀ y ∈ closedDisk 2 \ {z}, z ∉ segment ℝ y κ₁ ∨ z ∉ segment ℝ y κ₂ := by
    rintro y ⟨-, hyz⟩
    by_contra h
    push Not at h
    obtain ⟨⟨a, b, ha, hb, hab, h₁⟩, ⟨a', b', ha', hb', hab', h₂⟩⟩ := h
    have e0 := congrFun h₁ 0
    have e1 := congrFun h₁ 1
    have f0 := congrFun h₂ 0
    have f1 := congrFun h₂ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, κ₁, κ₂, Matrix.cons_val_one,
      Matrix.cons_val_zero] at e0 e1 f0 f1
    by_cases hbb : b = b'
    · subst hbb
      have haa : a' = a := by linarith
      rw [haa] at f0
      have hb0 : b = 0 := by linarith
      subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      exact hyz (by rw [← h₁]; simp)
    · have hy1 : y 1 = s := by
        have : (b' - b) * (y 1 - s) = 0 := by
          have : a = 1 - b := by linarith
          have : a' = 1 - b' := by linarith
          subst_vars
          linear_combination e1 - f1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by linarith) hbb
        · linarith
      apply hzs
      rw [← e1, hy1]
      linear_combination s * hab
  refine isPreconnected_of_forall κ₁ fun y hy => ?_
  have hseg : ∀ κ ∈ closedDisk 2, z ∉ segment ℝ y κ → segment ℝ y κ ⊆ closedDisk 2 \ {z} :=
    fun κ hκ hz w hw => ⟨hconv.segment_subset hy.1 hκ hw, fun h => hz (h ▸ hw)⟩
  rcases hsee y hy with h | h
  · exact ⟨segment ℝ y κ₁, hseg κ₁ hκ₁ h, right_mem_segment _ _ _, left_mem_segment _ _ _,
      (convex_segment _ _).isPreconnected⟩
  · refine ⟨segment ℝ y κ₂ ∪ segment ℝ κ₁ κ₂, union_subset (hseg κ₂ hκ₂ h) hedge,
      Or.inr (left_mem_segment _ _ _), Or.inl (left_mem_segment _ _ _), ?_⟩
    exact (convex_segment _ _).isPreconnected.union κ₂ (right_mem_segment _ _ _)
      (right_mem_segment _ _ _) (convex_segment _ _).isPreconnected

/-- The square is the closure of the square minus a point. -/
theorem closedDisk_two_subset_closure_sdiff (z : Fin 2 → ℝ) :
    closedDisk 2 ⊆ closure (closedDisk 2 \ {z}) := by
  have h1 : Metric.ball (0 : Fin 2 → ℝ) 1 ⊆ closure (Metric.ball 0 1 ∩ {z}ᶜ) :=
    (dense_compl_singleton z).open_subset_closure_inter Metric.isOpen_ball
  have h2 : Metric.ball (0 : Fin 2 → ℝ) 1 ∩ {z}ᶜ ⊆ closedDisk 2 \ {z} :=
    fun w ⟨hw, hwz⟩ => ⟨Metric.ball_subset_closedBall hw, hwz⟩
  change Metric.closedBall 0 1 ⊆ _
  rw [← closure_ball (0 : Fin 2 → ℝ) one_ne_zero]
  exact closure_minimal (h1.trans (closure_mono h2)) isClosed_closure

variable {m : ℕ} {X : Set (Fin m → ℝ)}

theorem sdiff_singleton_eq_image_of_plHomeo (Ψ : PLHomeo X (closedDisk 2)) {q : Fin m → ℝ}
    (hq : q ∈ X) : X \ {q} = Subtype.val '' (Ψ.homeo ⁻¹'
      {w : closedDisk 2 | (w : Fin 2 → ℝ) ≠ Ψ.homeo ⟨q, hq⟩}) := by
  ext x
  constructor
  · rintro ⟨hx, hxq⟩
    refine ⟨⟨x, hx⟩, fun h => hxq ?_, rfl⟩
    have := Ψ.homeo.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · rintro ⟨⟨y, hy⟩, hyI, rfl⟩
    exact ⟨hy, fun h => hyI (by subst h; rfl)⟩

/-- **A PL disk minus a point is preconnected.** -/
theorem PLHomeo.isPreconnected_puncture_closedDisk (Ψ : PLHomeo X (closedDisk 2))
    (q : Fin m → ℝ) : IsPreconnected (X \ {q}) := by
  by_cases hq : q ∈ X
  swap
  · rw [sdiff_singleton_eq_self hq]
    exact Ψ.isPreconnected_of_closedDisk
  have hT : IsPreconnected {w : closedDisk 2 | (w : Fin 2 → ℝ) ≠ Ψ.homeo ⟨q, hq⟩} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have : Subtype.val '' {w : closedDisk 2 | (w : Fin 2 → ℝ) ≠ Ψ.homeo ⟨q, hq⟩} =
        closedDisk 2 \ {(Ψ.homeo ⟨q, hq⟩ : Fin 2 → ℝ)} := by
      ext w
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
        mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [this]
    exact isPreconnected_closedDisk_two_sdiff _
  rw [sdiff_singleton_eq_image_of_plHomeo Ψ hq, ← Ψ.homeo.image_symm]
  exact (hT.image _ Ψ.homeo.symm.continuous.continuousOn).image _
    continuous_subtypeVal.continuousOn

/-- **A PL disk is the closure of the disk minus a point.** -/
theorem PLHomeo.subset_closure_puncture_closedDisk (Ψ : PLHomeo X (closedDisk 2))
    (q : Fin m → ℝ) : X ⊆ closure (X \ {q}) := by
  intro x hx
  by_cases hq : q ∈ X
  swap
  · rw [sdiff_singleton_eq_self hq]; exact subset_closure hx
  have hdense : Dense {w : closedDisk 2 | (w : Fin 2 → ℝ) ≠ Ψ.homeo ⟨q, hq⟩} := by
    rw [Subtype.dense_iff]
    have : Subtype.val '' {w : closedDisk 2 | (w : Fin 2 → ℝ) ≠ Ψ.homeo ⟨q, hq⟩} =
        closedDisk 2 \ {(Ψ.homeo ⟨q, hq⟩ : Fin 2 → ℝ)} := by
      ext w
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
        mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [this]
    exact closedDisk_two_subset_closure_sdiff _
  have hmem : (⟨x, hx⟩ : X) ∈
      closure (Ψ.homeo ⁻¹' {w : closedDisk 2 | (w : Fin 2 → ℝ) ≠ Ψ.homeo ⟨q, hq⟩}) := by
    rw [(hdense.preimage Ψ.homeo.isOpenMap).closure_eq]
    exact mem_univ _
  rw [sdiff_singleton_eq_image_of_plHomeo Ψ hq]
  exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, hmem, rfl⟩

/-- **A PL disk covered by two closed sets meeting on it in at most one point lies in one of
them.** -/
theorem PLHomeo.subset_or_subset_of_puncture_closedDisk (Ψ : PLHomeo X (closedDisk 2))
    {D D' : Set (Fin m → ℝ)} (hDc : IsClosed D) (hD'c : IsClosed D') (hsub : X ⊆ D ∪ D')
    {q : Fin m → ℝ} (hI : X ∩ (D ∩ D') ⊆ {q}) : X ⊆ D ∨ X ⊆ D' := by
  have hcl := Ψ.subset_closure_puncture_closedDisk q
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (Ψ.isPreconnected_puncture_closedDisk q) D D' hDc hD'c (sdiff_subset.trans hsub)
      (eq_empty_of_forall_notMem fun x ⟨hx, hxI⟩ => hx.2 (hI ⟨hx.1, hxI⟩)) with h | h
  · exact Or.inl (hcl.trans (closure_minimal h hDc))
  · exact Or.inr (hcl.trans (closure_minimal h hD'c))

end PuncturedDisk

/-! ### Cone cap families -/

section ConeFamily

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {p : Fin 3 → ℝ} {S X : Set (Fin 3 → ℝ)}
  {𝓔 𝓒 : Set (Set (Fin 3 → ℝ))}

/-- **A cone cap family** `𝓒` of `S`, next to the flat caps `𝓔`: PL disks of `S`, each in a
closed half-space on one side of the level of `p`, meeting that level in at most `p`, and meeting
each other and the flat caps in at most `p`. These are the caps produced by `IsConeCapPush`. -/
structure IsConeCapFamily (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (S : Set (Fin 3 → ℝ))
    (𝓔 𝓒 : Set (Set (Fin 3 → ℝ))) : Prop where
  finite : 𝓒.Finite
  subset : ∀ C ∈ 𝓒, C ⊆ S
  disk : ∀ C ∈ 𝓒, Nonempty (PLHomeo C (closedDisk 2))
  level : ∀ C ∈ 𝓒, C ∩ {x | ℓ x = ℓ p} ⊆ {p}
  side : ∀ C ∈ 𝓒, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ C ⊆ {x | 0 ≤ s * (ℓ x - ℓ p)}
  touch : 𝓒.Pairwise fun C C' => C ∩ C' ⊆ {p}
  touch_flat : ∀ C ∈ 𝓒, ∀ E ∈ 𝓔, C ∩ E ⊆ {p}

/-- The empty cone cap family. -/
theorem isConeCapFamily_empty : IsConeCapFamily ℓ p S 𝓔 ∅ :=
  ⟨finite_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
    pairwise_empty _, fun _ h => h.elim⟩

namespace IsConeCapFamily

/-- **Cone caps under a compression at the vertex level**: the cone caps lying in `D`, next to
the flat caps of `D` and the new flat cap `E` at the level of `p`. -/
theorem compress (h : IsConeCapFamily ℓ p S 𝓔 𝓒) {D E : Set (Fin 3 → ℝ)}
    (hE : E ⊆ {x | ℓ x = ℓ p}) :
    IsConeCapFamily ℓ p (D ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) {C | C ∈ 𝓒 ∧ C ⊆ D} := by
  refine ⟨h.finite.subset fun C hC => hC.1, fun C hC => hC.2.trans subset_union_left,
    fun C hC => h.disk C hC.1, fun C hC => h.level C hC.1, fun C hC => h.side C hC.1,
    h.touch.mono fun C hC => hC.1, ?_⟩
  rintro C hC E' (rfl | hE')
  · exact fun x hx => h.level C hC.1 ⟨hx.1, hE hx.2⟩
  · exact h.touch_flat C hC.1 E' hE'.1

/-- **Each cone cap lies on one side of a compression** whose two halves meet in a set of the
level of `p`. -/
theorem subset_or_subset (h : IsConeCapFamily ℓ p S 𝓔 𝓒) {D D' : Set (Fin 3 → ℝ)}
    (hDD' : D ∪ D' = S) (hDc : IsClosed D) (hD'c : IsClosed D')
    (hI : D ∩ D' ⊆ {x | ℓ x = ℓ p}) {C : Set (Fin 3 → ℝ)} (hC : C ∈ 𝓒) : C ⊆ D ∨ C ⊆ D' := by
  obtain ⟨Ψ⟩ := h.disk C hC
  exact Ψ.subset_or_subset_of_puncture_closedDisk hDc hD'c (hDD' ▸ h.subset C hC)
    fun x ⟨hxC, hxI⟩ => h.level C hC ⟨hxC, hI hxI⟩

end IsConeCapFamily

end ConeFamily

/-! ### Thin pieces with cone caps -/

section ConeInput

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ δ' : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 𝓒 : Set (Set (Fin 3 → ℝ))}

/-- **A relaxed thin piece with cone caps**: the hypotheses of `IsPetalThinInput`, with flat caps
`𝓔` and cone caps `𝓒` (`IsConeCapFamily`, inside the window `(c, d)`), the points of `S` off
`|K₀|` lying in a cap of either kind. -/
structure IsConeThinInput (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (H : Finset ℝ) (a b c d : ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 𝓒 : Set (Set (Fin 3 → ℝ))) : Prop where
  heights : ∀ h ∈ H, h ≠ ℓ p → ∀ v ∈ K₀.vertices, ℓ v ≠ h
  le_a : ℓ p - δ ≤ a
  b_le : b ≤ ℓ p + δ
  a_lt : a < ℓ p
  lt_b : ℓ p < b
  unique : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → v = p
  c_lt : c < ℓ p
  lt_d : ℓ p < d
  off : ∀ h ∈ H, h ≠ ℓ p → h ∉ Icc c d
  sphere : Nonempty (PLHomeo S (diskBoundary 3))
  slab : S ⊆ {x | a < ℓ x ∧ ℓ x < b}
  caps : IsPetalCapFamily ℓ H p S 𝓔
  cones : IsConeCapFamily ℓ p S 𝓔 𝓒
  window : ∀ C ∈ 𝓒, C ⊆ {x | c < ℓ x ∧ ℓ x < d}
  cover : S ⊆ K₀.space ∪ ⋃₀ 𝓔 ∪ ⋃₀ 𝓒

/-- A relaxed thin piece is one with no cone caps. -/
theorem IsPetalThinInput.isConeThinInput (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) :
    IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 ∅ :=
  ⟨hI.heights, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.c_lt, hI.lt_d, hI.off, hI.sphere,
    hI.slab, hI.caps, isConeCapFamily_empty, fun _ h => h.elim, by
      rw [sUnion_empty, union_empty]; exact hI.cover⟩

namespace IsConeThinInput

/-- Without cone caps, a relaxed thin piece. -/
theorem isPetalThinInput (hI : IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 ∅) :
    IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 :=
  ⟨hI.heights, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.c_lt, hI.lt_d, hI.off, hI.sphere,
    hI.slab, hI.caps, by simpa using hI.cover⟩

/-- Without cone caps and without flat caps at the level of `p`, a thin piece of
`AlexanderThinPieceAt`. -/
theorem isThinPieceInput (hI : IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 ∅)
    (hn : ∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p}) : IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔 :=
  ⟨hI.heights, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.c_lt, hI.lt_d, hI.off, hI.sphere,
    hI.slab, hI.caps.isCapFamily_of_not_subset hn, by simpa using hI.cover⟩

/-- An input for a radius is one for every larger radius. -/
theorem mono (hI : IsConeThinInput K₀ ℓ p δ' H a b c d S 𝓔 𝓒) (h : δ' ≤ δ) :
    IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒 :=
  { hI with le_a := by linarith [hI.le_a], b_le := by linarith [hI.b_le] }

end IsConeThinInput

end ConeInput

/-! ### Free compressions with cone caps -/

section ConeFree

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 𝓒 : Set (Set (Fin 3 → ℝ))}

/-- **A free compression at the vertex level, with cone caps.** As `exists_petalThin_free_step`:
let `E` be a planar disk of the level of `p` whose rim is one of the circles `l₀` and which meets
`S` only in its rim. Compressing along `E` gives two thin pieces with cone caps `D₁ ∪ E`, `D₂ ∪ E`
with level data and fewer circles, and `S` bounds a ball as soon as both do. Each cone cap meets
the rim in at most `p`, so it lies on one side (`PLHomeo.subset_or_subset_of_puncture_closedDisk`). -/
theorem exists_coneThin_free_step (hℓ : ℓ ≠ 0) (hI : IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒)
    {L P : Finset (List (Fin 3 → ℝ))} (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P)
    {l₀ : List (Fin 3 → ℝ)} (hl₀ : l₀ ∈ L ∪ P) {E : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) (hE : E ⊆ {x | ℓ x = ℓ p}) (hrim : chartRim Ψ = polygonSet l₀)
    (hES : E ∩ S = chartRim Ψ) :
    ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ 𝓒₁ 𝓒₂ : Set (Set (Fin 3 → ℝ)))
      (L₁ P₁ L₂ P₂ : Finset (List (Fin 3 → ℝ))),
      IsConeThinInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D₁ ∪ E) 𝓔₁ 𝓒₁ ∧
      IsVertexLevelData (D₁ ∪ E) (levelCaps 𝓔₁ ℓ p) ℓ p L₁ P₁ ∧
      IsConeThinInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D₂ ∪ E) 𝓔₂ 𝓒₂ ∧
      IsVertexLevelData (D₂ ∪ E) (levelCaps 𝓔₂ ℓ p) ℓ p L₂ P₂ ∧
      (L₁ ∪ P₁).card < (L ∪ P).card ∧ (L₂ ∪ P₂).card < (L ∪ P).card ∧
      ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
        ∃ B, IsPLBallFilling 3 S B) := by
  classical
  obtain ⟨φ⟩ := hI.sphere
  obtain ⟨q, hqS, hqr⟩ := φ.exists_mem_apply_ne hℓ (ℓ p)
  have hqC : q ∉ chartRim Ψ := fun h => hqr (hE (chartRim_subset Ψ h))
  obtain ⟨D₁, D₂, d₁, d₂, hd₁, hd₂, hU, hII, h₁, h₂⟩ := φ.exists_split Ψ hES hqS hqC
  have hc : IsCompression ℓ (ℓ p) S E D₁ D₂ Ψ d₁ d₂ := ⟨hℓ, hE, hES, hd₁, hd₂, hU, hII⟩
  have hCE : chartRim Ψ ⊆ E := chartRim_subset Ψ
  have hCl : chartRim Ψ ⊆ {x | ℓ x = ℓ p} := hCE.trans hE
  have hsimple := hD.simple
  have htouch := hD.touch
  have hpcl : p ∈ chartRim Ψ → p ∈ closure (chartRim Ψ \ {p}) := fun h => by
    rw [hrim] at h ⊢
    exact mem_closure_polygonSet_sdiff (hsimple l₀ hl₀) h
  have hrimcap : ∀ E' ∈ 𝓔, E' ⊆ {x | ℓ x = ℓ p} → chartRim Ψ ∩ E' ⊆ {p} :=
    fun E' hE' hE'l x ⟨hxC, hxE'⟩ =>
      hD.inter_caps l₀ hl₀ ⟨hrim ▸ hxC, ⟨E', ⟨hE', hE'l⟩, hxE'⟩⟩
  -- every flat cap lies on one side
  have hcapside : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = S → D ∩ D' = chartRim Ψ → IsClosed D →
      IsClosed D' → ∀ E' ∈ 𝓔, E' ⊆ D ∨ E' ⊆ D' := by
    intro D D' hDD' hDI hDc hD'c E' hE'
    obtain ⟨Ψ'⟩ := hI.caps.disk E' hE'
    refine subset_or_subset_of_chartInterior Ψ' hDc hD'c (hDD' ▸ hI.caps.subset E' hE') ?_
    rw [hDI]
    obtain ⟨r, -, hE'r⟩ := hI.caps.level E' hE'
    by_cases hr : r = ℓ p
    · subst hr
      exact chartInterior_inter_eq_empty_of_level hℓ Ψ' hE'r hCl
        (fun x ⟨hxE', hxC⟩ => hrimcap E' hE' hE'r ⟨hxC, hxE'⟩) hpcl
    · refine eq_empty_of_forall_notMem fun x ⟨⟨hxE', _⟩, hxC⟩ => hr ?_
      have h1 : ℓ x = r := hE'r hxE'
      have h2 : ℓ x = ℓ p := hCl hxC
      exact h1.symm.trans h2
  -- every cone cap lies on one side
  have hconeside : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = S → D ∩ D' = chartRim Ψ → IsClosed D →
      IsClosed D' → ∀ C ∈ 𝓒, C ⊆ D ∨ C ⊆ D' := fun D D' hDD' hDI hDc hD'c C hC =>
    hI.cones.subset_or_subset hDD' hDc hD'c (hDI ▸ hCl) hC
  -- every other circle lies on one side
  have hcircside : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = S → D ∩ D' = chartRim Ψ → IsClosed D →
      IsClosed D' → ∀ l ∈ L ∪ P, l ≠ l₀ → polygonSet l ⊆ D ∨ polygonSet l ⊆ D' := by
    intro D D' hDD' hDI hDc hD'c l hl hll₀
    refine polygonSet_subset_or_subset (hsimple l hl) hDc hD'c (hDD' ▸ hD.subset l hl) (q := p) ?_
    rw [hDI, hrim]
    exact htouch l hl l₀ hl₀ hll₀
  -- the two pieces
  have piece : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = S → D ∩ D' = chartRim Ψ → IsClosed D →
      IsClosed D' → Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) →
      ∃ (𝓔' 𝓒' : Set (Set (Fin 3 → ℝ))) (L' P' : Finset (List (Fin 3 → ℝ))),
        IsConeThinInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D ∪ E) 𝓔' 𝓒' ∧
        IsVertexLevelData (D ∪ E) (levelCaps 𝓔' ℓ p) ℓ p L' P' ∧ L' ∪ P' ⊆ (L ∪ P).erase l₀ := by
    intro D D' hDD' hDI hDc hD'c hsph
    have hcs := hcapside D D' hDD' hDI hDc hD'c
    have hks := hconeside D D' hDD' hDI hDc hD'c
    have hls := hcircside D D' hDD' hDI hDc hD'c
    have hcov' : S ⊆ (K₀.space ∪ ⋃₀ 𝓒) ∪ ⋃₀ 𝓔 := fun x hx => by
      rcases hI.cover hx with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    obtain ⟨hcap, hcov⟩ := hI.caps.compress_vertexLevel hcov' hDD' hDI Ψ hE hCE hES.subset hcs
      hrimcap
    have hDS : D ⊆ S := hDD' ▸ subset_union_left
    set L' := (L.erase l₀).filter fun l => polygonSet l ⊆ D with hL'
    set P' := (P.erase l₀).filter fun l => polygonSet l ⊆ D with hP'
    have hmem' : ∀ l ∈ L' ∪ P', l ∈ L ∪ P ∧ l ≠ l₀ ∧ polygonSet l ⊆ D := by
      intro l hl
      rcases Finset.mem_union.1 hl with h | h
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        exact ⟨Finset.mem_union_left _ (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        exact ⟨Finset.mem_union_right _ (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1,
          h2⟩
    have hL'L : ∀ l ∈ L', l ∈ L := fun l hl =>
      Finset.mem_of_mem_erase (Finset.mem_filter.1 hl).1
    have hP'P : ∀ l ∈ P', l ∈ P := fun l hl =>
      Finset.mem_of_mem_erase (Finset.mem_filter.1 hl).1
    have hEcap : E ∈ insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D} := Or.inl rfl
    refine ⟨insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}, {C | C ∈ 𝓒 ∧ C ⊆ D}, L', P', ⟨fun h hh hhp =>
      hI.heights h ((Finset.mem_insert.1 hh).resolve_left hhp) hhp, hI.le_a, hI.b_le, hI.a_lt,
      hI.lt_b, hI.unique, hI.c_lt, hI.lt_d, fun h hh hhp => hI.off h
      ((Finset.mem_insert.1 hh).resolve_left hhp) hhp, hsph, ?_, hcap, hI.cones.compress hE,
      fun C hC => hI.window C hC.1, ?_⟩, ⟨fun l hl => hD.polygons l (hL'L l hl),
      fun l hl => hD.petals l (hP'P l hl),
      hD.pairwiseDisjoint.subset fun l hl => Finset.mem_coe.2 (hL'L l (Finset.mem_coe.1 hl)),
      fun l hl l' hl' => hD.disjoint_petals l (hL'L l hl) l' (hP'P l' hl'),
      fun l hl l' hl' => hD.petals_inter l (hP'P l hl) l' (hP'P l' hl'), ?_,
      fun l hl => (hmem' l hl).2.2.trans subset_union_left, ?_⟩,
      fun l hl => Finset.mem_erase.2 ⟨(hmem' l hl).2.1, (hmem' l hl).1⟩⟩
    · rintro x (hx | hx)
      · exact hI.slab (hDS hx)
      · have : ℓ x = ℓ p := hE hx
        exact ⟨this ▸ hI.a_lt, this ▸ hI.lt_b⟩
    · -- the cover: a point of `D` in a cone cap of the other side lies on the rim, hence in `E`
      intro x hx
      rcases hcov hx with (h | h) | h
      · exact Or.inl (Or.inl h)
      · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
        rcases hks C hC with hCD | hCD'
        · exact Or.inr (mem_sUnion.2 ⟨C, ⟨hC, hCD⟩, hxC⟩)
        · rcases hx with hxD | hxE
          · exact Or.inl (Or.inr (mem_sUnion.2 ⟨E, hEcap, hCE (hDI ▸ ⟨hxD, hCD' hxC⟩)⟩))
          · exact Or.inl (Or.inr (mem_sUnion.2 ⟨E, hEcap, hxE⟩))
      · exact Or.inl (Or.inr h)
    · -- the circles meet the new caps at the level of `p` in at most `p`
      intro l hl x ⟨hxl, E'', ⟨hE'', hE''l⟩, hxE''⟩
      obtain ⟨hlLP, hll₀, -⟩ := hmem' l hl
      rcases hE'' with rfl | hE''
      · have hxC : x ∈ chartRim Ψ := hES ▸ ⟨hxE'', hD.subset l hlLP hxl⟩
        rw [hrim] at hxC
        exact htouch l hlLP l₀ hl₀ hll₀ ⟨hxl, hxC⟩
      · exact hD.inter_caps l hlLP ⟨hxl, E'', ⟨hE''.1, hE''l⟩, hxE''⟩
    · -- the slice of the new sphere
      ext x
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · right
          rcases hx with ⟨E'', ⟨hE'', hE''l⟩, hxE''⟩ | hxL | hxP
          · rcases hE'' with rfl | hE''
            · exact ⟨Or.inr hxE'', hE''l hxE''⟩
            · exact ⟨Or.inl (hE''.2 hxE''), hE''l hxE''⟩
          · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxL
            have := hmem' l (Finset.mem_union_left _ hl)
            exact ⟨Or.inl (this.2.2 hxl), hD.polygonSet_subset_level this.1 hxl⟩
          · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxP
            have := hmem' l (Finset.mem_union_right _ hl)
            exact ⟨Or.inl (this.2.2 hxl), hD.polygonSet_subset_level this.1 hxl⟩
      · rintro (rfl | ⟨hxDE, hxl⟩)
        · exact Or.inl rfl
        have hinE : x ∈ E → x ∈ insert p (levelCaps (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) ℓ p ∪
            ((⋃ l ∈ L', polygonSet l) ∪ ⋃ l ∈ P', polygonSet l)) :=
          fun hxE => Or.inr (Or.inl ⟨E, ⟨hEcap, hE⟩, hxE⟩)
        rcases hxDE with hxD | hxE
        · have hx : x ∈ insert p (levelCaps 𝓔 ℓ p ∪
              ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) := by
            rw [hD.slice]
            exact Or.inr ⟨hDS hxD, hxl⟩
          rcases hx with h | ⟨E', ⟨hE', hE'l⟩, hxE'⟩ | hxL | hxP
          · exact Or.inl h
          · rcases hcs E' hE' with hE'D | hE'D'
            · exact Or.inr (Or.inl ⟨E', ⟨Or.inr ⟨hE', hE'D⟩, hE'l⟩, hxE'⟩)
            · exact hinE (hCE (hDI ▸ ⟨hxD, hE'D' hxE'⟩))
          · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 hxL
            by_cases hll₀ : l = l₀
            · subst hll₀
              exact hinE (hCE (hrim ▸ hxl'))
            rcases hls l (Finset.mem_union_left _ hl) hll₀ with hlD | hlD'
            · exact Or.inr (Or.inr (Or.inl (mem_iUnion₂.2 ⟨l, Finset.mem_filter.2
                ⟨Finset.mem_erase.2 ⟨hll₀, hl⟩, hlD⟩, hxl'⟩)))
            · exact hinE (hCE (hDI ▸ ⟨hxD, hlD' hxl'⟩))
          · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 hxP
            by_cases hll₀ : l = l₀
            · subst hll₀
              exact hinE (hCE (hrim ▸ hxl'))
            rcases hls l (Finset.mem_union_right _ hl) hll₀ with hlD | hlD'
            · exact Or.inr (Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_filter.2
                ⟨Finset.mem_erase.2 ⟨hll₀, hl⟩, hlD⟩, hxl'⟩)))
            · exact hinE (hCE (hDI ▸ ⟨hxD, hlD' hxl'⟩))
        · exact hinE hxE
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨𝓔₁, 𝓒₁, L₁, P₁, hI₁, hD₁, hsub₁⟩ := piece D₁ D₂ hU hII hD₁c hD₂c h₁
  obtain ⟨𝓔₂, 𝓒₂, L₂, P₂, hI₂, hD₂, hsub₂⟩ := piece D₂ D₁ (by rw [union_comm]; exact hU)
    (by rw [inter_comm]; exact hII) hD₂c hD₁c h₂
  have hlt : ∀ s ⊆ (L ∪ P).erase l₀, s.card < (L ∪ P).card := fun s hs =>
    (Finset.card_le_card hs).trans_lt (Finset.card_erase_lt_of_mem hl₀)
  exact ⟨D₁, D₂, 𝓔₁, 𝓔₂, 𝓒₁, 𝓒₂, L₁, P₁, L₂, P₂, hI₁, hD₁, hI₂, hD₂, hlt _ hsub₁, hlt _ hsub₂,
    hc.exists_isPLBallFilling φ⟩

/-- **The innermost disk with cone caps.** Without flat caps at the level of `p`, a thin piece with
cone caps, level data and a petal has a circle whose planar disk meets it only in its rim: the
cone caps meet the level in at most `p`, so the slice is the S1 slice
(`exists_innermost_vertex_slice_disk`). -/
theorem exists_coneThin_free_disk (hℓ : ℓ ≠ 0) {L P : Finset (List (Fin 3 → ℝ))}
    (hD : IsVertexLevelData S ∅ ℓ p L P) (hP : P.Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)), E ⊆ {x | ℓ x = ℓ p} ∧
      E ∩ S = chartRim Ψ ∧ ∃ l ∈ L ∪ P, chartRim Ψ = polygonSet l := by
  have hslice0 := hD.slice
  obtain ⟨l, hl⟩ := hP
  have hpS : p ∈ S := hD.subset l (Finset.mem_union_right _ hl) (hD.petals l hl).2
  have hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) =
      S ∩ {x | ℓ x = ℓ p} := by
    rwa [empty_union, insert_eq_of_mem (show p ∈ S ∩ {x | ℓ x = ℓ p} from ⟨hpS, rfl⟩)]
      at hslice0
  exact exists_innermost_vertex_slice_disk hℓ rfl hD.polygons hD.petals hD.pairwiseDisjoint
    hD.disjoint_petals hD.petals_inter hslice ⟨l, hl⟩

end ConeFree

/-! ### Pushing a flat cap with cone caps present -/

section ConePush

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ δ' : ℝ} {ε : ℝ} {S E E' S' C X : Set (Fin 3 → ℝ)}

/-- A subset of `S` meeting the collar in at most `p` stays in the new sphere. -/
theorem IsConeCapPush.subset_of_inter_collar (h : IsConeCapPush ℓ p ε S E E' S' C)
    (hX : X ⊆ S) (hXE : X ∩ E' ⊆ {p}) : X ⊆ S' := by
  intro x hx
  rw [h.eq_union]
  by_cases hxE' : x ∈ E'
  · have hxp : x = p := hXE ⟨hx, hxE'⟩
    subst hxp
    have hxE : x ∈ E := by
      rw [← h.collar_level]
      exact ⟨hxE', rfl⟩
    have : x ∈ C ∩ {y | ℓ y = ℓ x} := by rw [h.cap_level]; exact ⟨hxE, rfl⟩
    exact Or.inr this.1
  · exact Or.inl ⟨hX hx, hxE'⟩

/-- **Push data for every flat cap at the level of `p`, with cone caps present** (the form of
`PetalCapPushAt` that the induction needs). For every thin piece with cone caps and level data,
every flat cap `E` at the level of `p` and every `ε > 0`, there are push data on one side whose
collar `E'` meets every cone cap in at most `p`. -/
def ConeCapPushAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 𝓒 (L P : Finset (List (Fin 3 → ℝ))),
    IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒 → IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → ∀ ε > 0,
      ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
        ∃ (v : Fin 3 → ℝ) (E' : Set (Fin 3 → ℝ)) (g φ : (Fin 3 → ℝ) → ℝ), ℓ' v = 1 ∧
          TauCeti.IsPLOn g univ ∧ TauCeti.IsPLOn φ univ ∧ Nonempty (PLHomeo E' (closedDisk 2)) ∧
          IsCapPushData ℓ' v (ℓ' p) ε g φ S E E' p ∧ ∀ C ∈ 𝓒, E' ∩ C ⊆ {p}

/-- `ConeCapPushAt` contains `PetalCapPushAt` (no cone caps). -/
theorem petalCapPushAt_of_coneCapPushAt (h : ConeCapPushAt K₀ ℓ p δ) :
    PetalCapPushAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD E hE hEl ε hε
  obtain ⟨ℓ', hℓ', v, E', g, φ, hv, hg, hφ, hE', hd, -⟩ :=
    h H a b c d S 𝓔 ∅ L P hI.isConeThinInput hD E hE hEl ε hε
  exact ⟨ℓ', hℓ', v, E', g, φ, hv, hg, hφ, hE', hd⟩

theorem ConeCapPushAt.mono (h : ConeCapPushAt K₀ ℓ p δ) (hδ : δ' ≤ δ) : ConeCapPushAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 𝓒 L P hI hD => h H a b c d S 𝓔 𝓒 L P (hI.mono hδ) hD

/-- **The collar step with cone caps present** (the form of `PetalCapCollarAt` that the
induction needs): a collar on one side, a polyhedral `F ⊇ S \ E'` meeting the cap in at most `p`,
and the collar meets every cone cap in at most `p`. -/
def ConeCapCollarAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 𝓒 (L P : Finset (List (Fin 3 → ℝ))),
    IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒 → IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → ∀ ε > 0,
      ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
        ∃ E' F : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ S ∧
          E' ∩ {x | ℓ' x = ℓ' p} ⊆ E ∧ E' ⊆ {x | ℓ' p ≤ ℓ' x ∧ ℓ' x < ℓ' p + ε} ∧
          IsPolyhedralSet F ∧ S \ E' ⊆ F ∧ E ∩ F ⊆ {p} ∧ ∀ C ∈ 𝓒, E' ∩ C ⊆ {p}

/-- `ConeCapCollarAt` contains `PetalCapCollarAt` (no cone caps). -/
theorem petalCapCollarAt_of_coneCapCollarAt (h : ConeCapCollarAt K₀ ℓ p δ) :
    PetalCapCollarAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD E hE hEl ε hε
  obtain ⟨ℓ', hℓ', E', F, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    h H a b c d S 𝓔 ∅ L P hI.isConeThinInput hD E hE hEl ε hε
  exact ⟨ℓ', hℓ', E', F, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The collar step gives the push step, with cone caps present**: as
`petalCapPushAt_of_collarAt`, the thickness and height come from `exists_capPush_functions`. -/
theorem coneCapPushAt_of_collarAt (hℓ : ℓ ≠ 0) (h : ConeCapCollarAt K₀ ℓ p δ) :
    ConeCapPushAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 𝓒 L P hI hD E hE hEl ε hε
  obtain ⟨ℓ', hℓ', E', F, hE', hEE', hE'S, hE'l, hE'slab, hFp, hSF, hEF, hcone⟩ :=
    h H a b c d S 𝓔 𝓒 L P hI hD E hE hEl ε hε
  have hℓ'0 : ℓ' ≠ 0 := by
    rcases hℓ' with rfl | rfl
    · exact hℓ
    · exact neg_ne_zero.2 hℓ
  obtain ⟨v, hv⟩ := exists_apply_eq_one hℓ'0
  have hEl' : E ⊆ {x | ℓ' x = ℓ' p} := fun x hx => by
    have : ℓ x = ℓ p := hEl hx
    rcases hℓ' with rfl | rfl
    · exact this
    · change -ℓ x = -ℓ p
      rw [this]
  obtain ⟨Ψ⟩ := hI.caps.disk E hE
  obtain ⟨hEpoly, hEc⟩ :=
    Ψ.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)
  obtain ⟨ρ₁, hρ₁, hEcon⟩ := hEpoly.exists_isLocalCone p
  obtain ⟨ρ₂, hρ₂, hFcon⟩ := hFp.exists_isLocalCone p
  obtain ⟨g, φ, hg, hφ, hgε, hpos, hat, hhalf, hfix⟩ :=
    exists_capPush_functions (ℓ := ℓ') (v := v) hEc hFp.isClosed hEl' hEF (lt_min hρ₁ hρ₂)
      (hEcon.mono (min_le_left _ _)) (hFcon.mono (min_le_right _ _)) hε
  exact ⟨ℓ', hℓ', v, E', g, φ, hv, hg, hφ, hE',
    { subset_collar := hEE'
      collar_subset := hE'S
      level := hEl'
      collar_level := hE'l
      collar_ge := fun x hx => (hE'slab hx).1
      collar_lt := fun x hx => (hE'slab hx).2
      le_eps := hgε
      pos := hpos
      at_vertex := hat
      half := hhalf
      fix := fun x hx hx' => hfix x (hSF ⟨hx, hx'⟩) }, hcone⟩

variable {H : Finset ℝ} {a b c d : ℝ} {𝓔 𝓒 : Set (Set (Fin 3 → ℝ))}
  {L P : Finset (List (Fin 3 → ℝ))}

/-- **Pushing one flat cap at the level of `p`.** Given `ConeCapPushAt`, a flat cap `E` at the
level of `p` of a thin piece with cone caps and level data is replaced by a cone cap `C`: the new
sphere is a thin piece with cone caps `insert C 𝓒` and flat caps `𝓔 \ {E}`, with the same circles
as level data, and it bounds a ball iff `S` does. -/
theorem IsConeThinInput.exists_push (hpush : ConeCapPushAt K₀ ℓ p δ)
    (hI : IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) :
    ∃ S' C : Set (Fin 3 → ℝ), IsConeThinInput K₀ ℓ p δ H a b c d S' (𝓔 \ {E}) (insert C 𝓒) ∧
      IsVertexLevelData S' (levelCaps (𝓔 \ {E}) ℓ p) ℓ p L P ∧
      ((∃ B, IsPLBallFilling 3 S B) ↔ ∃ B, IsPLBallFilling 3 S' B) := by
  classical
  set ε : ℝ := min (min (ℓ p - a) (b - ℓ p)) (min (ℓ p - c) (d - ℓ p)) / 2 with hεdef
  have h1 := hI.a_lt
  have h2 := hI.lt_b
  have h3 := hI.c_lt
  have h4 := hI.lt_d
  have hε : 0 < ε := by
    rw [hεdef]
    have : 0 < min (min (ℓ p - a) (b - ℓ p)) (min (ℓ p - c) (d - ℓ p)) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    linarith
  have hm1 := min_le_left (min (ℓ p - a) (b - ℓ p)) (min (ℓ p - c) (d - ℓ p))
  have hm2 := min_le_right (min (ℓ p - a) (b - ℓ p)) (min (ℓ p - c) (d - ℓ p))
  have hm3 := min_le_left (ℓ p - a) (b - ℓ p)
  have hm4 := min_le_right (ℓ p - a) (b - ℓ p)
  have hm5 := min_le_left (ℓ p - c) (d - ℓ p)
  have hm6 := min_le_right (ℓ p - c) (d - ℓ p)
  have hεa : a ≤ ℓ p - ε := by linarith
  have hεb : ℓ p + ε ≤ b := by linarith
  have hεc : c < ℓ p - ε := by linarith
  have hεd : ℓ p + ε < d := by linarith
  obtain ⟨ℓ', hℓ', v, E', g, φ, hv, hg, hφ, hE', hd, hcone⟩ :=
    hpush H a b c d S 𝓔 𝓒 L P hI hD E hE hEl ε hε
  have key : ∃ S' C, IsConeCapPush ℓ p ε S E E' S' C := by
    rcases hℓ' with rfl | rfl
    · exact ⟨_, _, hd.isConeCapPush hv hg hφ⟩
    · exact ⟨_, _, (hd.isConeCapPush hv hg hφ).of_neg⟩
  obtain ⟨S', C, hC⟩ := key
  have hEA : E ⊆ levelCaps 𝓔 ℓ p := fun x hx => ⟨E, ⟨hE, hEl⟩, hx⟩
  -- other flat caps meet the collar in at most `p`
  have hinter : ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ∩ E' ⊆ {p} := by
    intro E₂ hE₂ hne x ⟨hx₂, hx'⟩
    obtain ⟨r, hr, hE₂r⟩ := hI.caps.level E₂ hE₂
    have hxr : ℓ x = r := hE₂r hx₂
    have hxa := _root_.abs_lt.1 (hC.abs_sub_lt (Or.inl hx'))
    by_cases hrp : r = ℓ p
    · have hxE : x ∈ E := by
        rw [← hC.collar_level]
        exact ⟨hx', show ℓ x = ℓ p by rw [hxr, hrp]⟩
      rcases hI.caps.touch hE₂ hE hne with hdis | ⟨_, _, hsubp⟩
      · exact absurd hxE (Set.disjoint_left.1 hdis hx₂)
      · exact hsubp ⟨hx₂, hxE⟩
    · exact absurd ⟨by linarith, by linarith⟩ (hI.off r hr hrp)
  have hconeS : ∀ C₂ ∈ 𝓒, C₂ ∩ E' ⊆ {p} := fun C₂ hC₂ x hx => hcone C₂ hC₂ ⟨hx.2, hx.1⟩
  -- the circles meet the collar in at most `p`
  have hcirc : ∀ l ∈ L ∪ P, polygonSet l ∩ E' ⊆ {p} := by
    intro l hl x ⟨hxl, hx'⟩
    have hxE : x ∈ E := by
      rw [← hC.collar_level]
      exact ⟨hx', hD.polygonSet_subset_level hl hxl⟩
    exact hD.inter_caps l hl ⟨hxl, hEA hxE⟩
  have hsub𝓔 : 𝓔 \ {E} ⊆ 𝓔 := sdiff_subset
  have hA'A : levelCaps (𝓔 \ {E}) ℓ p ⊆ levelCaps 𝓔 ℓ p :=
    sUnion_subset_sUnion fun E₂ h => ⟨h.1.1, h.2⟩
  obtain ⟨s, hs, hsC⟩ := hC.side
  refine ⟨S', C, ⟨hI.heights, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.c_lt, hI.lt_d,
    hI.off, hC.sphere_iff.1 hI.sphere, hC.subset_slab hI.slab hεa hεb,
    ⟨hI.caps.finite.subset hsub𝓔, fun E₂ h => hC.subset_of_inter_collar (hI.caps.subset E₂ h.1)
      (hinter E₂ h.1 h.2), fun E₂ h => hI.caps.level E₂ h.1, fun E₂ h => hI.caps.disk E₂ h.1,
      hI.caps.touch.mono hsub𝓔⟩, ⟨hI.cones.finite.insert C, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
    ⟨hD.polygons, hD.petals, hD.pairwiseDisjoint, hD.disjoint_petals, hD.petals_inter,
      fun l hl x hx => hD.inter_caps l hl ⟨hx.1, hA'A hx.2⟩,
      fun l hl => hC.subset_of_inter_collar (hD.subset l hl) (hcirc l hl), ?_⟩, hC.filling_iff⟩
  · rintro C₂ (rfl | hC₂)
    · exact hC.cap_subset
    · exact hC.subset_of_inter_collar (hI.cones.subset C₂ hC₂) (hconeS C₂ hC₂)
  · rintro C₂ (rfl | hC₂)
    · exact hC.disk_iff.1 hE'
    · exact hI.cones.disk C₂ hC₂
  · rintro C₂ (rfl | hC₂)
    · rw [hC.cap_level]; exact inter_subset_right
    · exact hI.cones.level C₂ hC₂
  · rintro C₂ (rfl | hC₂)
    · refine ⟨s, hs, fun x hx => (hsC (Or.inr hx)).1⟩
    · exact hI.cones.side C₂ hC₂
  · refine hI.cones.touch.insert fun C₂ hC₂ _ => ?_
    have h' := hC.inter_cap_subset (hI.cones.subset C₂ hC₂) (hconeS C₂ hC₂)
    exact ⟨fun x hx => h' ⟨hx.2, hx.1⟩, h'⟩
  · rintro C₂ (rfl | hC₂) E₂ hE₂
    · have h' := hC.inter_cap_subset (hI.caps.subset E₂ hE₂.1) (hinter E₂ hE₂.1 hE₂.2)
      exact fun x hx => h' ⟨hx.2, hx.1⟩
    · exact hI.cones.touch_flat C₂ hC₂ E₂ hE₂.1
  · rintro C₂ (rfl | hC₂)
    · intro x hx
      have := _root_.abs_lt.1 (hC.abs_sub_lt (Or.inr hx))
      exact ⟨by linarith, by linarith⟩
    · exact hI.window C₂ hC₂
  · -- the cover
    intro x hx
    rw [hC.eq_union] at hx
    rcases hx with ⟨hxS, hxE'⟩ | hxC
    · rcases hI.cover hxS with (h | h) | h
      · exact Or.inl (Or.inl h)
      · obtain ⟨E₂, hE₂, hx₂⟩ := mem_sUnion.1 h
        have hne : E₂ ≠ E := fun he => hxE' (hC.subset_collar (he ▸ hx₂))
        exact Or.inl (Or.inr (mem_sUnion.2 ⟨E₂, ⟨hE₂, hne⟩, hx₂⟩))
      · obtain ⟨C₂, hC₂, hx₂⟩ := mem_sUnion.1 h
        exact Or.inr (mem_sUnion.2 ⟨C₂, Or.inr hC₂, hx₂⟩)
    · exact Or.inr (mem_sUnion.2 ⟨C, Or.inl rfl, hxC⟩)
  · -- the slice: the old one minus `E`
    have hslice := hD.slice
    have hlev := hC.inter_level
    ext x
    by_cases hxp : x = p
    · subst hxp; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    have e1 : x ∈ insert p (levelCaps 𝓔 ℓ p ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l))
        ↔ x ∈ insert p (S ∩ {x | ℓ x = ℓ p}) := by rw [hslice]
    simp only [mem_insert_iff, hxp, false_or] at e1 ⊢
    rw [hlev]
    have hxEp : x ∈ (S ∩ {x | ℓ x = ℓ p}) \ E ∪ E ∩ {p} ↔ x ∈ (S ∩ {x | ℓ x = ℓ p}) \ E :=
      ⟨fun h => h.resolve_right fun h => hxp h.2, Or.inl⟩
    rw [hxEp]
    constructor
    · intro h
      have hxE : x ∉ E := by
        intro hxE
        rcases h with ⟨E₂, ⟨⟨hE₂, hne⟩, hE₂l⟩, hx₂⟩ | h
        · rcases hI.caps.touch hE₂ hE hne with hdis | ⟨_, _, hsubp⟩
          · exact Set.disjoint_left.1 hdis hx₂ hxE
          · exact hxp (hsubp ⟨hx₂, hxE⟩)
        · rcases h with h | h
          · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
            exact hxp (hD.inter_caps l (Finset.mem_union_left _ hl) ⟨hxl, hEA hxE⟩)
          · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
            exact hxp (hD.inter_caps l (Finset.mem_union_right _ hl) ⟨hxl, hEA hxE⟩)
      refine ⟨e1.1 ?_, hxE⟩
      rcases h with h | h
      · exact Or.inl (hA'A h)
      · exact Or.inr h
    · rintro ⟨hxS, hxE⟩
      rcases e1.2 hxS with ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ | h
      · have hne : E₂ ≠ E := fun he => hxE (he ▸ hx₂)
        exact Or.inl ⟨E₂, ⟨⟨hE₂, hne⟩, hE₂l⟩, hx₂⟩
      · exact Or.inr h

end ConePush

/-! ### The induction with cone caps -/

section ConeInduction

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ δ' : ℝ}

/-- **The petal-free thin pieces with cone caps and no flat cap at the level of `p`**: with level
data consisting of circles missing `p` only, they bound balls. -/
def ConeThinFreeAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 𝓒 (L : Finset (List (Fin 3 → ℝ))), IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒 →
    (∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p}) → IsVertexLevelData S ∅ ℓ p L ∅ →
    ∃ B, IsPLBallFilling 3 S B

/-- **The new petal-free Prop**: as `ConeThinFreeAt`, but with at least one cone cap. Without cone
caps the piece is a petal-free thin piece of `AlexanderThinPieceAt` (`ThinPiecePetalFreeAt`). -/
def ConeCapPetalFreeAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 𝓒 (L : Finset (List (Fin 3 → ℝ))), IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒 →
    𝓒.Nonempty → (∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p}) → IsVertexLevelData S ∅ ℓ p L ∅ →
    ∃ B, IsPLBallFilling 3 S B

theorem ConeCapPetalFreeAt.mono (h : ConeCapPetalFreeAt K₀ ℓ p δ) (hδ : δ' ≤ δ) :
    ConeCapPetalFreeAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 𝓒 L hI => h H a b c d S 𝓔 𝓒 L (hI.mono hδ)

/-- **The petal-free pieces with cone caps** from the petal-free thin pieces (no cone caps; then
there are no touching caps either, so a relaxed cap family is a cap family) and
`ConeCapPetalFreeAt`. -/
theorem coneThinFreeAt_of_petalFree_of_coneFree (hf : ThinPiecePetalFreeAt K₀ ℓ p δ)
    (hc : ConeCapPetalFreeAt K₀ ℓ p δ) : ConeThinFreeAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 𝓒 L hI hn hD
  rcases 𝓒.eq_empty_or_nonempty with rfl | h𝓒
  · refine hf H a b c d S 𝓔 (hI.isThinPieceInput hn) ?_
    rw [levelCaps_eq_empty hn, hD.petalCount_eq, Finset.card_empty]
  · exact hc H a b c d S 𝓔 𝓒 L hI h𝓒 hn hD

/-- **The induction with cone caps.** Every thin piece with cone caps and level data bounds a PL
ball, given `ConeThinFreeAt` and `ConeCapPushAt`. Outer strong induction on the number of
circles, inner on the number of flat caps at the level of `p`: a flat cap at the level is pushed
off it (`IsConeThinInput.exists_push`; same circles, one flat cap fewer). Without one, the piece
is petal-free (`ConeThinFreeAt`) or its innermost disk is free (`exists_coneThin_free_disk`,
`exists_coneThin_free_step`). There is no blocked case, and caps never touch. -/
theorem exists_isPLBallFilling_of_coneThin (hℓ : ℓ ≠ 0) (hfree : ConeThinFreeAt K₀ ℓ p δ)
    (hpush : ConeCapPushAt K₀ ℓ p δ) :
    ∀ (H : Finset ℝ) (a b c d : ℝ) (S : Set (Fin 3 → ℝ)) (𝓔 𝓒 : Set (Set (Fin 3 → ℝ)))
      (L P : Finset (List (Fin 3 → ℝ))), IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒 →
      IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P → ∃ B, IsPLBallFilling 3 S B := by
  classical
  suffices h : ∀ n k : ℕ, ∀ (H : Finset ℝ) (a b c d : ℝ) (S : Set (Fin 3 → ℝ))
      (𝓔 𝓒 : Set (Set (Fin 3 → ℝ))) (L P : Finset (List (Fin 3 → ℝ))),
      IsConeThinInput K₀ ℓ p δ H a b c d S 𝓔 𝓒 →
      IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P → (L ∪ P).card = n →
      {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}}.ncard = k → ∃ B, IsPLBallFilling 3 S B from
    fun H a b c d S 𝓔 𝓒 L P hI hD => h _ _ H a b c d S 𝓔 𝓒 L P hI hD rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro H a b c d S 𝓔 𝓒 L P hI hD hn hk
  by_cases hcap : ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p}
  · obtain ⟨E, hE, hEl⟩ := hcap
    obtain ⟨S', C, hI', hD', hiff⟩ := hI.exists_push hpush hD hE hEl
    refine hiff.2 (ihk _ ?_ H a b c d S' _ _ L P hI' hD' hn rfl)
    rw [← hk]
    refine ncard_lt_ncard ⟨fun E₂ h => ⟨h.1.1, h.2⟩, fun hsub => (hsub ⟨hE, hEl⟩).1.2 rfl⟩
      (hI.caps.finite.subset fun E₂ h => h.1)
  push Not at hcap
  have hA : levelCaps 𝓔 ℓ p = ∅ := levelCaps_eq_empty hcap
  rw [hA] at hD
  rcases P.eq_empty_or_nonempty with rfl | hP
  · exact hfree H a b c d S 𝓔 𝓒 L hI hcap hD
  obtain ⟨E, Ψ, hE, hES, l₀, hl₀, hrim⟩ := exists_coneThin_free_disk hℓ hD hP
  rw [← hA] at hD
  obtain ⟨D₁, D₂, 𝓔₁, 𝓔₂, 𝓒₁, 𝓒₂, L₁, P₁, L₂, P₂, hI₁, hD₁, hI₂, hD₂, hlt₁, hlt₂, hball⟩ :=
    exists_coneThin_free_step hℓ hI hD hl₀ Ψ hE hrim hES
  exact hball (ihn _ (hn ▸ hlt₁) _ _ _ _ _ _ _ _ _ _ _ hI₁ hD₁ rfl rfl)
    (ihn _ (hn ▸ hlt₂) _ _ _ _ _ _ _ _ _ _ _ hI₂ hD₂ rfl rfl)

/-- **The blocked relaxed thin pieces bound balls** (the Prop `PetalThinBlockedAt` of
`FCT.Alexander.PetalRelax`, without using its inductive hypothesis). -/
theorem petalThinBlockedAt_of_coneThin (hℓ : ℓ ≠ 0) (hfree : ConeThinFreeAt K₀ ℓ p δ)
    (hpush : ConeCapPushAt K₀ ℓ p δ) : PetalThinBlockedAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD _ _ _ _ =>
    exists_isPLBallFilling_of_coneThin hℓ hfree hpush H a b c d S 𝓔 ∅ L P hI.isConeThinInput hD

/-- **Every relaxed thin piece with level data bounds a ball** (touching caps included), given
`ConeThinFreeAt` and `ConeCapPushAt`. -/
theorem exists_isPLBallFilling_of_petalThin_of_cone (hℓ : ℓ ≠ 0)
    (hfree : ConeThinFreeAt K₀ ℓ p δ) (hpush : ConeCapPushAt K₀ ℓ p δ) {H : Finset ℝ}
    {a b c d : ℝ} {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    {L P : Finset (List (Fin 3 → ℝ))} (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) : ∃ B, IsPLBallFilling 3 S B :=
  exists_isPLBallFilling_of_coneThin hℓ hfree hpush H a b c d S 𝓔 ∅ L P hI.isConeThinInput hD

/-- **The thin pieces without caps at the vertex level from the cone-cap Props**: the petal-free
thin pieces, `ConeCapPetalFreeAt` and `ConeCapPushAt`. If `p ∉ S` the piece is petal-free;
otherwise S1 gives level data without caps and the cone-cap induction applies. Neither
`PetalThinTouchFreeAt` nor `PetalThinBlockedAt` is used. -/
theorem alexanderThinOffLevelAt_of_cone (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0) (hpK : p ∈ K₀.vertices)
    (hf : ThinPiecePetalFreeAt K₀ ℓ p δ) (hc : ConeCapPetalFreeAt K₀ ℓ p δ)
    (hpush : ConeCapPushAt K₀ ℓ p δ) : AlexanderThinOffLevelAt K₀ ℓ p δ := by
  rw [alexanderThinOffLevelAt_iff]
  intro H a b c d S 𝓔 hI hpH
  have hcap : ∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p} := fun E hE hEl => by
    obtain ⟨r, hr, hEr⟩ := hI.caps.level E hE
    obtain ⟨Ψ⟩ := hI.caps.disk E hE
    obtain ⟨x, hx, -⟩ := chartInterior_nonempty Ψ
    have h1 : ℓ x = r := hEr hx
    have h2 : ℓ x = ℓ p := hEl hx
    exact hpH ((h1.symm.trans h2) ▸ hr)
  have hA : levelCaps 𝓔 ℓ p = ∅ := levelCaps_eq_empty hcap
  obtain ⟨φ⟩ := hI.sphere
  have hSc : IsClosed S := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
  by_cases hpS : p ∈ S
  swap
  · exact hf H a b c d S 𝓔 hI (petalCount_eq_zero_of_notMem hSc _ ℓ hpS)
  have hH : ∀ h ∈ H, h ∉ Icc c d := fun h hh => hI.off h hh fun e => hpH (e ▸ hh)
  have hoff : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ≠ ℓ p := fun v hv hvp hvl =>
    hvp (hI.unique v hv ⟨hvl ▸ hI.a_lt, hvl ▸ hI.lt_b⟩)
  obtain ⟨-, -, -, -, -, L, P, hL, hP, hLd, hLP, hPP, hslice, -⟩ :=
    exists_vertex_slice_polygons_of_capFamily hKf hK₀ ℓ H hH hI.sphere hI.caps hI.cover hpK hpS
      hI.c_lt hI.lt_d hoff
  refine exists_isPLBallFilling_of_petalThin_of_cone hℓ
    (coneThinFreeAt_of_petalFree_of_coneFree hf hc) hpush hI.isPetalThinInput (L := L) (P := P) ?_
  rw [hA]
  exact IsVertexLevelData.of_slice hL hP hLd hLP hPP hslice

/-- **The cone-cap reduction at the saddle vertices**: at every vertex with a neighbour below and
a neighbour above, the core of the thin piece (`ThinPieceCoreAt`), the petal-free pieces with cone
caps (`ConeCapPetalFreeAt`) and the push step with cone caps (`ConeCapPushAt`) hold, each for some
radius. No touching-cap or blocked Prop appears. -/
def AlexanderSaddleConeReduction : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
      (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
      (∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ) ∧ (∃ δ > 0, ConeCapPetalFreeAt K₀ ℓ p δ) ∧
        ∃ δ > 0, ConeCapPushAt K₀ ℓ p δ

/-- **At one vertex, from the cone-cap Props**, each for its own radius, to the thin pieces
without caps at the vertex level. -/
theorem exists_alexanderThinOffLevelAt_of_cone (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0) (hpK : p ∈ K₀.vertices)
    (hfree : ∃ δ > 0, ThinPiecePetalFreeAt K₀ ℓ p δ)
    (hcone : ∃ δ > 0, ConeCapPetalFreeAt K₀ ℓ p δ) (hpush : ∃ δ > 0, ConeCapPushAt K₀ ℓ p δ) :
    ∃ δ > 0, AlexanderThinOffLevelAt K₀ ℓ p δ := by
  obtain ⟨δ₁, hδ₁, hf⟩ := hfree
  obtain ⟨δ₂, hδ₂, hc⟩ := hcone
  obtain ⟨δ₃, hδ₃, hp⟩ := hpush
  exact ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃,
    alexanderThinOffLevelAt_of_cone hKf hK₀ hℓ hpK
      (hf.mono ((min_le_left _ _).trans (min_le_left _ _)))
      (hc.mono ((min_le_left _ _).trans (min_le_right _ _))) (hp.mono (min_le_right _ _))⟩

/-- **The thin pieces without caps at the vertex level from the cone-cap saddle reduction**:
local extrema are unconditional, saddles go through `exists_thinPiecePetalFreeAt_of_core` and the
cone-cap induction. -/
theorem alexanderThinOffLevelCase_of_saddleConeReduction (h : AlexanderSaddleConeReduction) :
    AlexanderThinOffLevelCase := by
  intro K₀ hK₀f hK₀ ℓ hℓ hinj p hp
  have hoff : ∀ {δ}, AlexanderThinPieceAt K₀ ℓ p δ → AlexanderThinOffLevelAt K₀ ℓ p δ :=
    alexanderThinOffLevelAt_of_thinPieceAt
  by_cases hmax : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < ℓ p
  · obtain ⟨δ, hδ, hT⟩ := alexanderThinPieceAt_of_localMax hK₀f hK₀ hℓ hp hmax
    exact ⟨δ, hδ, hoff hT⟩
  by_cases hmin : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ p < ℓ v
  · obtain ⟨δ, hδ, hT⟩ := alexanderThinPieceAt_of_localMin hK₀f hK₀ hℓ hp hmin
    exact ⟨δ, hδ, hoff hT⟩
  push Not at hmax hmin
  obtain ⟨σ, hσ, hpσ, v, hv, hvp, hle⟩ := hmax
  obtain ⟨τ, hτ, hpτ, w, hw, hwp, hle'⟩ := hmin
  have hvK : v ∈ K₀.vertices := K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (by simp)
  have hwK : w ∈ K₀.vertices := K₀.down_closed hτ (Finset.singleton_subset_iff.2 hw) (by simp)
  have hv' : ℓ p < ℓ v := lt_of_le_of_ne hle fun he => hvp (hinj hvK hp he.symm)
  have hw' : ℓ w < ℓ p := lt_of_le_of_ne hle' fun he => hwp (hinj hwK hp he)
  obtain ⟨hcore, hcone, hpush⟩ :=
    h K₀ hK₀f hK₀ ℓ hℓ hinj p hp ⟨τ, hτ, hpτ, w, hw, hw'⟩ ⟨σ, hσ, hpσ, v, hv, hv'⟩
  exact exists_alexanderThinOffLevelAt_of_cone hK₀f hK₀ hℓ hp
    (exists_thinPiecePetalFreeAt_of_core hK₀f hK₀ hℓ hinj hp hcore) hcone hpush

/-- **Alexander's theorem from the cone-cap reduction at the saddle vertices**: from
`ThinPieceCoreAt`, `ConeCapPetalFreeAt` and `ConeCapPushAt` alone. -/
theorem ballFilling_three_of_saddleConeReduction (h : AlexanderSaddleConeReduction) :
    BallFilling 3 :=
  ballFilling_three_of_thinOffLevelCase (alexanderThinOffLevelCase_of_saddleConeReduction h)

/-- The same reduction with the collar step `ConeCapCollarAt` in place of the push step. -/
def AlexanderSaddleConeCollarReduction : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
      (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
      (∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ) ∧ (∃ δ > 0, ConeCapPetalFreeAt K₀ ℓ p δ) ∧
        ∃ δ > 0, ConeCapCollarAt K₀ ℓ p δ

theorem alexanderSaddleConeReduction_of_collar (h : AlexanderSaddleConeCollarReduction) :
    AlexanderSaddleConeReduction := by
  intro K₀ hK₀f hK₀ ℓ hℓ hinj p hp hlo hhi
  obtain ⟨hcore, hcone, δ, hδ, hcol⟩ := h K₀ hK₀f hK₀ ℓ hℓ hinj p hp hlo hhi
  exact ⟨hcore, hcone, δ, hδ, coneCapPushAt_of_collarAt hℓ hcol⟩

/-- **Alexander's theorem from the collar form of the cone-cap reduction.** -/
theorem ballFilling_three_of_saddleConeCollarReduction (h : AlexanderSaddleConeCollarReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleConeReduction (alexanderSaddleConeReduction_of_collar h)

end ConeInduction

end FCT.Geometry
