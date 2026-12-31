module

public import FCT.Alexander.WalledTrackedInduction

/-!
# The entry of the walled induction keeps the caps off the levels pairwise disjoint

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the nested
petals at a saddle vertex `p` via the flat-box excision (route (A), W3 brief §37b, §46b).

* **The entry piece** (**`IsPetalThinInput.eventually_walledPiece_offLevel`**): the excised sphere
  of `IsPetalThinInput.eventually_walledPiece` (same proof) with a cap family in which two distinct
  caps are disjoint unless both are mixed caps of the cut disk `D₁` on one face of the box, at the
  level `ℓ p - ρ` or `ℓ p + ρ`. In particular the caps off the three levels are pairwise disjoint
  (`IsWalledOffLevelDisjoint`), and so are the caps at the level of `p`: the old caps off the level
  of `p` are pairwise disjoint and miss the box, and the old caps through `p` meet only in `p`,
  which the excision removes.
* **The planar steps for pieces with the invariant** (`PetalWalledPlanarStepsTrackedAt`, named
  Prop): `PetalWalledPlanarStepsInAt` with the four Props restricted to walled pieces whose caps off
  the levels are pairwise disjoint (`WalledIsolatedCapComplexTrackedAt`,
  `WalledInnermostPlanarTrackedAt`, `WalledNoCurvePlanarTrackedAt`, `WalledSlabBaseTrackedAt`); it
  follows from `PetalWalledPlanarStepsInAt` (`PetalWalledPlanarStepsInAt.tracked`).
* **The flat-box nested petals from it**
  (**`petalNestFlatBoxAt_of_petalWalledPlanarStepsTrackedAt`**): the walled induction keeping the
  invariant (`exists_isPLBallFilling_of_walledTracked`, `walledTrackedBlockedAt_of_planar`) from the
  entry piece.
* **Alexander's theorem from it** (`AlexanderSaddleWalledTrackedReduction`, named Prop, and
  **`ballFilling_three_of_saddleWalledTrackedReduction`**).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### The entry piece -/

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
  {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The entry step keeps the caps apart.** As `IsPetalThinInput.eventually_walledPiece` (same
proof): eventually for small `ρ`, the excised sphere `(S \ e⁻¹' ball (e p) ρ) ∪ D₁` is a walled
piece with walled level data at `{ℓ p - ρ, ℓ p, ℓ p + ρ}`, for a cap family in which two distinct
caps are disjoint unless both are mixed caps of `D₁` at one of the face levels `ℓ p ± ρ`. Hence the
caps off the three levels are pairwise disjoint (`IsWalledOffLevelDisjoint.of_pairwise`). -/
theorem IsPetalThinInput.eventually_walledPiece_offLevel (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) (he : IsGenericFlatBoxChart K₀ ℓ p e)
    (hpK : p ∈ K₀.vertices) (hcap : ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → p ∈ E)
    {l₀ : List (Fin 3 → ℝ)} (hl₀ : l₀ ∈ P) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) ∧
        ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
          (d₂ : PLHomeo D₂ (closedDisk 2)),
          chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ ∧
          chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ ∧
          D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ ∧ D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ ∧
          ∃ (𝓔' : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))),
            IsWalledPieceInput K₀ ℓ p δ (H ∪ {ℓ p - ρ, ℓ p, ℓ p + ρ}) a b
              (e ⁻¹' closedBall (e p) ρ) D₁ {ℓ p - ρ, ℓ p, ℓ p + ρ}
              ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔' ∧
            IsWalledLevelData ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔' ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} N ∧
            𝓔'.Pairwise (fun E E' => Disjoint E E' ∨
              ∃ r, (r = ℓ p - ρ ∨ r = ℓ p + ρ) ∧ E ∪ E' ⊆ D₁ ∩ {x | ℓ x = r}) ∧
            IsWalledOffLevelDisjoint ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} 𝓔' := by
  classical
  have hp : p ∈ S := hD.mem_of_petal hl₀
  have hdim := card_le_three_of_plHomeo_space hKf hK₀.some
  -- the caps of the level minus a small box are planar PL disks
  have hF4 : ∀ E ∈ 𝓔, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), E ⊆ {x | ℓ x = ℓ p} →
      Nonempty (PLHomeo (E \ e ⁻¹' ball (e p) ρ) (closedDisk 2)) := by
    intro E hE
    by_cases hEl : E ⊆ {x | ℓ x = ℓ p}
    · set Ψ := (hI.caps.disk E hE).some
      have hEA : E ⊆ levelCaps 𝓔 ℓ p := fun x hx => mem_sUnion_of_mem hx ⟨hE, hEl⟩
      have hpr := hD.mem_chartRim_of_petal hℓ hl₀ hEA hEl (hcap E hE hEl) Ψ
      filter_upwards [Ψ.eventually_disk_sdiff_box he.height hEl hpr] with ρ ⟨Ψ', _⟩ _
      exact ⟨Ψ'⟩
    · exact Eventually.of_forall fun _ h => absurd h hEl
  -- the caps off the level miss a small box
  have hF5 : ∀ h ∈ H, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), h ≠ ℓ p → ρ < |h - ℓ p| := by
    intro h _
    by_cases hh : h = ℓ p
    · exact Eventually.of_forall fun _ h' => absurd hh h'
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 hh))] with ρ hρ _ using hρ.2
  have hab : 0 < min (ℓ p - a) (b - ℓ p) :=
    lt_min (sub_pos.2 hI.a_lt) (sub_pos.2 hI.lt_b)
  filter_upwards [hI.sphere.some.eventually_affineBoxCut e hp,
    hI.eventually_face_levelData hKf hK₀ he.toIsFlatBoxChart hpK
      (hD.mem_closure_level_of_petal hl₀),
    hI.eventually_vertex_levelData hℓ hKf hdim hD he hpK,
    (hI.caps.finite.eventually_all).2 hF4, (Finset.eventually_all (I := H)).2 hF5,
    Ioo_mem_nhdsGT hab] with ρ ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII⟩ hface hvert hdisk hfar
    hρab
  have hρ : 0 < ρ := hρab.1
  have hρa : ρ < ℓ p - a := hρab.2.trans_le (min_le_left _ _)
  have hρb : ρ < b - ℓ p := hρab.2.trans_le (min_le_right _ _)
  refine ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, ?_⟩
  obtain ⟨N₁, 𝓡, hN₁, h𝓡f, h𝓡sub, h𝓡disk, h𝓡pw, -⟩ := hface hρ hcone d₁ d₂ h₁ hU hII
  obtain ⟨N₂, hN₂⟩ := hvert d₁ d₂ h₁ h₂ hU hII
  set Bl := e ⁻¹' ball (e p) ρ with hBl
  set X := (S \ Bl) ∪ D₁ with hX
  set 𝓔₀ : Set (Set (Fin 3 → ℝ)) := {E | E ∈ 𝓔 ∧ ¬ E ⊆ {x | ℓ x = ℓ p}} with h𝓔₀
  set 𝓔ₗ : Set (Set (Fin 3 → ℝ)) :=
    (fun E => E \ Bl) '' {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}} with h𝓔ₗ
  set 𝓔' := 𝓔₀ ∪ 𝓔ₗ ∪ 𝓡 with h𝓔'
  have hD₁S : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ := hU ▸ subset_union_left
  have hD₁box : ∀ x ∈ D₁, |ℓ x - ℓ p| ≤ ρ := fun x hx =>
    abs_sub_le_of_mem_box he.height (sphere_subset_closedBall (hD₁S hx))
  -- the levels of the caps
  have hlev₀ : ∀ E ∈ 𝓔₀, ∃ h ∈ H, h ≠ ℓ p ∧ ρ < |h - ℓ p| ∧ E ⊆ {x | ℓ x = h} := by
    rintro E ⟨hE, hEl⟩
    obtain ⟨h, hH, hEh⟩ := hI.caps.level E hE
    have hh : h ≠ ℓ p := fun h' => hEl (h' ▸ hEh)
    exact ⟨h, hH, hh, hfar h hH hh, hEh⟩
  have hlevₗ : ∀ E ∈ 𝓔ₗ, E ⊆ {x | ℓ x = ℓ p} := by
    rintro _ ⟨E, ⟨-, hEl⟩, rfl⟩ x hx
    exact hEl hx.1
  have hlevR : ∀ E ∈ 𝓡, E ⊆ {x | ℓ x = ℓ p - ρ} ∨ E ⊆ {x | ℓ x = ℓ p + ρ} := fun E hE =>
    (h𝓡sub E hE).2
  have hne₁ : ℓ p - ρ ≠ ℓ p := by linarith
  have hne₂ : ℓ p + ρ ≠ ℓ p := by linarith
  have hne₃ : ℓ p - ρ ≠ ℓ p + ρ := by linarith
  have hfarne : ∀ h, ρ < |h - ℓ p| → h ≠ ℓ p - ρ ∧ h ≠ ℓ p + ρ := fun h hh => by
    constructor <;> rintro rfl <;> simp [abs_of_pos hρ] at hh
  -- the caps off the level miss the box
  have hoffbox : ∀ E ∈ 𝓔₀, E ∩ Bl = ∅ := by
    intro E hE
    obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
    refine eq_empty_of_forall_notMem fun x ⟨hxE, hxB⟩ => ?_
    have := abs_sub_le_of_mem_box he.height (ball_subset_closedBall hxB)
    rw [hEh hxE] at this
    linarith
  -- distinct caps are disjoint, unless both are mixed caps of one face
  have hpair : 𝓔'.Pairwise (fun E E' => Disjoint E E' ∨
      ∃ r, (r = ℓ p - ρ ∨ r = ℓ p + ρ) ∧ E ∪ E' ⊆ D₁ ∩ {x | ℓ x = r}) := by
    have hR₀ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
      intro E hE E' hE'
      obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
      rcases hlevR E' hE' with h' | h'
      · exact inter_eq_empty_of_level_ne (hfarne h hh).1 hEh h'
      · exact inter_eq_empty_of_level_ne (hfarne h hh).2 hEh h'
    have hRₗ : ∀ E ∈ 𝓔ₗ, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
      intro E hE E' hE'
      rcases hlevR E' hE' with h' | h'
      · exact inter_eq_empty_of_level_ne hne₁.symm (hlevₗ E hE) h'
      · exact inter_eq_empty_of_level_ne hne₂.symm (hlevₗ E hE) h'
    have h₀ₗ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓔ₗ, E ∩ E' = ∅ := by
      intro E hE E' hE'
      obtain ⟨h, -, hh, -, hEh⟩ := hlev₀ E hE
      exact inter_eq_empty_of_level_ne hh hEh (hlevₗ E' hE')
    have hd : ∀ {E E' : Set (Fin 3 → ℝ)}, E ∩ E' = ∅ → Disjoint E E' ∨
        ∃ r, (r = ℓ p - ρ ∨ r = ℓ p + ρ) ∧ E ∪ E' ⊆ D₁ ∩ {x | ℓ x = r} :=
      fun h => Or.inl (Set.disjoint_iff_inter_eq_empty.2 h)
    intro E hE E' hE' hne
    rcases hE with (hE | hE) | hE <;> rcases hE' with (hE' | hE') | hE'
    · rcases hI.caps.touch hE.1 hE'.1 hne with h | ⟨h1, -, -⟩
      · exact Or.inl h
      · exact absurd h1 hE.2
    · exact hd (h₀ₗ E hE E' hE')
    · exact hd (hR₀ E hE E' hE')
    · exact hd (by rw [inter_comm]; exact h₀ₗ E' hE' E hE)
    · obtain ⟨E₁, ⟨hE₁, -⟩, rfl⟩ := hE
      obtain ⟨E₂, ⟨hE₂, -⟩, rfl⟩ := hE'
      have hne' : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
      refine hd (eq_empty_of_forall_notMem fun x ⟨hx₁, hx₂⟩ => ?_)
      rcases hI.caps.touch hE₁ hE₂ hne' with h | ⟨-, -, h3⟩
      · exact Set.disjoint_left.1 h hx₁.1 hx₂.1
      · have : x = p := h3 ⟨hx₁.1, hx₂.1⟩
        exact hx₁.2 (this ▸ (by rw [hBl, mem_preimage]; exact mem_ball_self hρ))
    · exact hd (hRₗ E hE E' hE')
    · exact hd (by rw [inter_comm]; exact hR₀ E' hE' E hE)
    · exact hd (by rw [inter_comm]; exact hRₗ E' hE' E hE)
    · have hsub := fun {F} (hF : F ∈ 𝓡) => (h𝓡sub F hF).1
      rcases hlevR E hE with h | h <;> rcases hlevR E' hE' with h' | h'
      · exact Or.inr ⟨ℓ p - ρ, Or.inl rfl, union_subset (subset_inter (hsub hE) h)
          (subset_inter (hsub hE') h')⟩
      · exact hd (inter_eq_empty_of_level_ne hne₃ h h')
      · exact hd (inter_eq_empty_of_level_ne hne₃.symm h h')
      · exact Or.inr ⟨ℓ p + ρ, Or.inr rfl, union_subset (subset_inter (hsub hE) h)
          (subset_inter (hsub hE') h')⟩
  have hoff : IsWalledOffLevelDisjoint ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} 𝓔' :=
    IsWalledOffLevelDisjoint.of_pairwise fun E hE E' hE' hne =>
      (hpair hE hE' hne).imp_right fun ⟨r, hr, hl⟩ =>
        ⟨r, by rcases hr with rfl | rfl <;> simp, hl.trans inter_subset_right⟩
  refine ⟨𝓔', N₁ ∪ N₂, ⟨?_, ?_, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, ?_, ?_, ?_, ?_⟩, ?_,
    hpair, hoff⟩
  · -- heights
    intro h hh hhp v hv hvh
    rcases Finset.mem_union.1 hh with hH | hR
    · exact hI.heights h hH hhp v hv hvh
    · have hvab : ℓ v ∈ Ioo a b := by
        rw [hvh]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · constructor <;> linarith
        · exact absurd rfl hhp
        · constructor <;> linarith
      have := hI.unique v hv hvab
      subst this
      exact hhp hvh.symm
  · -- the levels are heights
    exact Finset.subset_union_right
  · -- the excised sphere is a PL sphere
    exact hI.sphere.some.nonempty_plHomeo_affineBoxCut e hp hρ hcone d₁ hD₁S h₁
  · -- the slab
    rintro x (⟨hxS, -⟩ | hxD)
    · exact hI.slab hxS
    · have := abs_le.1 (hD₁box x hxD)
      exact ⟨by linarith, by linarith⟩
  · -- the caps
    refine ⟨((hI.caps.finite.subset (t := 𝓔₀) fun E hE => hE.1).union
        ((hI.caps.finite.subset (t := {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}})
          fun E hE => hE.1).image _)).union h𝓡f, ?_, ?_, ?_, ?_⟩
    · rintro E ((hE | ⟨E, ⟨hE, -⟩, rfl⟩) | hE)
      · intro x hx
        refine Or.inl ⟨hI.caps.subset E hE.1 hx, fun hxB => ?_⟩
        have : x ∈ E ∩ Bl := ⟨hx, hxB⟩
        rw [hoffbox E hE] at this
        exact this
      · exact fun x hx => Or.inl ⟨hI.caps.subset E hE hx.1, hx.2⟩
      · exact fun x hx => Or.inr ((h𝓡sub E hE).1 hx)
    · rintro E ((hE | hE) | hE)
      · obtain ⟨h, hH, -, -, hEh⟩ := hlev₀ E hE
        exact ⟨h, Finset.mem_union_left _ hH, hEh⟩
      · exact ⟨ℓ p, by simp, hlevₗ E hE⟩
      · rcases hlevR E hE with h | h
        · exact ⟨ℓ p - ρ, by simp, h⟩
        · exact ⟨ℓ p + ρ, by simp, h⟩
    · rintro E ((hE | ⟨E, ⟨hE, hEl⟩, rfl⟩) | hE)
      · exact hI.caps.disk E hE.1
      · exact hdisk E hE hEl
      · exact h𝓡disk E hE
    · -- two caps meet only in their rims
      have hempty : ∀ {E E' : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
          (Ψ' : PLHomeo E' (closedDisk 2)), E ∩ E' = ∅ → E ∩ E' ⊆ chartRim Ψ ∩ chartRim Ψ' :=
        fun _ _ h => h ▸ empty_subset _
      have hR₀ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
        intro E hE E' hE'
        obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
        rcases hlevR E' hE' with h' | h'
        · exact inter_eq_empty_of_level_ne (hfarne h hh).1 hEh h'
        · exact inter_eq_empty_of_level_ne (hfarne h hh).2 hEh h'
      have hRₗ : ∀ E ∈ 𝓔ₗ, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
        intro E hE E' hE'
        rcases hlevR E' hE' with h' | h'
        · exact inter_eq_empty_of_level_ne hne₁.symm (hlevₗ E hE) h'
        · exact inter_eq_empty_of_level_ne hne₂.symm (hlevₗ E hE) h'
      have h₀ₗ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓔ₗ, E ∩ E' = ∅ := by
        intro E hE E' hE'
        obtain ⟨h, -, hh, -, hEh⟩ := hlev₀ E hE
        exact inter_eq_empty_of_level_ne hh hEh (hlevₗ E' hE')
      intro E hE E' hE' hne Ψ Ψ'
      rcases hE with (hE | hE) | hE <;> rcases hE' with (hE' | hE') | hE'
      · -- two caps off the level
        refine hempty Ψ Ψ' ?_
        rcases hI.caps.touch hE.1 hE'.1 hne with hd | ⟨h1, -, -⟩
        · exact hd.inter_eq
        · exact absurd h1 hE.2
      · exact hempty Ψ Ψ' (h₀ₗ E hE E' hE')
      · exact hempty Ψ Ψ' (hR₀ E hE E' hE')
      · exact hempty Ψ Ψ' (by rw [inter_comm]; exact h₀ₗ E' hE' E hE)
      · -- two caps of the level minus the box
        obtain ⟨E₁, ⟨hE₁, -⟩, rfl⟩ := hE
        obtain ⟨E₂, ⟨hE₂, -⟩, rfl⟩ := hE'
        have hne' : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
        refine hempty Ψ Ψ' (eq_empty_of_forall_notMem fun x ⟨hx₁, hx₂⟩ => ?_)
        rcases hI.caps.touch hE₁ hE₂ hne' with hd | ⟨-, -, h3⟩
        · exact Set.disjoint_left.1 hd hx₁.1 hx₂.1
        · have : x = p := h3 ⟨hx₁.1, hx₂.1⟩
          exact hx₁.2 (this ▸ (by rw [hBl, mem_preimage]; exact mem_ball_self hρ))
      · exact hempty Ψ Ψ' (hRₗ E hE E' hE')
      · exact hempty Ψ Ψ' (by rw [inter_comm]; exact hR₀ E' hE' E hE)
      · exact hempty Ψ Ψ' (by rw [inter_comm]; exact hRₗ E' hE' E hE)
      · exact h𝓡pw hE hE' hne Ψ Ψ'
  · -- the cover
    rintro x (⟨hxS, hxB⟩ | hxD)
    · rcases hI.cover hxS with hxK | hxE
      · exact Or.inl (Or.inl ⟨hxK, by rwa [interior_preimage_closedBall hρ]⟩)
      · obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 hxE
        by_cases hEl : E ⊆ {x | ℓ x = ℓ p}
        · exact Or.inr (mem_sUnion_of_mem (t := E \ Bl) ⟨hxE, hxB⟩
            (Or.inl (Or.inr ⟨E, ⟨hE, hEl⟩, rfl⟩)))
        · exact Or.inr (mem_sUnion_of_mem hxE (Or.inl (Or.inl ⟨hE, hEl⟩)))
    · exact Or.inl (Or.inr hxD)
  · -- the level data
    have hN₁' : IsWalledLevelData X 𝓔' ℓ {ℓ p - ρ, ℓ p + ρ} N₁ := by
      have := hN₁.union_caps_of_level (𝓕 := 𝓔₀ ∪ 𝓔ₗ) (by
        rintro E (hE | hE)
        · obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
          refine ⟨h, ?_, hEh⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact hfarne h hh
        · refine ⟨ℓ p, ?_, hlevₗ E hE⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne₁.symm, hne₂.symm⟩)
      rwa [union_comm] at this
    have hN₂' : IsWalledLevelData X 𝓔' ℓ {ℓ p} N₂ := by
      have := hN₂.union_caps_of_level (𝓕 := 𝓔₀ ∪ 𝓡) (by
        rintro E (hE | hE)
        · obtain ⟨h, -, hh, -, hEh⟩ := hlev₀ E hE
          exact ⟨h, by simpa using hh, hEh⟩
        · rcases hlevR E hE with h' | h'
          · exact ⟨ℓ p - ρ, by simpa using hne₁, h'⟩
          · exact ⟨ℓ p + ρ, by simpa using hne₂, h'⟩)
      have h𝓔eq : 𝓔ₗ ∪ (𝓔₀ ∪ 𝓡) = 𝓔' := by
        ext E
        simp only [h𝓔', mem_union]
        tauto
      rwa [h𝓔eq] at this
    have hR : ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ) = {ℓ p - ρ, ℓ p + ρ} ∪ {ℓ p} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
    rw [hR]
    exact hN₁'.union hN₂' (Finset.disjoint_singleton_right.2 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne₁.symm, hne₂.symm⟩))

end Entry

/-! ### The planar steps and the assembly -/

section Assembly

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The planar walled steps for pieces with the invariant** (named Prop). As
`PetalWalledPlanarStepsInAt`, with the complexes of the flat moves, the planar cases and the
localized base pieces asked for only for walled pieces whose caps off the three levels are pairwise
disjoint, at the box `univ`, the sheet wall and the levels `{ℓ p - ρ, ℓ p, ℓ p + ρ}`. -/
def PetalWalledPlanarStepsTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        WalledIsolatedCapComplexTrackedAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledInnermostPlanarTrackedAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurvePlanarTrackedAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseTrackedAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- The planar walled steps for all pieces give those for pieces with the invariant. -/
theorem PetalWalledPlanarStepsInAt.tracked (h : PetalWalledPlanarStepsInAt K₀ ℓ p δ) :
    PetalWalledPlanarStepsTrackedAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD e he =>
    (h H a b c d S 𝓔 L P hI hD e he).mono fun _ hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII => by
      obtain ⟨hK, hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
      exact ⟨hK.tracked, hs.tracked, hnc.tracked, hbase.tracked⟩

/-- **The flat-box nested petals from the planar walled steps for pieces with the invariant.** The
entry piece has the invariant (`IsPetalThinInput.eventually_walledPiece_offLevel`), lies in the
sheet wall off its caps (`IsWalledPieceInput.sheetWall`), and the walled induction keeping the
invariant fills it (`exists_isPLBallFilling_of_walledTracked`, `walledTrackedBlockedAt_of_planar`).
-/
theorem petalNestFlatBoxAt_of_petalWalledPlanarStepsTrackedAt
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices)
    (h : PetalWalledPlanarStepsTrackedAt K₀ ℓ p δ) : PetalNestFlatBoxAt K₀ ℓ p δ := by
  intro hKf hℓ H a b c d S 𝓔 L P hI hD hcap _ _ hinn _
  obtain ⟨l₀, hl₀, -⟩ := hinn
  obtain ⟨e, he⟩ := exists_isGenericFlatBoxChart_of_plHomeo hKf hK₀.some hℓ hI.apply_ne
  obtain ⟨ρ, ⟨⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, 𝓔', N, hW, hN, -, hQ⟩, hb⟩, hρ⟩ :=
    (((hI.eventually_walledPiece_offLevel hKf hK₀ hℓ hD he hpK hcap hl₀).and
      (h H a b c d S 𝓔 L P hI hD e he)).and self_mem_nhdsWithin).exists
  obtain ⟨hK, hs, hnc, hbase⟩ := hb hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_walledTracked hℓ
    (walledTrackedBlockedAt_of_planar hℓ hKf hK hs hnc hbase) (hW.sheetWall hρ) hN hQ
  exact ⟨e, he.toIsFlatBoxChart, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩

/-- **The walled saddle reduction for pieces with the invariant** (named Prop): the rim-disk case,
the touching rim case and, at every saddle vertex `p`, for one radius `δ`, the planar walled steps
for pieces whose caps off the levels are pairwise disjoint (`PetalWalledPlanarStepsTrackedAt`). -/
def AlexanderSaddleWalledTrackedReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledPlanarStepsTrackedAt K₀ ℓ p δ

/-- **Alexander's theorem from the walled saddle reduction for pieces with the invariant.** -/
theorem ballFilling_three_of_saddleWalledTrackedReduction
    (h : AlexanderSaddleWalledTrackedReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddlePetalFlatBoxReduction ⟨h.1, h.2.1,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
      obtain ⟨δ, hδ, hst⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
      exact ⟨δ, hδ, petalNestFlatBoxAt_of_petalWalledPlanarStepsTrackedAt hK₀ hp hst⟩⟩

end Assembly

end FCT.Geometry
