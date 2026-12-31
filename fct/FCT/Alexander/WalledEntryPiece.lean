module

public import FCT.Alexander.NecklacePairing
public import FCT.Alexander.WalledFace
public import FCT.Alexander.NecklaceLevel

/-!
# The entry step of the walled induction: the excised sphere is a walled piece

Part of the walled induction for the nested petals (PLAN §5.2 W3, step 10; W3 brief §39b, step 1):
for a generic flat box chart `e` at `p` and every small `ρ > 0`, the sphere `S` is the cone from
`p` inside the box `U = e⁻¹' closedBall (e p) ρ`, the box boundary is cut along the link into two
planar PL disks `D₁`, `D₂`, and the excised sphere `X = (S \ e⁻¹' ball (e p) ρ) ∪ D₁` is a walled
piece (`IsWalledPieceInput`, wall `D₁`, levels `R = {ℓ p - ρ, ℓ p, ℓ p + ρ}`) with walled level data
at `R`.

* The caps of the piece: the caps of `S` off the level of `p` (they miss the small box), the caps
  of the level minus the open box (planar PL disks by `PLHomeo.eventually_disk_sdiff_box`, since `p`
  is on their rims, `IsVertexLevelData.mem_chartRim_of_petal`), and the mixed caps of the two faces
  (`IsPetalThinInput.eventually_face_levelData`).
* The level data: the slice circles and mixed caps at `ℓ p ± ρ`
  (`IsPetalThinInput.eventually_face_levelData`) and the circles and necklaces at `ℓ p`
  (`IsPetalThinInput.eventually_vertex_levelData`), each extended by the caps at the other levels
  (`IsWalledLevelData.union_caps_of_level`) and combined (`IsWalledLevelData.union`).
* **`IsPetalThinInput.eventually_walledPiece`**: the entry step in `∀ᶠ ρ` form.
* **`PetalWalledBlockedAt`** (named Prop: `WalledBlockedAt` for the small boxes of generic flat box
  charts and the cuts of their boundaries along the link, given the induction hypothesis of
  `PetalNestFlatBoxAt`) and **`petalNestFlatBoxAt_of_petalWalledBlockedAt`**: the flat-box nested
  petals (`PetalNestFlatBoxAt`) follow by the walled induction (`exists_isPLBallFilling_of_walled`).
  `petalWalledBlockedAt_of_forall` is the form without the sphere.
* **`AlexanderSaddleWalledReduction`** (named Prop) and
  **`ballFilling_three_of_saddleWalledReduction`**: Alexander's theorem from the rim cases and the
  blocked walled pieces at the saddle vertices; the Prop holds once Alexander's theorem does
  (`alexanderSaddleWalledReduction_of_ballFilling`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

section Box

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ : ℝ}

/-- Points of the box `e⁻¹' closedBall (e p) ρ` of a chart with first coordinate `ℓ` are within `ρ`
of the height of `p`. -/
theorem abs_sub_le_of_mem_box (he : ∀ x, e x 0 = ℓ x) {x : Fin 3 → ℝ}
    (hx : x ∈ e ⁻¹' closedBall (e p) ρ) : |ℓ x - ℓ p| ≤ ρ := by
  rw [← he, ← he, ← Real.norm_eq_abs, ← Pi.sub_apply]
  exact (norm_le_pi_norm _ 0).trans (by rw [← dist_eq_norm]; exact hx)

/-- Two sets in different levels are disjoint. -/
theorem inter_eq_empty_of_level_ne {X Y : Set (Fin 3 → ℝ)} {r s : ℝ} (hrs : r ≠ s)
    (hX : X ⊆ {x | ℓ x = r}) (hY : Y ⊆ {x | ℓ x = s}) : X ∩ Y = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => hrs ((hX hx.1).symm.trans (hY hx.2))

/-- The interior of the box of a chart is the open box. -/
theorem interior_preimage_closedBall (hρ : 0 < ρ) :
    interior (e ⁻¹' closedBall (e p) ρ) = e ⁻¹' ball (e p) ρ := by
  change interior (e.toHomeomorph ⁻¹' closedBall (e p) ρ) = e.toHomeomorph ⁻¹' ball (e p) ρ
  rw [← Homeomorph.preimage_interior, interior_closedBall _ hρ.ne']

end Box

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
  {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The entry step of the walled induction.** Let `S` be a relaxed thin piece of a sphere complex
`K₀` with level data at the vertex `p`, every cap of the level of `p` through `p`, and a petal. For
a generic flat box chart `e` and every small `ρ > 0`, inside the box `U = e⁻¹' closedBall (e p) ρ`
the sphere is the cone from `p` over its link, the box boundary is cut along the link into two
planar PL disks `D₁`, `D₂`, and the excised sphere `(S \ e⁻¹' ball (e p) ρ) ∪ D₁` is a walled piece
with wall `D₁` and levels `{ℓ p - ρ, ℓ p, ℓ p + ρ}`, with walled level data at these levels. -/
theorem IsPetalThinInput.eventually_walledPiece (hKf : K₀.faces.Finite)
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
            IsWalledLevelData ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔' ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} N := by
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
  refine ⟨𝓔', N₁ ∪ N₂, ⟨?_, ?_, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, ?_, ?_, ?_, ?_⟩, ?_⟩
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

/-- **The blocked walled pieces of the nested petals** (named Prop). For every relaxed thin piece
`S` at `p` with vertex level data, given the induction hypothesis of `PetalNestFlatBoxAt` (pieces
with the same `a`, `b` and a smaller `thinPieceCount` bound balls), every generic flat box chart
`e` at `p`, every small `ρ > 0` for which `S` is the cone from `p` inside the box
`e⁻¹' closedBall (e p) ρ`, and every cut `D₁ ∪ D₂` of the box boundary along the link into planar
PL disks: the blocked walled pieces with box `e⁻¹' closedBall (e p) ρ`, wall `D₁` and levels
`{ℓ p - ρ, ℓ p, ℓ p + ρ}` bound balls (`WalledBlockedAt`). The induction hypothesis is what the
base pieces outside the box levels need (`exists_isPLBallFilling_of_inter_level_eq_empty`). -/
def PetalWalledBlockedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    (∀ H' c' d' S' 𝓔' (L' P' : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' →
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L' P' →
      thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B') →
    ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        WalledBlockedAt K₀ ℓ p δ (e ⁻¹' closedBall (e p) ρ) D₁ {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- The blocked walled pieces of the nested petals, from `WalledBlockedAt` for all small boxes of
generic flat box charts and all their cuts. -/
theorem petalWalledBlockedAt_of_forall
    (h : ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = chartRim d₂ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = chartRim d₁ →
        WalledBlockedAt K₀ ℓ p δ (e ⁻¹' closedBall (e p) ρ) D₁ {ℓ p - ρ, ℓ p, ℓ p + ρ}) :
    PetalWalledBlockedAt K₀ ℓ p δ := fun _ _ _ _ _ _ _ _ _ _ _ _ e he =>
  (h e he).mono fun _ hρ _ D₁ D₂ d₁ d₂ h₁ h₂ hU hII =>
    hρ D₁ D₂ d₁ d₂ (h₁.trans h₂.symm) hU (hII.trans h₁.symm)

/-- The blocked walled pieces of the nested petals bound balls once Alexander's theorem holds. -/
theorem petalWalledBlockedAt_of_ballFilling (hB : BallFilling 3) :
    PetalWalledBlockedAt K₀ ℓ p δ :=
  petalWalledBlockedAt_of_forall fun _ _ =>
    Eventually.of_forall fun _ _ _ _ _ _ _ _ => walledBlockedAt_of_ballFilling hB

/-- **The flat-box nested petals from the blocked walled pieces.** For a finite sphere complex
`K₀` and a vertex `p`, the flat-box nested petals hold at `p` (`PetalNestFlatBoxAt`) once the
blocked walled pieces of the nested petals do (`PetalWalledBlockedAt`): the excised sphere is a
walled piece (`IsPetalThinInput.eventually_walledPiece`) and the walled induction gives its ball
(`exists_isPLBallFilling_of_walled`). -/
theorem petalNestFlatBoxAt_of_petalWalledBlockedAt
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices)
    (hbl : PetalWalledBlockedAt K₀ ℓ p δ) : PetalNestFlatBoxAt K₀ ℓ p δ := by
  intro hKf hℓ H a b c d S 𝓔 L P hI hD hcap _ _ hinn ih
  obtain ⟨l₀, hl₀, -⟩ := hinn
  obtain ⟨e, he⟩ := exists_isGenericFlatBoxChart_of_plHomeo hKf hK₀.some hℓ hI.apply_ne
  obtain ⟨ρ, ⟨⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, 𝓔', N, hW, hN⟩, hb⟩, hρ⟩ :=
    (((hI.eventually_walledPiece hKf hK₀ hℓ hD he hpK hcap hl₀).and
      (hbl H a b c d S 𝓔 L P hI hD ih e he)).and self_mem_nhdsWithin).exists
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_walled hℓ
    (hb hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII) hW hN
  exact ⟨e, he.toIsFlatBoxChart, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩

/-- **The walled saddle reduction** (named Prop): the rim-disk case (`RimDiskFillingZero`), the
touching rim case (`RimTouchFillingZero`), and at every saddle vertex `p`, for one radius `δ`, the
blocked walled pieces of the nested petals (`PetalWalledBlockedAt`). -/
def AlexanderSaddleWalledReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledBlockedAt K₀ ℓ p δ

/-- The walled saddle reduction gives the petal flat-box reduction. -/
theorem alexanderSaddlePetalFlatBoxReduction_of_walled (h : AlexanderSaddleWalledReduction) :
    AlexanderSaddlePetalFlatBoxReduction :=
  ⟨h.1, h.2.1, fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
    obtain ⟨δ, hδ, hbl⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
    exact ⟨δ, hδ, petalNestFlatBoxAt_of_petalWalledBlockedAt hK₀ hp hbl⟩⟩

/-- **Alexander's theorem from the walled saddle reduction.** -/
theorem ballFilling_three_of_saddleWalledReduction (h : AlexanderSaddleWalledReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddlePetalFlatBoxReduction (alexanderSaddlePetalFlatBoxReduction_of_walled h)

/-- The walled saddle reduction holds once Alexander's theorem does. -/
theorem alexanderSaddleWalledReduction_of_ballFilling (hB : BallFilling 3) :
    AlexanderSaddleWalledReduction :=
  ⟨rimDiskFillingZero_of_ballFilling hB, rimTouchFillingZero_of_ballFilling hB,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, petalWalledBlockedAt_of_ballFilling hB⟩⟩

end Entry

end FCT.Geometry
