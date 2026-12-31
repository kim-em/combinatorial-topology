module

public import FCT.Alexander.WalledSheet
public import FCT.Alexander.WalledSlabBase

/-!
# The sheet wall off the face levels

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals with the sheet wall (`FCT.Alexander.WalledSheet`). The sheet wall
`((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ D₁` contains the parts of the cut disk `D₁` on the top and
bottom faces of the box. These are two-dimensional at the levels `ℓ p ± ρ`, so any complex
containing the wall has vertices there, possibly inside the cap moved by a flat move (W3 brief
§47b, open issue 1). They lie in the mixed caps of the entry piece, so the wall can be shrunk:

* **The face levels of the cut disk lie in the caps**
  (`IsPetalThinInput.eventually_face_levelData_cover`,
  `IsPetalThinInput.eventually_walledPiece_faceCaps`): the face data and the entry step of
  `FCT.Alexander.WalledFace` and `FCT.Alexander.WalledEntryPiece`, with the cover of
  `D₁ ∩ {ℓ = ℓ p ± ρ}` by the mixed caps exported.
* **The sheet wall off the faces** `((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ⁻¹' {ℓ p ± ρ})`:
  the excised sphere is a walled piece for it (`IsWalledPieceInput.sheetWallOff`); at the face
  levels the wall lies in `K₀.space` (`sheetWallOff_inter_face_subset`), so off their caps the
  slices of every piece at these levels lie in `K₀.space`
  (`IsWalledPieceInput.inter_face_subset_space_union`).
* **The entry with it**: `PetalWalledBlockedOffAt` (named Prop),
  `petalNestFlatBoxAt_of_petalWalledBlockedOffAt`, `AlexanderSaddleWalledOffReduction`,
  `ballFilling_three_of_saddleWalledOffReduction`; and from the steps, `PetalWalledStepsOffAt`
  (named Prop) and `petalWalledBlockedOffAt_of_steps`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### The face levels of the cut disk lie in the caps -/

section Face

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
  {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The walled level data at the faces of the flat box, with the cover of the wall.** As
`IsPetalThinInput.eventually_face_levelData`, and moreover the mixed caps cover the part of the
cut disk `D₁` at each face level `ℓ p ± ρ`. -/
theorem IsPetalThinInput.eventually_face_levelData_cover (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) (he : IsFlatBoxChart K₀ ℓ p e)
    (hpK : p ∈ K₀.vertices) (hpcl : p ∈ closure ((S ∩ {x | ℓ x = ℓ p}) \ {p})) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ →
      S ∩ e ⁻¹' closedBall (e p) ρ = insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ {D₁ D₂ : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2)), PLHomeo D₂ (closedDisk 2) →
      chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ → D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ →
      D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
      ∃ (N : Finset (Set (Fin 3 → ℝ))) (𝓡 : Set (Set (Fin 3 → ℝ))),
        IsWalledLevelData ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓡 ℓ {ℓ p - ρ, ℓ p + ρ} N ∧
        𝓡.Finite ∧
        (∀ R ∈ 𝓡, R ⊆ D₁ ∧ (R ⊆ {x | ℓ x = ℓ p - ρ} ∨ R ⊆ {x | ℓ x = ℓ p + ρ})) ∧
        (∀ R ∈ 𝓡, Nonempty (PLHomeo R (closedDisk 2))) ∧
        𝓡.Pairwise (fun R R' => ∀ (Ψ₁ : PLHomeo R (closedDisk 2))
          (Ψ₂ : PLHomeo R' (closedDisk 2)), R ∩ R' ⊆ chartRim Ψ₁ ∩ chartRim Ψ₂) ∧
        (∀ C ∈ N, C ⊆ S) ∧ ∀ r, |r - ℓ p| = ρ → D₁ ∩ {x | ℓ x = r} ⊆ ⋃₀ 𝓡 := by
  classical
  filter_upwards [hI.eventually_face_crosscuts hKf hK₀ he hpK] with ρ hρc hρ hcone D₁ D₂ d₁ d₂
    h₁ hU hII
  have hT : IsPreconnected (S ∩ e ⁻¹' Metric.sphere (e p) ρ) := h₁ ▸ isPreconnected_chartRim d₁
  have hz := exists_mem_link_level hρ hcone hpcl
  have hSD : S ∩ e ⁻¹' Metric.sphere (e p) ρ ⊆ D₁ := h₁ ▸ chartRim_subset d₁
  -- one face
  have hface : ∀ r, |r - ℓ p| = ρ → ∃ (N : Finset (Set (Fin 3 → ℝ)))
      (𝓡 : Set (Set (Fin 3 → ℝ))), (∀ C ∈ N, Nonempty (PLHomeo C (diskBoundary 2))) ∧
      (∀ C ∈ N, C ⊆ {x | ℓ x = r}) ∧ (N : Set (Set (Fin 3 → ℝ))).Pairwise Disjoint ∧
      ⋃₀ (N : Set (Set (Fin 3 → ℝ))) = S ∩ {x | ℓ x = r} ∧ 𝓡.Finite ∧
      (∀ R ∈ 𝓡, R ⊆ D₁ ∩ {x | ℓ x = r}) ∧ (∀ R ∈ 𝓡, Nonempty (PLHomeo R (closedDisk 2))) ∧
      𝓡.Pairwise (fun R R' => ∀ (Ψ₁ : PLHomeo R (closedDisk 2))
        (Ψ₂ : PLHomeo R' (closedDisk 2)), R ∩ R' ⊆ chartRim Ψ₁ ∩ chartRim Ψ₂) ∧
      (∀ C ∈ N, ∀ R ∈ 𝓡, ∀ Ψ : PLHomeo R (closedDisk 2), C ∩ R ⊆ chartRim Ψ) ∧
      D₁ ∩ {x | ℓ x = r} ⊆ ⋃₀ 𝓡 := by
    intro r hr
    obtain ⟨L, hL, hLd, hLU, hcr⟩ := hρc hρ r hr
    obtain ⟨𝓡, hf, hsub, hdisk, hpw, hrim, hcov⟩ :=
      exists_mixed_caps he.height hρ hr d₁ d₂ h₁ hU hII hLd hLU fun l hl =>
        hcr l hl (exists_notMem_ball_of_slice he.height hρ hr hcone hT hz hL hLd hLU hl)
    have hlT : ∀ l ∈ L, polygonSet l ⊆ S ∩ {x | ℓ x = r} := fun l hl x hx =>
      hLU ▸ mem_biUnion hl hx
    refine ⟨L.image polygonSet, 𝓡, ?_, ?_, ?_, ?_, hf, hsub, hdisk, hpw, ?_, hcov⟩
    · intro C hC
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
      exact (hL l hl).nonempty_plHomeo
    · intro C hC
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
      exact fun x hx => (hlT l hl hx).2
    · intro C hC C' hC' hne
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hC'
      exact hLd hl hl' fun h => hne (h ▸ rfl)
    · rw [← hLU, Finset.coe_image, sUnion_image]
      rfl
    · intro C hC
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
      exact hrim l hl
  have hr₁ : |(ℓ p - ρ) - ℓ p| = ρ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ]
  have hr₂ : |(ℓ p + ρ) - ℓ p| = ρ := by
    rw [add_sub_cancel_left, abs_of_pos hρ]
  obtain ⟨N₁, 𝓡₁, hN₁c, hN₁l, hN₁d, hN₁S, hf₁, hsub₁, hdisk₁, hpw₁, hrim₁, hcov₁⟩ :=
    hface _ hr₁
  obtain ⟨N₂, 𝓡₂, hN₂c, hN₂l, hN₂d, hN₂S, hf₂, hsub₂, hdisk₂, hpw₂, hrim₂, hcov₂⟩ :=
    hface _ hr₂
  have hne : ℓ p - ρ ≠ ℓ p + ρ := by linarith
  have hlev : ∀ {A B : Set (Fin 3 → ℝ)} {s t : ℝ}, s ≠ t → A ⊆ {x | ℓ x = s} →
      B ⊆ {x | ℓ x = t} → A ∩ B = ∅ := fun hst hA hB =>
    eq_empty_of_forall_notMem fun x hx => hst ((hA hx.1).symm.trans (hB hx.2))
  set 𝓡 := 𝓡₁ ∪ 𝓡₂ with h𝓡
  have hcov' : ∀ {𝓡' : Set (Set (Fin 3 → ℝ))} {r : ℝ}, 𝓡' ⊆ 𝓡 →
      (∀ R ∈ 𝓡', R ⊆ D₁ ∩ {x | ℓ x = r}) → D₁ ∩ {x | ℓ x = r} ⊆ ⋃₀ 𝓡' →
      D₁ ∩ {x | ℓ x = r} ⊆ ⋃₀ {E | E ∈ 𝓡 ∧ E ⊆ {x | ℓ x = r}} := by
    intro 𝓡' r h𝓡' hs hc x hx
    obtain ⟨R, hR, hxR⟩ := mem_sUnion.1 (hc hx)
    exact mem_sUnion_of_mem hxR ⟨h𝓡' hR, fun y hy => (hs R hR hy).2⟩
  have hd₁ := isWalledLevelData_excised_level (𝓔 := 𝓡) he.height hρ hcone hSD hr₁ hN₁c hN₁l
    hN₁d hN₁S
    (by
      rintro C hC E (hE | hE) Ψ
      · exact hrim₁ C hC E hE Ψ
      · rw [hlev hne (hN₁l C hC) fun x hx => (hsub₂ E hE hx).2]
        exact empty_subset _)
    (hcov' subset_union_left hsub₁ hcov₁)
  have hd₂ := isWalledLevelData_excised_level (𝓔 := 𝓡) he.height hρ hcone hSD hr₂ hN₂c hN₂l
    hN₂d hN₂S
    (by
      rintro C hC E (hE | hE) Ψ
      · rw [hlev hne.symm (hN₂l C hC) fun x hx => (hsub₁ E hE hx).2]
        exact empty_subset _
      · exact hrim₂ C hC E hE Ψ)
    (hcov' subset_union_right hsub₂ hcov₂)
  refine ⟨N₁ ∪ N₂, 𝓡, ?_, hf₁.union hf₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.insert_eq]
    exact hd₁.union hd₂ (Finset.disjoint_singleton.2 hne)
  · rintro R (hR | hR)
    · exact ⟨fun x hx => (hsub₁ R hR hx).1, Or.inl fun x hx => (hsub₁ R hR hx).2⟩
    · exact ⟨fun x hx => (hsub₂ R hR hx).1, Or.inr fun x hx => (hsub₂ R hR hx).2⟩
  · rintro R (hR | hR)
    · exact hdisk₁ R hR
    · exact hdisk₂ R hR
  · refine pairwise_union.2 ⟨hpw₁, hpw₂, fun R hR R' hR' _ => ⟨fun Ψ₁ Ψ₂ => ?_, fun Ψ₁ Ψ₂ => ?_⟩⟩
    · rw [hlev hne (fun x hx => (hsub₁ R hR hx).2) fun x hx => (hsub₂ R' hR' hx).2]
      exact empty_subset _
    · rw [hlev hne.symm (fun x hx => (hsub₂ R' hR' hx).2) fun x hx => (hsub₁ R hR hx).2]
      exact empty_subset _
  · intro C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact fun x hx => ((hN₁S ▸ mem_sUnion_of_mem hx h : x ∈ S ∩ {x | ℓ x = ℓ p - ρ})).1
    · exact fun x hx => ((hN₂S ▸ mem_sUnion_of_mem hx h : x ∈ S ∩ {x | ℓ x = ℓ p + ρ})).1
  · intro r hr x hx
    rcases (abs_eq hρ.le).1 hr with h | h
    · obtain rfl : r = ℓ p + ρ := by linarith
      obtain ⟨R, hR, hxR⟩ := mem_sUnion.1 (hcov₂ hx)
      exact mem_sUnion_of_mem hxR (Or.inr hR)
    · obtain rfl : r = ℓ p - ρ := by linarith
      obtain ⟨R, hR, hxR⟩ := mem_sUnion.1 (hcov₁ hx)
      exact mem_sUnion_of_mem hxR (Or.inl hR)

/-- **The entry step of the walled induction, with the face levels of the wall in the caps.** As
`IsPetalThinInput.eventually_walledPiece`, and moreover the caps of the excised sphere cover the
part of the cut disk `D₁` at the face levels `ℓ p ± ρ` (they contain the mixed caps). -/
theorem IsPetalThinInput.eventually_walledPiece_faceCaps (hKf : K₀.faces.Finite)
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
            D₁ ∩ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ} ⊆ ⋃₀ 𝓔' := by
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
    hI.eventually_face_levelData_cover hKf hK₀ he.toIsFlatBoxChart hpK
      (hD.mem_closure_level_of_petal hl₀),
    hI.eventually_vertex_levelData hℓ hKf hdim hD he hpK,
    (hI.caps.finite.eventually_all).2 hF4, (Finset.eventually_all (I := H)).2 hF5,
    Ioo_mem_nhdsGT hab] with ρ ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII⟩ hface hvert hdisk hfar
    hρab
  have hρ : 0 < ρ := hρab.1
  have hρa : ρ < ℓ p - a := hρab.2.trans_le (min_le_left _ _)
  have hρb : ρ < b - ℓ p := hρab.2.trans_le (min_le_right _ _)
  refine ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, ?_⟩
  obtain ⟨N₁, 𝓡, hN₁, h𝓡f, h𝓡sub, h𝓡disk, h𝓡pw, -, h𝓡cov⟩ := hface hρ hcone d₁ d₂ h₁ hU hII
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
  refine ⟨𝓔', N₁ ∪ N₂, ⟨?_, ?_, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · -- the wall at the face levels lies in the mixed caps
    rintro x ⟨hxD, hxl⟩
    have hr : |ℓ x - ℓ p| = ρ := by
      rcases hxl with h | h
      · rw [h, sub_sub_cancel_left, abs_neg, abs_of_pos hρ]
      · rw [mem_singleton_iff.1 h, add_sub_cancel_left, abs_of_pos hρ]
    obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 (h𝓡cov (ℓ x) hr ⟨hxD, rfl⟩)
    exact mem_sUnion_of_mem hxE (Or.inr hE)

end Face


/-! ### The sheet wall off the faces -/

section Wall

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b ρ : ℝ} {R : Finset ℝ}
  {S D₁ X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The excised sphere lies in the sheet wall off the faces, off its caps**: a walled piece with
box `e⁻¹' closedBall (e p) ρ` and wall `D₁` whose sphere is `(S \ e⁻¹' ball (e p) ρ) ∪ D₁`, and whose
caps cover `D₁` at the face levels `ℓ p ± ρ`, is a walled piece with box `univ` and the wall
`((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ⁻¹' {ℓ p - ρ, ℓ p + ρ})`. -/
theorem IsWalledPieceInput.sheetWallOff (hρ : 0 < ρ)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b (e ⁻¹' closedBall (e p) ρ) D₁ R
      ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔)
    (hface : D₁ ∩ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ} ⊆ ⋃₀ 𝓔) :
    IsWalledPieceInput K₀ ℓ p δ H a b univ
      (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ})) R
      ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔 := by
  have hI' := hI.sheetWall hρ
  refine hI'.of_cover fun x hx => ?_
  rcases hI'.subset_wall_of_univ hx with (h | h) | h
  · exact Or.inl (Or.inr (Or.inl h))
  · by_cases hxl : x ∈ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}
    · exact Or.inr (hface ⟨h, hxl⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨h, hxl⟩))
  · exact Or.inr h

/-- At the face levels the sheet wall off the faces lies in `K₀.space`. -/
theorem sheetWallOff_inter_face_subset {r : ℝ} (hr : r = ℓ p - ρ ∨ r = ℓ p + ρ) :
    (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ})) ∩
        {x | ℓ x = r} ⊆ S ∩ K₀.space := by
  rintro x ⟨h | h, hx⟩
  · exact h.1
  · refine (h.2 ?_).elim
    have hx' : ℓ x = r := hx
    rcases hr with rfl | rfl
    · exact Or.inl hx'
    · exact Or.inr (mem_singleton_iff.2 hx')

/-- **The slices of a piece at the face levels lie in `K₀.space` off its caps**, for the box `univ`
and the sheet wall off the faces. -/
theorem IsWalledPieceInput.inter_face_subset_space_union
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ
      (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ})) R X 𝓔)
    {r : ℝ} (hr : r = ℓ p - ρ ∨ r = ℓ p + ρ) :
    X ∩ {x | ℓ x = r} ⊆ K₀.space ∪ ⋃₀ 𝓔 := by
  rintro x ⟨hxX, hx⟩
  rcases hI.subset_wall_of_univ hxX with h | h
  · exact Or.inl (sheetWallOff_inter_face_subset (K₀ := K₀) (S := S) (D₁ := D₁) (e := e) hr
      ⟨h, hx⟩).2
  · exact Or.inr h

end Wall

/-! ### The entry with the sheet wall off the faces -/

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The blocked walled pieces of the nested petals with the sheet wall off the faces** (named
Prop). As `PetalWalledBlockedInAt`, with the wall
`((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ⁻¹' {ℓ p - ρ, ℓ p + ρ})`: the parts of the cut disk
on the top and bottom faces of the box are left to the caps. -/
def PetalWalledBlockedOffAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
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
        WalledBlockedAt K₀ ℓ p δ univ
          (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
          {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- The blocked walled pieces with the sheet wall off the faces bound balls once Alexander's
theorem holds. -/
theorem petalWalledBlockedOffAt_of_ballFilling (hB : BallFilling 3) :
    PetalWalledBlockedOffAt K₀ ℓ p δ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ => walledBlockedAt_of_ballFilling hB

/-- **The flat-box nested petals from the blocked walled pieces with the sheet wall off the
faces.** As `petalNestFlatBoxAt_of_petalWalledBlockedInAt`: the excised sphere is a walled piece
whose caps cover the face levels of the cut disk (`IsPetalThinInput.eventually_walledPiece_faceCaps`),
hence one for the sheet wall off the faces (`IsWalledPieceInput.sheetWallOff`). -/
theorem petalNestFlatBoxAt_of_petalWalledBlockedOffAt
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices)
    (hbl : PetalWalledBlockedOffAt K₀ ℓ p δ) : PetalNestFlatBoxAt K₀ ℓ p δ := by
  intro hKf hℓ H a b c d S 𝓔 L P hI hD hcap _ _ hinn _
  obtain ⟨l₀, hl₀, -⟩ := hinn
  obtain ⟨e, he⟩ := exists_isGenericFlatBoxChart_of_plHomeo hKf hK₀.some hℓ hI.apply_ne
  obtain ⟨ρ, ⟨⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, 𝓔', N, hW, hN, hface⟩, hb⟩, hρ⟩ :=
    (((hI.eventually_walledPiece_faceCaps hKf hK₀ hℓ hD he hpK hcap hl₀).and
      (hbl H a b c d S 𝓔 L P hI hD e he)).and self_mem_nhdsWithin).exists
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_walled hℓ
    (hb hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII) (hW.sheetWallOff hρ hface) hN
  exact ⟨e, he.toIsFlatBoxChart, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩

/-- **The walled saddle reduction with the sheet wall off the faces** (named Prop): the rim-disk
case, the touching rim case and, at every saddle vertex `p`, for one radius `δ`,
`PetalWalledBlockedOffAt`. -/
def AlexanderSaddleWalledOffReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledBlockedOffAt K₀ ℓ p δ

/-- **Alexander's theorem from the walled saddle reduction with the sheet wall off the faces.** -/
theorem ballFilling_three_of_saddleWalledOffReduction (h : AlexanderSaddleWalledOffReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddlePetalFlatBoxReduction ⟨h.1, h.2.1,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
      obtain ⟨δ, hδ, hbl⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
      exact ⟨δ, hδ, petalNestFlatBoxAt_of_petalWalledBlockedOffAt hK₀ hp hbl⟩⟩

/-- The walled saddle reduction with the sheet wall off the faces holds once Alexander's theorem
does. -/
theorem alexanderSaddleWalledOffReduction_of_ballFilling (hB : BallFilling 3) :
    AlexanderSaddleWalledOffReduction :=
  ⟨rimDiskFillingZero_of_ballFilling hB, rimTouchFillingZero_of_ballFilling hB,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, petalWalledBlockedOffAt_of_ballFilling hB⟩⟩

/-- **The steps of the walled induction with the sheet wall off the faces** (named Prop). As
`PetalWalledStepsInAt`, with the wall
`((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ⁻¹' {ℓ p - ρ, ℓ p + ρ})`. -/
def PetalWalledStepsOffAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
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
        WalledInnermostStepAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurveCaseAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- **`PetalWalledBlockedOffAt` from the steps** (`walledBlockedAt_of_innermost_steps`). -/
theorem petalWalledBlockedOffAt_of_steps (hK₀f : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (h : PetalWalledStepsOffAt K₀ ℓ p δ) : PetalWalledBlockedOffAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD e he =>
    (h H a b c d S 𝓔 L P hI hD e he).mono fun _ hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII => by
      obtain ⟨hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
      exact walledBlockedAt_of_innermost_steps hℓ hK₀f hs hnc hbase

end Entry


/-! ### Smaller walls: the class and the step Props -/

section Mono

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b : ℝ} {U W W' : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A walled piece for a wall is a walled piece for every larger wall. -/
theorem IsWalledPieceInput.mono_wall (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hW : W ⊆ W') : IsWalledPieceInput K₀ ℓ p δ H a b U W' R X 𝓔 :=
  hI.of_cover (hI.cover.trans (union_subset_union_left _ (union_subset_union_right _ hW)))

/-- The complexes of the flat moves for a wall serve every smaller wall. -/
theorem WalledIsolatedCapComplexAt.mono_wall (h : WalledIsolatedCapComplexAt K₀ ℓ p δ U W' R)
    (hW : W ⊆ W') : WalledIsolatedCapComplexAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 N hI => h H a b X 𝓔 N (hI.mono_wall hW)

/-- The planar cases at innermost disks for a wall hold for every smaller wall. -/
theorem WalledInnermostPlanarAt.mono_wall (h : WalledInnermostPlanarAt K₀ ℓ p δ U W' R)
    (hW : W ⊆ W') : WalledInnermostPlanarAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 N hI => h H a b X 𝓔 N (hI.mono_wall hW)

/-- The planar cases without curves for a wall hold for every smaller wall. -/
theorem WalledNoCurvePlanarAt.mono_wall (h : WalledNoCurvePlanarAt K₀ ℓ p δ U W' R)
    (hW : W ⊆ W') : WalledNoCurvePlanarAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI => h H a b X 𝓔 (hI.mono_wall hW)

/-- The localized base pieces for a wall bound balls for every smaller wall. -/
theorem WalledSlabBaseAt.mono_wall (h : WalledSlabBaseAt K₀ ℓ p δ U W' R) (hW : W ⊆ W') :
    WalledSlabBaseAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI => h H a b X 𝓔 (hI.mono_wall hW)

/-- The complexes of the inner slabs for a wall serve every smaller wall. -/
theorem WalledSlabComplexAt.mono_wall (h : WalledSlabComplexAt ℓ W' R) (hW : W ⊆ W') :
    WalledSlabComplexAt ℓ W R := fun r₁ hr₁ r₂ hr₂ hr hR => by
  obtain ⟨K, hKf, hKv, hKl, hWK⟩ := h r₁ hr₁ r₂ hr₂ hr hR
  exact ⟨K, hKf, hKv, hKl, (inter_subset_inter_left _ hW).trans hWK⟩

end Mono

/-! ### The planar steps with the sheet wall off the faces -/

section Planar

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- The sheet wall off the faces lies in the sheet wall. -/
theorem sheetWallOff_subset {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {ρ : ℝ} {S D₁ : Set (Fin 3 → ℝ)} :
    ((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}) ⊆
      ((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁ :=
  union_subset_union_right _ sdiff_subset

/-- **The localized base pieces for the sheet wall off the faces** (`walledSlabBaseAt_sheetWall`
for the larger sheet wall, then `WalledSlabBaseAt.mono_wall`). -/
theorem walledSlabBaseAt_sheetWallOff (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ
        (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} ∅ →
      (∀ r ∈ ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ),
        IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ h ∈ H, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = h}})
    (hcx : WalledSlabComplexAt ℓ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
      {ℓ p - ρ, ℓ p, ℓ p + ρ}) :
    WalledSlabBaseAt K₀ ℓ p δ univ
      (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
      {ℓ p - ρ, ℓ p, ℓ p + ρ} :=
  (walledSlabBaseAt_sheetWall hℓ hK₀f hK₀ he hρ hD₁ hch hcx).mono_wall sheetWallOff_subset

/-- **The planar walled steps with the sheet wall off the faces** (named Prop). As
`PetalWalledPlanarStepsInAt`, with the wall
`((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ⁻¹' {ℓ p - ρ, ℓ p + ρ})`. -/
def PetalWalledPlanarStepsOffAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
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
        WalledIsolatedCapComplexAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledInnermostPlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurvePlanarAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- The planar walled steps with the sheet wall off the faces give the walled steps with it. -/
theorem PetalWalledPlanarStepsOffAt.petalWalledStepsOffAt (hℓ : ℓ ≠ 0)
    (h : PetalWalledPlanarStepsOffAt K₀ ℓ p δ) : PetalWalledStepsOffAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD e he =>
    (h H a b c d S 𝓔 L P hI hD e he).mono fun _ hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII => by
      obtain ⟨hK, hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
      exact ⟨hs.walledInnermostStepAt hℓ hK, hnc.walledNoCurveCaseAt hℓ hK, hbase⟩

/-- **The planar steps for the sheet wall give those for the sheet wall off the faces**: every
step Prop asks something of all pieces of the class, and the class of the smaller wall is
smaller (`IsWalledPieceInput.mono_wall`). So the wall can be shrunk at no cost. -/
theorem PetalWalledPlanarStepsInAt.petalWalledPlanarStepsOffAt
    (h : PetalWalledPlanarStepsInAt K₀ ℓ p δ) : PetalWalledPlanarStepsOffAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD e he =>
    (h H a b c d S 𝓔 L P hI hD e he).mono fun _ hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII => by
      obtain ⟨hK, hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
      exact ⟨hK.mono_wall sheetWallOff_subset, hs.mono_wall sheetWallOff_subset,
        hnc.mono_wall sheetWallOff_subset, hbase.mono_wall sheetWallOff_subset⟩

end Planar

end FCT.Geometry
