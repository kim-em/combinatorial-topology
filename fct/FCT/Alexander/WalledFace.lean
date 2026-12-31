module

public import FCT.Alexander.FaceTrace

/-!
# The mixed caps and the walled level data at the faces of the flat box

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10).
For the excised sphere `X = (S \ e⁻¹' ball (e p) ρ) ∪ D₁` (flat box chart `e`, the box boundary cut
along the link `S ∩ e⁻¹' sphere (e p) ρ` into the disks `D₁`, `D₂`), this file assembles the walled
level data of `X` at the levels `ℓ p ± ρ` of the top and bottom faces of the box.

* **The link is connected** (`isPreconnected_chartRim`), and near a point of the box boundary over
  the open square of a face the boundary is the open face (`level_eq_of_mem_sphere`).
* **No slice polygon lies over the open square** (`exists_notMem_ball_of_slice`): such a polygon
  would lie in the link and be open and closed in it, so it would be the whole link, which has a
  point at the level of `p` (`exists_mem_link_level`, from a point of `S` at that level near `p`,
  for instance along a petal polygon, `IsVertexLevelData.mem_closure_level_of_petal`).
* **The mixed caps** (`exists_mixed_caps`): the crosscuts of a face from the slice polygons cut the
  face into regions (`PLHomeo.exists_level_regions_of_crosscuts`), each lying in `D₁` or in `D₂`;
  the regions in `D₁` cover the trace of `D₁` on the face and meet the slice polygons only in their
  rims.
* **The walled level data at the faces** (**`IsPetalThinInput.eventually_face_levelData`**): for
  small boxes, the slice circles at `ℓ p ± ρ` are walled level data of `X` for the mixed caps of
  both faces.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### The link and the open faces -/

section Link

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ r : ℝ} {S : Set (Fin 3 → ℝ)}

/-- The rim of a disk chart is preconnected. -/
theorem isPreconnected_chartRim {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)) :
    IsPreconnected (chartRim d) := by
  obtain ⟨q, -, hq⟩ := nonempty_sdiff_chartRim d
  have h := isPreconnected_chartRim_sdiff_singleton d q
  rwa [sdiff_singleton_eq_self hq] at h

/-- **The box boundary near an open face.** A point of the boundary of the box over the open
square of a face, at height within `2ρ` of the face, lies on the face. -/
theorem level_eq_of_mem_sphere (he : ∀ x, e x 0 = ℓ x) (hr : |r - ℓ p| = ρ) {x : Fin 3 → ℝ}
    (hx : e x ∈ sphere (e p) ρ) (hxt : chartTail e x ∈ ball (chartTail e p) ρ)
    (hxr : |ℓ x - r| < 2 * ρ) : ℓ x = r := by
  have hρ : 0 ≤ ρ := hr ▸ abs_nonneg _
  have hle : |ℓ x - ℓ p| ≤ ρ := by
    have h := dist_le_pi_dist (e x) (e p) 0
    rw [mem_sphere.1 hx, Real.dist_eq, he, he] at h
    exact h
  have hge : ρ ≤ |ℓ x - ℓ p| := by
    by_contra hlt
    push Not at hlt
    have hρ' : 0 < ρ := (abs_nonneg _).trans_lt hlt
    have : dist (e x) (e p) < ρ := by
      rw [dist_pi_lt_iff hρ', Fin.forall_fin_succ]
      refine ⟨by rw [Real.dist_eq, he, he]; exact hlt, fun i => ?_⟩
      have h := (dist_pi_lt_iff hρ').1 hxt i
      rwa [chartTail_apply, chartTail_apply, Fin.tail, Fin.tail] at h
    exact this.ne (mem_sphere.1 hx)
  have hx' : |ℓ x - ℓ p| = ρ := le_antisymm hle hge
  rcases abs_eq hρ |>.1 hx' with h1 | h1 <;> rcases abs_eq hρ |>.1 hr with h2 | h2
  · linarith
  · rw [abs_lt] at hxr; linarith
  · rw [abs_lt] at hxr; linarith
  · linarith

/-- The open neighbourhood of an open face of the box used in `level_eq_of_mem_sphere`. -/
theorem isOpen_faceNbhd (r : ℝ) :
    IsOpen ({x | chartTail e x ∈ ball (chartTail e p) ρ} ∩ {x | |ℓ x - r| < 2 * ρ}) :=
  (isOpen_ball.preimage (chartTail e).continuous_of_finiteDimensional).inter
    (isOpen_lt ((ℓ.continuous.sub continuous_const).abs) continuous_const)

/-- **The faces lie in the boundary of the box.** -/
theorem face_subset_sphere (he : ∀ x, e x 0 = ℓ x) (hr : |r - ℓ p| = ρ) :
    {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} ⊆ e ⁻¹' sphere (e p) ρ := by
  intro x hx
  have hxB : x ∈ e ⁻¹' closedBall (e p) ρ ∩ {x | ℓ x = r} := by
    rw [preimage_closedBall_inter_level he hr.le]; exact hx
  refine mem_sphere.2 (le_antisymm (mem_closedBall.1 hxB.1) ?_)
  have h := dist_le_pi_dist (e x) (e p) 0
  rw [Real.dist_eq, he, he, show ℓ x = r from hx.1, hr] at h
  exact h

/-- **The boundary of the box at a face level is the face.** -/
theorem sphere_inter_level_subset (he : ∀ x, e x 0 = ℓ x) (hr : |r - ℓ p| = ρ) :
    e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = r} ⊆
      {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} := by
  intro x hx
  have hxB : x ∈ e ⁻¹' closedBall (e p) ρ ∩ {x | ℓ x = r} :=
    ⟨sphere_subset_closedBall hx.1, hx.2⟩
  rwa [preimage_closedBall_inter_level he hr.le] at hxB

/-- **The link has a point at the level of `p`** as soon as `S` has points at that level
arbitrarily close to `p` (for instance along a petal polygon at `p`): such a point lies on a cone
segment from `p` to the link. -/
theorem exists_mem_link_level (hρ : 0 < ρ)
    (hcone : S ∩ e ⁻¹' closedBall (e p) ρ =
      insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' sphere (e p) ρ)))
    (hp : p ∈ closure ((S ∩ {x | ℓ x = ℓ p}) \ {p})) :
    ∃ z ∈ S ∩ e ⁻¹' sphere (e p) ρ, ℓ z = ℓ p := by
  have hV : e ⁻¹' ball (e p) ρ ∈ 𝓝 p :=
    (isOpen_ball.preimage e.continuous).mem_nhds (mem_ball_self hρ)
  obtain ⟨x, hxV, ⟨hxS, hxl⟩, hxp⟩ := mem_closure_iff_nhds.1 hp _ hV
  have hxB : x ∈ S ∩ e ⁻¹' closedBall (e p) ρ := ⟨hxS, ball_subset_closedBall hxV⟩
  rw [hcone] at hxB
  rcases hxB with h | hx
  · exact absurd h hxp
  rw [convexJoin_singleton_left] at hx
  obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.1 hx
  rw [segment_eq_image] at hxz
  obtain ⟨θ, -, rfl⟩ := hxz
  refine ⟨z, hzT, ?_⟩
  have hθ : θ ≠ 0 := by
    rintro rfl
    exact hxp (by simp)
  have h : θ * (ℓ z - ℓ p) = 0 := by
    have := hxl
    rw [mem_ofPred_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hθ)

/-- **A petal polygon gives points of the level of `p` arbitrarily close to `p`**, the input of
`exists_mem_link_level` in the nested-petal case. -/
theorem IsVertexLevelData.mem_closure_level_of_petal {A : Set (Fin 3 → ℝ)}
    {L P : Finset (List (Fin 3 → ℝ))} (hD : IsVertexLevelData S A ℓ p L P)
    {l₀ : List (Fin 3 → ℝ)} (hl₀ : l₀ ∈ P) : p ∈ closure ((S ∩ {x | ℓ x = ℓ p}) \ {p}) := by
  obtain ⟨hsimp, hp⟩ := hD.petals l₀ hl₀
  have hsub : polygonSet l₀ ⊆ S ∩ {x | ℓ x = ℓ p} := by
    intro x hx
    have hxS := hD.subset l₀ (Finset.mem_union_right _ hl₀) hx
    have h : x ∈ insert p (A ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) :=
      Or.inr (Or.inr (Or.inr (mem_biUnion hl₀ hx)))
    rw [hD.slice] at h
    rcases h with rfl | h
    · exact ⟨hxS, rfl⟩
    · exact h
  obtain ⟨q, hql, hqp⟩ : ∃ q ∈ l₀, q ≠ p := by
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l₀ = a :: b :: t := by
      match l₀, hsimp.three_le_length with
      | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
    have hab : a ≠ b := fun h =>
      (List.nodup_cons.1 hsimp.nodup).1 (h ▸ List.mem_cons_self)
    by_cases ha : a = p
    · exact ⟨b, by simp, fun h => hab (ha.trans h.symm)⟩
    · exact ⟨a, List.mem_cons_self, ha⟩
  refine closure_mono ?_ (mem_closure_sdiff_pair (isPreconnected_polygonSet l₀) hp
    (mem_polygonSet_of_mem hql) hqp.symm)
  rintro x ⟨hx, hxpq⟩
  exact ⟨hsub hx, fun h => hxpq (Or.inl h)⟩

/-- **No slice polygon lies over the open square of a face.** Let the link
`S ∩ e⁻¹' sphere (e p) ρ` be preconnected, with a point at the level of `p`, and let `L` be
pairwise disjoint simple polygons with union the slice of `S` at a face level `r = ℓ p ± ρ`. Then
every polygon of `L` has a point off the open square: otherwise it would lie in the link and be
open and closed in it. -/
theorem exists_notMem_ball_of_slice (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (hr : |r - ℓ p| = ρ)
    (hcone : S ∩ e ⁻¹' closedBall (e p) ρ =
      insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' sphere (e p) ρ)))
    (hT : IsPreconnected (S ∩ e ⁻¹' sphere (e p) ρ))
    (hz : ∃ z ∈ S ∩ e ⁻¹' sphere (e p) ρ, ℓ z = ℓ p) {L : Finset (List (Fin 3 → ℝ))}
    (hL : ∀ l ∈ L, IsSimplePolygon l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLU : ⋃ l ∈ L, polygonSet l = S ∩ {x | ℓ x = r}) {l : List (Fin 3 → ℝ)} (hl : l ∈ L) :
    ∃ q ∈ polygonSet l, chartTail e q ∉ ball (chartTail e p) ρ := by
  classical
  by_contra hno
  push Not at hno
  set T := S ∩ e ⁻¹' sphere (e p) ρ with hTdef
  set O := ⋃ l' ∈ L.erase l, polygonSet l' with hOdef
  have hOc : IsClosed O :=
    (L.erase l).finite_toSet.isClosed_biUnion fun l' _ => (isCompact_polygonSet l').isClosed
  set V := ({x | chartTail e x ∈ ball (chartTail e p) ρ} ∩ {x | |ℓ x - r| < 2 * ρ}) ∩ Oᶜ
    with hVdef
  have hVo : IsOpen V := (isOpen_faceNbhd r).inter hOc.isOpen_compl
  have hlT : polygonSet l ⊆ S ∩ {x | ℓ x = r} := fun x hx => hLU ▸ mem_biUnion hl hx
  have hCV : polygonSet l ⊆ V := by
    intro x hx
    refine ⟨⟨hno x hx, ?_⟩, ?_⟩
    · rw [mem_ofPred_eq, show ℓ x = r from (hlT hx).2, sub_self, abs_zero]
      linarith
    · intro hxO
      obtain ⟨l', hl', hxl'⟩ := mem_iUnion₂.1 hxO
      obtain ⟨hne, hl'L⟩ := Finset.mem_erase.1 hl'
      exact Set.disjoint_left.1 (hLd hl hl'L (Ne.symm hne)) hx hxl'
  have hCT : polygonSet l ⊆ T := by
    intro x hx
    refine cone_inter_level_subset he hρ hcone hr ⟨⟨(hlT hx).1, ?_⟩, (hlT hx).2⟩
    have hmem : x ∈ {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} :=
      ⟨(hlT hx).2, ball_subset_closedBall (hno x hx)⟩
    rw [← preimage_closedBall_inter_level he hr.le] at hmem
    exact hmem.1
  have hTV : T ∩ V ⊆ polygonSet l := by
    rintro x ⟨⟨hxS, hxs⟩, ⟨hxt, hxr⟩, hxO⟩
    have hℓx : ℓ x = r := level_eq_of_mem_sphere he hr hxs hxt hxr
    have : x ∈ ⋃ l ∈ L, polygonSet l := hLU ▸ ⟨hxS, hℓx⟩
    obtain ⟨l', hl', hxl'⟩ := mem_iUnion₂.1 this
    by_cases h : l' = l
    · exact h ▸ hxl'
    · exact absurd (mem_iUnion₂.2 ⟨l', Finset.mem_erase.2 ⟨h, hl'⟩, hxl'⟩) hxO
  obtain ⟨q, hq⟩ := (hL l hl).polygonSet_nonempty
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT (polygonSet l) Vᶜ
      (isCompact_polygonSet l).isClosed hVo.isClosed_compl
      (fun x hx => by
        by_cases hxV : x ∈ V
        · exact Or.inl (hTV ⟨hx, hxV⟩)
        · exact Or.inr hxV)
      (eq_empty_of_forall_notMem fun x ⟨_, hx, hxV⟩ => hxV (hCV hx)) with h | h
  · obtain ⟨z, hzT, hzl⟩ := hz
    have hzr : ℓ z = r := (hlT (h hzT)).2
    rw [← hzr, hzl, sub_self, abs_zero] at hr
    exact hρ.ne hr
  · exact h (hCT hq) (hCV hq)

end Link

/-! ### The mixed caps of a face -/

section Mixed

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ r : ℝ} {S : Set (Fin 3 → ℝ)}

/-- **The mixed caps of a face of the flat box.** Let the box boundary be cut along the link
`T = S ∩ e⁻¹' sphere (e p) ρ` into the disks `D₁`, `D₂`, and let `L` be pairwise disjoint polygons
with union the slice of `S` at a face level `r = ℓ p ± ρ`, each meeting the face in finitely many
pairwise disjoint crosscuts of the face. Then finitely many planar PL disks of `D₁` at the level
(the regions of the face in `D₁`), pairwise meeting only in their rims, cover the trace of `D₁` on
the level and meet each polygon of `L` only in their rims. -/
theorem exists_mixed_caps (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (hr : |r - ℓ p| = ρ)
    {D₁ D₂ : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ e ⁻¹' sphere (e p) ρ) (hU : D₁ ∪ D₂ = e ⁻¹' sphere (e p) ρ)
    (hII : D₁ ∩ D₂ = S ∩ e ⁻¹' sphere (e p) ρ) {L : Finset (List (Fin 3 → ℝ))}
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLU : ⋃ l ∈ L, polygonSet l = S ∩ {x | ℓ x = r})
    (hcross : ∀ l ∈ L, ∃ L' : List (Fin 3 → ℝ), IsSimplePolygon L' ∧
      polygonSet L' = polygonSet l ∧
      ∃ (s : Finset ℕ) (x y : ℕ → Fin 3 → ℝ) (M : ℕ → List (Fin 3 → ℝ)),
        (∀ i ∈ s, IsCrosscut L' (chartRim (PLHomeo.boxFace (p := p) he hρ r))
          {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} (x i) (y i) (M i)) ∧
        (s : Set ℕ).PairwiseDisjoint (fun i => pathSet (x i :: (M i ++ [y i]))) ∧
        ⋃ i ∈ s, pathSet (x i :: (M i ++ [y i])) =
          polygonSet l ∩ {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ}) :
    ∃ 𝓡 : Set (Set (Fin 3 → ℝ)), 𝓡.Finite ∧ (∀ R ∈ 𝓡, R ⊆ D₁ ∩ {x | ℓ x = r}) ∧
      (∀ R ∈ 𝓡, Nonempty (PLHomeo R (closedDisk 2))) ∧
      𝓡.Pairwise (fun R R' => ∀ (Ψ₁ : PLHomeo R (closedDisk 2)) (Ψ₂ : PLHomeo R' (closedDisk 2)),
        R ∩ R' ⊆ chartRim Ψ₁ ∩ chartRim Ψ₂) ∧
      (∀ l ∈ L, ∀ R ∈ 𝓡, ∀ Ψ : PLHomeo R (closedDisk 2), polygonSet l ∩ R ⊆ chartRim Ψ) ∧
      D₁ ∩ {x | ℓ x = r} ⊆ ⋃₀ 𝓡 := by
  classical
  set F := {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} with hF
  set Ψ := PLHomeo.boxFace (p := p) he hρ r with hΨ
  set T := S ∩ e ⁻¹' sphere (e p) ρ with hTdef
  have hFl : F ⊆ {x | ℓ x = r} := fun x hx => hx.1
  have hFs : F ⊆ e ⁻¹' sphere (e p) ρ := face_subset_sphere he hr
  choose! L' hL'p hL'set s xs ys Ms hcc hcd hcu using hcross
  set G : List (Fin 3 → ℝ) × ℕ → Set (Fin 3 → ℝ) :=
    fun k => pathSet (xs k.1 k.2 :: (Ms k.1 k.2 ++ [ys k.1 k.2])) with hG
  set s' : Finset (List (Fin 3 → ℝ) × ℕ) := L.biUnion fun l => (s l).image fun i => (l, i)
    with hs'
  have hmem : ∀ k, k ∈ s' ↔ k.1 ∈ L ∧ k.2 ∈ s k.1 := by
    rintro ⟨l, i⟩
    simp only [hs', Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨l', hl', i', hi', rfl, rfl⟩
      exact ⟨hl', hi'⟩
    · rintro ⟨hl, hi⟩
      exact ⟨l, hl, i, hi, rfl, rfl⟩
  have hGsub : ∀ k ∈ s', G k ⊆ polygonSet k.1 ∩ F := fun k hk => by
    rw [← hcu k.1 ((hmem k).1 hk).1]
    exact subset_biUnion_of_mem (u := fun i => pathSet (xs k.1 i :: (Ms k.1 i ++ [ys k.1 i])))
      ((hmem k).1 hk).2
  have hlT : ∀ l ∈ L, polygonSet l ⊆ S ∩ {x | ℓ x = r} := fun l hl x hx =>
    hLU ▸ mem_biUnion hl hx
  -- the slice on the face lies in the crosscuts
  have hslice : ∀ x ∈ F, x ∈ S → ∃ k ∈ s', x ∈ G k := by
    intro x hxF hxS
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (hLU ▸ ⟨hxS, hxF.1⟩ : x ∈ ⋃ l ∈ L, polygonSet l)
    have : x ∈ ⋃ i ∈ s l, pathSet (xs l i :: (Ms l i ++ [ys l i])) := by
      rw [hcu l hl]; exact ⟨hxl, hxF⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 this
    exact ⟨(l, i), (hmem _).2 ⟨hl, hi⟩, hxi⟩
  obtain ⟨𝓡₀, hf₀, hU₀, hdisk₀, -, hcR₀, hpw₀⟩ :=
    Ψ.exists_level_regions_of_crosscuts he hFl s' (L := fun k => L' k.1)
      (x := fun k => xs k.1 k.2) (y := fun k => ys k.1 k.2) (m := fun k => Ms k.1 k.2)
      (fun k hk => hcc k.1 ((hmem k).1 hk).1 k.2 ((hmem k).1 hk).2)
      (fun k hk => by
        rw [hL'set k.1 ((hmem k).1 hk).1]
        exact fun x hx => (hlT k.1 ((hmem k).1 hk).1 hx).2)
      (by
        rintro ⟨l, i⟩ hk ⟨l', i'⟩ hk' hne
        have hk₁ := (hmem _).1 hk
        have hk₁' := (hmem _).1 hk'
        by_cases hll : l = l'
        · subst hll
          have hii : i ≠ i' := fun h => hne (by rw [h])
          exact hcd l hk₁.1 hk₁.2 hk₁'.2 hii
        · refine Set.disjoint_left.2 fun z hz hz' => ?_
          exact Set.disjoint_left.1 (hLd hk₁.1 hk₁'.1 hll) (hGsub _ hk hz).1 (hGsub _ hk' hz').1)
  have hRF : ∀ R ∈ 𝓡₀, R ⊆ F := fun R hR => hU₀ ▸ subset_sUnion_of_mem hR
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  -- each region lies on one side of the link
  have hside : ∀ R ∈ 𝓡₀, R ⊆ D₁ ∨ R ⊆ D₂ := by
    intro R hR
    obtain ⟨Ψ'⟩ := hdisk₀ R hR
    refine subset_or_subset_of_chartInterior Ψ' hD₁c hD₂c
      (fun x hx => hU ▸ hFs (hRF R hR hx)) ?_
    refine eq_empty_of_forall_notMem fun x ⟨⟨hxR, hxb⟩, hxT⟩ => ?_
    rw [hII] at hxT
    obtain ⟨k, hk, hxk⟩ := hslice x (hRF R hR hxR) hxT.1
    obtain ⟨_, h⟩ := hcR₀ R hR Ψ' k hk ⟨hxk, hxR⟩
    exact hxb h
  set 𝓡 := {R ∈ 𝓡₀ | R ⊆ D₁} with h𝓡
  have hf : 𝓡.Finite := hf₀.subset fun R hR => hR.1
  have hZc : IsClosed (⋃₀ 𝓡) := (hf.isCompact_sUnion fun R hR => by
    obtain ⟨Ψ'⟩ := hdisk₀ R hR.1
    exact Ψ'.isCompact (isCompact_closedDisk 2)).isClosed
  -- points of `D₁` off the link
  have hA : ∀ x ∈ F, x ∈ D₁ → x ∉ T → x ∈ ⋃₀ 𝓡 := by
    intro x hxF hx₁ hxT
    obtain ⟨R, hR, hxR⟩ := mem_sUnion.1 (hU₀.symm ▸ hxF : x ∈ ⋃₀ 𝓡₀)
    rcases hside R hR with h | h
    · exact mem_sUnion_of_mem hxR ⟨hR, h⟩
    · exact absurd (hII ▸ ⟨hx₁, h hxR⟩ : x ∈ T) hxT
  -- points of the link over the open square
  have hB : ∀ x ∈ T, chartTail e x ∈ ball (chartTail e p) ρ → ℓ x = r → x ∈ ⋃₀ 𝓡 := by
    intro x hxT hxt hxr
    set V := {x | chartTail e x ∈ ball (chartTail e p) ρ} ∩ {x | |ℓ x - r| < 2 * ρ} with hV
    have hxV : x ∈ V := ⟨hxt, by rw [mem_ofPred_eq, hxr, sub_self, abs_zero]; linarith⟩
    have hxcl : x ∈ closure (D₁ \ chartRim d₁) := chartRim_subset_closure d₁ (h₁ ▸ hxT)
    have hsub : V ∩ (D₁ \ chartRim d₁) ⊆ ⋃₀ 𝓡 := by
      rintro w ⟨⟨hwt, hwr⟩, hw₁, hwT⟩
      have hws : w ∈ e ⁻¹' sphere (e p) ρ := hU ▸ Or.inl hw₁
      have hwl : ℓ w = r := level_eq_of_mem_sphere he hr hws hwt hwr
      exact hA w ⟨hwl, ball_subset_closedBall hwt⟩ hw₁ (h₁ ▸ hwT)
    exact closure_minimal hsub hZc ((isOpen_faceNbhd r).inter_closure ⟨hxV, hxcl⟩)
  refine ⟨𝓡, hf, fun R hR => subset_inter hR.2 ((hRF R hR.1).trans hFl),
    fun R hR => hdisk₀ R hR.1, hpw₀.mono fun R hR => hR.1, ?_, ?_⟩
  · intro l hl R hR Ψ' x ⟨hxl, hxR⟩
    have : x ∈ ⋃ i ∈ s l, pathSet (xs l i :: (Ms l i ++ [ys l i])) := by
      rw [hcu l hl]; exact ⟨hxl, hRF R hR.1 hxR⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 this
    exact hcR₀ R hR.1 Ψ' (l, i) ((hmem _).2 ⟨hl, hi⟩) ⟨hxi, hxR⟩
  · rintro x ⟨hx₁, hxr⟩
    have hxF : x ∈ F := sphere_inter_level_subset he hr ⟨hU ▸ Or.inl hx₁, hxr⟩
    by_cases hxT : x ∈ T
    swap
    · exact hA x hxF hx₁ hxT
    obtain ⟨k, hk, hxk⟩ := hslice x hxF hxT.1
    have hkc := hcc k.1 ((hmem k).1 hk).1 k.2 ((hmem k).1 hk).2
    -- the open part of the crosscut lies over the open square
    have hopen : G k \ {xs k.1 k.2, ys k.1 k.2} ⊆ ⋃₀ 𝓡 := by
      rintro w ⟨hwG, hwe⟩
      have hwF : w ∈ F := hkc.subset hwG
      have hwt : chartTail e w ∈ ball (chartTail e p) ρ := by
        refine lt_of_le_of_ne (mem_closedBall.1 hwF.2) fun h => hwe ?_
        rw [← hkc.inter]
        refine ⟨hwG, ?_⟩
        rw [hΨ, chartRim_boxFace]
        exact ⟨hwF.1, mem_sphere.2 h⟩
      have hwS : w ∈ S := (hlT k.1 ((hmem k).1 hk).1 (hGsub k hk hwG).1).1
      exact hB w ⟨hwS, hFs hwF⟩ hwt hwF.1
    have hxcl : x ∈ closure (G k \ {xs k.1 k.2, ys k.1 k.2}) := by
      by_cases hxe : x ∈ ({xs k.1 k.2, ys k.1 k.2} : Set (Fin 3 → ℝ))
      · have hxm : xs k.1 k.2 ∈ G k := mem_pathSet_of_mem List.mem_cons_self
        have hym : ys k.1 k.2 ∈ G k := mem_pathSet_of_mem (by simp)
        rcases hxe with rfl | rfl
        · exact mem_closure_sdiff_pair (isPreconnected_pathSet _) hxm hym hkc.ne
        · have h := mem_closure_sdiff_pair (isPreconnected_pathSet _) hym hxm hkc.ne.symm
          rwa [pair_comm] at h
      · exact subset_closure ⟨hxk, hxe⟩
    exact closure_minimal hopen hZc hxcl

end Mixed

/-! ### The walled level data at the faces of a relaxed thin piece -/

section Thin

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The walled level data at the faces of the flat box.** Let `S` be a relaxed thin piece at a
vertex `p` of a sphere complex, with points at the level of `p` arbitrarily close to `p`, and `e` a
flat box chart at `p`. Eventually for small `ρ > 0`: if inside the box `S` is the cone from `p`
over its link, and the box boundary is cut along the link into the disks `D₁`, `D₂`, then the
slice circles of `S` at the face levels `ℓ p ± ρ` are walled level data of the excised sphere
`(S \ e⁻¹' ball (e p) ρ) ∪ D₁` at `{ℓ p - ρ, ℓ p + ρ}`, for finitely many planar PL disks of `D₁`
at these levels (the mixed caps) pairwise meeting only in their rims. -/
theorem IsPetalThinInput.eventually_face_levelData (hKf : K₀.faces.Finite)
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
        ∀ C ∈ N, C ⊆ S := by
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
  refine ⟨N₁ ∪ N₂, 𝓡, ?_, hf₁.union hf₂, ?_, ?_, ?_, ?_⟩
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

end Thin

end FCT.Geometry
