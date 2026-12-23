module

public import FCT.Mesh.Lifts

/-!
# Pairwise local path-connectedness lifts along 1-mesh bundles

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Obs 4.1.68; App. B (pairwise
locally path-connected stratifications); `docs/ReferenceResults.md` row DD14.

**`MeshFamily.IsBundle.locallyPathConnectedSpace_union`**: for a 1-mesh bundle with singular
limits over a boundary-constructible base with no 2-cycles of formal entrance paths, if the union
of any two base strata is locally path-connected, so is the union of any two total strata.  Over
unibranch bases the singular limits are automatic
(`IsBundle.locallyPathConnectedSpace_union_of_isUnibranch`).

## Proof

Over the closure of its base stratum `r`, a sheet is described by two bounds `L ≤ U`, continuous
on the closure of `r`: it is the graph of `L = U` over `r`, or the region strictly between them
(`FCT.Mesh.IsSheet`).  For a closed bundle with singular limits these are extended cuts
(`HasSingularLimits.isSheet`); the general case goes through the compactification, which has the
same strata.

Let `p` lie on the sheet `X` over `x`, and `q` on a sheet `Y` over `y` near `p`.
* If `p` is not in the closure of `Y`, nearby points lie on `X`.
* Otherwise `X` lies in the closure of `Y`, by frontier-constructibility of the total
  stratification.  Join `q.1` to `p.1` by a short path in the union of `x` and `y`, and stop it the
  first time it meets the closure of `x`.  It meets `x` there, since without 2-cycles the closure
  of `x` misses `y`.  Lift the path to `Y` by clamping a target height into a window between the
  bounds that shrinks to the closed interval at the stopping point (`IsSheet.lift`).  Then finish
  inside `X`, and join `q` to the start of the lift vertically (`IsSheet.joinedIn_vert`).

The same lift, with the stopping point at the end of the path, shows that each sheet is locally
path-connected.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace FCT.Mesh

/-! ### Local path-connectedness from joining paths -/

section Paths

variable {Y : Type*} [TopologicalSpace Y]

/-- A subset is locally path-connected if near each of its points every point of the subset can
be joined to it inside any given neighbourhood. -/
theorem locallyPathConnectedSpace_of_joinedIn {A : Set Y}
    (H : ∀ p ∈ A, ∀ N ∈ 𝓝 p, ∃ N' ∈ 𝓝 p, ∀ q ∈ N' ∩ A, JoinedIn (A ∩ N) q p) :
    LocallyPathConnectedSpace A := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro p u hu hpu
  obtain ⟨N, hN, hNu⟩ := (mem_nhds_subtype _ _ _).1 (hu.mem_nhds hpu)
  obtain ⟨N', hN', hj⟩ := H p p.2 N hN
  refine mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hN') ?_
  intro q hq
  obtain ⟨γ, hγ⟩ := (hj q ⟨hq, q.2⟩).symm
  exact ⟨⟨⟨fun t ↦ ⟨γ t, (hγ t).1⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
    Subtype.ext γ.target⟩, fun t ↦ hNu (hγ t).2⟩

/-- In a locally path-connected subset, nearby points are joined inside any neighbourhood. -/
theorem exists_joinedIn_of_locallyPathConnectedSpace {R : Set Y} [LocallyPathConnectedSpace R]
    {b : Y} (hb : b ∈ R) {W : Set Y} (hW : W ∈ 𝓝 b) :
    ∃ W' ∈ 𝓝 b, ∀ a ∈ W' ∩ R, JoinedIn (R ∩ W) a b := by
  have hu : ((↑) : R → Y) ⁻¹' W ∈ 𝓝 (⟨b, hb⟩ : R) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hW
  obtain ⟨W', hW', hsub⟩ := (mem_nhds_subtype _ _ _).1 (pathComponentIn_mem_nhds hu)
  refine ⟨W', hW', fun a ⟨haW, haR⟩ ↦ ?_⟩
  have h := (hsub (show (⟨a, haR⟩ : R) ∈ (↑) ⁻¹' W' from haW))
  have := (show JoinedIn _ _ _ from h).map continuous_subtypeVal.continuousOn
  refine (this.mono ?_).symm
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.2, hz⟩

end Paths

/-! ### Sheets -/

variable {B : Type*} [TopologicalSpace B] {S : Type*}

/-- A **sheet** over the stratum `r`: the graph of `L = U` over `r` (if `sg`), or the region
strictly between `L < U` over `r`, with bounds continuous on the closure of `r`. -/
structure IsSheet (σ : B → S) (A : Set (B × ℝ)) (r : S) (L U : B → ℝ) (sg : Prop) : Prop where
  contL : ContinuousOn L (closure (σ ⁻¹' {r}))
  contU : ContinuousOn U (closure (σ ⁻¹' {r}))
  le : ∀ x ∈ closure (σ ⁻¹' {r}), L x ≤ U x
  sing_eq : sg → ∀ x ∈ closure (σ ⁻¹' {r}), L x = U x
  reg_lt : ¬ sg → ∀ x, σ x = r → L x < U x
  mem_iff : ∀ p : B × ℝ, p ∈ A ↔
    σ p.1 = r ∧ ((sg ∧ p.2 = L p.1) ∨ (¬ sg ∧ L p.1 < p.2 ∧ p.2 < U p.1))

namespace IsSheet

variable {σ : B → S} {A : Set (B × ℝ)} {r : S} {L U : B → ℝ} {sg : Prop}

/-- The closure of a sheet lies between its bounds over the closure of its base stratum. -/
theorem closure_subset (h : IsSheet σ A r L U sg) :
    closure A ⊆ {p | p.1 ∈ closure (σ ⁻¹' {r}) ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1} := by
  refine closure_minimal (fun p hp ↦ ?_) ?_
  · obtain ⟨h1, h2⟩ := (h.mem_iff p).1 hp
    have hcl : p.1 ∈ closure (σ ⁻¹' {r}) := subset_closure (show p.1 ∈ σ ⁻¹' {r} from h1)
    refine ⟨hcl, ?_⟩
    rcases h2 with ⟨-, he⟩ | ⟨-, h3, h4⟩
    · exact ⟨he.ge, he ▸ h.le _ hcl⟩
    · exact ⟨h3.le, h4.le⟩
  · set K : Set (B × ℝ) := Prod.fst ⁻¹' closure (σ ⁻¹' {r})
    have hK : IsClosed K := isClosed_closure.preimage continuous_fst
    have hfst : ContinuousOn (Prod.fst : B × ℝ → B) K := continuous_fst.continuousOn
    have h1 : ContinuousOn (fun p : B × ℝ ↦ L p.1 - p.2) K :=
      (h.contL.comp hfst fun _ h ↦ h).sub continuous_snd.continuousOn
    have h2 : ContinuousOn (fun p : B × ℝ ↦ p.2 - U p.1) K :=
      continuous_snd.continuousOn.sub (h.contU.comp hfst fun _ h ↦ h)
    have := (h1.preimage_isClosed_of_isClosed hK (isClosed_Iic (a := (0 : ℝ)))).inter
      (h2.preimage_isClosed_of_isClosed hK (isClosed_Iic (a := (0 : ℝ))))
    convert this using 1
    ext p
    simp only [K, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
    tauto

/-- **Vertical joins** inside a sheet. -/
theorem joinedIn_vert (h : IsSheet σ A r L U sg) {x : B} {y y' : ℝ} (hy : (x, y) ∈ A)
    (hy' : (x, y') ∈ A) :
    JoinedIn {P | P ∈ A ∧ P.1 = x ∧ min y y' ≤ P.2 ∧ P.2 ≤ max y y'} (x, y) (x, y') := by
  refine JoinedIn.ofLine (f := fun s : ℝ ↦ (x, y + s * (y' - y)))
    (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
    (by simp) (by simp) ?_
  rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
  obtain ⟨hr, h1⟩ := (h.mem_iff _).1 hy
  obtain ⟨-, h2⟩ := (h.mem_iff _).1 hy'
  have hconv₁ : min y y' ≤ y + s * (y' - y) := by
    rcases le_total y y' with hyy | hyy
    · rw [min_eq_left hyy]; nlinarith
    · rw [min_eq_right hyy]; nlinarith
  have hconv₂ : y + s * (y' - y) ≤ max y y' := by
    rcases le_total y y' with hyy | hyy
    · rw [max_eq_right hyy]; nlinarith
    · rw [max_eq_left hyy]; nlinarith
  refine ⟨(h.mem_iff _).2 ⟨hr, ?_⟩, rfl, hconv₁, hconv₂⟩
  simp only at h1 h2 ⊢
  rcases h1 with ⟨hs, he⟩ | ⟨hs, h3, h4⟩
  · rcases h2 with ⟨-, he'⟩ | ⟨hs', -⟩
    · left; refine ⟨hs, ?_⟩; rw [he, he']; ring
    · exact absurd hs hs'
  · rcases h2 with ⟨hs', -⟩ | ⟨-, h5, h6⟩
    · exact absurd hs' hs
    · right
      refine ⟨hs, ?_, ?_⟩
      · rcases le_total y y' with hyy | hyy
        · nlinarith
        · nlinarith
      · rcases le_total y y' with hyy | hyy
        · nlinarith
        · nlinarith

/-- **Lifting an entrance path** into a sheet: a path in the base that stays in `r` until the time
`τ₀`, where it reaches the closure of `r`, lifts to a path in the sheet ending at any height `z`
between the bounds there, with heights controlled by the variation of the bounds. -/
theorem lift (h : IsSheet σ A r L U sg) {c : ℝ → B} (hc : Continuous c) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ ≤ 1) (hr : ∀ τ, 0 ≤ τ → τ < τ₀ → σ (c τ) = r)
    (hcl : c τ₀ ∈ closure (σ ⁻¹' {r})) {z : ℝ} (hz₁ : L (c τ₀) ≤ z) (hz₂ : z ≤ U (c τ₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀, (c 0, h₀) ∈ A ∧ JoinedIn {P | (P ∈ A ∨ P = (c τ₀, z)) ∧
      (∃ τ ∈ Icc 0 τ₀, c τ = P.1) ∧
      |P.2 - z| ≤ |L P.1 - L (c τ₀)| + |U P.1 - U (c τ₀)| + ε} (c 0, h₀) (c τ₀, z) := by
  set m : ℝ → ℝ := fun τ ↦ max 0 (min τ τ₀)
  have hm : Continuous m := continuous_const.max (continuous_id.min continuous_const)
  have hm0 : ∀ τ, 0 ≤ m τ := fun τ ↦ le_max_left _ _
  have hmτ : ∀ τ, m τ ≤ τ₀ := fun τ ↦ max_le hτ₀.le (min_le_right _ _)
  set g : ℝ → B := fun τ ↦ c (m τ)
  have hg : Continuous g := hc.comp hm
  have hgcl : ∀ τ, g τ ∈ closure (σ ⁻¹' {r}) := by
    intro τ
    rcases (hmτ τ).lt_or_eq with hlt | heq
    · exact subset_closure (show g τ ∈ σ ⁻¹' {r} from hr _ (hm0 τ) hlt)
    · show c (m τ) ∈ _
      rw [heq]; exact hcl
  have hLg : Continuous fun τ ↦ L (g τ) := h.contL.comp_continuous hg hgcl
  have hUg : Continuous fun τ ↦ U (g τ) := h.contU.comp_continuous hg hgcl
  set δ : ℝ → ℝ := fun τ ↦ min (min ((U (g τ) - L (g τ)) / 4) (τ₀ - m τ)) ε
  have hδ : Continuous δ :=
    (((hUg.sub hLg).div_const 4).min (continuous_const.sub hm)).min continuous_const
  have hδ0 : ∀ τ, 0 ≤ δ τ := fun τ ↦ le_min (le_min (by linarith [h.le _ (hgcl τ)])
    (by linarith [hmτ τ])) hε.le
  have hδε : ∀ τ, δ τ ≤ ε := fun τ ↦ min_le_right _ _
  have hδ4 : ∀ τ, δ τ ≤ (U (g τ) - L (g τ)) / 4 := fun τ ↦
    (min_le_left _ _).trans (min_le_left _ _)
  set hf : ℝ → ℝ := fun τ ↦ max (L (g τ) + δ τ) (min (U (g τ) - δ τ) z)
  have hhf : Continuous hf :=
    (hLg.add hδ).max ((hUg.sub hδ).min continuous_const)
  have hm00 : m 0 = 0 := by simp [m, min_eq_left hτ₀.le]
  have hm1 : m 1 = τ₀ := by simp [m, min_eq_right hτ₁, max_eq_right hτ₀.le]
  -- membership of the lift at times before `τ₀`
  have hmemA : ∀ τ, m τ < τ₀ → (g τ, hf τ) ∈ A := by
    intro τ hlt
    have hgr : σ (g τ) = r := hr _ (hm0 τ) hlt
    refine (h.mem_iff _).2 ⟨hgr, ?_⟩
    by_cases hs : sg
    · left
      refine ⟨hs, ?_⟩
      have he := h.sing_eq hs _ (hgcl τ)
      have : δ τ = 0 := le_antisymm (by linarith [hδ4 τ]) (hδ0 τ)
      show hf τ = L (g τ)
      simp only [hf, this, add_zero, sub_zero, ← he]
      exact max_eq_left (min_le_left _ _)
    · right
      refine ⟨hs, ?_, ?_⟩
      · have hlt' := h.reg_lt hs _ hgr
        have hpos : 0 < δ τ := lt_min (lt_min (by linarith) (by linarith)) hε
        exact (lt_add_of_pos_right _ hpos).trans_le (le_max_left _ _)
      · have hlt' := h.reg_lt hs _ hgr
        have hpos : 0 < δ τ := lt_min (lt_min (by linarith) (by linarith)) hε
        refine (max_le (by linarith [hδ4 τ]) (min_le_left _ _)).trans_lt ?_
        linarith
  -- the endpoint
  have hend : ∀ τ, m τ = τ₀ → (g τ, hf τ) = (c τ₀, z) := by
    intro τ heq
    have hg' : g τ = c τ₀ := by show c (m τ) = _; rw [heq]
    have hd : δ τ = 0 := by
      refine le_antisymm ((min_le_left _ _).trans ((min_le_right _ _).trans ?_)) (hδ0 τ)
      rw [heq, sub_self]
    refine Prod.ext hg' ?_
    show max (L (g τ) + δ τ) (min (U (g τ) - δ τ) z) = z
    rw [hd, hg', add_zero, sub_zero, min_eq_right hz₂, max_eq_right hz₁]
  refine ⟨hf 0, ?_, ?_⟩
  · have := hmemA 0 (by rw [hm00]; exact hτ₀)
    simpa [g, hm00] using this
  refine JoinedIn.ofLine (f := fun τ ↦ (g τ, hf τ)) (hg.prodMk hhf).continuousOn
    (by simp [g, hm00]) (hend 1 hm1) ?_
  rintro _ ⟨τ, -, rfl⟩
  refine ⟨?_, ⟨m τ, ⟨hm0 τ, hmτ τ⟩, rfl⟩, ?_⟩
  · rcases (hmτ τ).lt_or_eq with hlt | heq
    · exact Or.inl (hmemA τ hlt)
    · exact Or.inr (hend τ heq)
  · simp only
    have h₁ : hf τ ≤ max (L (g τ) + δ τ) z := max_le_max le_rfl (min_le_right _ _)
    have h₂ : min (U (g τ) - δ τ) z ≤ hf τ := le_max_right _ _
    have a₁ := le_abs_self (L (g τ) - L (c τ₀))
    have a₂ := neg_abs_le (L (g τ) - L (c τ₀))
    have a₃ := le_abs_self (U (g τ) - U (c τ₀))
    have a₄ := neg_abs_le (U (g τ) - U (c τ₀))
    have a₅ := abs_nonneg (L (g τ) - L (c τ₀))
    have a₆ := abs_nonneg (U (g τ) - U (c τ₀))
    have := hδ0 τ
    have := hδε τ
    rw [abs_le]
    constructor
    · rcases min_le_iff.1 (le_refl (min (U (g τ) - δ τ) z)) with hmin | hmin
      · have : U (g τ) - δ τ ≤ hf τ ∨ z ≤ hf τ := by
          by_contra hn
          push Not at hn
          exact absurd h₂ (not_le.2 (lt_min hn.1 hn.2))
        rcases this with h' | h' <;> linarith
      · have : U (g τ) - δ τ ≤ hf τ ∨ z ≤ hf τ := by
          by_contra hn
          push Not at hn
          exact absurd h₂ (not_le.2 (lt_min hn.1 hn.2))
        rcases this with h' | h' <;> linarith
    · rcases le_max_iff.1 h₁ with h' | h' <;> linarith

end IsSheet

/-! ### Joining near a point of a sheet -/

section Joining

variable {σ : B → S}

/-- Extract a box `u × (yp - 10 ε, yp + 10 ε)` inside a neighbourhood of `(b, yp)`. -/
lemma exists_box {N : Set (B × ℝ)} {b : B} {yp : ℝ} (hN : N ∈ 𝓝 (b, yp)) :
    ∃ u ∈ 𝓝 b, ∃ ε > 0, ∀ P : B × ℝ, P.1 ∈ u → |P.2 - yp| < 10 * ε → P ∈ N := by
  rw [nhds_prod_eq] at hN
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 hN
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hv
  refine ⟨u, hu, ε₀ / 10, by positivity, fun P hP hP2 ↦ huv ⟨hP, hball ?_⟩⟩
  rw [mem_ball, Real.dist_eq]
  linarith

/-- Near a point of the closure, a function continuous on the closure varies little. -/
lemma exists_near {D : Set B} {f : B → ℝ} (hf : ContinuousOn f D) {b : B} (hb : b ∈ D) {ε : ℝ}
    (hε : 0 < ε) : ∃ w ∈ 𝓝 b, ∀ x ∈ w, x ∈ D → |f x - f b| < ε := by
  have := Metric.tendsto_nhds.1 (hf b hb).tendsto ε hε
  obtain ⟨w, hw, hbw, hsub⟩ := mem_nhdsWithin.1 this
  refine ⟨w, hw.mem_nhds hbw, fun x hx hxD ↦ ?_⟩
  have := hsub ⟨hx, hxD⟩
  simpa [Real.dist_eq] using this

/-- **Joining to a point over the same stratum**: points of a sheet near a point `p` of its
closure over the same stratum are joined to `p` inside the sheet with `p`. -/
theorem IsSheet.joinedIn_of_eq {A : Set (B × ℝ)} {r : S} {L U : B → ℝ} {sg : Prop}
    (hA : IsSheet σ A r L U sg) [LocallyPathConnectedSpace ↥(σ ⁻¹' {r} ∪ σ ⁻¹' {r})]
    {p : B × ℝ} (hpr : σ p.1 = r) (hp : p ∈ closure A) {N : Set (B × ℝ)} (hN : N ∈ 𝓝 p) :
    ∃ N' ∈ 𝓝 p, ∀ q ∈ N' ∩ A, JoinedIn ((A ∪ {p}) ∩ N) q p := by
  obtain ⟨b, yp⟩ := p
  simp only at hpr
  obtain ⟨u, hu, ε, hε, hbox⟩ := exists_box hN
  have hbcl : b ∈ closure (σ ⁻¹' {r}) := subset_closure (show b ∈ σ ⁻¹' {r} from hpr)
  obtain ⟨-, hyL, hyU⟩ := hA.closure_subset hp
  obtain ⟨w₁, hw₁, hL₁⟩ := exists_near hA.contL hbcl hε
  obtain ⟨w₂, hw₂, hU₁⟩ := exists_near hA.contU hbcl hε
  set W := u ∩ w₁ ∩ w₂
  have hW : W ∈ 𝓝 b := inter_mem (inter_mem hu hw₁) hw₂
  obtain ⟨W', hW', hj⟩ := exists_joinedIn_of_locallyPathConnectedSpace
    (R := σ ⁻¹' {r} ∪ σ ⁻¹' {r}) (Or.inl hpr) hW
  refine ⟨(W' ∩ W) ×ˢ ball yp ε, prod_mem_nhds (inter_mem hW' hW) (ball_mem_nhds _ hε), ?_⟩
  rintro ⟨a, y⟩ ⟨⟨⟨haW', haW⟩, hy⟩, hq⟩
  rw [mem_ball, Real.dist_eq] at hy
  obtain ⟨har, -⟩ := (hA.mem_iff _).1 hq
  simp only at har
  obtain ⟨γ, hγ⟩ := hj a ⟨haW', Or.inl har⟩
  set c := γ.extend
  have hcI : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ (σ ⁻¹' {r} ∪ σ ⁻¹' {r}) ∩ W := by
    intro τ hτ
    rw [show c τ = γ ⟨τ, hτ⟩ from γ.extend_apply hτ]
    exact hγ _
  have hc1 : c 1 = b := γ.extend_one
  have hc0 : c 0 = a := γ.extend_zero
  simp only at hyL hyU
  obtain ⟨h₀, hh₀, hjoin⟩ := hA.lift (z := yp) γ.continuous_extend one_pos le_rfl
    (fun τ h0 h1 ↦ by
      rcases (hcI τ ⟨h0, h1.le⟩).1 with h | h <;> exact h)
    (by rw [hc1]; exact hbcl) (by rw [hc1]; exact hyL) (by rw [hc1]; exact hyU) hε
  simp only [Path.extend_zero, Path.extend_one] at hjoin hh₀
  -- bounds along the lift
  have hK : ∀ P ∈ {P : B × ℝ | (P ∈ A ∨ P = (b, yp)) ∧ (∃ τ ∈ Icc 0 1, c τ = P.1) ∧
      |P.2 - yp| ≤ |L P.1 - L b| + |U P.1 - U b| + ε},
      P ∈ (A ∪ {(b, yp)}) ∩ N ∧ |P.2 - yp| < 3 * ε := by
    rintro P ⟨hPA, ⟨τ, hτ, hcτ⟩, hP2⟩
    have hPW := (hcI τ hτ).2
    rw [hcτ] at hPW
    have hPcl : P.1 ∈ closure (σ ⁻¹' {r}) := by
      have := (hcI τ hτ).1
      rw [hcτ] at this
      exact subset_closure (show P.1 ∈ σ ⁻¹' {r} by rcases this with h | h <;> exact h)
    have h₁ := hL₁ P.1 hPW.1.2 hPcl
    have h₂ := hU₁ P.1 hPW.2 hPcl
    have h3 : |P.2 - yp| < 3 * ε := by linarith
    refine ⟨⟨?_, hbox P hPW.1.1 (by linarith)⟩, h3⟩
    rcases hPA with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hjoin' := hjoin.mono fun P hP ↦ (hK P hP).1
  have hh₀' := (hK _ hjoin.source_mem).2
  simp only at hh₀'
  refine JoinedIn.trans ((hA.joinedIn_vert hq hh₀).mono ?_) hjoin'
  rintro P ⟨hPA, hP1, hP2, hP3⟩
  refine ⟨Or.inl hPA, hbox P (by rw [hP1]; exact haW.1.1) ?_⟩
  rw [abs_lt]
  constructor
  · have := min_le_iff.1 hP2
    have hb₁ := abs_lt.1 hy
    have hb₂ := abs_lt.1 hh₀'
    rcases le_total y h₀ with h' | h'
    · rw [min_eq_left h'] at hP2; linarith
    · rw [min_eq_right h'] at hP2; linarith
  · have hb₁ := abs_lt.1 hy
    have hb₂ := abs_lt.1 hh₀'
    rcases le_total y h₀ with h' | h'
    · rw [max_eq_right h'] at hP3; linarith
    · rw [max_eq_left h'] at hP3; linarith

/-- **Joining to a point over another stratum**: if the sheet `X` over `x` lies in the closure of
the sheet `Y` over `y`, and the closure of `x` misses `y`, points of `Y` near a point `p` of `X` are
joined to `p` inside `X ∪ Y`.  A base path from the point of `Y` to `p` is stopped where it first
meets the closure of `x`, lifted into `Y`, and continued inside `X`. -/
theorem IsSheet.joinedIn_of_ne {X Y : Set (B × ℝ)} {x y : S} {LX UX LY UY : B → ℝ}
    {sX sY : Prop} (hX : IsSheet σ X x LX UX sX) (hY : IsSheet σ Y y LY UY sY)
    (hsub : X ⊆ closure Y) (hcl : closure (σ ⁻¹' {x}) ∩ σ ⁻¹' {y} = ∅)
    [LocallyPathConnectedSpace ↥(σ ⁻¹' {y} ∪ σ ⁻¹' {x})] {p : B × ℝ} (hp : p ∈ X)
    (hself : ∀ N ∈ 𝓝 p, ∃ N' ∈ 𝓝 p, ∀ q ∈ N' ∩ X, JoinedIn (X ∩ N) q p)
    {N : Set (B × ℝ)} (hN : N ∈ 𝓝 p) :
    ∃ N' ∈ 𝓝 p, ∀ q ∈ N' ∩ Y, JoinedIn ((X ∪ Y) ∩ N) q p := by
  obtain ⟨b, yp⟩ := p
  obtain ⟨u, hu, ε, hε, hbox⟩ := exists_box hN
  obtain ⟨NX, hNX, hjX⟩ := hself N hN
  obtain ⟨hbx, hbX⟩ := (hX.mem_iff _).1 hp
  simp only at hbx hbX
  have hbcly : b ∈ closure (σ ⁻¹' {y}) := (hY.closure_subset (hsub hp)).1
  obtain ⟨w₁, hw₁, hL₁⟩ := exists_near hY.contL hbcly hε
  obtain ⟨w₂, hw₂, hU₁⟩ := exists_near hY.contU hbcly hε
  have hbxcl : b ∈ closure (σ ⁻¹' {x}) := subset_closure (show b ∈ σ ⁻¹' {x} from hbx)
  -- endpoints in `X` near `p`
  have hball : {P : B × ℝ | |P.2 - yp| < ε} ∈ 𝓝 (b, yp) :=
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hε)
  have hev : ∀ᶠ b' in 𝓝[σ ⁻¹' {x}] b, ∃ z, (b', z) ∈ X ∧ (b', z) ∈ NX ∧ |z - yp| < ε := by
    rcases hbX with ⟨hs, he⟩ | ⟨hs, h1, h2⟩
    · have ht : Tendsto (fun b' ↦ (b', LX b')) (𝓝[σ ⁻¹' {x}] b) (𝓝 (b, yp)) := by
        rw [he]
        exact (continuousWithinAt_id.prodMk ((hX.contL b hbxcl).mono subset_closure)).tendsto
      filter_upwards [ht (inter_mem hNX hball), self_mem_nhdsWithin] with b' h hb'
      exact ⟨LX b', (hX.mem_iff _).2 ⟨hb', Or.inl ⟨hs, rfl⟩⟩, h.1, h.2⟩
    · have ht : Tendsto (fun b' ↦ (b', yp)) (𝓝[σ ⁻¹' {x}] b) (𝓝 (b, yp)) :=
        ((continuous_id.prodMk continuous_const).tendsto b).mono_left nhdsWithin_le_nhds
      have hLt := ((hX.contL b hbxcl).mono subset_closure).tendsto.eventually (gt_mem_nhds h1)
      have hUt := ((hX.contU b hbxcl).mono subset_closure).tendsto.eventually (lt_mem_nhds h2)
      filter_upwards [ht hNX, hLt, hUt, self_mem_nhdsWithin] with b' h hl hu' hb'
      exact ⟨yp, (hX.mem_iff _).2 ⟨hb', Or.inr ⟨hs, hl, hu'⟩⟩, h, by simpa using hε⟩
  obtain ⟨w₃, hw₃o, hbw₃, hw₃⟩ := mem_nhdsWithin.1 hev
  set W := u ∩ w₁ ∩ w₂ ∩ w₃
  have hW : W ∈ 𝓝 b := inter_mem (inter_mem (inter_mem hu hw₁) hw₂) (hw₃o.mem_nhds hbw₃)
  obtain ⟨W', hW', hj⟩ := exists_joinedIn_of_locallyPathConnectedSpace
    (R := σ ⁻¹' {y} ∪ σ ⁻¹' {x}) (Or.inr hbx) hW
  refine ⟨(W' ∩ W) ×ˢ ball yp ε, prod_mem_nhds (inter_mem hW' hW) (ball_mem_nhds _ hε), ?_⟩
  rintro ⟨a, y'⟩ ⟨⟨⟨haW', haW⟩, hy⟩, hq⟩
  rw [mem_ball, Real.dist_eq] at hy
  simp only at hy haW haW'
  obtain ⟨hay, -⟩ := (hY.mem_iff _).1 hq
  simp only at hay
  obtain ⟨γ, hγ⟩ := hj a ⟨haW', Or.inl hay⟩
  set c := γ.extend
  have hcI : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ (σ ⁻¹' {y} ∪ σ ⁻¹' {x}) ∩ W := by
    intro τ hτ
    rw [show c τ = γ ⟨τ, hτ⟩ from γ.extend_apply hτ]
    exact hγ _
  have hc1 : c 1 = b := γ.extend_one
  have hc0 : c 0 = a := γ.extend_zero
  -- the first time the base path meets the closure of `x`
  set T : Set ℝ := Icc 0 1 ∩ c ⁻¹' closure (σ ⁻¹' {x})
  have hT : IsClosed T := isClosed_Icc.inter (isClosed_closure.preimage γ.continuous_extend)
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by
    show c 1 ∈ closure (σ ⁻¹' {x}); rw [hc1]; exact hbxcl⟩
  have hbdd : BddBelow T := ⟨0, fun τ h ↦ h.1.1⟩
  set τ₀ := sInf T
  have hτ₀T : τ₀ ∈ T := hT.csInf_mem ⟨1, h1T⟩ hbdd
  have hxy : ∀ z : B, z ∈ closure (σ ⁻¹' {x}) → σ z ≠ y := fun z hz hzy ↦ by
    have : z ∈ closure (σ ⁻¹' {x}) ∩ σ ⁻¹' {y} := ⟨hz, hzy⟩
    rw [hcl] at this
    exact this
  have hb'x : σ (c τ₀) = x := by
    rcases (hcI τ₀ hτ₀T.1).1 with h | h
    · exact absurd h (hxy _ hτ₀T.2)
    · exact h
  have hbefore : ∀ τ, 0 ≤ τ → τ < τ₀ → σ (c τ) = y := by
    intro τ h0 hlt
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨h0, hlt.le.trans hτ₀T.1.2⟩
    rcases (hcI τ hτI).1 with h | h
    · exact h
    · exact absurd (csInf_le hbdd ⟨hτI, subset_closure (show c τ ∈ σ ⁻¹' {x} from h)⟩)
        (not_le.2 hlt)
  have hτ₀pos : 0 < τ₀ := by
    refine lt_of_le_of_ne hτ₀T.1.1 fun h ↦ ?_
    have := hτ₀T.2
    rw [← h] at this
    exact hxy _ this (by show σ (c 0) = y; rw [hc0]; exact hay)
  obtain ⟨z, hzX, hzN, hz⟩ := hw₃ ⟨(hcI τ₀ hτ₀T.1).2.2, hb'x⟩
  obtain ⟨hzcl, hz₁, hz₂⟩ := hY.closure_subset (hsub hzX)
  simp only at hzcl hz₁ hz₂
  obtain ⟨h₀, hh₀, hjoin⟩ := hY.lift (z := z) γ.continuous_extend hτ₀pos hτ₀T.1.2 hbefore hzcl
    hz₁ hz₂ hε
  simp only [Path.extend_zero] at hjoin hh₀
  have hb'W : c τ₀ ∈ W := (hcI τ₀ hτ₀T.1).2
  have hK : ∀ P ∈ {P : B × ℝ | (P ∈ Y ∨ P = (c τ₀, z)) ∧ (∃ τ ∈ Icc 0 τ₀, c τ = P.1) ∧
      |P.2 - z| ≤ |LY P.1 - LY (c τ₀)| + |UY P.1 - UY (c τ₀)| + ε},
      P ∈ (X ∪ Y) ∩ N ∧ |P.2 - yp| < 6 * ε := by
    rintro P ⟨hPA, ⟨τ, hτ, hcτ⟩, hP2⟩
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hτ₀T.1.2⟩
    have hPW := (hcI τ hτI).2
    rw [hcτ] at hPW
    have hPcl : P.1 ∈ closure (σ ⁻¹' {y}) := by
      rcases hτ.2.lt_or_eq with hlt | heq
      · rw [← hcτ]
        exact subset_closure (show c τ ∈ σ ⁻¹' {y} from hbefore τ hτ.1 hlt)
      · rw [← hcτ, heq]; exact hzcl
    have h₁ := hL₁ P.1 hPW.1.1.2 hPcl
    have h₂ := hU₁ P.1 hPW.1.2 hPcl
    have h₃ := hL₁ _ hb'W.1.1.2 hzcl
    have h₄ := hU₁ _ hb'W.1.2 hzcl
    have e₁ := abs_sub_le (LY P.1) (LY b) (LY (c τ₀))
    have e₂ := abs_sub_le (UY P.1) (UY b) (UY (c τ₀))
    rw [abs_sub_comm (LY b)] at e₁
    rw [abs_sub_comm (UY b)] at e₂
    have hz' := abs_sub_le P.2 z yp
    have h6 : |P.2 - yp| < 6 * ε := by linarith
    refine ⟨⟨?_, hbox P hPW.1.1.1 (by linarith)⟩, h6⟩
    rcases hPA with h | h
    · exact Or.inr h
    · rw [h]; exact Or.inl hzX
  have hjoin' := hjoin.mono fun P hP ↦ (hK P hP).1
  have hh₀' := (hK _ hjoin.source_mem).2
  simp only at hh₀'
  have hX' : JoinedIn ((X ∪ Y) ∩ N) (c τ₀, z) (b, yp) :=
    (hjX (c τ₀, z) ⟨hzN, hzX⟩).mono fun P hP ↦ ⟨Or.inl hP.1, hP.2⟩
  refine JoinedIn.trans ((hY.joinedIn_vert hq hh₀).mono ?_) (hjoin'.trans hX')
  rintro P ⟨hPA, hP1, hP2, hP3⟩
  refine ⟨Or.inr hPA, hbox P (by rw [hP1]; exact haW.1.1.1) ?_⟩
  have hb₁ := abs_lt.1 hy
  have hb₂ := abs_lt.1 hh₀'
  rw [abs_lt]
  rcases le_total y' h₀ with h' | h'
  · rw [min_eq_left h'] at hP2; rw [max_eq_right h'] at hP3
    constructor <;> linarith
  · rw [min_eq_right h'] at hP2; rw [max_eq_left h'] at hP3
    constructor <;> linarith

/-- One side of the union of two sheets. -/
theorem IsSheet.joinedIn_union {X Y : Set (B × ℝ)} {x y : S} {LX UX LY UY : B → ℝ}
    {sX sY : Prop} (hX : IsSheet σ X x LX UX sX) (hY : IsSheet σ Y y LY UY sY)
    (hXY : (X ∩ closure Y).Nonempty → X ⊆ closure Y)
    (hanti : ∀ r s, ClosureMeets σ r s → ClosureMeets σ s r → r = s)
    (hlpc : ∀ r s, LocallyPathConnectedSpace ↥(σ ⁻¹' {r} ∪ σ ⁻¹' {s}))
    {p : B × ℝ} (hp : p ∈ X) {N : Set (B × ℝ)} (hN : N ∈ 𝓝 p) :
    ∃ N' ∈ 𝓝 p, ∀ q ∈ N' ∩ (X ∪ Y), JoinedIn ((X ∪ Y) ∩ N) q p := by
  have hpx : σ p.1 = x := ((hX.mem_iff p).1 hp).1
  have hself : ∀ N ∈ 𝓝 p, ∃ N' ∈ 𝓝 p, ∀ q ∈ N' ∩ X, JoinedIn (X ∩ N) q p := by
    intro N hN
    have := hlpc x x
    obtain ⟨N', hN', hj⟩ := hX.joinedIn_of_eq hpx (subset_closure hp) hN
    refine ⟨N', hN', fun q hq ↦ (hj q hq).mono ?_⟩
    rintro P ⟨hP | hP, hPN⟩
    · exact ⟨hP, hPN⟩
    · rw [mem_singleton_iff] at hP; subst hP; exact ⟨hp, hPN⟩
  obtain ⟨NX, hNX, hjX⟩ := hself N hN
  by_cases hpY : p ∈ closure Y
  · have hsub := hXY ⟨p, hp, hpY⟩
    have hbcly : p.1 ∈ closure (σ ⁻¹' {y}) := (hY.closure_subset hpY).1
    obtain ⟨NY, hNY, hjY⟩ : ∃ NY ∈ 𝓝 p, ∀ q ∈ NY ∩ Y, JoinedIn ((X ∪ Y) ∩ N) q p := by
      by_cases hxy : x = y
      · subst hxy
        have := hlpc x x
        obtain ⟨NY, hNY, hj⟩ := hY.joinedIn_of_eq hpx hpY hN
        refine ⟨NY, hNY, fun q hq ↦ (hj q hq).mono ?_⟩
        rintro P ⟨hP | hP, hPN⟩
        · exact ⟨Or.inr hP, hPN⟩
        · rw [mem_singleton_iff] at hP; subst hP; exact ⟨Or.inl hp, hPN⟩
      · have hcl : closure (σ ⁻¹' {x}) ∩ σ ⁻¹' {y} = ∅ := by
          by_contra hne
          obtain ⟨w, hw⟩ := ne_empty_iff_nonempty.1 hne
          exact hxy (hanti x y ⟨w, hw.1, hw.2⟩ ⟨p.1, hbcly, hpx⟩)
        have := hlpc y x
        exact hX.joinedIn_of_ne hY hsub hcl hp hself hN
    refine ⟨NX ∩ NY, inter_mem hNX hNY, ?_⟩
    rintro q ⟨⟨hqX, hqY⟩, hq | hq⟩
    · exact (hjX q ⟨hqX, hq⟩).mono fun P hP ↦ ⟨Or.inl hP.1, hP.2⟩
    · exact hjY q ⟨hqY, hq⟩
  · refine ⟨NX ∩ (closure Y)ᶜ, inter_mem hNX (isClosed_closure.isOpen_compl.mem_nhds hpY), ?_⟩
    rintro q ⟨⟨hqX, hqY⟩, hq | hq⟩
    · exact (hjX q ⟨hqX, hq⟩).mono fun P hP ↦ ⟨Or.inl hP.1, hP.2⟩
    · exact absurd (subset_closure hq) hqY

/-- **The union of two sheets is locally path-connected**, if each lies in the closure of the
other as soon as it meets it, over a base without 2-cycles whose pairs of strata are locally
path-connected. -/
theorem IsSheet.locallyPathConnectedSpace_union {X Y : Set (B × ℝ)} {x y : S}
    {LX UX LY UY : B → ℝ} {sX sY : Prop} (hX : IsSheet σ X x LX UX sX)
    (hY : IsSheet σ Y y LY UY sY) (hXY : (X ∩ closure Y).Nonempty → X ⊆ closure Y)
    (hYX : (Y ∩ closure X).Nonempty → Y ⊆ closure X)
    (hanti : ∀ r s, ClosureMeets σ r s → ClosureMeets σ s r → r = s)
    (hlpc : ∀ r s, LocallyPathConnectedSpace ↥(σ ⁻¹' {r} ∪ σ ⁻¹' {s})) :
    LocallyPathConnectedSpace ↥(X ∪ Y) := by
  refine locallyPathConnectedSpace_of_joinedIn fun p hp N hN ↦ ?_
  rcases hp with hp | hp
  · exact hX.joinedIn_union hY hXY hanti hlpc hp hN
  · rw [union_comm]
    exact hY.joinedIn_union hX hYX hanti hlpc hp hN

end Joining

/-! ### Total strata -/

lemma locallyPathConnectedSpace_empty {Y : Type*} [TopologicalSpace Y] :
    LocallyPathConnectedSpace ↥(∅ : Set Y) :=
  locallyPathConnectedSpace_of_joinedIn fun _ hp ↦ absurd hp (notMem_empty _)

namespace MeshFamily

variable {σ : B → S} {F : MeshFamily σ}

/-- In a closed family with singular limits, every nonempty total stratum is a sheet bounded by
extended cuts. -/
theorem HasSingularLimits.isSheet (hL : F.HasSingularLimits)
    (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) {t : S × ℕ}
    (ht : (F.tot ⁻¹' {t}).Nonempty) :
    ∃ L U sg, IsSheet σ (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t})) t.1 L U sg := by
  obtain ⟨r, k⟩ := t
  obtain ⟨q, hq⟩ := ht
  have hq' : F.tot q = (r, k) := hq
  have hσ : σ q.1.1 = r := congrArg Prod.fst hq'
  by_cases hc : q.1.2 ∈ F.cutSet q.1.1
  · obtain ⟨i, hi, hiy⟩ := F.mem_cutSet.1 hc
    have hi' : i < F.ncut r := hσ ▸ hi
    have hk : k = 2 * i + 1 := by
      have := F.tot_eq_sing_iff.2 ⟨rfl, hi, hiy.symm⟩
      rw [hq', hσ] at this
      exact congrArg Prod.snd this
    subst hk
    refine ⟨F.extendCut r i, F.extendCut r i, True, hL.continuousOn_extendCut hi',
      hL.continuousOn_extendCut hi', fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
      fun h ↦ absurd trivial h, fun p ↦ ?_⟩
    show p ∈ (↑) '' (F.tot ⁻¹' {(r, 2 * i + 1)}) ↔ _
    rw [F.image_sheet hi']
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, Or.inl ⟨trivial, (extendCut_eq_cut_of_continuousOn hi' hx).symm⟩⟩
    · rintro ⟨hx, h | ⟨h, -⟩⟩
      · refine ⟨p.1, hx, Prod.ext rfl ?_⟩
        show F.cut r i p.1 = p.2
        rw [h.2, extendCut_eq_cut_of_continuousOn hi' hx]
      · exact absurd trivial h
  · obtain ⟨h₁, h₂⟩ := below_bounds_of_closed (hcl q.1.1) q.2 hc
    set i := F.below q.1.1 q.1.2
    have h₂' : i < F.ncut r := hσ ▸ h₂
    have hk : k = 2 * i := by
      have h2 : F.height q.1.1 q.1.2 = k := congrArg Prod.snd hq'
      rw [← h2]
      exact F.height_even_of_notMem hc
    subst hk
    have hi₀ : i - 1 < F.ncut r := by omega
    refine ⟨F.extendCut r (i - 1), F.extendCut r i, False, hL.continuousOn_extendCut hi₀,
      hL.continuousOn_extendCut h₂', fun x hx ↦ hL.extendCut_le (by omega) h₂' hx,
      fun h ↦ h.elim, fun _ x hx ↦ ?_, fun p ↦ ?_⟩
    · rw [extendCut_eq_cut_of_continuousOn hi₀ hx, extendCut_eq_cut_of_continuousOn h₂' hx]
      have := F.cut_lt x (i := i - 1) (j := i) (by omega) (hx ▸ h₂')
      rwa [hx] at this
    · show p ∈ (↑) '' (F.tot ⁻¹' {(r, 2 * i)}) ↔ _
      rw [image_reg_sheet h₁ h₂']
      constructor
      · rintro ⟨hx, h3, h4⟩
        refine ⟨hx, Or.inr ⟨not_false, ?_, ?_⟩⟩
        · rw [extendCut_eq_cut_of_continuousOn hi₀ hx]; exact h3
        · rw [extendCut_eq_cut_of_continuousOn h₂' hx]; exact h4
      · rintro ⟨hx, ⟨h, -⟩ | ⟨-, h3, h4⟩⟩
        · exact h.elim
        · refine ⟨hx, ?_, ?_⟩
          · rw [← extendCut_eq_cut_of_continuousOn hi₀ hx]; exact h3
          · rw [← extendCut_eq_cut_of_continuousOn h₂' hx]; exact h4

/-- Total strata of a bundle with singular limits over a boundary-constructible base lie in the
closure of each other as soon as they meet it. -/
lemma IsBundle.subset_closure_image (hF : F.IsBundle) (hL : F.HasSingularLimits)
    (hB : IsBoundaryConstructible σ) (t u : S × ℕ)
    (h : (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t}) ∩
      closure ((↑) '' (F.tot ⁻¹' {u}))).Nonempty) :
    ((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t}) ⊆ closure ((↑) '' (F.tot ⁻¹' {u})) := by
  obtain ⟨_, ⟨q, hq, rfl⟩, hcl⟩ := h
  have hfr := hF.isBoundaryConstructible hL hB u t ⟨q, closure_subtype.2 hcl, hq⟩
  rintro _ ⟨q', hq', rfl⟩
  exact closure_subtype.1 (hfr hq')

/-- **Pairwise local path-connectedness lifts, closed case.** -/
theorem IsBundle.locallyPathConnectedSpace_union_of_closed (hF : F.IsBundle)
    (hL : F.HasSingularLimits) (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
    (hB : IsBoundaryConstructible σ)
    (hanti : ∀ r s, ClosureMeets σ r s → ClosureMeets σ s r → r = s)
    (hlpc : ∀ r s, LocallyPathConnectedSpace ↥(σ ⁻¹' {r} ∪ σ ⁻¹' {s})) (t u : S × ℕ) :
    LocallyPathConnectedSpace
      ↥(((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t} ∪ F.tot ⁻¹' {u})) := by
  have hone : ∀ t u, (F.tot ⁻¹' {t}).Nonempty → (F.tot ⁻¹' {u}).Nonempty →
      LocallyPathConnectedSpace
        ↥(((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t}) ∪ (↑) '' (F.tot ⁻¹' {u})) := by
    intro t u ht hu
    obtain ⟨LX, UX, sX, hX⟩ := hL.isSheet hcl ht
    obtain ⟨LY, UY, sY, hY⟩ := hL.isSheet hcl hu
    exact hX.locallyPathConnectedSpace_union hY (hF.subset_closure_image hL hB t u)
      (hF.subset_closure_image hL hB u t) hanti hlpc
  rw [image_union]
  by_cases ht : (F.tot ⁻¹' {t}).Nonempty
  · by_cases hu : (F.tot ⁻¹' {u}).Nonempty
    · exact hone t u ht hu
    · rw [not_nonempty_iff_eq_empty.1 hu, image_empty, union_empty]
      have := hone t t ht ht
      rwa [union_self] at this
  · rw [not_nonempty_iff_eq_empty.1 ht, image_empty, empty_union]
    by_cases hu : (F.tot ⁻¹' {u}).Nonempty
    · have := hone u u hu hu
      rwa [union_self] at this
    · rw [not_nonempty_iff_eq_empty.1 hu, image_empty]
      exact locallyPathConnectedSpace_empty

/-- **Pairwise local path-connectedness lifts** (DD Obs 4.1.68, with singular limits): over a
boundary-constructible base without 2-cycles of formal entrance paths whose pairs of strata have
locally path-connected unions, the union of any two total strata of a 1-mesh bundle with singular
limits is locally path-connected.  The strata are those of the compactification. -/
theorem IsBundle.locallyPathConnectedSpace_union (hF : F.IsBundle) (hL : F.HasSingularLimits)
    (hB : IsBoundaryConstructible σ)
    (hanti : ∀ r s, ClosureMeets σ r s → ClosureMeets σ s r → r = s)
    (hlpc : ∀ r s, LocallyPathConnectedSpace ↥(σ ⁻¹' {r} ∪ σ ⁻¹' {s})) (t u : S × ℕ) :
    LocallyPathConnectedSpace
      ↥(((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t} ∪ F.tot ⁻¹' {u})) := by
  obtain ⟨hC, hLC⟩ := hF.compact hL
  have hcomp := hC.1.locallyPathConnectedSpace_union_of_closed hLC hC.2 hB hanti hlpc
  have himg : ∀ t, (F.tot ⁻¹' {t}).Nonempty →
      ((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t}) =
        ((↑) : F.compact.total → B × ℝ) '' (F.compact.tot ⁻¹' {F.shift t}) :=
    fun t ht ↦ image_tot_eq_image_compact ht
  rw [image_union]
  by_cases ht : (F.tot ⁻¹' {t}).Nonempty
  · by_cases hu : (F.tot ⁻¹' {u}).Nonempty
    · rw [himg t ht, himg u hu, ← image_union]
      exact hcomp _ _
    · rw [not_nonempty_iff_eq_empty.1 hu, image_empty, union_empty, himg t ht]
      have := hcomp (F.shift t) (F.shift t)
      rwa [union_self] at this
  · rw [not_nonempty_iff_eq_empty.1 ht, image_empty, empty_union]
    by_cases hu : (F.tot ⁻¹' {u}).Nonempty
    · rw [himg u hu]
      have := hcomp (F.shift u) (F.shift u)
      rwa [union_self] at this
    · rw [not_nonempty_iff_eq_empty.1 hu, image_empty]
      exact locallyPathConnectedSpace_empty

/-- **Pairwise local path-connectedness lifts over unibranch bases** (DD Obs 4.1.68):
unconditional, given no 2-cycles of formal entrance paths in the base. -/
theorem IsBundle.locallyPathConnectedSpace_union_of_isUnibranch (hF : F.IsBundle)
    (hU : IsUnibranch σ) (hanti : ∀ r s, ClosureMeets σ r s → ClosureMeets σ s r → r = s)
    (hlpc : ∀ r s, LocallyPathConnectedSpace ↥(σ ⁻¹' {r} ∪ σ ⁻¹' {s})) (t u : S × ℕ) :
    LocallyPathConnectedSpace
      ↥(((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t} ∪ F.tot ⁻¹' {u})) :=
  hF.locallyPathConnectedSpace_union (hF.hasSingularLimits_of_isUnibranch hU) hU.frontier hanti
    hlpc t u

end MeshFamily

end FCT.Mesh
