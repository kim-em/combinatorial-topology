module

public import FCT.Mesh.Unibranch

/-!
# Regularity properties lift along 1-mesh bundles

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Lemma 4.1.64, Prop 4.1.63,
Obs 4.1.66 and Obs 4.1.67; `docs/ReferenceResults.md` row DD14.

* **Finiteness and local finiteness lift** (Obs 4.1.66): `MeshFamily.finite_range_tot`,
  `IsLocallyFinite.tot`.  Each fibre has at most `2 n + 1` strata, where `n` is its number of
  cuts.
* **Frontier-constructibility lifts, with singular limits** (Obs 4.1.67):
  `MeshFamily.IsBundle.isBoundaryConstructible`, hence unconditionally over unibranch bases
  (`IsBundle.isBoundaryConstructible_of_isUnibranch`).  The closure of a sheet over `r` is the
  region between the extended sections of its bounding cuts over the closure of `r`
  (`HasSingularLimits.closure_between`).  Over a stratum `s` in that closure, each extended
  section lands on one cut of `s`, the same one at every point of `s`
  (`IsBundle.extendCut_eq_of_eq`), because the lift of a cut sheet is unique.  So the closure
  meets the fibres over `s` in the same heights everywhere.  The general case reduces to closed
  bundles through the compactification.
* **Cellularity lifts over regular-cell bases** (Lemma 4.1.64 for regular-cell bases):
  `IsBundle.isCellular_of_isRegularCellStrat`.  The total stratification is a constructible
  substratification of the compactification, whose strata are regular cells and which is
  boundary-constructible.
* **Cellulability lifts along regular-cell refinements** (Prop 4.1.63 for bases that refine to a
  regular-cell stratification): `IsBundle.hasCellRefinement_of_refines`, for bundles with singular
  limits.  Pull the bundle back to the refinement and apply the previous result.

For fully cellular bases, Lemma 4.1.64 needs the bundle extended over the ambient cell complex,
which goes through truss realization; it is not formalized here.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

section Base

universe u v

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- A **boundary-constructible** stratification (DD App. B): a stratum that meets the closure of
another lies in that closure, so closures of strata are unions of strata. -/
def IsBoundaryConstructible (τ : X → I) : Prop :=
  ∀ r s, ClosureMeets τ r s → τ ⁻¹' {s} ⊆ closure (τ ⁻¹' {r})

/-- A **locally finite** stratification (DD App. B): every point has a neighbourhood meeting only
finitely many strata. -/
def IsLocallyFinite (τ : X → I) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, {i | (U ∩ τ ⁻¹' {i}).Nonempty}.Finite

/-- A **admitting a regular cell refinement stratification** (DD Term 4.1.62): one that refines to a cellular
stratification. -/
def HasCellRefinement (σ : X → I) : Prop :=
  ∃ (J : Type u) (c : X → J) (g : J → I), (∀ x, σ x = g (c x)) ∧ IsCellular c

/-- Cellularity is invariant under homeomorphisms. -/
theorem IsCellular.comp_homeomorph {X' : Type u} [TopologicalSpace X'] {τ : X → I}
    (h : IsCellular τ) (e : X' ≃ₜ X) : IsCellular (τ ∘ e) := by
  obtain ⟨Y, _, _, J, τ', ι, hτ', hι⟩ := h
  refine ⟨Y, _, inferInstance, J, τ', ι ∘ e, hτ', hι.isInducing.comp e.isInducing, fun r hr ↦ ?_⟩
  obtain ⟨x, hx⟩ := hr
  obtain ⟨j, hj⟩ := hι.exists_eq r ⟨e x, hx⟩
  refine ⟨j, ?_⟩
  rw [image_comp, preimage_comp, image_preimage_eq _ e.surjective, hj]

/-- A subset of a closed subspace is a regular cell there if its image is a regular cell. -/
theorem IsRegularCell.of_image_val {K : Set X} (hK : IsClosed K) {A : Set K}
    (h : IsRegularCell (((↑) : K → X) '' A)) : IsRegularCell A := by
  obtain ⟨m, f, hf, hinj, hrange, hball⟩ := h
  have hfK : ∀ x, f x ∈ K := fun x ↦ by
    have : f x ∈ closure (((↑) : K → X) '' A) := hrange ▸ mem_range_self x
    exact closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact y.2) hK this
  refine ⟨m, fun x ↦ ⟨f x, hfK x⟩, hf.subtype_mk _, fun x y hxy ↦ hinj (congrArg Subtype.val hxy),
    ?_, fun x ↦ ?_⟩
  · ext y
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage, ← hrange]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩
  · rw [← hball x]
    constructor
    · intro hx; exact ⟨_, hx, rfl⟩
    · rintro ⟨y, hy, e⟩
      have : y = ⟨f x, hfK x⟩ := Subtype.ext e
      show (⟨f x, hfK x⟩ : K) ∈ A
      rw [← this]; exact hy

end Base

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

namespace MeshFamily

variable {F : MeshFamily σ}

/-! ### Finiteness -/

/-- **Finiteness lifts** (DD Obs 4.1.66). -/
theorem finite_range_tot (h : (range σ).Finite) : (range F.tot).Finite := by
  refine (h.biUnion fun s _ ↦ (Set.finite_Iic (2 * F.ncut s)).image (fun n ↦ (s, n))).subset ?_
  rintro _ ⟨q, rfl⟩
  simp only [mem_iUnion, mem_image, mem_Iic]
  exact ⟨σ q.1.1, ⟨q.1.1, rfl⟩, F.height q.1.1 q.1.2, height_le q, rfl⟩

/-- **Local finiteness lifts** (DD Obs 4.1.66). -/
theorem _root_.FCT.Mesh.IsLocallyFinite.tot (h : IsLocallyFinite σ) : IsLocallyFinite F.tot := by
  intro q
  obtain ⟨U, hU, hfin⟩ := h q.1.1
  refine ⟨(fun p : F.total ↦ p.1.1) ⁻¹' U,
    (continuous_fst.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds hU, ?_⟩
  refine (hfin.biUnion fun s _ ↦ (Set.finite_Iic (2 * F.ncut s)).image (fun n ↦ (s, n))).subset ?_
  rintro t ⟨p, hpU, hpt⟩
  have hpt : F.tot p = t := hpt
  simp only [mem_iUnion, mem_image, mem_Iic, mem_ofPred_eq]
  exact ⟨σ p.1.1, ⟨p.1.1, hpU, rfl⟩, F.height p.1.1 p.1.2, height_le p, hpt⟩

/-! ### Heights and cuts -/

lemma cut_lt_iff_below {b : B} {y : ℝ} {j : ℕ} (hj : j < F.ncut (σ b)) :
    F.cut (σ b) j b < y ↔ j + 1 ≤ F.below b y := by
  constructor
  · intro h
    have hsub : Finset.range (j + 1) ⊆
        (Finset.range (F.ncut (σ b))).filter (fun k ↦ F.cut (σ b) k b < y) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, (F.cut_le (by omega) hj).trans_lt h⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact this
  · intro h
    by_contra h'
    have hsub : (Finset.range (F.ncut (σ b))).filter (fun k ↦ F.cut (σ b) k b < y) ⊆
        Finset.range j := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      by_contra hk'
      exact h' ((F.cut_le (not_lt.1 hk') hk.1).trans_lt hk.2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold below at h
    omega

lemma cut_le_cut_iff {b : B} {j k : ℕ} (hj : j < F.ncut (σ b)) (hk : k < F.ncut (σ b)) :
    F.cut (σ b) j b ≤ F.cut (σ b) k b ↔ j ≤ k :=
  ⟨fun h ↦ not_lt.1 fun hkj ↦ (F.cut_lt b hkj hj).not_ge h, fun h ↦ F.cut_le h hk⟩

/-- A point lies above the cut `j` exactly when its height is at least that of the cut. -/
lemma cut_le_iff_height {b : B} {y : ℝ} {j : ℕ} (hj : j < F.ncut (σ b)) :
    F.cut (σ b) j b ≤ y ↔ 2 * j + 1 ≤ F.height b y := by
  by_cases hc : y ∈ F.cutSet b
  · obtain ⟨k, hk, rfl⟩ := F.mem_cutSet.1 hc
    rw [(F.height_eq_odd_iff (i := k)).2 ⟨hk, rfl⟩, cut_le_cut_iff hj hk]
    omega
  · rw [F.height_even_of_notMem hc]
    have hne : F.cut (σ b) j b ≠ y := fun he ↦ hc (F.mem_cutSet.2 ⟨j, hj, he⟩)
    rw [le_iff_lt_or_eq, or_iff_left hne, cut_lt_iff_below hj]
    omega

/-- A point lies below the cut `j` exactly when its height is at most that of the cut. -/
lemma le_cut_iff_height {b : B} {y : ℝ} {j : ℕ} (hj : j < F.ncut (σ b)) :
    y ≤ F.cut (σ b) j b ↔ F.height b y ≤ 2 * j + 1 := by
  by_cases hc : y ∈ F.cutSet b
  · obtain ⟨k, hk, rfl⟩ := F.mem_cutSet.1 hc
    rw [(F.height_eq_odd_iff (i := k)).2 ⟨hk, rfl⟩, cut_le_cut_iff hk hj]
    omega
  · rw [F.height_even_of_notMem hc, ← not_lt, cut_lt_iff_below hj]
    omega

/-! ### Closures of sheets -/

/-- **The closure of a region between two cuts** is the region between their extended sections
over the closure of the base stratum. -/
theorem HasSingularLimits.closure_between (hL : F.HasSingularLimits) {r : S} {l u : ℕ}
    (hlu : l ≤ u) (hu : u < F.ncut r) {A : Set (B × ℝ)}
    (hA : A ⊆ {p | σ p.1 = r ∧ F.cut r l p.1 ≤ p.2 ∧ p.2 ≤ F.cut r u p.1})
    (hA' : ∀ a, σ a = r → ∀ s ∈ Ioo (0 : ℝ) 1,
      (a, (1 - s) * F.cut r l a + s * F.cut r u a) ∈ A) :
    closure A = {p | p.1 ∈ closure (σ ⁻¹' {r}) ∧ F.extendCut r l p.1 ≤ p.2 ∧
      p.2 ≤ F.extendCut r u p.1} := by
  have hl : l < F.ncut r := hlu.trans_lt hu
  apply Subset.antisymm
  · refine closure_minimal (fun p hp ↦ ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := hA hp
      refine ⟨subset_closure (show p.1 ∈ σ ⁻¹' {r} from h1), ?_, ?_⟩
      · rw [extendCut_eq_cut_of_continuousOn hl h1]; exact h2
      · rw [extendCut_eq_cut_of_continuousOn hu h1]; exact h3
    · set K : Set (B × ℝ) := Prod.fst ⁻¹' closure (σ ⁻¹' {r})
      have hK : IsClosed K := isClosed_closure.preimage continuous_fst
      have hfst : ContinuousOn (Prod.fst : B × ℝ → B) K := continuous_fst.continuousOn
      have h1 : ContinuousOn (fun p : B × ℝ ↦ F.extendCut r l p.1 - p.2) K :=
        ((hL.continuousOn_extendCut hl).comp hfst fun _ h ↦ h).sub continuous_snd.continuousOn
      have h2 : ContinuousOn (fun p : B × ℝ ↦ p.2 - F.extendCut r u p.1) K :=
        continuous_snd.continuousOn.sub ((hL.continuousOn_extendCut hu).comp hfst fun _ h ↦ h)
      have := (h1.preimage_isClosed_of_isClosed hK (isClosed_Iic (a := (0 : ℝ)))).inter
        (h2.preimage_isClosed_of_isClosed hK (isClosed_Iic (a := (0 : ℝ))))
      convert this using 1
      ext p
      simp only [K, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
      tauto
  · rintro ⟨b, y⟩ ⟨hb, h1, h2⟩
    simp only at hb h1 h2
    have : NeBot (𝓝[σ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
    have hLl := hL.tendsto_extendCut hl hb
    have hLu := hL.tendsto_extendCut hu hb
    obtain ⟨s, hs, hy⟩ : ∃ s ∈ Icc (0 : ℝ) 1,
        y = (1 - s) * F.extendCut r l b + s * F.extendCut r u b := by
      rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [le_antisymm (h2.trans he.ge) h1]
        ring
      · refine ⟨(y - F.extendCut r l b) / (F.extendCut r u b - F.extendCut r l b),
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
          ?_⟩
        field_simp
        ring
    have : NeBot (𝓝[Ioo (0 : ℝ) 1] s) := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo zero_ne_one]; exact hs)
    have hf : Tendsto Prod.fst (𝓝[σ ⁻¹' {r}] b ×ˢ 𝓝[Ioo (0 : ℝ) 1] s) (𝓝[σ ⁻¹' {r}] b) :=
      tendsto_fst
    have hsn : Tendsto Prod.snd (𝓝[σ ⁻¹' {r}] b ×ˢ 𝓝[Ioo (0 : ℝ) 1] s) (𝓝 s) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    refine mem_closure_of_tendsto
      (f := fun z : B × ℝ ↦ (z.1, (1 - z.2) * F.cut r l z.1 + z.2 * F.cut r u z.1))
      (b := 𝓝[σ ⁻¹' {r}] b ×ˢ 𝓝[Ioo (0 : ℝ) 1] s) ?_ ?_
    · rw [hy]
      exact (hf.mono_right nhdsWithin_le_nhds).prodMk_nhds
        (((tendsto_const_nhds.sub hsn).mul (hLl.comp hf)).add (hsn.mul (hLu.comp hf)))
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with z hz
      exact hA' z.1 hz.1 z.2 hz.2

/-- In a closed family with singular limits, the closure of a nonempty sheet over `r` is the
region between the extended sections of two cuts over the closure of `r`. -/
theorem HasSingularLimits.closure_sheet (hL : F.HasSingularLimits)
    (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) {t : S × ℕ}
    (ht : (F.tot ⁻¹' {t}).Nonempty) :
    ∃ l u, l ≤ u ∧ u < F.ncut t.1 ∧ closure (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t})) =
      {p | p.1 ∈ closure (σ ⁻¹' {t.1}) ∧ F.extendCut t.1 l p.1 ≤ p.2 ∧
        p.2 ≤ F.extendCut t.1 u p.1} := by
  obtain ⟨q, hq⟩ := ht
  have hq' : F.tot q = t := hq
  have hσ : σ q.1.1 = t.1 := congrArg Prod.fst hq'
  by_cases hc : q.1.2 ∈ F.cutSet q.1.1
  · obtain ⟨i, hi, hiy⟩ := F.mem_cutSet.1 hc
    have hi' : i < F.ncut t.1 := hσ ▸ hi
    have ht' : t = (t.1, 2 * i + 1) := by
      rw [← hq']
      exact F.tot_eq_sing_iff.2 ⟨rfl, hi, hiy.symm⟩
    refine ⟨i, i, le_rfl, hi', ?_⟩
    rw [ht', F.image_sheet hi']
    refine hL.closure_between le_rfl hi' ?_ fun a ha s _ ↦ ⟨a, ha, Prod.ext rfl (by ring)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, le_rfl, le_rfl⟩
  · obtain ⟨h₁, h₂⟩ := below_bounds_of_closed (hcl q.1.1) q.2 hc
    set i := F.below q.1.1 q.1.2
    have h₂' : i < F.ncut t.1 := hσ ▸ h₂
    have ht' : t = (t.1, 2 * i) := by
      rw [← hq']
      exact Prod.ext rfl (F.height_even_of_notMem hc)
    refine ⟨i - 1, i, by omega, h₂', ?_⟩
    rw [ht', image_reg_sheet h₁ h₂']
    refine hL.closure_between (by omega) h₂' (fun p hp ↦ ⟨hp.1, hp.2.1.le, hp.2.2.le⟩)
      fun a ha s hs ↦ ?_
    have hlt := F.cut_lt a (i := i - 1) (j := i) (by omega) (ha ▸ h₂')
    rw [ha] at hlt
    have h3 := mul_pos hs.1 (sub_pos.2 hlt)
    have h4 := mul_pos (sub_pos.2 hs.2) (sub_pos.2 hlt)
    exact ⟨ha, by nlinarith, by nlinarith⟩

/-! ### Landing of extended sections -/

/-- A point where the extended section of a cut sheet meets a cut of the fibre is in the closure
of the sheet. -/
lemma HasSingularLimits.closureMeets_of_extendCut (hL : F.HasSingularLimits) {r : S} {i : ℕ}
    (hi : i < F.ncut r) {c : B} (hc : c ∈ closure (σ ⁻¹' {r})) {k : ℕ}
    (hk : k < F.ncut (σ c)) (he : F.extendCut r i c = F.cut (σ c) k c) :
    ClosureMeets F.tot (r, 2 * i + 1) (σ c, 2 * k + 1) := by
  have : NeBot (𝓝[σ ⁻¹' {r}] c) := mem_closure_iff_nhdsWithin_neBot.1 hc
  refine ⟨⟨(c, F.cut (σ c) k c), F.cut_mem c hk⟩, ?_, F.tot_eq_sing_iff.2 ⟨rfl, hk, rfl⟩⟩
  rw [closure_subtype, F.image_sheet hi]
  have hlim := hL.tendsto_extendCut hi hc
  rw [he] at hlim
  refine mem_closure_of_tendsto ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ⟨x, hx, rfl⟩

/-- **Extended sections land on the same cut along a stratum**: if the extended section of a cut
over `r` meets the cut `j` over one point of a stratum `s`, it meets the cut `j` over every point
of `s` in the closure of `r`. -/
theorem IsBundle.extendCut_eq_of_eq (hF : F.IsBundle) (hL : F.HasSingularLimits) {r s : S}
    {i : ℕ} (hi : i < F.ncut r) {b b' : B} (hb : b ∈ closure (σ ⁻¹' {r}))
    (hb' : b' ∈ closure (σ ⁻¹' {r})) (hbs : σ b = s) (hb's : σ b' = s) {j : ℕ}
    (hj : j < F.ncut s) (he : F.extendCut r i b = F.cut s j b) :
    F.extendCut r i b' = F.cut s j b' := by
  obtain ⟨j', hj', he', -⟩ := hL.extendCut_eq hi hb'
  have h₁ := hL.closureMeets_of_extendCut hi hb (k := j) (hbs ▸ hj) (by rw [hbs]; exact he)
  have h₂ := hL.closureMeets_of_extendCut hi hb' hj' he'
  rw [hbs] at h₁
  rw [hb's] at h₂ hj' he'
  suffices j' = j by rw [← this]; exact he'
  obtain ⟨a, ha⟩ : (σ ⁻¹' {r}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hb
    exact hb
  have ha' : σ a = r := ha
  set p : F.total := ⟨(a, F.cut r i a), ha' ▸ F.cut_mem a (ha' ▸ hi)⟩
  have hp : F.tot p = (r, 2 * i + 1) := F.tot_eq_sing_iff.2 ⟨ha', hi, rfl⟩
  have hEntr : Entr σ r s := Relation.ReflTransGen.single ⟨b, hb, hbs⟩
  obtain ⟨u, -, huniq⟩ := hF.constructible r s hEntr p ha' (by rw [hp]; exact ⟨i, hi, rfl⟩)
  have e₁ := huniq _ rfl (by rw [hp]; exact Relation.ReflTransGen.single h₁)
  have e₂ := huniq _ rfl (by rw [hp]; exact Relation.ReflTransGen.single h₂)
  have := congrArg Prod.snd (e₂.trans e₁.symm)
  simp only at this
  omega

/-! ### Frontier-constructibility -/

/-- **Frontier-constructibility lifts, closed case** (DD Obs 4.1.67 for closed bundles with
singular limits). -/
theorem IsBundle.isBoundaryConstructible_of_closed (hF : F.IsBundle) (hL : F.HasSingularLimits)
    (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hB : IsBoundaryConstructible σ) :
    IsBoundaryConstructible F.tot := by
  rintro ⟨r, h⟩ v ⟨q, hq, hqv⟩ q' hq'
  have hqv : F.tot q = v := hqv
  have hq'v : F.tot q' = v := hq'
  have hne : (F.tot ⁻¹' {(r, h)}).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    rw [h', closure_empty] at hq
    exact hq
  obtain ⟨l, u, hlu, hu, hA⟩ := hL.closure_sheet hcl hne
  rw [closure_subtype, hA] at hq ⊢
  obtain ⟨hb, h₁, h₂⟩ := hq
  simp only at hb h₁ h₂ hA
  set b := q.1.1
  set b' := q'.1.1
  set s := σ b with hs
  have hb's : σ b' = s := (congrArg Prod.fst hq'v).trans (congrArg Prod.fst hqv).symm
  have hb' : b' ∈ closure (σ ⁻¹' {r}) :=
    hB r s ⟨b, hb, rfl⟩ (show σ b' ∈ ({s} : Set S) from hb's)
  have hhh : F.height b' q'.1.2 = F.height b q.1.2 :=
    (congrArg Prod.snd hq'v).trans (congrArg Prod.snd hqv).symm
  have hl : l < F.ncut r := hlu.trans_lt hu
  obtain ⟨jl, hjl, hel, -⟩ := hL.extendCut_eq hl hb
  obtain ⟨ju, hju, heu, -⟩ := hL.extendCut_eq hu hb
  have hel' := hF.extendCut_eq_of_eq hL hl hb hb' rfl hb's hjl hel
  have heu' := hF.extendCut_eq_of_eq hL hu hb hb' rfl hb's hju heu
  refine ⟨hb', ?_, ?_⟩
  · show F.extendCut r l b' ≤ q'.1.2
    rw [hel']
    have := F.cut_le_iff_height (b := b') (y := q'.1.2) (j := jl) (by rw [hb's]; exact hjl)
    rw [hb's] at this
    rw [this, hhh, ← cut_le_iff_height hjl, ← hel]
    exact h₁
  · show q'.1.2 ≤ F.extendCut r u b'
    rw [heu']
    have := F.le_cut_iff_height (b := b') (y := q'.1.2) (j := ju) (by rw [hb's]; exact hju)
    rw [hb's] at this
    rw [this, hhh, ← le_cut_iff_height hju, ← heu]
    exact h₂

/-- **Frontier-constructibility lifts, with singular limits** (DD Obs 4.1.67): the total
stratification of a 1-mesh bundle with singular limits over a boundary-constructible base is
boundary-constructible.  The strata are strata of the compactification, which is a closed bundle
with singular limits. -/
theorem IsBundle.isBoundaryConstructible (hF : F.IsBundle) (hL : F.HasSingularLimits)
    (hB : IsBoundaryConstructible σ) : IsBoundaryConstructible F.tot := by
  obtain ⟨hC, hLC⟩ := hF.compact hL
  have hfr := hC.1.isBoundaryConstructible_of_closed hLC hC.2 hB
  rintro t v ⟨q, hq, hqv⟩ q' hq'
  have hqv : F.tot q = v := hqv
  have hq'v : F.tot q' = v := hq'
  have hne : (F.tot ⁻¹' {t}).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    rw [h', closure_empty] at hq
    exact hq
  let ι : F.total → F.compact.total := fun p ↦ ⟨p.1, total_subset_compact p.2⟩
  have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
  have hιt : ∀ p, F.compact.tot (ι p) = F.shift (F.tot p) := compact_tot
  have hcm : ClosureMeets F.compact.tot (F.shift t) (F.shift v) := by
    refine ⟨ι q, map_mem_closure hι hq fun p hp ↦ ?_, ?_⟩
    · show F.compact.tot (ι p) = _
      rw [hιt]; exact congrArg F.shift hp
    · show F.compact.tot (ι q) = _
      rw [hιt, hqv]
  have h₁ := hfr _ _ hcm (show F.compact.tot (ι q') = F.shift v by rw [hιt, hq'v])
  rw [closure_subtype] at h₁ ⊢
  rw [image_tot_eq_image_compact hne]
  exact h₁

/-- **Frontier-constructibility lifts over unibranch bases** (DD Obs 4.1.67): unconditional. -/
theorem IsBundle.isBoundaryConstructible_of_isUnibranch (hF : F.IsBundle) (hU : IsUnibranch σ) :
    IsBoundaryConstructible F.tot :=
  hF.isBoundaryConstructible (hF.hasSingularLimits_of_isUnibranch hU) hU.frontier

end MeshFamily

/-! ### Cellularity -/

section Cellular

universe u

variable {B : Type u} [TopologicalSpace B] {S : Type u} {σ : B → S}

namespace MeshFamily

variable {F : MeshFamily σ}

/-- The total space of the compactification of a family with continuous bounds is closed. -/
lemma isClosed_compact_total (hF : F.IsBundle) : IsClosed F.compact.total := by
  have : F.compact.total = {p : B × ℝ | F.lo p.1 ≤ p.2 ∧ p.2 ≤ F.hi p.1} := by
    ext p; exact F.mem_total_compact
  rw [this]
  exact (isClosed_le (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd (hF.continuous_hi.comp continuous_fst))

/-- The total stratification is a constructible substratification of the compactification. -/
theorem isConstructibleSub_compact :
    IsConstructibleSub F.tot F.compact.tot
      (fun p : F.total ↦ (⟨p.1, total_subset_compact p.2⟩ : F.compact.total)) := by
  refine ⟨IsInducing.of_comp (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
    IsInducing.subtypeVal, fun t ht ↦ ⟨F.shift t, ?_⟩⟩
  apply Subtype.val_injective.image_injective
  rw [← image_comp, ← image_tot_eq_image_compact ht]
  rfl

variable [T2Space B]

/-- Over a regular-cell base, the compactification of a 1-mesh bundle with singular limits is a
regular-cell stratification. -/
theorem IsBundle.isRegularCellStrat_compact (hF : F.IsBundle) (hL : F.HasSingularLimits)
    (hB : IsRegularCellStrat σ) : IsRegularCellStrat F.compact.tot := by
  obtain ⟨hC, hLC⟩ := hF.compact hL
  exact ⟨fun t ht ↦ IsRegularCell.of_image_val (isClosed_compact_total hF)
    (hC.isRegularCell hB.isRegularCell ht),
    hC.1.isBoundaryConstructible_of_closed hLC hC.2 hB.frontier⟩

/-- **Cellularity lifts over regular-cell bases** (DD Lemma 4.1.64 for regular-cell bases): the
total stratification of a 1-mesh bundle over a regular-cell stratification is cellular, as a
constructible substratification of its compactification. -/
theorem IsBundle.isCellular_of_isRegularCellStrat (hF : F.IsBundle) (hB : IsRegularCellStrat σ) :
    IsCellular F.tot :=
  ⟨F.compact.total, inferInstance, inferInstance, S × ℕ, F.compact.tot, _,
    hF.isRegularCellStrat_compact (hF.hasSingularLimits_of_isUnibranch hB.isUnibranch) hB,
    isConstructibleSub_compact⟩

/-- **Cellulability lifts along regular-cell refinements** (DD Prop 4.1.63 for bases that refine
to a regular-cell stratification, for bundles with singular limits): pull the bundle back to the
refinement; its total stratification is cellular and refines the total stratification. -/
theorem IsBundle.hasCellRefinement_of_refines (hF : F.IsBundle) (hL : F.HasSingularLimits)
    {J : Type u} {c : B → J} (hc : IsRegularCellStrat c) {g : J → S}
    (hσ : ∀ b, σ b = g (c b)) : HasCellRefinement F.tot := by
  have hσ' : ∀ b, σ (id b) = g (c b) := hσ
  set G := F.pullback continuous_id hσ'
  have hG : G.IsBundle := (hF.pullback F continuous_id hσ' hL).1
  have he : F.total = G.total := by
    ext p
    exact (mem_supp_pullback (F := F) (hG := continuous_id) (hσ := hσ')).symm
  set e : F.total ≃ₜ G.total := Homeomorph.setCongr he
  refine ⟨J × ℕ, G.tot ∘ e, fun t ↦ (g t.1, t.2), fun p ↦ ?_,
    (hG.isCellular_of_isRegularCellStrat hc).comp_homeomorph e⟩
  show (σ p.1.1, F.height p.1.1 p.1.2) = (g (c p.1.1), G.height p.1.1 p.1.2)
  rw [height_pullback, hσ]
  rfl

end MeshFamily

end Cellular

end FCT.Mesh
