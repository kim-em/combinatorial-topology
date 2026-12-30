module

public import FCT.Realization.BundleIso

/-!
# The bundle isomorphism for closed families with singular limits

The bundle isomorphism of `FCT.Realization.BundleIso` (`MeshFamily.kappaStrat`) is stated for
closed 1-mesh bundles.  Of the source it only uses that the bounds are continuous, that the fibres
are closed, and that the cuts have singular limits; constructibility enters only through singular
limits.  This file records these three facts as `MeshFamily.IsClosedLim` and rebuilds the
isomorphism under them.  It is needed for families whose constructibility is not known in advance,
such as the coarsened families of `FCT.Realization.CrsMsh`.

* `MeshFamily.IsClosedLim`, `IsClosedBundle.isClosedLim`.
* **`MeshFamily.kappaLHomeo`**: over a stratified homeomorphism `h` of the bases with landing data,
  the target base having a cellular model, a homeomorphism of total spaces over `h`, keeping
  heights (`height_kappaL`) and strictly increasing on fibres (`kappaL_strictMono`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

universe u v w

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}

/-- A **closed family with singular limits**: continuous bounds, closed fibres, and cuts with
singular limits. -/
structure IsClosedLim (F : MeshFamily τ) : Prop where
  continuous_lo : Continuous F.lo
  continuous_hi : Continuous F.hi
  closed : ∀ x, F.loClosed (τ x) ∧ F.hiClosed (τ x)
  lim : F.HasSingularLimits

lemma IsClosedBundle.isClosedLim {F : MeshFamily τ} (hF : F.IsClosedBundle) : F.IsClosedLim :=
  ⟨hF.1.continuous_lo, hF.1.continuous_hi, hF.2, hF.hasSingularLimits⟩

variable {F : MeshFamily τ}

lemma IsClosedLim.supp_eq (hF : F.IsClosedLim) (x : X) : F.supp x = Icc (F.lo x) (F.hi x) := by
  obtain ⟨hlo, hhi⟩ := hF.closed x
  ext y
  simp only [supp, mem_Icc]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.elim le_of_lt fun h ↦ h.2.ge, h₂.elim le_of_lt fun h ↦ h.2.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.lt_or_eq.imp id fun h ↦ ⟨hlo, h.symm⟩, h₂.lt_or_eq.imp id fun h ↦ ⟨hhi, h⟩⟩

lemma IsClosedLim.extendCut_zero (hF : F.IsClosedLim) {r : I} {b : X}
    (hb : b ∈ closure (τ ⁻¹' {r})) (hn : 0 < F.ncut r) : F.extendCut r 0 b = F.lo b := by
  have : NeBot (𝓝[τ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  refine tendsto_nhds_unique (hF.lim.tendsto_extendCut hn hb) ?_
  refine ((hF.continuous_lo.tendsto b).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : τ a = r)
  have := (F.lo_cut a (hF.closed a).1).2
  rw [ha] at this
  exact this.symm

lemma IsClosedLim.extendCut_last (hF : F.IsClosedLim) {r : I} {b : X}
    (hb : b ∈ closure (τ ⁻¹' {r})) (hn : 0 < F.ncut r) :
    F.extendCut r (F.ncut r - 1) b = F.hi b := by
  have : NeBot (𝓝[τ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  refine tendsto_nhds_unique (hF.lim.tendsto_extendCut (by omega) hb) ?_
  refine ((hF.continuous_hi.tendsto b).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : τ a = r)
  have := (F.hi_cut a (hF.closed a).2).2
  rw [ha] at this
  exact this.symm

lemma IsClosedLim.ncut_pos (hF : F.IsClosedLim) (x : X) : 0 < F.ncut (τ x) :=
  (F.lo_cut x (hF.closed x).1).1

lemma IsClosedLim.isCompact_total (hF : F.IsClosedLim) [CompactSpace X] : IsCompact F.total := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := F.lo) hF.continuous_lo.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := F.hi) hF.continuous_hi.continuousOn
  have hcl : IsClosed {q : X × ℝ | F.lo q.1 ≤ q.2 ∧ q.2 ≤ F.hi q.1} :=
    (isClosed_le (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hF.continuous_hi.comp continuous_fst))
  have heq : F.total = {q : X × ℝ | F.lo q.1 ≤ q.2 ∧ q.2 ≤ F.hi q.1} := by
    ext q
    change q.2 ∈ F.supp q.1 ↔ _
    rw [hF.supp_eq]
    rfl
  rw [heq]
  refine (isCompact_univ.prod (isCompact_Icc (a := -A) (b := B))).of_isClosed_subset hcl ?_
  rintro q ⟨h1, h2⟩
  have e1 := hA q.1 trivial
  have e2 := hB q.1 trivial
  rw [Real.norm_eq_abs, abs_le] at e1 e2
  exact ⟨trivial, by linarith, by linarith⟩

section CutPairL

variable {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F' : MeshFamily τ'} (hF : F.IsClosedLim) (hF' : F'.IsClosedLim)
  (h : StratHomeo τ τ') (L : LandData F F' h)
  {P : Type w} [PartialOrder P] [Finite P] (M : CellModel τ' P)

omit [Finite P] in
include L in
/-- The cuts of the second bundle are strictly increasing over each open dual cell. -/
lemma cutPairL_g_lt (z : P) {i j : ℕ} (hij : i < j) (hj : j < F.ncut ((M.comap h).ι z))
    {v : OrdReal P} (hv : v ∈ dualCell z) :
    F'.extendCut (M.ι z) i (M.φ.symm v) < F'.extendCut (M.ι z) j (M.φ.symm v) := by
  have hτ : τ' (M.φ.symm v) = M.ι z := by rw [label_symm M v]; exact congrArg _ hv
  have hj' : j < F'.ncut (M.ι z) := by rw [ncut_comap h L M]; exact hj
  rw [extendCut_eq_cut_of_continuousOn (hij.trans hj') hτ,
    extendCut_eq_cut_of_continuousOn hj' hτ]
  have := F'.cut_lt (M.φ.symm v) hij (by rw [hτ]; exact hj')
  rwa [hτ] at this

/-- **The cut pair of two closed families with singular limits and landing data**, over the
cellular model of the base of the second. -/
def cutPairL : Interp.CutPair P where
  A := univ
  isLowerSet_A := isLowerSet_univ
  n z := F.ncut ((M.comap h).ι z)
  f z j v := F.extendCut ((M.comap h).ι z) j ((M.comap h).φ.symm v)
  g z j v := F'.extendCut (M.ι z) j (M.φ.symm v)
  n_pos z _ := by
    have := hF.ncut_pos ((M.comap h).pt z)
    rwa [(M.comap h).label_pt] at this
  continuousOn_f z _ j hj := (hF.lim.continuousOn_extendCut hj).comp
    (M.comap h).φ.symm.continuous.continuousOn fun _ hv ↦ mem_closure_symm _ hv.1
  continuousOn_g z _ j hj := ((hF'.lim.continuousOn_extendCut
    (by rw [ncut_comap h L M]; exact hj)).comp
    M.φ.symm.continuous.continuousOn fun _ hv ↦ mem_closure_symm _ hv).mono inter_subset_left
  bdd_g z _ j hj := Interp.bdd_of_continuousOn ((hF'.lim.continuousOn_extendCut
    (by rw [ncut_comap h L M]; exact hj)).comp
    M.φ.symm.continuous.continuousOn fun _ hv ↦ mem_closure_symm _ hv) _
  f_lt z _ i j hij hj v hv := by
    have hτ : τ ((M.comap h).φ.symm v) = (M.comap h).ι z := by
      rw [label_symm (M.comap h) v]; exact congrArg _ hv
    rw [extendCut_eq_cut_of_continuousOn (hij.trans hj) hτ,
      extendCut_eq_cut_of_continuousOn hj hτ]
    have := F.cut_lt ((M.comap h).φ.symm v) hij (by rw [hτ]; exact hj)
    rwa [hτ] at this
  g_mono z _ _ _ hij hj _ hv := (cutPairL_g_lt h L M z hij hj hv).le
  land z _ j hj v hv := by
    have hv := hv.1
    have hx := mem_closure_symm (M.comap h) hv
    have hx' : h.toHomeomorph ((M.comap h).φ.symm v) ∈
        closure (τ' ⁻¹' {h.lab ((M.comap h).ι z)}) := by
      rw [comap_symm_apply, lab_comap_ι]; exact mem_closure_symm M hv
    obtain ⟨m, hm, he, he'⟩ := L.land hj hx hx'
      ⟨(M.comap h).pt z, (M.comap h).label_pt z⟩
    rw [label_symm (M.comap h) v] at hm he
    rw [comap_symm_apply, lab_comap_ι, label_symm M v] at he'
    refine ⟨m, hm, ?_, ?_⟩
    · rw [he, extendCut_self _ hm]
    · rw [he', extendCut_self _ (by rw [ncut_comap h L M]; exact hm)]
  land_zero z _ v hv := by
    have hv := hv.1
    have hx := mem_closure_symm (M.comap h) hv
    have hxs := subset_closure (show (M.comap h).φ.symm v ∈
      τ ⁻¹' {(M.comap h).ι (OrdReal.leastVertex v)} from label_symm _ v)
    have hy := mem_closure_symm M hv
    have hys := subset_closure (show M.φ.symm v ∈ τ' ⁻¹' {M.ι (OrdReal.leastVertex v)} from
      label_symm _ v)
    have hn (z : P) : 0 < F.ncut ((M.comap h).ι z) := by
      have := hF.ncut_pos ((M.comap h).pt z)
      rwa [(M.comap h).label_pt] at this
    have hn' (z : P) : 0 < F'.ncut (M.ι z) := by
      have := hF'.ncut_pos (M.pt z)
      rwa [M.label_pt] at this
    refine ⟨?_, ?_⟩
    · rw [hF.extendCut_zero hx (hn z), hF.extendCut_zero hxs (hn _)]
    · rw [hF'.extendCut_zero hy (hn' z), hF'.extendCut_zero hys (hn' _)]
  land_last z _ v hv := by
    have hv := hv.1
    have hx := mem_closure_symm (M.comap h) hv
    have hxs := subset_closure (show (M.comap h).φ.symm v ∈
      τ ⁻¹' {(M.comap h).ι (OrdReal.leastVertex v)} from label_symm _ v)
    have hy := mem_closure_symm M hv
    have hys := subset_closure (show M.φ.symm v ∈ τ' ⁻¹' {M.ι (OrdReal.leastVertex v)} from
      label_symm _ v)
    have hn (z : P) : 0 < F.ncut ((M.comap h).ι z) := by
      have := hF.ncut_pos ((M.comap h).pt z)
      rwa [(M.comap h).label_pt] at this
    have hn' (z : P) : 0 < F'.ncut (M.ι z) := by
      have := hF'.ncut_pos (M.pt z)
      rwa [M.label_pt] at this
    refine ⟨?_, ?_⟩
    · rw [hF.extendCut_last hx (hn z), hF.extendCut_last hxs (hn _)]
    · rw [← ncut_comap h L M, ← ncut_comap h L M, hF'.extendCut_last hy (hn' z),
        hF'.extendCut_last hys (hn' _)]

lemma cutPairL_gStrict : (cutPairL hF hF' h L M).GStrict :=
  fun z _ _ _ hij hj _ hv ↦ cutPairL_g_lt h L M z hij hj hv

lemma cutPairL_f (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPairL hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ x)) i ((M.comap h).φ x) =
      F.cut (τ x) i x := by
  change F.extendCut _ i ((M.comap h).φ.symm ((M.comap h).φ x)) = _
  rw [Homeomorph.symm_apply_apply, ← (M.comap h).label x]
  exact extendCut_eq_cut_of_continuousOn hi rfl

lemma cutPairL_g (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPairL hF hF' h L M).g (OrdReal.leastVertex ((M.comap h).φ x)) i ((M.comap h).φ x) =
      F'.cut (τ' (h.toHomeomorph x)) i (h.toHomeomorph x) := by
  change F'.extendCut _ i (M.φ.symm (M.φ (h.toHomeomorph x))) = _
  rw [Homeomorph.symm_apply_apply, comap_apply, ← M.label (h.toHomeomorph x)]
  exact extendCut_eq_cut_of_continuousOn (by rw [L.ncut]; exact hi) rfl

lemma cutPairL_n (x : X) :
    (cutPairL hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ x)) = F.ncut (τ x) := by
  change F.ncut _ = _
  rw [← (M.comap h).label x]

lemma supp_eq_cutPairL (x : X) : F.supp x =
    Icc ((cutPairL hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ x)) 0 ((M.comap h).φ x))
      ((cutPairL hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ x))
        ((cutPairL hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ x)) - 1)
        ((M.comap h).φ x)) := by
  have hpos := hF.ncut_pos x
  rw [cutPairL_n, cutPairL_f hF hF' h L M x hpos, cutPairL_f hF hF' h L M x (by omega),
    hF.supp_eq, (F.lo_cut x (hF.closed x).1).2, (F.hi_cut x (hF.closed x).2).2]

lemma supp_eq_cutPairL' (x : X) : F'.supp (h.toHomeomorph x) =
    Icc ((cutPairL hF hF' h L M).g (OrdReal.leastVertex ((M.comap h).φ x)) 0 ((M.comap h).φ x))
      ((cutPairL hF hF' h L M).g (OrdReal.leastVertex ((M.comap h).φ x))
        ((cutPairL hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ x)) - 1)
        ((M.comap h).φ x)) := by
  have hpos := hF.ncut_pos x
  have hk := L.ncut x
  rw [cutPairL_n, cutPairL_g hF hF' h L M x hpos, cutPairL_g hF hF' h L M x (by omega),
    hF'.supp_eq, (F'.lo_cut _ (hF'.closed _).1).2, ← hk, (F'.hi_cut _ (hF'.closed _).2).2]

variable [Fintype P] [DecidableEq P]

/-- **The bundle isomorphism**, as a map of total spaces. -/
def kappaL (q : F.total) : F'.total :=
  ⟨(h.toHomeomorph q.1.1, (cutPairL hF hF' h L M).G ((M.comap h).φ q.1.1) q.1.2), by
    change _ ∈ F'.supp _
    rw [supp_eq_cutPairL' hF hF' h L M]
    have := q.2
    change q.1.2 ∈ F.supp q.1.1 at this
    rw [supp_eq_cutPairL hF hF' h L M] at this
    exact (cutPairL hF hF' h L M).G_mem_Icc trivial rfl this⟩

lemma continuous_kappaL : Continuous (kappaL hF hF' h L M) :=
  Continuous.subtype_mk ((h.toHomeomorph.continuous.comp (continuous_fst.comp
    continuous_subtypeVal)).prodMk (((cutPairL hF hF' h L M).continuous_Gp rfl).comp
      (((M.comap h).φ.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal)))) _

omit [Fintype P] [DecidableEq P] in
lemma mem_Icc_kappaL (q : F.total) : q.1.2 ∈ Icc
    ((cutPairL hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ q.1.1)) 0 ((M.comap h).φ q.1.1))
    ((cutPairL hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ q.1.1))
      ((cutPairL hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ q.1.1)) - 1)
      ((M.comap h).φ q.1.1)) := by
  have := q.2
  change q.1.2 ∈ F.supp q.1.1 at this
  rwa [supp_eq_cutPairL hF hF' h L M] at this

/-- **The bundle isomorphism keeps heights.** -/
lemma height_kappaL (q : F.total) :
    F'.height (kappaL hF hF' h L M q).1.1 (kappaL hF hF' h L M q).1.2 = F.height q.1.1 q.1.2 := by
  set D := cutPairL hF hF' h L M
  set x := q.1.1
  have hy := mem_Icc_kappaL hF hF' h L M q
  have hk := L.ncut x
  refine (height_eq_of_cmp' hk.symm (fun i hi ↦ ?_) (fun i hi ↦ ?_)).symm
  · rw [← cutPairL_f hF hF' h L M x hi, ← cutPairL_g hF hF' h L M x hi]
    exact D.lt_iff_lt_G (cutPairL_gStrict hF hF' h L M) trivial rfl hy
      (by rw [cutPairL_n]; exact hi)
  · rw [← cutPairL_f hF hF' h L M x hi, ← cutPairL_g hF hF' h L M x hi]
    exact D.eq_iff_eq_G (cutPairL_gStrict hF hF' h L M) trivial rfl hy
      (by rw [cutPairL_n]; exact hi)

lemma kappaL_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    (kappaL hF hF' h L M q).1.2 < (kappaL hF hF' h L M q').1.2 := by
  have hy := mem_Icc_kappaL hF hF' h L M q
  have hy' := mem_Icc_kappaL hF hF' h L M q'
  rw [← hb] at hy'
  change (cutPairL hF hF' h L M).G _ q.1.2 < (cutPairL hF hF' h L M).G _ q'.1.2
  rw [← hb]
  exact (cutPairL hF hF' h L M).strictMonoOn_G (cutPairL_gStrict hF hF' h L M) trivial rfl hy hy'
    hlt

lemma kappaL_injective : Function.Injective (kappaL hF hF' h L M) := by
  intro q q' he
  have he' := congrArg Subtype.val he
  simp only [kappaL, Prod.mk.injEq, h.toHomeomorph.injective.eq_iff] at he'
  obtain ⟨hb, hy⟩ := he'
  refine Subtype.ext (Prod.ext hb ?_)
  rcases lt_trichotomy q.1.2 q'.1.2 with hlt | heq | hlt
  · exact absurd hy (kappaL_strictMono hF hF' h L M hb hlt).ne
  · exact heq
  · exact absurd hy (kappaL_strictMono hF hF' h L M hb.symm hlt).ne'

lemma kappaL_surjective : Function.Surjective (kappaL hF hF' h L M) := by
  rintro ⟨⟨x', y'⟩, hq⟩
  set x := h.toHomeomorph.symm x'
  have hx : h.toHomeomorph x = x' := h.toHomeomorph.apply_symm_apply x'
  have hq' : y' ∈ F'.supp (h.toHomeomorph x) := by rw [hx]; exact hq
  rw [supp_eq_cutPairL' hF hF' h L M] at hq'
  obtain ⟨y, hy, hGy⟩ := (cutPairL hF hF' h L M).exists_G_eq trivial rfl hq'
  have hyx : y ∈ F.supp x := by rw [supp_eq_cutPairL hF hF' h L M]; exact hy
  exact ⟨⟨(x, y), hyx⟩, Subtype.ext (Prod.ext hx hGy)⟩

/-- **The bundle isomorphism is a homeomorphism** of total spaces (compact to Hausdorff). -/
def kappaLHomeo : F.total ≃ₜ F'.total :=
  haveI : CompactSpace X := (M.comap h).φ.symm.compactSpace
  haveI : T2Space X' := M.φ.isEmbedding.t2Space
  haveI : CompactSpace F.total := isCompact_iff_compactSpace.1 hF.isCompact_total
  (continuous_kappaL hF hF' h L M).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨kappaL_injective hF hF' h L M, kappaL_surjective hF hF' h L M⟩)

@[simp] lemma kappaLHomeo_apply (q : F.total) :
    kappaLHomeo hF hF' h L M q = kappaL hF hF' h L M q := rfl

lemma kappaL_fst (q : F.total) : (kappaL hF hF' h L M q).1.1 = h.toHomeomorph q.1.1 := rfl

end CutPairL

end MeshFamily

end FCT.Mesh
