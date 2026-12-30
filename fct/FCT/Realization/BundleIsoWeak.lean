module

public import FCT.Realization.BundleIsoPart
public import FCT.Realization.InterpWeak

/-!
# The bundle isomorphism over a partial cellular base that need not be open

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Prop 4.86 and Constr 4.92 over a
base with a partial cellular model by **any** set of cells, given an interpolation of the cut pair
(`Interp.WCutPair.IsInterp`).  This is the version of FCT/Realization/BundleIsoPart.lean that
does not need the cells of the base to form a lower set: neither the interpolation nor the
continuity of the inverse uses local compactness of the base.

* `MeshFamily.IsClosedLim.isProperMap_proj`: the projection of the total space of a closed family
  with continuous bounds to the base is proper.
* `MeshFamily.cutPairW`: the weak cut pair of two closed 1-mesh bundles over a partial cellular
  base; `cutPairW_gStrict`.
* **`MeshFamily.kappaWHomeo`**, `kappaWStrat`: from an interpolation, a homeomorphism of total
  spaces (a continuous proper bijection, `isProperMap_kappaW`) keeping heights.
* **`MeshFamily.kappaPartWStrat`**, `kappaPartWHom`, `kappaPartWInvHom`: for 1-mesh bundles with
  singular limits and matching end types, the restriction of that of the compactifications.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

universe u v w

namespace MeshFamily

/-! ### Properness of the projection -/

section Proper

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {F : MeshFamily τ}

/-- **The projection of a closed family with continuous bounds is proper.** -/
theorem IsClosedLim.isProperMap_proj (hF : F.IsClosedLim) :
    IsProperMap (fun q : F.total ↦ q.1.1) := by
  refine isProperMap_iff_ultrafilter.2
    ⟨continuous_fst.comp continuous_subtypeVal, fun 𝒰 x hx ↦ ?_⟩
  have hU : {y : X | F.lo x - 1 < F.lo y ∧ F.hi y < F.hi x + 1} ∈ 𝓝 x :=
    ((hF.continuous_lo.tendsto x).eventually (lt_mem_nhds (sub_one_lt _))).and
      ((hF.continuous_hi.tendsto x).eventually (gt_mem_nhds (lt_add_one _)))
  have hK : (fun q : F.total ↦ q.1.2) ⁻¹' Icc (F.lo x - 1) (F.hi x + 1) ∈ 𝒰 := by
    refine Filter.mem_of_superset (hx hU) fun q hq ↦ ?_
    have hs := q.2
    change q.1.2 ∈ F.supp q.1.1 at hs
    rw [hF.supp_eq] at hs
    exact ⟨by linarith [hq.1, hs.1], by linarith [hq.2, hs.2]⟩
  obtain ⟨t, -, ht⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun q : F.total ↦ q.1.2)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hK)
  rw [Ultrafilter.coe_map] at ht
  have hv : Tendsto (fun q : F.total ↦ q.1) 𝒰 (𝓝 (x, t)) := by
    rw [nhds_prod_eq]
    exact hx.prodMk ht
  have hcl : IsClosed F.total := by
    have e : F.total = {p : X × ℝ | F.lo p.1 ≤ p.2 ∧ p.2 ≤ F.hi p.1} := by
      ext p
      change p.2 ∈ F.supp p.1 ↔ _
      rw [hF.supp_eq]
      rfl
    rw [e]
    exact (isClosed_le (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hF.continuous_hi.comp continuous_fst))
  have hm : (x, t) ∈ F.total := hcl.mem_of_tendsto hv (Eventually.of_forall fun q ↦ q.2)
  exact ⟨⟨(x, t), hm⟩, rfl, tendsto_subtype_rng.2 hv⟩

end Proper

/-! ### The weak cut pair over a partial cellular base -/

section CutPairW

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedLim) (hF' : F'.IsClosedLim)
  (h : StratHomeo τ τ') (L : LandData F F' h)
  {P : Type w} [PartialOrder P] {A : Set P} (N : PCellModel τ' P A)
  (gc : F'.GlobalCuts N)

/-- **The weak cut pair of two closed 1-mesh bundles over a partial cellular base** by any set of
cells: the cuts of the first read on the base, and global cuts of the second. -/
def cutPairW [Finite P] : Interp.WCutPair P where
  A := A
  n z := F.ncut ((N.comap h).ι z)
  f z j := (N.comap h).ext (F.extendCut ((N.comap h).ι z) j)
  g := gc.g
  n_pos z hz := (minH_maxH_of_closed hF.closed ((N.comap h).stratum ⟨z, hz⟩)).1
  continuousOn_f z hz j hj := (N.comap h).continuousOn_ext inter_subset_right
    ((hF.lim.continuousOn_extendCut hj).mono fun x hx ↦ by
      rw [(N.comap h).closure_preimage_label hz]; exact hx.1)
  continuousOn_g z _ j _ := (gc.continuous_g z j).continuousOn
  bdd_g z _ j _ := Interp.bdd_of_continuousOn (gc.continuous_g z j).continuousOn _
  f_lt z hz i j hij hj v hv := by
    obtain ⟨x, rfl⟩ :=
      (N.comap h).exists_eq_of_cellsOf ((show OrdReal.leastVertex v = z from hv) ▸ hz)
    have hτ : τ x = (N.comap h).ι z := by rw [(N.comap h).label]; exact congrArg _ hv
    rw [PCellModel.ext_apply, PCellModel.ext_apply, extendCut_eq_cut_of_continuousOn
      (hij.trans hj) hτ, extendCut_eq_cut_of_continuousOn hj hτ]
    have := F.cut_lt x hij (by rw [hτ]; exact hj)
    rwa [hτ] at this
  g_mono z hz _ _ hij hj _ hv := (cutPairP_g_lt h L N gc hz hij hj hv).le
  land z hz j hj v hv := by
    obtain ⟨hv, hvA⟩ := hv
    obtain ⟨x, rfl⟩ := (N.comap h).exists_eq_of_cellsOf hvA
    have hx : x ∈ closure (τ ⁻¹' {(N.comap h).ι z}) := by
      rw [(N.comap h).closure_preimage_label hz]; exact hv
    have hx' : h.toHomeomorph x ∈ closure (τ' ⁻¹' {h.lab ((N.comap h).ι z)}) := by
      rw [PCellModel.lab_comap_ι N h hz, N.closure_preimage_label hz]; exact hv
    obtain ⟨m, hm, he, he'⟩ := L.land hj hx hx' ⟨(N.comap h).pt hz, (N.comap h).label_pt hz⟩
    set c := OrdReal.leastVertex ((N.comap h).φ x)
    have hcA : c ∈ A := (N.comap h).leastVertex_mem x
    have hτ : τ x = (N.comap h).ι c := (N.comap h).label x
    have hτ' : τ' (h.toHomeomorph x) = N.ι c := N.label _
    rw [hτ] at hm he
    rw [hτ', PCellModel.lab_comap_ι N h hz] at he'
    have hmc : m < F'.ncut (N.ι c) := by rw [ncut_comapP h L N hcA]; exact hm
    refine ⟨m, hm, ?_, ?_⟩
    · rw [PCellModel.ext_apply, PCellModel.ext_apply, he,
        extendCut_eq_cut_of_continuousOn hm hτ]
    · change gc.g z j (N.φ (h.toHomeomorph x)) = gc.g c m (N.φ (h.toHomeomorph x))
      rw [← gc.eq z hz j (by rw [ncut_comapP h L N hz]; exact hj) _ hv, he',
        ← gc.eq c hcA m hmc _ (Interp.CutPair.mem_spanned_of_dualCell rfl),
        extendCut_eq_cut_of_continuousOn hmc hτ']
  land_zero z hz v hv := by
    obtain ⟨hv, hvA⟩ := hv
    obtain ⟨x, rfl⟩ := (N.comap h).exists_eq_of_cellsOf hvA
    set c := OrdReal.leastVertex ((N.comap h).φ x)
    have hcA : c ∈ A := (N.comap h).leastVertex_mem x
    have hx : x ∈ closure (τ ⁻¹' {(N.comap h).ι z}) := by
      rw [(N.comap h).closure_preimage_label hz]; exact hv
    have hxs : x ∈ closure (τ ⁻¹' {(N.comap h).ι c}) :=
      subset_closure ((N.comap h).label x)
    have hy : h.toHomeomorph x ∈ closure (τ' ⁻¹' {N.ι z}) := by
      rw [N.closure_preimage_label hz]; exact hv
    have hys : h.toHomeomorph x ∈ closure (τ' ⁻¹' {N.ι c}) := subset_closure (N.label _)
    have hpos : 0 < F.ncut ((N.comap h).ι z) :=
      (minH_maxH_of_closed hF.closed ((N.comap h).stratum ⟨z, hz⟩)).1
    have hposc : 0 < F.ncut ((N.comap h).ι c) :=
      (minH_maxH_of_closed hF.closed ((N.comap h).stratum ⟨c, hcA⟩)).1
    have hpos' : 0 < F'.ncut (N.ι z) := (minH_maxH_of_closed hF'.closed (N.stratum ⟨z, hz⟩)).1
    have hposc' : 0 < F'.ncut (N.ι c) := (minH_maxH_of_closed hF'.closed (N.stratum ⟨c, hcA⟩)).1
    refine ⟨?_, ?_⟩
    · rw [PCellModel.ext_apply, PCellModel.ext_apply, hF.extendCut_zero hx hpos,
        hF.extendCut_zero hxs hposc]
    · change gc.g z 0 (N.φ (h.toHomeomorph x)) = gc.g c 0 (N.φ (h.toHomeomorph x))
      rw [← gc.eq z hz 0 hpos' _ hv,
        ← gc.eq c hcA 0 hposc' _ (Interp.CutPair.mem_spanned_of_dualCell rfl),
        hF'.extendCut_zero hy hpos', hF'.extendCut_zero hys hposc']
  land_last z hz v hv := by
    obtain ⟨hv, hvA⟩ := hv
    obtain ⟨x, rfl⟩ := (N.comap h).exists_eq_of_cellsOf hvA
    set c := OrdReal.leastVertex ((N.comap h).φ x)
    have hcA : c ∈ A := (N.comap h).leastVertex_mem x
    have hx : x ∈ closure (τ ⁻¹' {(N.comap h).ι z}) := by
      rw [(N.comap h).closure_preimage_label hz]; exact hv
    have hxs : x ∈ closure (τ ⁻¹' {(N.comap h).ι c}) :=
      subset_closure ((N.comap h).label x)
    have hy : h.toHomeomorph x ∈ closure (τ' ⁻¹' {N.ι z}) := by
      rw [N.closure_preimage_label hz]; exact hv
    have hys : h.toHomeomorph x ∈ closure (τ' ⁻¹' {N.ι c}) := subset_closure (N.label _)
    have hpos : 0 < F.ncut ((N.comap h).ι z) :=
      (minH_maxH_of_closed hF.closed ((N.comap h).stratum ⟨z, hz⟩)).1
    have hposc : 0 < F.ncut ((N.comap h).ι c) :=
      (minH_maxH_of_closed hF.closed ((N.comap h).stratum ⟨c, hcA⟩)).1
    have hpos' : 0 < F'.ncut (N.ι z) := (minH_maxH_of_closed hF'.closed (N.stratum ⟨z, hz⟩)).1
    have hposc' : 0 < F'.ncut (N.ι c) := (minH_maxH_of_closed hF'.closed (N.stratum ⟨c, hcA⟩)).1
    refine ⟨?_, ?_⟩
    · rw [PCellModel.ext_apply, PCellModel.ext_apply, hF.extendCut_last hx hpos,
        hF.extendCut_last hxs hposc]
    · change gc.g z (F.ncut ((N.comap h).ι z) - 1) (N.φ (h.toHomeomorph x)) =
        gc.g c (F.ncut ((N.comap h).ι c) - 1) (N.φ (h.toHomeomorph x))
      rw [← ncut_comapP h L N hz, ← ncut_comapP h L N hcA,
        ← gc.eq z hz _ (by omega) _ hv,
        ← gc.eq c hcA _ (by omega) _ (Interp.CutPair.mem_spanned_of_dualCell rfl),
        hF'.extendCut_last hy hpos', hF'.extendCut_last hys hposc']


lemma cutPairW_gStrict [Finite P] : (cutPairW hF hF' h L N gc).GStrict :=
  fun _ hz _ _ hij hj _ hv ↦ cutPairP_g_lt h L N gc hz hij hj hv

end CutPairW

/-! ### The bundle isomorphism from an interpolation -/

section KappaW

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
variable {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedLim) (hF' : F'.IsClosedLim)
  (h : StratHomeo τ τ') (L : LandData F F' h)
  {P : Type w} [PartialOrder P] [Finite P] {A : Set P}
  (N : PCellModel τ' P A) (gc : F'.GlobalCuts N) {G : OrdReal P → ℝ → ℝ}
  (hG : (cutPairW hF hF' h L N gc).IsInterp G)

lemma cutPairW_f (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPairW hF hF' h L N gc).f (OrdReal.leastVertex ((N.comap h).φ x)) i
      ((N.comap h).φ x) = F.cut (τ x) i x := by
  change (N.comap h).ext _ ((N.comap h).φ x) = _
  rw [PCellModel.ext_apply, ← (N.comap h).label x]
  exact extendCut_eq_cut_of_continuousOn hi rfl

lemma cutPairW_g (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPairW hF hF' h L N gc).g (OrdReal.leastVertex ((N.comap h).φ x)) i
      ((N.comap h).φ x) = F'.cut (τ' (h.toHomeomorph x)) i (h.toHomeomorph x) := by
  change gc.g (OrdReal.leastVertex (N.φ (h.toHomeomorph x))) i (N.φ (h.toHomeomorph x)) = _
  have hc := N.leastVertex_mem (h.toHomeomorph x)
  have hτ' := N.label (h.toHomeomorph x)
  have hi' : i < F'.ncut (N.ι (OrdReal.leastVertex (N.φ (h.toHomeomorph x)))) := by
    rw [← hτ', L.ncut]; exact hi
  rw [← gc.eq _ hc i hi' _ (Interp.CutPair.mem_spanned_of_dualCell rfl),
    extendCut_eq_cut_of_continuousOn hi' hτ', hτ']

lemma cutPairW_n (x : X) :
    (cutPairW hF hF' h L N gc).n (OrdReal.leastVertex ((N.comap h).φ x)) = F.ncut (τ x) := by
  change F.ncut _ = _
  rw [← (N.comap h).label x]

lemma supp_eq_cutPairW (x : X) : F.supp x =
    Icc ((cutPairW hF hF' h L N gc).f (OrdReal.leastVertex ((N.comap h).φ x)) 0
      ((N.comap h).φ x))
      ((cutPairW hF hF' h L N gc).f (OrdReal.leastVertex ((N.comap h).φ x))
        ((cutPairW hF hF' h L N gc).n (OrdReal.leastVertex ((N.comap h).φ x)) - 1)
        ((N.comap h).φ x)) := by
  have hpos := (F.lo_cut x (hF.closed x).1).1
  rw [cutPairW_n, cutPairW_f hF hF' h L N gc x hpos,
    cutPairW_f hF hF' h L N gc x (by omega),
    hF.supp_eq, (F.lo_cut x (hF.closed x).1).2, (F.hi_cut x (hF.closed x).2).2]

lemma supp_eq_cutPairW' (x : X) : F'.supp (h.toHomeomorph x) =
    Icc ((cutPairW hF hF' h L N gc).g (OrdReal.leastVertex ((N.comap h).φ x)) 0
      ((N.comap h).φ x))
      ((cutPairW hF hF' h L N gc).g (OrdReal.leastVertex ((N.comap h).φ x))
        ((cutPairW hF hF' h L N gc).n (OrdReal.leastVertex ((N.comap h).φ x)) - 1)
        ((N.comap h).φ x)) := by
  have hpos := (F.lo_cut x (hF.closed x).1).1
  have hk := L.ncut x
  rw [cutPairW_n, cutPairW_g hF hF' h L N gc x hpos,
    cutPairW_g hF hF' h L N gc x (by omega),
    hF'.supp_eq, (F'.lo_cut _ (hF'.closed _).1).2, ← hk, (F'.hi_cut _ (hF'.closed _).2).2]

lemma mem_Icc_kappaW (q : F.total) : q.1.2 ∈ Icc
    ((cutPairW hF hF' h L N gc).f (OrdReal.leastVertex ((N.comap h).φ q.1.1)) 0
      ((N.comap h).φ q.1.1))
    ((cutPairW hF hF' h L N gc).f (OrdReal.leastVertex ((N.comap h).φ q.1.1))
      ((cutPairW hF hF' h L N gc).n (OrdReal.leastVertex ((N.comap h).φ q.1.1)) - 1)
      ((N.comap h).φ q.1.1)) := by
  have := q.2
  change q.1.2 ∈ F.supp q.1.1 at this
  rwa [supp_eq_cutPairW hF hF' h L N gc] at this

/-- **The bundle isomorphism over a partial cellular base, from an interpolation**, as a map of
total spaces. -/
def kappaW (q : F.total) : F'.total :=
  ⟨(h.toHomeomorph q.1.1, G ((N.comap h).φ q.1.1) q.1.2), by
    change _ ∈ F'.supp _
    rw [supp_eq_cutPairW' hF hF' h L N gc]
    have := q.2
    change q.1.2 ∈ F.supp q.1.1 at this
    rw [supp_eq_cutPairW hF hF' h L N gc] at this
    exact hG.mem_Icc ((N.comap h).leastVertex_mem _) rfl this⟩

lemma continuous_kappaW : Continuous (kappaW hF hF' h L N gc hG) :=
  Continuous.subtype_mk ((h.toHomeomorph.continuous.comp (continuous_fst.comp
    continuous_subtypeVal)).prodMk (hG.continuousOn.comp_continuous
      (((N.comap h).isEmbedding.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal))
      fun q ↦ ⟨(N.comap h).leastVertex_mem q.1.1, mem_Icc_kappaW hF hF' h L N gc q⟩)) _

/-- **The bundle isomorphism keeps heights.** -/
lemma height_kappaW (q : F.total) :
    F'.height (kappaW hF hF' h L N gc hG q).1.1 (kappaW hF hF' h L N gc hG q).1.2 =
      F.height q.1.1 q.1.2 := by
  set D := cutPairW hF hF' h L N gc
  set x := q.1.1
  have hy := mem_Icc_kappaW hF hF' h L N gc q
  have hk := L.ncut x
  have hc := (N.comap h).leastVertex_mem x
  refine (height_eq_of_cmp' hk.symm (fun i hi ↦ ?_) (fun i hi ↦ ?_)).symm
  · rw [← cutPairW_f hF hF' h L N gc x hi, ← cutPairW_g hF hF' h L N gc x hi]
    exact hG.lt_iff hc rfl hy
      (by rw [cutPairW_n]; exact hi)
  · rw [← cutPairW_f hF hF' h L N gc x hi, ← cutPairW_g hF hF' h L N gc x hi]
    exact hG.eq_iff hc rfl hy
      (by rw [cutPairW_n]; exact hi)

lemma kappaW_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    (kappaW hF hF' h L N gc hG q).1.2 < (kappaW hF hF' h L N gc hG q').1.2 := by
  have hy := mem_Icc_kappaW hF hF' h L N gc q
  have hy' := mem_Icc_kappaW hF hF' h L N gc q'
  rw [← hb] at hy'
  change G _ q.1.2 < G _ q'.1.2
  rw [← hb]
  exact hG.strictMonoOn _ ((N.comap h).leastVertex_mem _) _ rfl hy hy' hlt

lemma kappaW_injective : Function.Injective (kappaW hF hF' h L N gc hG) := by
  intro q q' he
  have he' := congrArg Subtype.val he
  simp only [kappaW, Prod.mk.injEq, h.toHomeomorph.injective.eq_iff] at he'
  obtain ⟨hb, hy⟩ := he'
  refine Subtype.ext (Prod.ext hb ?_)
  rcases lt_trichotomy q.1.2 q'.1.2 with hlt | heq | hlt
  · exact absurd hy (kappaW_strictMono hF hF' h L N gc hG hb hlt).ne
  · exact heq
  · exact absurd hy (kappaW_strictMono hF hF' h L N gc hG hb.symm hlt).ne'

lemma kappaW_surjective : Function.Surjective (kappaW hF hF' h L N gc hG) := by
  rintro ⟨⟨x', y'⟩, hq⟩
  set x := h.toHomeomorph.symm x'
  have hx : h.toHomeomorph x = x' := h.toHomeomorph.apply_symm_apply x'
  have hq' : y' ∈ F'.supp (h.toHomeomorph x) := by rw [hx]; exact hq
  rw [supp_eq_cutPairW' hF hF' h L N gc] at hq'
  obtain ⟨y, hy, hGy⟩ := hG.exists_eq ((N.comap h).leastVertex_mem _) rfl hq'
  have hyx : y ∈ F.supp x := by rw [supp_eq_cutPairW hF hF' h L N gc]; exact hy
  exact ⟨⟨(x, y), hyx⟩, Subtype.ext (Prod.ext hx hGy)⟩

/-- The bundle isomorphism is a proper map: composed with the projection to the base, it is the
projection of the source, which is proper since the fibres are compact intervals with continuous
bounds. -/
lemma isProperMap_kappaW : IsProperMap (kappaW hF hF' h L N gc hG) := by
  have : T2Space X' := N.isEmbedding.t2Space
  refine isProperMap_of_comp_of_t2 (g := fun q' : F'.total ↦ h.toHomeomorph.symm q'.1.1)
    (continuous_kappaW hF hF' h L N gc hG)
    (h.toHomeomorph.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)) ?_
  have e : ((fun q' : F'.total ↦ h.toHomeomorph.symm q'.1.1) ∘ kappaW hF hF' h L N gc hG) =
      fun q : F.total ↦ q.1.1 := funext fun q ↦ h.toHomeomorph.symm_apply_apply q.1.1
  rw [e]
  exact hF.isProperMap_proj

/-- **The bundle isomorphism over a partial cellular base is a homeomorphism** of total spaces:
a continuous closed bijection.  No local compactness of the base is needed. -/
def kappaWHomeo : F.total ≃ₜ F'.total :=
  (Equiv.ofBijective _ ⟨kappaW_injective hF hF' h L N gc hG,
      kappaW_surjective hF hF' h L N gc hG⟩).toHomeomorphOfContinuousClosed
    (continuous_kappaW hF hF' h L N gc hG) (isProperMap_kappaW hF hF' h L N gc hG).isClosedMap

@[simp] lemma kappaWHomeo_apply (q : F.total) :
    kappaWHomeo hF hF' h L N gc hG q = kappaW hF hF' h L N gc hG q := rfl

/-- **The bundle isomorphism over a partial regular cell base, as a stratified homeomorphism** of
total stratifications: the sheet `(s, k)` goes to `(lab s, k)`. -/
def kappaWStrat : StratHomeo F.tot F'.tot where
  toHomeomorph := kappaWHomeo hF hF' h L N gc hG
  lab t := (h.lab t.1, t.2)
  labInv t := (h.labInv t.1, t.2)
  comm q := Prod.ext (h.comm q.1.1) (height_kappaW hF hF' h L N gc hG q)
  comm_symm q' := by
    obtain ⟨q, rfl⟩ := kappaW_surjective hF hF' h L N gc hG q'
    have hq : (kappaWHomeo hF hF' h L N gc hG).symm (kappaW hF hF' h L N gc hG q) = q :=
      (kappaWHomeo hF hF' h L N gc hG).symm_apply_apply q
    rw [hq]
    refine Prod.ext ?_ (height_kappaW hF hF' h L N gc hG q).symm
    change τ q.1.1 = h.labInv (τ' (h.toHomeomorph q.1.1))
    rw [h.comm, h.labInv_lab]

lemma kappaWStrat_symm_fst (q' : F'.total) :
    ((kappaWStrat hF hF' h L N gc hG).toHomeomorph.symm q').1.1 = h.toHomeomorph.symm q'.1.1 := by
  obtain ⟨q, rfl⟩ := kappaW_surjective hF hF' h L N gc hG q'
  change ((kappaWHomeo hF hF' h L N gc hG).symm (kappaWHomeo hF hF' h L N gc hG q)).1.1 = _
  rw [Homeomorph.symm_apply_apply]
  exact (h.toHomeomorph.symm_apply_apply q.1.1).symm

end KappaW

/-! ### Mixed ends: restricting the bundle isomorphism of the compactifications -/

section KappaPartW

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hB : F.IsBundle) (hB' : F'.IsBundle)
  (hL : F.HasSingularLimits) (hL' : F'.HasSingularLimits) (h : StratHomeo τ τ')
  (L : LandData F F' h) (hE : EndMatch F F' h) {P : Type w} [PartialOrder P] [Fintype P]
  [DecidableEq P] {A : Set P} (N : PCellModel τ' P A)
  (gc : F'.compact.GlobalCuts N) {G : OrdReal P → ℝ → ℝ}
  (hG : (cutPairW (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
    (L.compactMixed hB hB' hE) N gc).IsInterp G)

/-- The bundle isomorphism of the compactifications. -/
abbrev kappaCptW : StratHomeo F.compact.tot F'.compact.tot :=
  kappaWStrat (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
    (L.compactMixed hB hB' hE) N gc hG

omit [DecidableEq P] in
lemma height_kappaCptW (q : F.compact.total) :
    F'.compact.height ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph q).1.1
      ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph q).1.2 =
      F.compact.height q.1.1 q.1.2 :=
  height_kappaW (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
    (L.compactMixed hB hB' hE) N gc hG q

omit [DecidableEq P] in
lemma height_kappaCptW_symm (q : F'.compact.total) :
    F.compact.height ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph.symm q).1.1
      ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph.symm q).1.2 =
      F'.compact.height q.1.1 q.1.2 :=
  congrArg Prod.snd ((kappaCptW hB hB' hL hL' h L hE N gc hG).comm_symm q)

/-- **The bundle isomorphism over a partial regular cell base, mixed ends**, the restriction of that
of the compactifications, as a homeomorphism of total spaces. -/
def kappaPartWHomeo : F.total ≃ₜ F'.total :=
  homeoRestrict F.total_subset_compact F'.total_subset_compact
    (kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph
    (fun z hz ↦ by
      have hb : ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph
          ⟨z, F.total_subset_compact hz⟩).1.1 = h.toHomeomorph z.1 := rfl
      have he := height_kappaCptW hB hB' hL hL' h L hE N gc hG ⟨z, F.total_subset_compact hz⟩
      have hc : F.compact.height z.1 z.2 = F.height z.1 z.2 + 2 * F.loNew (τ z.1) :=
        compact_height hz
      have hle : F.height z.1 z.2 ≤ 2 * F.ncut (τ z.1) := F.height_le ⟨z, hz⟩
      have hn := L.ncut z.1
      obtain ⟨hl, hh⟩ := hE z.1
      have hnc := compact_ncut (F := F') (τ' (h.toHomeomorph z.1))
      refine mem_total_of_compact_height_mixed
        ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph _).2 ?_ ?_
      · rw [he, hb, hl, hc]; omega
      · rw [he, hb, hh, hnc, hn, hl, hh, hc]; omega)
    (fun w hw ↦ by
      have hb : ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph.symm
          ⟨w, F'.total_subset_compact hw⟩).1.1 = h.toHomeomorph.symm w.1 :=
        kappaWStrat_symm_fst (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
          (L.compactMixed hB hB' hE) N gc hG _
      have he := height_kappaCptW_symm hB hB' hL hL' h L hE N gc hG
        ⟨w, F'.total_subset_compact hw⟩
      have hc : F'.compact.height w.1 w.2 = F'.height w.1 w.2 + 2 * F'.loNew (τ' w.1) :=
        compact_height hw
      have hle : F'.height w.1 w.2 ≤ 2 * F'.ncut (τ' w.1) := F'.height_le ⟨w, hw⟩
      have hn := L.ncut (h.toHomeomorph.symm w.1)
      obtain ⟨hl, hh⟩ := hE (h.toHomeomorph.symm w.1)
      rw [Homeomorph.apply_symm_apply] at hn hl hh
      have hnc := compact_ncut (F := F) (τ (h.toHomeomorph.symm w.1))
      refine mem_total_of_compact_height_mixed
        ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph.symm _).2 ?_ ?_
      · rw [he, hb, ← hl, hc]; omega
      · rw [he, hb, hnc, ← hn, ← hl, ← hh, hc]; omega)

omit [DecidableEq P] in
lemma kappaPartWHomeo_symm_apply (q : F'.total) :
    ((kappaPartWHomeo hB hB' hL hL' h L hE N gc hG).symm q).1 =
    ((kappaCptW hB hB' hL hL' h L hE N gc hG).toHomeomorph.symm
      ⟨q.1, F'.total_subset_compact q.2⟩).1 :=
  rfl

/-- **The bundle isomorphism over a partial regular cell base, mixed ends, as a stratified
homeomorphism**: the sheet `(s, k)` goes to `(lab s, k)`. -/
def kappaPartWStrat : StratHomeo F.tot F'.tot where
  toHomeomorph := kappaPartWHomeo hB hB' hL hL' h L hE N gc hG
  lab t := (h.lab t.1, t.2)
  labInv t := (h.labInv t.1, t.2)
  comm q := by
    set k := kappaCptW hB hB' hL hL' h L hE N gc hG
    set y := (k.toHomeomorph ⟨q.1, F.total_subset_compact q.2⟩).1.2
    have he : F'.compact.height (h.toHomeomorph q.1.1) y = F.compact.height q.1.1 q.1.2 :=
      height_kappaCptW hB hB' hL hL' h L hE N gc hG ⟨q.1, F.total_subset_compact q.2⟩
    have hc : F.compact.height q.1.1 q.1.2 = F.height q.1.1 q.1.2 + 2 * F.loNew (τ q.1.1) :=
      compact_height q.2
    have hc' : F'.compact.height (h.toHomeomorph q.1.1) y =
        F'.height (h.toHomeomorph q.1.1) y + 2 * F'.loNew (τ' (h.toHomeomorph q.1.1)) :=
      compact_height (kappaPartWHomeo hB hB' hL hL' h L hE N gc hG q).2
    have hl := (hE q.1.1).1
    refine Prod.ext (h.comm q.1.1) ?_
    change F'.height (h.toHomeomorph q.1.1) y = F.height q.1.1 q.1.2
    omega
  comm_symm q := by
    refine Prod.ext ?_ ?_
    · change τ ((kappaPartWHomeo hB hB' hL hL' h L hE N gc hG).symm q).1.1 = h.labInv (τ' q.1.1)
      rw [kappaPartWHomeo_symm_apply, kappaWStrat_symm_fst, h.comm_symm]
    · set k := kappaCptW hB hB' hL hL' h L hE N gc hG
      set y := (k.toHomeomorph.symm ⟨q.1, F'.total_subset_compact q.2⟩).1.2
      set b := (k.toHomeomorph.symm ⟨q.1, F'.total_subset_compact q.2⟩).1.1
      have hb : b = h.toHomeomorph.symm q.1.1 :=
        kappaWStrat_symm_fst (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
          (L.compactMixed hB hB' hE) N gc hG _
      have he : F.compact.height b y = F'.compact.height q.1.1 q.1.2 :=
        height_kappaCptW_symm hB hB' hL hL' h L hE N gc hG ⟨q.1, F'.total_subset_compact q.2⟩
      have hc : F'.compact.height q.1.1 q.1.2 =
          F'.height q.1.1 q.1.2 + 2 * F'.loNew (τ' q.1.1) := compact_height q.2
      have hc' : F.compact.height b y = F.height b y + 2 * F.loNew (τ b) :=
        compact_height ((kappaPartWHomeo hB hB' hL hL' h L hE N gc hG).symm q).2
      have hl := (hE b).1
      rw [hb, Homeomorph.apply_symm_apply] at hl
      rw [← hb] at hl
      change F.height b y = F'.height q.1.1 q.1.2
      omega

lemma kappaPartW_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    ((kappaPartWStrat hB hB' hL hL' h L hE N gc hG).toHomeomorph q).1.2 <
      ((kappaPartWStrat hB hB' hL hL' h L hE N gc hG).toHomeomorph q').1.2 :=
  kappaW_strictMono (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
    (L.compactMixed hB hB' hE) N gc hG
    (q := ⟨q.1, F.total_subset_compact q.2⟩) (q' := ⟨q'.1, F.total_subset_compact q'.2⟩) hb hlt

lemma kappaPartWStrat_symm_fst (q' : F'.total) :
    ((kappaPartWStrat hB hB' hL hL' h L hE N gc hG).toHomeomorph.symm q').1.1 =
      h.toHomeomorph.symm q'.1.1 :=
  kappaWStrat_symm_fst (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
          (L.compactMixed hB hB' hE) N gc hG _

/-- **The bundle isomorphism over a partial regular cell base, mixed ends** (DD Constr 4.92, with
our reduction to closed bundles) as a map of 1-mesh bundles. -/
def kappaPartWHom : Hom F F' h.toStratMap where
  toStratMap := (kappaPartWStrat hB hB' hL hL' h L hE N gc hG).toStratMap
  fst _ := rfl
  mono q q' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (kappaPartW_strictMono hB hB' hL hL' h L hE N gc hG hb hlt).le
    · have : q = q' := Subtype.ext (Prod.ext hb heq)
      rw [this]

/-- **The inverse bundle isomorphism over a partial regular cell base, mixed ends.** -/
def kappaPartWInvHom : Hom F' F h.symm.toStratMap where
  toStratMap := (kappaPartWStrat hB hB' hL hL' h L hE N gc hG).symm.toStratMap
  fst q' := kappaPartWStrat_symm_fst hB hB' hL hL' h L hE N gc hG q'
  mono q₁ q₂ hb hle := by
    set k := kappaPartWStrat hB hB' hL hL' h L hE N gc hG
    by_contra hlt
    push Not at hlt
    have hb' : (k.toHomeomorph.symm q₂).1.1 = (k.toHomeomorph.symm q₁).1.1 := by
      rw [kappaPartWStrat_symm_fst, kappaPartWStrat_symm_fst, hb]
    have := kappaPartW_strictMono hB hB' hL hL' h L hE N gc hG hb' hlt
    change (k.toHomeomorph (k.toHomeomorph.symm q₂)).1.2 <
      (k.toHomeomorph (k.toHomeomorph.symm q₁)).1.2 at this
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    exact absurd hle (not_le.2 this)

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] in
/-- **The bundle isomorphism induces the truss isomorphism** on entrance path posets. -/
lemma kappaPartWStrat_fposIso (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle)
    (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') h.fposIso) :
    (kappaPartWStrat hB hB' hL hL' h L hE N gc hG).fposIso = c.toOrderIso := by
  ext a
  exact Subtype.ext (isoOver_val_gen hΦ hΦ' c a).symm

end KappaPartW

end MeshFamily

end FCT.Mesh
