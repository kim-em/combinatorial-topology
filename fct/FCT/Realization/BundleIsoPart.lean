module

public import FCT.Realization.BundleIsoMixed
public import FCT.Realization.KappaLim

/-!
# The bundle isomorphism of conservativity over a partial regular cell base

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Prop 4.86 (isomorphisms
between 1-mesh bundles) and Constr 4.92 (the bundle isomorphism) over a base with a
**partial** cellular model (`FCT.Mesh.PCellModel`), the base of a stage of the classifying mesh of
a general truss tower, by our reduction to closed bundles by compactification.

The source is any closed family with continuous bounds and singular limits
(`MeshFamily.IsClosedLim`, for instance a closed bundle); the target a closed bundle whose cuts
over a cell extend to continuous functions on the whole closed dual cell (`GlobalCuts`).  This
holds for the compactification of the realization of a general stage (`globalCuts_stageMesh`),
whose cuts are sheet heights.

* `PCellModel.comap`, `PCellModel.ext`: pulling back partial cellular models along stratified
  homeomorphisms, and reading functions on the base as functions on `|Δ P|`.
* `MeshFamily.cutPairP`: the cut pair (FCT/Realization/Interp.lean) over the partial base.
* **`MeshFamily.kappaPStrat`**: the bundle isomorphism, a stratified homeomorphism of total spaces
  taking the sheet `(s, k)` to `(lab s, k)`.  The base is not compact; the inverse is continuous
  because the base is locally compact (`continuous_symm_of_isCompact_image_mem_nhds`).
* **`MeshFamily.kappaPartStrat`**, `kappaPartHom`, `kappaPartInvHom`: for 1-mesh bundles with
  singular limits and matching end types, the restriction of the bundle isomorphism of the
  compactifications.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Partial cellular models along stratified homeomorphisms -/

namespace PCellModel

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {Y : Type u} [TopologicalSpace Y] {J : Type v} {τ' : Y → J} {P : Type w} [PartialOrder P]
  {A : Set P}

/-- A partial cellular model pulled back along a stratified homeomorphism. -/
def comap (M : PCellModel τ' P A) (h : StratHomeo τ τ') : PCellModel τ P A where
  φ := M.φ ∘ h.toHomeomorph
  isEmbedding := M.isEmbedding.comp h.toHomeomorph.isEmbedding
  range_eq := by rw [range_comp, h.toHomeomorph.range_coe, image_univ, M.range_eq]
  ι := h.labInv ∘ M.ι
  injOn a ha b hb hab := M.injOn ha hb (by
    have e := congrArg h.lab hab
    simp only [Function.comp_apply] at e
    rwa [← M.label_pt ha, ← M.label_pt hb, h.lab_labInv, h.lab_labInv, M.label_pt,
      M.label_pt] at e)
  label x := by
    have := h.comm_symm (h.toHomeomorph x)
    rw [Homeomorph.symm_apply_apply, M.label] at this
    exact this

lemma comap_φ (M : PCellModel τ' P A) (h : StratHomeo τ τ') (x : X) :
    (M.comap h).φ x = M.φ (h.toHomeomorph x) := rfl

lemma lab_comap_ι (M : PCellModel τ' P A) (h : StratHomeo τ τ') {z : P} (hz : z ∈ A) :
    h.lab ((M.comap h).ι z) = M.ι z := by
  change h.lab (h.labInv (M.ι z)) = M.ι z
  rw [← M.label_pt hz, h.lab_labInv]

variable (M : PCellModel τ P A)

lemma mem_range_of_cellsOf {v : OrdReal P} (hv : v ∈ cellsOf A) : v ∈ range M.φ :=
  M.range_eq ▸ hv

open Classical in
/-- A function on the space, read on the base `cellsOf A` (`0` off it). -/
def ext (f : X → ℝ) (v : OrdReal P) : ℝ :=
  if hv : v ∈ range M.φ then f (M.isEmbedding.toHomeomorph.symm ⟨v, hv⟩) else 0

lemma ext_apply (f : X → ℝ) (x : X) : M.ext f (M.φ x) = f x := by
  rw [ext, dite_eq_left_of_eq_true (eq_true (mem_range_self x))]
  exact congrArg f (M.isEmbedding.toHomeomorph_symm_apply x)

lemma continuousOn_ext {f : X → ℝ} {S : Set (OrdReal P)} (hS : S ⊆ cellsOf A)
    (hf : ContinuousOn f (M.φ ⁻¹' S)) : ContinuousOn (M.ext f) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : S.domRestrict (M.ext f) =
      f ∘ fun s : S ↦ M.isEmbedding.toHomeomorph.symm ⟨s.1, M.mem_range_of_cellsOf (hS s.2)⟩ := by
    funext s
    obtain ⟨x, hx⟩ := M.mem_range_of_cellsOf (hS s.2)
    change M.ext f s.1 = f (M.isEmbedding.toHomeomorph.symm ⟨s.1, _⟩)
    have e : (⟨s.1, M.mem_range_of_cellsOf (hS s.2)⟩ : range M.φ) = ⟨M.φ x, mem_range_self x⟩ :=
      Subtype.ext hx.symm
    rw [e, M.isEmbedding.toHomeomorph_symm_apply, ← hx, ext_apply]
  rw [he]
  refine hf.comp_continuous (M.isEmbedding.toHomeomorph.symm.continuous.comp
    ((continuous_subtypeVal).subtype_mk _)) fun s ↦ ?_
  change M.φ (M.isEmbedding.toHomeomorph.symm _) ∈ S
  obtain ⟨x, hx⟩ := M.mem_range_of_cellsOf (hS s.2)
  have e : (⟨s.1, M.mem_range_of_cellsOf (hS s.2)⟩ : range M.φ) = ⟨M.φ x, mem_range_self x⟩ :=
    Subtype.ext hx.symm
  rw [e, M.isEmbedding.toHomeomorph_symm_apply, hx]
  exact s.2

lemma exists_eq_of_cellsOf {v : OrdReal P} (hv : v ∈ cellsOf A) : ∃ x, M.φ x = v :=
  M.mem_range_of_cellsOf hv

end PCellModel

/-! ### Cut systems extending to whole closed dual cells -/

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {P : Type w} [PartialOrder P] {A : Set P}

variable (F : MeshFamily τ) (N : PCellModel τ P A) in
/-- **Global cuts** of a family over a partial regular cell base: functions on `|Δ P|`, continuous,
which over the closed dual cell of each cell of the base (within the base) are the extensions of
the cuts of that cell. -/
structure GlobalCuts where
  /-- The functions. -/
  g : P → ℕ → OrdReal P → ℝ
  continuous_g : ∀ z j, Continuous (g z j)
  eq : ∀ z ∈ A, ∀ j < F.ncut (N.ι z), ∀ x, N.φ x ∈ spanned (Ici z) →
    F.extendCut (N.ι z) j x = g z j (N.φ x)

end MeshFamily

/-! ### The cut pair over a partial regular cell base -/

namespace MeshFamily

section CutPairP

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedLim) (hF' : F'.IsClosedLim)
  (h : StratHomeo τ τ') (L : LandData F F' h)
  {P : Type w} [PartialOrder P] {A : Set P} (hA : IsLowerSet A) (N : PCellModel τ' P A)
  (gc : F'.GlobalCuts N)

include L in
lemma ncut_comapP {z : P} (hz : z ∈ A) : F'.ncut (N.ι z) = F.ncut ((N.comap h).ι z) := by
  have := L.ncut ((N.comap h).pt hz)
  rwa [h.comm, (N.comap h).label_pt hz, PCellModel.lab_comap_ι N h hz] at this

include L in
/-- The global cuts are strictly increasing over each open dual cell of the base. -/
lemma cutPairP_g_lt {z : P} (hz : z ∈ A) {i j : ℕ} (hij : i < j)
    (hj : j < F.ncut ((N.comap h).ι z)) {v : OrdReal P} (hv : v ∈ dualCell z) :
    gc.g z i v < gc.g z j v := by
  obtain ⟨x, rfl⟩ := N.exists_eq_of_cellsOf ((show OrdReal.leastVertex v = z from hv) ▸ hz)
  have hτ : τ' x = N.ι z := by rw [N.label]; exact congrArg _ hv
  have hj' : j < F'.ncut (N.ι z) := by rw [ncut_comapP h L N hz]; exact hj
  have hs : N.φ x ∈ spanned (Ici z) := Interp.CutPair.mem_spanned_of_dualCell hv
  rw [← gc.eq z hz i (hij.trans hj') x hs, ← gc.eq z hz j hj' x hs,
    extendCut_eq_cut_of_continuousOn (hij.trans hj') hτ, extendCut_eq_cut_of_continuousOn hj' hτ]
  have := F'.cut_lt x hij (by rw [hτ]; exact hj')
  rwa [hτ] at this

/-- **The cut pair of two closed 1-mesh bundles over a partial regular cell base**: the cuts of the
first read on the base, and global cuts of the second. -/
def cutPairP [Finite P] : Interp.CutPair P where
  A := A
  isLowerSet_A := hA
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

lemma cutPairP_gStrict [Finite P] : (cutPairP hF hF' h L hA N gc).GStrict :=
  fun _ hz _ _ hij hj _ hv ↦ cutPairP_g_lt h L N gc hz hij hj hv

end CutPairP

/-! ### The bundle isomorphism over a partial regular cell base -/

section KappaP

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}

lemma isCompact_total_inter {F : MeshFamily τ} (hF : F.IsClosedLim) [T2Space X] {K : Set X}
    (hK : IsCompact K) : IsCompact {q : F.total | q.1.1 ∈ K} := by
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn (f := F.lo) hF.continuous_lo.continuousOn
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (f := F.hi) hF.continuous_hi.continuousOn
  set S := {q : X × ℝ | q.1 ∈ K ∧ F.lo q.1 ≤ q.2 ∧ q.2 ≤ F.hi q.1}
  have hcl : IsClosed S := (hK.isClosed.preimage continuous_fst).inter
    ((isClosed_le (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hF.continuous_hi.comp continuous_fst)))
  have hS : IsCompact S := by
    refine (hK.prod (isCompact_Icc (a := -a) (b := b))).of_isClosed_subset hcl ?_
    rintro q ⟨h0, h1, h2⟩
    have e1 := ha q.1 h0
    have e2 := hb q.1 h0
    rw [Real.norm_eq_abs, abs_le] at e1 e2
    exact ⟨h0, by linarith, by linarith⟩
  have hsub : S ⊆ F.total := fun q hq ↦ by
    change q.2 ∈ F.supp q.1
    rw [hF.supp_eq]
    exact ⟨hq.2.1, hq.2.2⟩
  have he : {q : F.total | q.1.1 ∈ K} = Subtype.val ⁻¹' S := by
    ext q
    have := q.2
    change q.1.2 ∈ F.supp q.1.1 at this
    rw [hF.supp_eq] at this
    exact ⟨fun hq ↦ ⟨hq, this.1, this.2⟩, fun hq ↦ hq.1⟩
  rw [he, IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe])]
  exact hS

variable {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedLim) (hF' : F'.IsClosedLim)
  (h : StratHomeo τ τ') (L : LandData F F' h)
  {P : Type w} [PartialOrder P] [Finite P] {A : Set P} (hA : IsLowerSet A)
  (N : PCellModel τ' P A) (gc : F'.GlobalCuts N)

lemma cutPairP_f (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPairP hF hF' h L hA N gc).f (OrdReal.leastVertex ((N.comap h).φ x)) i
      ((N.comap h).φ x) = F.cut (τ x) i x := by
  change (N.comap h).ext _ ((N.comap h).φ x) = _
  rw [PCellModel.ext_apply, ← (N.comap h).label x]
  exact extendCut_eq_cut_of_continuousOn hi rfl

lemma cutPairP_g (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPairP hF hF' h L hA N gc).g (OrdReal.leastVertex ((N.comap h).φ x)) i
      ((N.comap h).φ x) = F'.cut (τ' (h.toHomeomorph x)) i (h.toHomeomorph x) := by
  change gc.g (OrdReal.leastVertex (N.φ (h.toHomeomorph x))) i (N.φ (h.toHomeomorph x)) = _
  have hc := N.leastVertex_mem (h.toHomeomorph x)
  have hτ' := N.label (h.toHomeomorph x)
  have hi' : i < F'.ncut (N.ι (OrdReal.leastVertex (N.φ (h.toHomeomorph x)))) := by
    rw [← hτ', L.ncut]; exact hi
  rw [← gc.eq _ hc i hi' _ (Interp.CutPair.mem_spanned_of_dualCell rfl),
    extendCut_eq_cut_of_continuousOn hi' hτ', hτ']

lemma cutPairP_n (x : X) :
    (cutPairP hF hF' h L hA N gc).n (OrdReal.leastVertex ((N.comap h).φ x)) = F.ncut (τ x) := by
  change F.ncut _ = _
  rw [← (N.comap h).label x]

lemma supp_eq_cutPairP (x : X) : F.supp x =
    Icc ((cutPairP hF hF' h L hA N gc).f (OrdReal.leastVertex ((N.comap h).φ x)) 0
      ((N.comap h).φ x))
      ((cutPairP hF hF' h L hA N gc).f (OrdReal.leastVertex ((N.comap h).φ x))
        ((cutPairP hF hF' h L hA N gc).n (OrdReal.leastVertex ((N.comap h).φ x)) - 1)
        ((N.comap h).φ x)) := by
  have hpos := (F.lo_cut x (hF.closed x).1).1
  rw [cutPairP_n, cutPairP_f hF hF' h L hA N gc x hpos,
    cutPairP_f hF hF' h L hA N gc x (by omega),
    hF.supp_eq, (F.lo_cut x (hF.closed x).1).2, (F.hi_cut x (hF.closed x).2).2]

lemma supp_eq_cutPairP' (x : X) : F'.supp (h.toHomeomorph x) =
    Icc ((cutPairP hF hF' h L hA N gc).g (OrdReal.leastVertex ((N.comap h).φ x)) 0
      ((N.comap h).φ x))
      ((cutPairP hF hF' h L hA N gc).g (OrdReal.leastVertex ((N.comap h).φ x))
        ((cutPairP hF hF' h L hA N gc).n (OrdReal.leastVertex ((N.comap h).φ x)) - 1)
        ((N.comap h).φ x)) := by
  have hpos := (F.lo_cut x (hF.closed x).1).1
  have hk := L.ncut x
  rw [cutPairP_n, cutPairP_g hF hF' h L hA N gc x hpos,
    cutPairP_g hF hF' h L hA N gc x (by omega),
    hF'.supp_eq, (F'.lo_cut _ (hF'.closed _).1).2, ← hk, (F'.hi_cut _ (hF'.closed _).2).2]

variable [Fintype P] [DecidableEq P]

/-- **The bundle isomorphism over a partial regular cell base**, as a map of total spaces. -/
def kappaP (q : F.total) : F'.total :=
  ⟨(h.toHomeomorph q.1.1, (cutPairP hF hF' h L hA N gc).G ((N.comap h).φ q.1.1) q.1.2), by
    change _ ∈ F'.supp _
    rw [supp_eq_cutPairP' hF hF' h L hA N gc]
    have := q.2
    change q.1.2 ∈ F.supp q.1.1 at this
    rw [supp_eq_cutPairP hF hF' h L hA N gc] at this
    exact (cutPairP hF hF' h L hA N gc).G_mem_Icc ((N.comap h).leastVertex_mem _) rfl this⟩

lemma continuous_kappaP : Continuous (kappaP hF hF' h L hA N gc) :=
  Continuous.subtype_mk ((h.toHomeomorph.continuous.comp (continuous_fst.comp
    continuous_subtypeVal)).prodMk (((cutPairP hF hF' h L hA N gc).continuousOn_Gp).comp_continuous
      (((N.comap h).isEmbedding.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal))
      fun q ↦ ⟨(N.comap h).leastVertex_mem q.1.1, trivial⟩)) _

omit [Fintype P] [DecidableEq P] in
lemma mem_Icc_kappaP (q : F.total) : q.1.2 ∈ Icc
    ((cutPairP hF hF' h L hA N gc).f (OrdReal.leastVertex ((N.comap h).φ q.1.1)) 0
      ((N.comap h).φ q.1.1))
    ((cutPairP hF hF' h L hA N gc).f (OrdReal.leastVertex ((N.comap h).φ q.1.1))
      ((cutPairP hF hF' h L hA N gc).n (OrdReal.leastVertex ((N.comap h).φ q.1.1)) - 1)
      ((N.comap h).φ q.1.1)) := by
  have := q.2
  change q.1.2 ∈ F.supp q.1.1 at this
  rwa [supp_eq_cutPairP hF hF' h L hA N gc] at this

/-- **The bundle isomorphism keeps heights.** -/
lemma height_kappaP (q : F.total) :
    F'.height (kappaP hF hF' h L hA N gc q).1.1 (kappaP hF hF' h L hA N gc q).1.2 =
      F.height q.1.1 q.1.2 := by
  set D := cutPairP hF hF' h L hA N gc
  set x := q.1.1
  have hy := mem_Icc_kappaP hF hF' h L hA N gc q
  have hk := L.ncut x
  have hc := (N.comap h).leastVertex_mem x
  refine (height_eq_of_cmp' hk.symm (fun i hi ↦ ?_) (fun i hi ↦ ?_)).symm
  · rw [← cutPairP_f hF hF' h L hA N gc x hi, ← cutPairP_g hF hF' h L hA N gc x hi]
    exact D.lt_iff_lt_G (cutPairP_gStrict hF hF' h L hA N gc) hc rfl hy
      (by rw [cutPairP_n]; exact hi)
  · rw [← cutPairP_f hF hF' h L hA N gc x hi, ← cutPairP_g hF hF' h L hA N gc x hi]
    exact D.eq_iff_eq_G (cutPairP_gStrict hF hF' h L hA N gc) hc rfl hy
      (by rw [cutPairP_n]; exact hi)

lemma kappaP_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    (kappaP hF hF' h L hA N gc q).1.2 < (kappaP hF hF' h L hA N gc q').1.2 := by
  have hy := mem_Icc_kappaP hF hF' h L hA N gc q
  have hy' := mem_Icc_kappaP hF hF' h L hA N gc q'
  rw [← hb] at hy'
  change (cutPairP hF hF' h L hA N gc).G _ q.1.2 < (cutPairP hF hF' h L hA N gc).G _ q'.1.2
  rw [← hb]
  exact (cutPairP hF hF' h L hA N gc).strictMonoOn_G (cutPairP_gStrict hF hF' h L hA N gc)
    ((N.comap h).leastVertex_mem _) rfl hy hy' hlt

lemma kappaP_injective : Function.Injective (kappaP hF hF' h L hA N gc) := by
  intro q q' he
  have he' := congrArg Subtype.val he
  simp only [kappaP, Prod.mk.injEq, h.toHomeomorph.injective.eq_iff] at he'
  obtain ⟨hb, hy⟩ := he'
  refine Subtype.ext (Prod.ext hb ?_)
  rcases lt_trichotomy q.1.2 q'.1.2 with hlt | heq | hlt
  · exact absurd hy (kappaP_strictMono hF hF' h L hA N gc hb hlt).ne
  · exact heq
  · exact absurd hy (kappaP_strictMono hF hF' h L hA N gc hb.symm hlt).ne'

lemma kappaP_surjective : Function.Surjective (kappaP hF hF' h L hA N gc) := by
  rintro ⟨⟨x', y'⟩, hq⟩
  set x := h.toHomeomorph.symm x'
  have hx : h.toHomeomorph x = x' := h.toHomeomorph.apply_symm_apply x'
  have hq' : y' ∈ F'.supp (h.toHomeomorph x) := by rw [hx]; exact hq
  rw [supp_eq_cutPairP' hF hF' h L hA N gc] at hq'
  obtain ⟨y, hy, hGy⟩ := (cutPairP hF hF' h L hA N gc).exists_G_eq
    ((N.comap h).leastVertex_mem _) rfl hq'
  have hyx : y ∈ F.supp x := by rw [supp_eq_cutPairP hF hF' h L hA N gc]; exact hy
  exact ⟨⟨(x, y), hyx⟩, Subtype.ext (Prod.ext hx hGy)⟩

/-- Every point of the target total space has a neighbourhood that is the image of a compact set:
the base is locally compact, an open subspace of `|Δ P|`. -/
lemma kappaP_loc (w : F'.total) :
    ∃ T : Set F.total, IsCompact T ∧ kappaP hF hF' h L hA N gc '' T ∈ 𝓝 w := by
  have : T2Space X := (N.comap h).isEmbedding.t2Space
  obtain ⟨K₀, hK₀, hwK, hK₀U⟩ :=
    exists_compact_subset (isOpen_cellsOf hA) (N.leastVertex_mem w.1.1)
  have hK : IsCompact ((N.comap h).φ ⁻¹' K₀) :=
    ((N.comap h).isEmbedding.isInducing.isCompact_preimage_iff
      (by rw [(N.comap h).range_eq]; exact hK₀U)).2 hK₀
  refine ⟨{q | q.1.1 ∈ (N.comap h).φ ⁻¹' K₀}, isCompact_total_inter hF hK, ?_⟩
  have hn : {q' : F'.total | N.φ q'.1.1 ∈ K₀} ∈ 𝓝 w :=
    (N.isEmbedding.continuous.comp (continuous_fst.comp continuous_subtypeVal)).continuousAt
      |>.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hwK)
  refine mem_of_superset hn fun q' hq' ↦ ?_
  obtain ⟨q, rfl⟩ := kappaP_surjective hF hF' h L hA N gc q'
  exact ⟨q, hq', rfl⟩

/-- **The bundle isomorphism over a partial regular cell base is a homeomorphism** of total spaces.
-/
def kappaPHomeo : F.total ≃ₜ F'.total :=
  haveI : T2Space X' := N.isEmbedding.t2Space
  { Equiv.ofBijective _ ⟨kappaP_injective hF hF' h L hA N gc,
      kappaP_surjective hF hF' h L hA N gc⟩ with
    continuous_toFun := continuous_kappaP hF hF' h L hA N gc
    continuous_invFun := continuous_symm_of_isCompact_image_mem_nhds
      (Equiv.ofBijective _ ⟨kappaP_injective hF hF' h L hA N gc,
        kappaP_surjective hF hF' h L hA N gc⟩)
      (continuous_kappaP hF hF' h L hA N gc) (kappaP_loc hF hF' h L hA N gc) }

@[simp] lemma kappaPHomeo_apply (q : F.total) :
    kappaPHomeo hF hF' h L hA N gc q = kappaP hF hF' h L hA N gc q := rfl

/-- **The bundle isomorphism over a partial regular cell base, as a stratified homeomorphism** of
total stratifications: the sheet `(s, k)` goes to `(lab s, k)`. -/
def kappaPStrat : StratHomeo F.tot F'.tot where
  toHomeomorph := kappaPHomeo hF hF' h L hA N gc
  lab t := (h.lab t.1, t.2)
  labInv t := (h.labInv t.1, t.2)
  comm q := Prod.ext (h.comm q.1.1) (height_kappaP hF hF' h L hA N gc q)
  comm_symm q' := by
    obtain ⟨q, rfl⟩ := kappaP_surjective hF hF' h L hA N gc q'
    have hq : (kappaPHomeo hF hF' h L hA N gc).symm (kappaP hF hF' h L hA N gc q) = q :=
      (kappaPHomeo hF hF' h L hA N gc).symm_apply_apply q
    rw [hq]
    refine Prod.ext ?_ (height_kappaP hF hF' h L hA N gc q).symm
    change τ q.1.1 = h.labInv (τ' (h.toHomeomorph q.1.1))
    rw [h.comm, h.labInv_lab]

lemma kappaPStrat_symm_fst (q' : F'.total) :
    ((kappaPStrat hF hF' h L hA N gc).toHomeomorph.symm q').1.1 = h.toHomeomorph.symm q'.1.1 := by
  obtain ⟨q, rfl⟩ := kappaP_surjective hF hF' h L hA N gc q'
  change ((kappaPHomeo hF hF' h L hA N gc).symm (kappaPHomeo hF hF' h L hA N gc q)).1.1 = _
  rw [Homeomorph.symm_apply_apply]
  exact (h.toHomeomorph.symm_apply_apply q.1.1).symm

end KappaP

/-! ### Mixed ends: restricting the bundle isomorphism of the compactifications -/

section KappaPart

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hB : F.IsBundle) (hB' : F'.IsBundle)
  (hL : F.HasSingularLimits) (hL' : F'.HasSingularLimits) (h : StratHomeo τ τ')
  (L : LandData F F' h) (hE : EndMatch F F' h) {P : Type w} [PartialOrder P] [Fintype P]
  [DecidableEq P] {A : Set P} (hA : IsLowerSet A) (N : PCellModel τ' P A)
  (gc : F'.compact.GlobalCuts N)

/-- The bundle isomorphism of the compactifications. -/
abbrev kappaCptP : StratHomeo F.compact.tot F'.compact.tot :=
  kappaPStrat (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
    (L.compactMixed hB hB' hE) hA N gc

lemma height_kappaCptP (q : F.compact.total) :
    F'.compact.height ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph q).1.1
      ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph q).1.2 =
      F.compact.height q.1.1 q.1.2 :=
  height_kappaP _ _ _ _ _ _ _ q

lemma height_kappaCptP_symm (q : F'.compact.total) :
    F.compact.height ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph.symm q).1.1
      ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph.symm q).1.2 =
      F'.compact.height q.1.1 q.1.2 :=
  congrArg Prod.snd ((kappaCptP hB hB' hL hL' h L hE hA N gc).comm_symm q)

/-- **The bundle isomorphism over a partial regular cell base, mixed ends**, the restriction of that
of the compactifications, as a homeomorphism of total spaces. -/
def kappaPartHomeo : F.total ≃ₜ F'.total :=
  homeoRestrict F.total_subset_compact F'.total_subset_compact
    (kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph
    (fun z hz ↦ by
      have hb : ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph
          ⟨z, F.total_subset_compact hz⟩).1.1 = h.toHomeomorph z.1 := rfl
      have he := height_kappaCptP hB hB' hL hL' h L hE hA N gc ⟨z, F.total_subset_compact hz⟩
      have hc : F.compact.height z.1 z.2 = F.height z.1 z.2 + 2 * F.loNew (τ z.1) :=
        compact_height hz
      have hle : F.height z.1 z.2 ≤ 2 * F.ncut (τ z.1) := F.height_le ⟨z, hz⟩
      have hn := L.ncut z.1
      obtain ⟨hl, hh⟩ := hE z.1
      have hnc := compact_ncut (F := F') (τ' (h.toHomeomorph z.1))
      refine mem_total_of_compact_height_mixed
        ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph _).2 ?_ ?_
      · rw [he, hb, hl, hc]; omega
      · rw [he, hb, hh, hnc, hn, hl, hh, hc]; omega)
    (fun w hw ↦ by
      have hb : ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph.symm
          ⟨w, F'.total_subset_compact hw⟩).1.1 = h.toHomeomorph.symm w.1 :=
        kappaPStrat_symm_fst _ _ _ _ _ _ _ _
      have he := height_kappaCptP_symm hB hB' hL hL' h L hE hA N gc
        ⟨w, F'.total_subset_compact hw⟩
      have hc : F'.compact.height w.1 w.2 = F'.height w.1 w.2 + 2 * F'.loNew (τ' w.1) :=
        compact_height hw
      have hle : F'.height w.1 w.2 ≤ 2 * F'.ncut (τ' w.1) := F'.height_le ⟨w, hw⟩
      have hn := L.ncut (h.toHomeomorph.symm w.1)
      obtain ⟨hl, hh⟩ := hE (h.toHomeomorph.symm w.1)
      rw [Homeomorph.apply_symm_apply] at hn hl hh
      have hnc := compact_ncut (F := F) (τ (h.toHomeomorph.symm w.1))
      refine mem_total_of_compact_height_mixed
        ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph.symm _).2 ?_ ?_
      · rw [he, hb, ← hl, hc]; omega
      · rw [he, hb, hnc, ← hn, ← hl, ← hh, hc]; omega)

lemma kappaPartHomeo_symm_apply (q : F'.total) :
    ((kappaPartHomeo hB hB' hL hL' h L hE hA N gc).symm q).1 =
    ((kappaCptP hB hB' hL hL' h L hE hA N gc).toHomeomorph.symm
      ⟨q.1, F'.total_subset_compact q.2⟩).1 :=
  rfl

/-- **The bundle isomorphism over a partial regular cell base, mixed ends, as a stratified
homeomorphism**: the sheet `(s, k)` goes to `(lab s, k)`. -/
def kappaPartStrat : StratHomeo F.tot F'.tot where
  toHomeomorph := kappaPartHomeo hB hB' hL hL' h L hE hA N gc
  lab t := (h.lab t.1, t.2)
  labInv t := (h.labInv t.1, t.2)
  comm q := by
    set k := kappaCptP hB hB' hL hL' h L hE hA N gc
    set y := (k.toHomeomorph ⟨q.1, F.total_subset_compact q.2⟩).1.2
    have he : F'.compact.height (h.toHomeomorph q.1.1) y = F.compact.height q.1.1 q.1.2 :=
      height_kappaCptP hB hB' hL hL' h L hE hA N gc ⟨q.1, F.total_subset_compact q.2⟩
    have hc : F.compact.height q.1.1 q.1.2 = F.height q.1.1 q.1.2 + 2 * F.loNew (τ q.1.1) :=
      compact_height q.2
    have hc' : F'.compact.height (h.toHomeomorph q.1.1) y =
        F'.height (h.toHomeomorph q.1.1) y + 2 * F'.loNew (τ' (h.toHomeomorph q.1.1)) :=
      compact_height (kappaPartHomeo hB hB' hL hL' h L hE hA N gc q).2
    have hl := (hE q.1.1).1
    refine Prod.ext (h.comm q.1.1) ?_
    change F'.height (h.toHomeomorph q.1.1) y = F.height q.1.1 q.1.2
    omega
  comm_symm q := by
    refine Prod.ext ?_ ?_
    · change τ ((kappaPartHomeo hB hB' hL hL' h L hE hA N gc).symm q).1.1 = h.labInv (τ' q.1.1)
      rw [kappaPartHomeo_symm_apply, kappaPStrat_symm_fst, h.comm_symm]
    · set k := kappaCptP hB hB' hL hL' h L hE hA N gc
      set y := (k.toHomeomorph.symm ⟨q.1, F'.total_subset_compact q.2⟩).1.2
      set b := (k.toHomeomorph.symm ⟨q.1, F'.total_subset_compact q.2⟩).1.1
      have hb : b = h.toHomeomorph.symm q.1.1 := kappaPStrat_symm_fst _ _ _ _ _ _ _ _
      have he : F.compact.height b y = F'.compact.height q.1.1 q.1.2 :=
        height_kappaCptP_symm hB hB' hL hL' h L hE hA N gc ⟨q.1, F'.total_subset_compact q.2⟩
      have hc : F'.compact.height q.1.1 q.1.2 =
          F'.height q.1.1 q.1.2 + 2 * F'.loNew (τ' q.1.1) := compact_height q.2
      have hc' : F.compact.height b y = F.height b y + 2 * F.loNew (τ b) :=
        compact_height ((kappaPartHomeo hB hB' hL hL' h L hE hA N gc).symm q).2
      have hl := (hE b).1
      rw [hb, Homeomorph.apply_symm_apply] at hl
      rw [← hb] at hl
      change F.height b y = F'.height q.1.1 q.1.2
      omega

lemma kappaPart_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    ((kappaPartStrat hB hB' hL hL' h L hE hA N gc).toHomeomorph q).1.2 <
      ((kappaPartStrat hB hB' hL hL' h L hE hA N gc).toHomeomorph q').1.2 :=
  kappaP_strictMono (hB.compact hL).1.isClosedLim (hB'.compact hL').1.isClosedLim h
    (L.compactMixed hB hB' hE) hA N gc
    (q := ⟨q.1, F.total_subset_compact q.2⟩) (q' := ⟨q'.1, F.total_subset_compact q'.2⟩) hb hlt

lemma kappaPartStrat_symm_fst (q' : F'.total) :
    ((kappaPartStrat hB hB' hL hL' h L hE hA N gc).toHomeomorph.symm q').1.1 =
      h.toHomeomorph.symm q'.1.1 :=
  kappaPStrat_symm_fst _ _ _ _ _ _ _ _

/-- **The bundle isomorphism over a partial regular cell base, mixed ends** (DD Constr 4.92, with
our reduction to closed bundles) as a map of 1-mesh bundles. -/
def kappaPartHom : Hom F F' h.toStratMap where
  toStratMap := (kappaPartStrat hB hB' hL hL' h L hE hA N gc).toStratMap
  fst _ := rfl
  mono q q' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (kappaPart_strictMono hB hB' hL hL' h L hE hA N gc hb hlt).le
    · have : q = q' := Subtype.ext (Prod.ext hb heq)
      rw [this]

/-- **The inverse bundle isomorphism over a partial regular cell base, mixed ends.** -/
def kappaPartInvHom : Hom F' F h.symm.toStratMap where
  toStratMap := (kappaPartStrat hB hB' hL hL' h L hE hA N gc).symm.toStratMap
  fst q' := kappaPartStrat_symm_fst hB hB' hL hL' h L hE hA N gc q'
  mono q₁ q₂ hb hle := by
    set k := kappaPartStrat hB hB' hL hL' h L hE hA N gc
    by_contra hlt
    push Not at hlt
    have hb' : (k.toHomeomorph.symm q₂).1.1 = (k.toHomeomorph.symm q₁).1.1 := by
      rw [kappaPartStrat_symm_fst, kappaPartStrat_symm_fst, hb]
    have := kappaPart_strictMono hB hB' hL hL' h L hE hA N gc hb' hlt
    change (k.toHomeomorph (k.toHomeomorph.symm q₂)).1.2 <
      (k.toHomeomorph (k.toHomeomorph.symm q₁)).1.2 at this
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    exact absurd hle (not_le.2 this)

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] in
/-- **The bundle isomorphism induces the truss isomorphism** on entrance path posets. -/
lemma kappaPartStrat_fposIso (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle)
    (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') h.fposIso) :
    (kappaPartStrat hB hB' hL hL' h L hE hA N gc).fposIso = c.toOrderIso := by
  ext a
  exact Subtype.ext (isoOver_val_gen hΦ hΦ' c a).symm

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] in
include hB hB' hL hL' hA N gc in
/-- **Conservativity for 1-mesh bundles with singular limits over a partial regular cell base**
(DD Prop 4.86, via our reduction to closed bundles by compactification): 1-mesh bundles with
singular limits over stratified homeomorphic bases, the second with a partial cellular model by a
lower set over which the cuts of its compactification are global, whose entrance path 1-truss
bundles are isomorphic over the homeomorphism, are isomorphic over it. -/
theorem exists_hom_of_isoOver_part (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle)
    (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') h.fposIso) :
    ∃ (k : Hom F F' h.toStratMap) (k' : Hom F' F h.symm.toStratMap),
      (∀ q, k'.toFun (k.toFun q) = q) ∧ ∀ q', k.toFun (k'.toFun q') = q' :=
  have L := LandData.of_isoOver_gen hΦ hΦ' h c hL hL' hB'
  have hE := IsoOver.endMatch hΦ hΦ' h c
  ⟨kappaPartHom hB hB' hL hL' h L hE hA N gc, kappaPartInvHom hB hB' hL hL' h L hE hA N gc,
    (kappaPartStrat hB hB' hL hL' h L hE hA N gc).toHomeomorph.symm_apply_apply,
    (kappaPartStrat hB hB' hL hL' h L hE hA N gc).toHomeomorph.apply_symm_apply⟩

end KappaPart

end MeshFamily

/-! ### Global cuts of the compactified realization of a stage -/

namespace MeshFamily

section GlobalGen

open FCT.Truss.Bundle

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {C D : Type w} [PartialOrder C] [PartialOrder D] [Fintype C] [DecidableEq C]
  (q : Bundle C D) {A : Set C} (M : PCellModel τ C A) (O : Set D)
  (hc : ∀ y, (q.fibre y).IsClosed) (hO : IsOldPart q A O)

lemma genStage_loNew {z : C} (hz : z ∈ A) :
    (genStage q M O hc hO).loNew (M.ι z) = loN q O z := by
  have e : (genStage q M O hc hO).loClosed (M.ι z) = (bot q z ∈ O) := by
    dsimp only [genStage]; exact M.lift_ι _ _ hz
  unfold MeshFamily.loNew loN
  by_cases hb : bot q z ∈ O
  · rw [ite_eq_left (by rw [e]; exact hb), ite_eq_left hb]
  · rw [ite_eq_right (by rw [e]; exact hb), ite_eq_right hb]

lemma genStage_hiNew {z : C} (hz : z ∈ A) :
    (genStage q M O hc hO).hiNew (M.ι z) = hiN q O z := by
  have e : (genStage q M O hc hO).hiClosed (M.ι z) = (top q z ∈ O) := by
    dsimp only [genStage]; exact M.lift_ι _ _ hz
  unfold MeshFamily.hiNew hiN
  by_cases hb : top q z ∈ O
  · rw [ite_eq_left (by rw [e]; exact hb), ite_eq_left hb]
  · rw [ite_eq_right (by rw [e]; exact hb), ite_eq_right hb]

lemma genStage_cut {z : C} (hz : z ∈ A) (i : ℕ) (x : X) :
    (genStage q M O hc hO).cut (M.ι z) i x =
      q.sheetHeight q.fh (q.elt z (2 * (i + loN q O z))) (M.φ x) := by
  dsimp only [genStage]
  exact M.lift_ι (fun c ↦ q.sheetHeight q.fh (q.elt c (2 * (i + loN q O c))) (M.φ x)) 0 hz

/-- **The cuts of the compactified realization of a stage are global**: over the cell of `c` the
`j`-th cut is the sheet height of the `2j`-th element over `c`, a continuous function on all of
`|Δ C|`. -/
def globalCuts_genStage : (genStage q M O hc hO).compact.GlobalCuts M where
  g z j := q.sheetHeight q.fh (q.elt z (2 * j))
  continuous_g z j := continuous_sheetHeight _
  eq z hz j hj x hx := by
    replace hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hx
    refine extendCut_eq_of_eqOn ((continuous_sheetHeight _).comp M.isEmbedding.continuous)
      (fun y (hy : τ y = M.ι z) ↦ ?_) hx
    have hyz : OrdReal.leastVertex (M.φ y) = z :=
      M.injOn (M.leastVertex_mem y) hz ((M.label y).symm.trans hy)
    have hl := genStage_loNew q M O hc hO hz
    have hh := genStage_hiNew q M O hc hO hz
    have hn := genStage_lift_ncut (q := q) (M := M) (O := O) (hc := hc) (hO := hO) hz
    rw [compact_ncut, hl, hh, hn] at hj
    have hodd := fmax_fcard_odd hc z
    have hl1 := loN_le (q := q) (O := O) z
    have hh1 := hiN_le (q := q) (O := O) z
    have h3 : loN q O z = 1 ∨ hiN q O z = 1 → 3 ≤ q.fcard z := three_le_fcard hc hO hz
    have hpos := fcard_pos (p := q) z
    change (genStage q M O hc hO).compact.cut (M.ι z) j y =
      q.sheetHeight q.fh (q.elt z (2 * j)) (M.φ y)
    rw [compact_cut_apply, hl, hn]
    split_ifs with h₁ h₂
    · obtain rfl : j = 0 := by omega
      change (0 : ℝ) = _
      rw [Nat.mul_zero, elt_zero_eq_bot, sheetHeight_bot hc hyz]
    · rw [genStage_cut q M O hc hO hz, Nat.sub_add_cancel (by omega)]
    · change q.topHeight q.fh (M.φ y) = _
      have hj' : 2 * j = q.fcard z - 1 := by omega
      rw [hj', elt_last_eq_top, sheetHeight_top hc hyz]

end GlobalGen

end MeshFamily

end FCT.Mesh
