module

public import FCT.Coarsening.JoinMesh
public import FCT.Mesh.Compact

/-!
# The join of two 1-mesh bundles is a 1-mesh bundle

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Lemma 5.25 (join stability of
1-mesh bundles), constructibility part, over unibranch (in particular regular cell) base joins;
`docs/ReferenceResults.md` row DD10.

## Main declarations

* `FCT.Mesh.IsBoundaryConstructible.comp_homeomorph`, `IsBoundaryConstructible.entr_subset`:
  boundary-constructibility is invariant under homeomorphisms, and the closure of a stratum
  contains every stratum it reaches in the entrance path order.
* `FCT.Mesh.eq_of_mapClusterPt`: a function continuous on a set that is locally preconnected at
  a point, whose cluster values at that point lie in a finite set, has at most one cluster value.
* `MeshJoin.IsGen.tendsto_nhdsSet`: along a base join stratum, a join cut converges into the cut
  set of either family.
* `MeshJoin.isBoundaryConstructible_T`: the joined total stratification is
  boundary-constructible.
* **`MeshJoin.isBundle_family`** (Lemma 5.25): over a unibranch base join, the join family is a
  1-mesh bundle.  **`MeshJoin.isBundle_bundleFamily`**,
  **`MeshJoin.isBundle_bundleFamily_of_isCellular`** and
  `MeshJoin.hasSingularLimits_bundleFamily` specialize it.

## The proof

Fix a singular sheet `t` of the join family over a base join stratum `R`: the graph of the join
cut `c = jcutAt j` over `R`.  At a point `b` of the closure of `R`, the join cut converges along
each stratum of the first base inside `R` to a cut of the first family over `b`, by singular
limits.  So every cluster value of `c` at `b` is a cut over `b`.  Since `R` is locally
preconnected at `b` (unibranch) and `c` is continuous on `R` (Lemma 5.24), two cluster values
would force every value in between to be one, which is impossible for a finite set.  So the closure
of `t` meets each fibre over the closure of `R` in exactly one point, which is a cut of both
families.

The joined total stratification is boundary-constructible (joins of finite
boundary-constructible stratifications, `isBoundaryConstructible_join`, applied to the two total
stratifications, which are boundary-constructible by Obs 4.34).  So the closure of `t` contains
the whole join stratum of each of its points.  These are therefore singular, and a singular sheet
over a stratum `S` in the closure of `R` is the graph of a join cut over all of `S`.  By the
uniqueness of the limit point, the closure of `t` meets the fibres over `S` in a single sheet,
which is the unique lift.

Here `IsBundle` is posetal, so the base join is assumed unibranch.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Relation

namespace FCT.Mesh

/-! ### Boundary-constructibility -/

section Frontier

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {I : Type*}

/-- boundary-constructibility is invariant under homeomorphisms. -/
lemma IsBoundaryConstructible.comp_homeomorph (e : X ≃ₜ Y) {τ : Y → I}
    (h : IsBoundaryConstructible τ) : IsBoundaryConstructible (τ ∘ e) := by
  rintro r s ⟨x, hx, hxs⟩ y hy
  have hpre : (τ ∘ e) ⁻¹' {r} = e ⁻¹' (τ ⁻¹' {r}) := rfl
  rw [hpre, ← e.preimage_closure] at hx ⊢
  exact h r s ⟨e x, hx, hxs⟩ hy

/-- The closure of a stratum contains every stratum it reaches in the entrance path order. -/
lemma IsBoundaryConstructible.entr_subset {τ : X → I} (h : IsBoundaryConstructible τ) {a b : I}
    (hab : Entr τ a b) : τ ⁻¹' {b} ⊆ closure (τ ⁻¹' {a}) := by
  induction hab with
  | refl => exact subset_closure
  | tail _ hcm ih =>
    exact (h _ _ hcm).trans (closure_minimal ih isClosed_closure)

/-- A stratum reached from a nonempty stratum is nonempty. -/
lemma entr_nonempty {τ : X → I} {a b : I} (hab : Entr τ a b) (ha : (τ ⁻¹' {a}).Nonempty) :
    (τ ⁻¹' {b}).Nonempty := by
  induction hab with
  | refl => exact ha
  | tail _ hcm _ => exact hcm.nonempty_right

end Frontier

/-! ### Cluster values -/

section Cluster

variable {B : Type*} [TopologicalSpace B]

/-- A point of the closure of a graph gives a cluster value. -/
lemma mapClusterPt_of_mem_closure_graph {f : B → ℝ} {A : Set B} {b : B} {y : ℝ}
    (h : (b, y) ∈ closure ((fun x ↦ (x, f x)) '' A)) : MapClusterPt y (𝓝[A] b) f := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨W, hW, hWU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨_, hq, x, hx, rfl⟩ := mem_closure_iff_nhds.1 h (W ×ˢ s) (prod_mem_nhds hW hs)
  exact ⟨x, hWU ⟨hq.1, hx⟩, hq.2⟩

/-- **Intermediate cluster values.** For a function continuous on a set that is locally
preconnected at `b`, every value between two cluster values at `b` is a cluster value. -/
lemma mapClusterPt_of_isPreconnected {A : Set B} {c : B → ℝ} {b : B} (hc : ContinuousOn c A)
    (hA : ∀ U ∈ 𝓝 b, ∃ O ∈ 𝓝 b, O ∩ A ⊆ U ∧ IsPreconnected (O ∩ A)) {y₁ y₂ z : ℝ}
    (h₁ : MapClusterPt y₁ (𝓝[A] b) c) (h₂ : MapClusterPt y₂ (𝓝[A] b) c) (hz : z ∈ Ioo y₁ y₂) :
    MapClusterPt z (𝓝[A] b) c := by
  rw [mapClusterPt_iff_frequently]
  intro V hV
  rw [Filter.frequently_iff]
  intro W hW
  obtain ⟨u, hu, hbu, huW⟩ := mem_nhdsWithin.1 hW
  obtain ⟨O, hO, hOu, hOc⟩ := hA u (hu.mem_nhds hbu)
  have hOA : A ∩ O ∈ 𝓝[A] b := inter_mem_nhdsWithin A hO
  obtain ⟨x₁, ⟨hx₁A, hx₁O⟩, hx₁⟩ := Filter.frequently_iff.1
    (mapClusterPt_iff_frequently.1 h₁ (Iio z) (Iio_mem_nhds hz.1)) hOA
  obtain ⟨x₂, ⟨hx₂A, hx₂O⟩, hx₂⟩ := Filter.frequently_iff.1
    (mapClusterPt_iff_frequently.1 h₂ (Ioi z) (Ioi_mem_nhds hz.2)) hOA
  have himg := hOc.image c (hc.mono inter_subset_right)
  obtain ⟨x, hx, hxz⟩ := himg.Icc_subset (mem_image_of_mem c ⟨hx₁O, hx₁A⟩)
    (mem_image_of_mem c ⟨hx₂O, hx₂A⟩) ⟨(show c x₁ < z from hx₁).le, (show z < c x₂ from hx₂).le⟩
  refine ⟨x, huW ⟨hOu hx, hx.2⟩, ?_⟩
  rw [hxz]; exact mem_of_mem_nhds hV

/-- **At most one cluster value.** A function continuous on a set that is locally preconnected at
`b`, whose cluster values at `b` lie in a finite set, has at most one cluster value at `b`. -/
lemma eq_of_mapClusterPt {A : Set B} {c : B → ℝ} {b : B} (hc : ContinuousOn c A)
    (hA : ∀ U ∈ 𝓝 b, ∃ O ∈ 𝓝 b, O ∩ A ⊆ U ∧ IsPreconnected (O ∩ A)) (P : Finset ℝ)
    (hP : ∀ y, MapClusterPt y (𝓝[A] b) c → y ∈ P) {y₁ y₂ : ℝ}
    (h₁ : MapClusterPt y₁ (𝓝[A] b) c) (h₂ : MapClusterPt y₂ (𝓝[A] b) c) : y₁ = y₂ := by
  have key : ∀ a a', a < a' → MapClusterPt a (𝓝[A] b) c → MapClusterPt a' (𝓝[A] b) c →
      False := by
    intro a a' h ha ha'
    obtain ⟨z, hz, hzP⟩ := (Ioo_infinite h).exists_notMem_finset P
    exact hzP (hP z (mapClusterPt_of_isPreconnected hc hA ha ha' hz))
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  exacts [key _ _ h h₁ h₂, key _ _ h h₂ h₁]

end Cluster

namespace MeshJoin

variable {B : Type*} [TopologicalSpace B] {S S' : Type*} {σ : B → S} {σ' : B → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'}

/-! ### Limits of join cuts -/

section Generator

variable {K : Type*} {κ : B → K} {G : MeshFamily κ} (hG : IsGen F F' G)
include hG

/-- Along a stratum of either base inside a base join stratum, a join cut converges to a cut. -/
theorem IsGen.tendsto_piece (hL : G.HasSingularLimits) {R : Set B} (hR : IsSat κ R) {j : ℕ}
    (hj : ∀ b ∈ R, j < (jcut F F' b).card) {a : B} (ha : a ∈ R) {b : B}
    (hb : b ∈ closure (κ ⁻¹' {κ a})) :
    ∃ k < G.ncut (κ b), Tendsto (jcutAt F F' j) (𝓝[κ ⁻¹' {κ a}] b) (𝓝 (G.cut (κ b) k b)) := by
  have hsub : κ ⁻¹' {κ a} ⊆ R := fun x hx ↦ hR a x (hx : κ x = κ a).symm ha
  obtain ⟨i, hi, hfi⟩ := hG.exists_jcutAt_eq (hj a ha)
  obtain ⟨k, hk, ht⟩ := hL (κ a) i hi b hb
  exact ⟨k, hk, ht.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
    (hfi x hx (hj x (hsub hx))).symm)⟩

/-- **Join cuts converge into the cut set** of either family, along a base join stratum. -/
theorem IsGen.tendsto_nhdsSet (hL : G.HasSingularLimits) (hfin : (range κ).Finite) {R : Set B}
    (hR : IsSat κ R) {j : ℕ} (hj : ∀ b ∈ R, j < (jcut F F' b).card) (b : B) :
    Tendsto (jcutAt F F' j) (𝓝[R] b) (𝓝ˢ (↑(G.cutSet b) : Set ℝ)) := by
  have hRU : R = ⋃ v ∈ range κ, R ∩ κ ⁻¹' {v} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_range,
      exists_prop]
    exact ⟨fun hx ↦ ⟨κ x, ⟨x, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  rw [hRU, nhdsWithin_biUnion hfin, tendsto_iSup]
  intro v
  rw [tendsto_iSup]
  rintro ⟨a, rfl⟩
  by_cases ha : a ∈ R
  · have hsub : κ ⁻¹' {κ a} ⊆ R := fun x hx ↦ hR a x (hx : κ x = κ a).symm ha
    rw [inter_eq_right.2 hsub]
    by_cases hcl : b ∈ closure (κ ⁻¹' {κ a})
    · obtain ⟨k, hk, ht⟩ := hG.tendsto_piece hL hR hj ha hcl
      exact ht.mono_right (nhds_le_nhdsSet (G.mem_cutSet.2 ⟨k, hk, rfl⟩))
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact tendsto_bot
  · have : R ∩ κ ⁻¹' {κ a} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hx hxa ↦ ha (hR x a hxa hx)
    rw [this, nhdsWithin_empty]
    exact tendsto_bot

/-- **Cluster values of a join cut are cuts** of either family. -/
theorem IsGen.mem_cutSet_of_mapClusterPt (hL : G.HasSingularLimits) (hfin : (range κ).Finite)
    {R : Set B} (hR : IsSat κ R) {j : ℕ} (hj : ∀ b ∈ R, j < (jcut F F' b).card) {b : B} {y : ℝ}
    (h : MapClusterPt y (𝓝[R] b) (jcutAt F F' j)) : y ∈ G.cutSet b := by
  have hc : ClusterPt y (𝓝ˢ (↑(G.cutSet b) : Set ℝ)) :=
    ClusterPt.mono h (hG.tendsto_nhdsSet hL hfin hR hj b)
  by_contra hy
  have hd : Disjoint (𝓝ˢ (↑(G.cutSet b) : Set ℝ)) (𝓝 y) := by
    rw [disjoint_nhdsSet_nhds, (G.cutSet b).finite_toSet.isClosed.closure_eq]
    exact hy
  exact (show NeBot (𝓝 y ⊓ 𝓝ˢ (↑(G.cutSet b) : Set ℝ)) from hc).ne
    (by rw [inf_comm]; exact hd.eq_bot)

/-- **A join cut has a limit point in the total space** at every point of the closure of a base
join stratum. -/
theorem IsGen.exists_mem_closure (hL : G.HasSingularLimits) (hfin : (range κ).Finite)
    {R : Set B} (hR : IsSat κ R) {j : ℕ} (hj : ∀ b ∈ R, j < (jcut F F' b).card) {b : B}
    (hb : b ∈ closure R) :
    ∃ y ∈ G.supp b, (b, y) ∈ closure ((fun x ↦ (x, jcutAt F F' j x)) '' R) := by
  rw [closure_eq_biUnion hfin hR] at hb
  simp only [mem_iUnion, mem_inter_iff, mem_range, mem_image, exists_prop] at hb
  obtain ⟨_, ⟨-, a, ha, rfl⟩, hb⟩ := hb
  obtain ⟨k, hk, ht⟩ := hG.tendsto_piece hL hR hj ha hb
  have hsub : κ ⁻¹' {κ a} ⊆ R := fun x hx ↦ hR a x (hx : κ x = κ a).symm ha
  have : NeBot (𝓝[κ ⁻¹' {κ a}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  refine ⟨_, MeshFamily.cut_mem_supp hk, mem_closure_graph_of_mapClusterPt ?_⟩
  exact ht.mapClusterPt.mono (map_mono (nhdsWithin_mono _ hsub))

end Generator

/-! ### boundary-constructibility of the joined total stratification -/

section Frontier

variable (hs : ∀ b, F'.supp b = F.supp b)
include hs

lemma total_eq : F.total = F'.total := by
  ext p
  exact (Set.ext_iff.1 (hs p.1) p.2).symm

lemma τ₂_eq : τ₂ F F' = F'.tot ∘ Homeomorph.setCongr (total_eq hs) := rfl

/-- **The joined total stratification is boundary-constructible** (the join of finite
boundary-constructible stratifications, applied to the total stratifications, which are
boundary-constructible by Obs 4.34). -/
theorem isBoundaryConstructible_T (hB : F.IsBundle) (hL : F.HasSingularLimits)
    (hB' : F'.IsBundle) (hL' : F'.HasSingularLimits) (hfin : (range σ).Finite)
    (hfin' : (range σ').Finite) (hfc : IsBoundaryConstructible σ)
    (hfc' : IsBoundaryConstructible σ') : IsBoundaryConstructible (T F F') := by
  have h₂ : IsBoundaryConstructible (τ₂ F F') := by
    rw [τ₂_eq hs]
    exact (hB'.isBoundaryConstructible hL' hfc').comp_homeomorph _
  have hf₂ : (range (τ₂ F F')).Finite := by
    rw [τ₂_eq hs]
    exact (F'.finite_range_tot hfin').subset (range_comp_subset_range _ _)
  exact isBoundaryConstructible_join (hB.isBoundaryConstructible hL hfc) h₂
    (F.finite_range_tot hfin) hf₂

end Frontier

/-! ### Lemma 5.25 -/

section Bundle

variable (hs : ∀ b, F'.supp b = F.supp b)
  {hcut : ∀ l j, j < (jcut F F' l.out).card →
      ContinuousOn (jcutAt F F' j) (join σ σ' ⁻¹' {l})}
  {hlo : Continuous F.lo} {hhi : Continuous F.hi}
include hs

/-- The join strata, as subsets of `B × ℝ`, are the strata of the join family. -/
lemma image_T_eq (p : F.total) :
    ((↑) : F.total → B × ℝ) '' (T F F' ⁻¹' {T F F' p}) =
      ((↑) : (family F F' hs hcut hlo hhi).total → B × ℝ) ''
        ((family F F' hs hcut hlo hhi).tot ⁻¹' {(family F F' hs hcut hlo hhi).lab p.1}) := by
  have hm : ∀ {q : B × ℝ}, q ∈ (family F F' hs hcut hlo hhi).total ↔ q ∈ F.total :=
    mem_total_family hs
  ext q
  simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨hq, he⟩
    exact ⟨hm.2 hq, (T_eq_iff_family hs (p := ⟨q, hq⟩) (q := p)).1 he⟩
  · rintro ⟨hq, he⟩
    exact ⟨hm.1 hq, (T_eq_iff_family hs (p := ⟨q, hm.1 hq⟩) (q := p)).2 he⟩

/-- The total stratification of the join family is boundary-constructible. -/
theorem isBoundaryConstructible_tot_family (hfT : IsBoundaryConstructible (T F F')) :
    IsBoundaryConstructible (family F F' hs hcut hlo hhi).tot := by
  set J := family F F' hs hcut hlo hhi
  have hm : ∀ {q : B × ℝ}, q ∈ J.total ↔ q ∈ F.total := mem_total_family hs
  have hTJ : ∀ {p q : F.total}, T F F' p = T F F' q ↔ J.lab p.1 = J.lab q.1 :=
    T_eq_iff_family hs
  have hIm : ∀ p : F.total, ((↑) : F.total → B × ℝ) '' (T F F' ⁻¹' {T F F' p}) =
      ((↑) : J.total → B × ℝ) '' (J.tot ⁻¹' {J.lab p.1}) := image_T_eq hs
  rintro a v ⟨x, hx, hxv⟩ y hy
  have hne : (J.tot ⁻¹' {a}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hx
    exact hx
  obtain ⟨z, hz⟩ := hne
  set x' : F.total := ⟨x.1, hm.1 x.2⟩
  set y' : F.total := ⟨y.1, hm.1 y.2⟩
  set z' : F.total := ⟨z.1, hm.1 z.2⟩
  have hza : J.lab z'.1 = a := hz
  have hxy : T F F' y' = T F F' x' :=
    hTJ.2 ((show J.tot y = v from hy).trans (show J.tot x = v from hxv).symm)
  have hcm : ClosureMeets (T F F') (T F F' z') (T F F' x') := by
    refine ⟨x', ?_, rfl⟩
    rw [closure_subtype, hIm _, hza]
    exact closure_subtype.1 hx
  have := hfT _ _ hcm hxy
  rw [closure_subtype, hIm _, hza] at this
  exact closure_subtype.2 this

/-- **Join stability of 1-mesh bundles** (DD Lemma 5.25): over a unibranch base join, the join
of two 1-mesh bundles with singular limits and the same support, over finite boundary-constructible
bases, is a 1-mesh bundle. -/
theorem isBundle_family (hU : IsUnibranch (join σ σ')) (hB : F.IsBundle)
    (hL : F.HasSingularLimits) (hB' : F'.IsBundle) (hL' : F'.HasSingularLimits)
    (hfin : (range σ).Finite) (hfin' : (range σ').Finite) (hfc : IsBoundaryConstructible σ)
    (hfc' : IsBoundaryConstructible σ') : (family F F' hs hcut hlo hhi).IsBundle := by
  set J := family F F' hs hcut hlo hhi
  have hm : ∀ {q : B × ℝ}, q ∈ J.total ↔ q ∈ F.total := mem_total_family hs
  have hTJ : ∀ {p q : F.total}, T F F' p = T F F' q ↔ J.lab p.1 = J.lab q.1 :=
    T_eq_iff_family hs
  have hIm : ∀ p : F.total, ((↑) : F.total → B × ℝ) '' (T F F' ⁻¹' {T F F' p}) =
      ((↑) : J.total → B × ℝ) '' (J.tot ⁻¹' {J.lab p.1}) := image_T_eq hs
  have hfT := isBoundaryConstructible_T hs hB hL hB' hL' hfin hfin' hfc hfc'
  have hfJ : IsBoundaryConstructible J.tot := isBoundaryConstructible_tot_family hs hfT
  refine ⟨hlo, hhi, ?_⟩
  intro r s hrs p hpr hsing
  obtain ⟨j, hj, hpj⟩ := hsing
  have hpt : J.tot p = (r, 2 * j + 1) := Prod.ext hpr hpj
  rw [show (J.tot p).1 = r from hpr] at hj
  set R := join σ σ' ⁻¹' {r}
  set c := jcutAt F F' j
  set Γ := (fun x ↦ (x, c x)) '' R
  have hΓ : ((↑) : J.total → B × ℝ) '' (J.tot ⁻¹' {(r, 2 * j + 1)}) = Γ := J.image_sheet hj
  have hRσ : IsSat σ R := fun x y hxy hx ↦ ((join_eq_of_left hxy).symm.trans hx :)
  have hRσ' : IsSat σ' R := fun x y hxy hx ↦ ((join_eq_of_right hxy).symm.trans hx :)
  have hjR : ∀ b ∈ R, j < (jcut F F' b).card := fun b hb ↦ by
    rw [card_jcut_eq hs (show join σ σ' b = join σ σ' r.out from
      (hb : join σ σ' b = r).trans (Quotient.out_eq r).symm)]
    exact hj
  have hcR : ContinuousOn c R := J.continuousOn_cut r j hj
  -- the closure of the sheet meets each fibre in at most one point
  have huniq : ∀ {b y y'}, (b, y) ∈ closure Γ → (b, y') ∈ closure Γ → y = y' := by
    intro b y y' hy hy'
    have hb : b ∈ closure R := by
      have := map_mem_closure continuous_fst hy (t := R) (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      exact this
    exact eq_of_mapClusterPt hcR (hU.exists_nhds r b hb) (F.cutSet b)
      (fun z hz ↦ (isGen_left F F').mem_cutSet_of_mapClusterPt hL hfin hRσ hjR hz)
      (mapClusterPt_of_mem_closure_graph hy) (mapClusterPt_of_mem_closure_graph hy')
  -- the closure of the sheet meets only singular join strata
  have hsingcl : ∀ q : F.total, q.1 ∈ closure Γ → q.1.2 ∈ jcut F F' q.1.1 := by
    intro q hq
    set p' : F.total := ⟨p.1, hm.1 p.2⟩
    have hΓT : ((↑) : F.total → B × ℝ) '' (T F F' ⁻¹' {T F F' p'}) = Γ := by
      rw [hIm _]
      exact (show J.lab p'.1 = (r, 2 * j + 1) from hpt) ▸ hΓ
    have hcm : ClosureMeets (T F F') (T F F' p') (T F F' q) := by
      refine ⟨q, ?_, rfl⟩
      rw [closure_subtype, hΓT]
      exact hq
    refine mem_jcut_iff.2 ⟨q.2, fun x hx ↦ ?_⟩
    have hx' := closure_subtype.1 (hfT _ _ hcm hx)
    rw [hΓT] at hx'
    have hcl := mapClusterPt_of_mem_closure_graph (b := x.1.1) (y := x.1.2) hx'
    exact ⟨(isGen_left F F').mem_cutSet_of_mapClusterPt hL hfin hRσ hjR hcl,
      (isGen_right hs).mem_cutSet_of_mapClusterPt hL' hfin' hRσ' hjR hcl⟩
  -- the limit sheet is constant along base join strata
  have hconst : ∀ q q' : F.total, q.1 ∈ closure Γ → q'.1 ∈ closure Γ →
      join σ σ' q.1.1 = join σ σ' q'.1.1 → J.lab q.1 = J.lab q'.1 := by
    intro q q' hq hq' hρ
    have hqc : q.1.2 ∈ J.cutSet q.1.1 := by rw [cutSet_family]; exact hsingcl q hq
    obtain ⟨k, hk, hkq⟩ := J.mem_cutSet.1 hqc
    have hk' : k < J.ncut (join σ σ' q'.1.1) := hρ ▸ hk
    have hxm : (q'.1.1, J.cut (join σ σ' q'.1.1) k q'.1.1) ∈ F.total :=
      hm.1 (J.cut_mem_supp hk')
    set x : F.total := ⟨_, hxm⟩
    have hlq : J.lab q.1 = (join σ σ' q.1.1, 2 * k + 1) := by
      refine Prod.ext rfl ?_
      show J.height q.1.1 q.1.2 = _
      rw [← hkq]; exact MeshFamily.height_cut hk
    have hlx : J.lab x.1 = J.lab q.1 := by
      rw [hlq]
      refine Prod.ext hρ.symm ?_
      show J.height q'.1.1 (J.cut (join σ σ' q'.1.1) k q'.1.1) = _
      exact MeshFamily.height_cut hk'
    -- `x` lies in the join stratum of `q`, hence in the closure of the sheet
    have hcm : ClosureMeets (T F F') (T F F' ⟨p.1, hm.1 p.2⟩) (T F F' q) := by
      refine ⟨q, ?_, rfl⟩
      rw [closure_subtype, hIm _]
      exact (show J.lab p.1 = (r, 2 * j + 1) from hpt) ▸ hΓ ▸ hq
    have hxT : T F F' x = T F F' q := hTJ.2 hlx
    have hx := closure_subtype.1 (hfT _ _ hcm hxT)
    rw [hIm _,
      show J.lab p.1 = (r, 2 * j + 1) from hpt, hΓ] at hx
    have hy := huniq hq' hx
    rw [← hlx]
    exact Prod.ext rfl (congrArg (J.height q'.1.1) hy.symm)
  -- the closure of `R` contains the target stratum
  have hSR : join σ σ' ⁻¹' {s} ⊆ closure R :=
    (show IsBoundaryConstructible (join σ σ') from hU.frontier).entr_subset hrs
  obtain ⟨b, hbs⟩ := entr_nonempty hrs ⟨p.1.1, hpr⟩
  obtain ⟨y, hyF, hyΓ⟩ := (isGen_left F F').exists_mem_closure hL hfin hRσ hjR (hSR hbs)
  set q₀ : F.total := ⟨(b, y), hyF⟩
  have hq₀J : (b, y) ∈ J.total := hm.2 hyF
  refine ⟨J.lab (b, y), ⟨hbs, ?_, ?_⟩, ?_⟩
  · refine ReflTransGen.single ⟨⟨(b, y), hq₀J⟩, ?_, rfl⟩
    rw [closure_subtype, hpt, hΓ]
    exact hyΓ
  · have := (J.isSing_tot_iff ⟨(b, y), hq₀J⟩).2 (by rw [cutSet_family]; exact hsingcl q₀ hyΓ)
    exact this
  · intro v hv hpv
    obtain ⟨q, hq⟩ := entr_nonempty hpv ⟨p, rfl⟩
    have hqΓ : q.1 ∈ closure Γ := by
      have := closure_subtype.1 (hfJ.entr_subset hpv hq)
      rwa [hpt, hΓ] at this
    have hqv : J.tot q = v := hq
    rw [← hqv]
    exact hconst ⟨q.1, hm.1 q.2⟩ q₀ hqΓ hyΓ
      ((show (J.tot q).1 = join σ σ' q.1.1 from rfl).symm.trans (hqv ▸ hv) |>.trans hbs.symm)

end Bundle

/-! ### The join bundle -/

section JoinBundle

variable (hs : ∀ b, F'.supp b = F.supp b) (hB : F.IsBundle) (hL : F.HasSingularLimits)
  (hB' : F'.IsBundle) (hL' : F'.HasSingularLimits) (hfin : (range σ).Finite)
  (hfin' : (range σ').Finite) (hfc : IsBoundaryConstructible σ)
  (hfc' : IsBoundaryConstructible σ') (hanti : IsEntrAntisymm σ)

/-- **Join stability of 1-mesh bundles** (DD Lemma 5.25), over a unibranch base join. -/
theorem isBundle_bundleFamily (hU : IsUnibranch (join σ σ')) :
    (bundleFamily hs hB hL hB' hL' hfin hfin' hfc hfc' hanti).IsBundle :=
  isBundle_family hs hU hB hL hB' hL' hfin hfin' hfc hfc'

/-- **Join stability of 1-mesh bundles** (DD Lemma 5.25), over a regular cell base join. -/
theorem isBundle_bundleFamily_of_isCellular (hC : IsCellular (join σ σ')) :
    (bundleFamily hs hB hL hB' hL' hfin hfin' hfc hfc' hanti).IsBundle :=
  isBundle_bundleFamily hs hB hL hB' hL' hfin hfin' hfc hfc' hanti hC.isUnibranch

/-- Over a unibranch base join, the join bundle has singular limits. -/
theorem hasSingularLimits_bundleFamily (hU : IsUnibranch (join σ σ')) :
    (bundleFamily hs hB hL hB' hL' hfin hfin' hfc hfc' hanti).HasSingularLimits :=
  (isBundle_bundleFamily hs hB hL hB' hL' hfin hfin' hfc hfc' hanti
    hU).hasSingularLimits_of_isUnibranch hU

end JoinBundle

end MeshJoin

end FCT.Mesh
