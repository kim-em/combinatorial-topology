module

public import FCT.Mesh.Limits

/-!
# Pullbacks of 1-mesh bundles

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Constr 4.1.57 (pullbacks of 1-mesh
bundles); `docs/ReferenceResults.md` row DD14.  A stratified map of bases is a continuous map
`G : B' → B` covering a map of strata `g` (`σ ∘ G = g ∘ σ'`).  The pullback family
(`MeshFamily.pullback`) has the fibre of `F` over `G b'` at `b'`.  Its total space maps to that of
`F` by `G × id`, which carries sheets to sheets with the same height (`tot_pullbackMap`).

**`MeshFamily.IsBundle.pullback`**: the pullback of a 1-mesh bundle with singular limits is a
1-mesh bundle with singular limits.  Lifts in the pullback exist because singular limits pull
back (`HasSingularLimits.pullback`, then `HasSingularLimits.exists_sing_lift`).  They are unique
and singular because formal entrance paths push forward along `G × id` (`Entr.map`), where `F`'s
lifts are unique.  In particular **closed** 1-mesh bundles pull back to closed 1-mesh bundles
(`IsClosedBundle.pullback`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

/-- Formal entrance paths push forward along maps of stratified spaces. -/
lemma ClosureMeets.map {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {τ : X → I}
    {τ' : Y → J} {φ : X → Y} (hφ : Continuous φ) {ψ : I → J} (hc : ∀ x, τ' (φ x) = ψ (τ x))
    {a c : I} (h : ClosureMeets τ a c) : ClosureMeets τ' (ψ a) (ψ c) := by
  obtain ⟨x, hx, hxc⟩ := h
  refine ⟨φ x, map_mem_closure hφ hx fun y hy ↦ ?_, ?_⟩
  · simp only [mem_preimage, mem_singleton_iff] at hy ⊢; rw [hc, hy]
  · simp only [mem_preimage, mem_singleton_iff] at hxc ⊢; rw [hc, hxc]

lemma Entr.map {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {τ : X → I}
    {τ' : Y → J} {φ : X → Y} (hφ : Continuous φ) {ψ : I → J} (hc : ∀ x, τ' (φ x) = ψ (τ x))
    {a c : I} (h : Entr τ a c) : Entr τ' (ψ a) (ψ c) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hbc.map hφ hc)

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}
  {B' : Type*} [TopologicalSpace B'] {S' : Type*} {σ' : B' → S'}

namespace MeshFamily

variable (F : MeshFamily σ) {G : B' → B} (hG : Continuous G) {g : S' → S}
  (hσ : ∀ b', σ (G b') = g (σ' b'))

/-- **The pullback of a family of 1-meshes** along a stratified map (DD Constr 4.1.57). -/
def pullback : MeshFamily σ' where
  lo b' := F.lo (G b')
  hi b' := F.hi (G b')
  loClosed s' := F.loClosed (g s')
  hiClosed s' := F.hiClosed (g s')
  ncut s' := F.ncut (g s')
  cut s' i b' := F.cut (g s') i (G b')
  lo_le_hi _ := F.lo_le_hi _
  closed_of_eq b' h := hσ b' ▸ F.closed_of_eq _ h
  cut_lt b' i j hij hj := by
    have := F.cut_lt (G b') hij (by rwa [hσ])
    rwa [hσ] at this
  cut_mem b' i hi := by
    have := F.cut_mem (G b') (i := i) (by rwa [hσ])
    rwa [hσ] at this
  lo_cut b' h := by
    have := F.lo_cut (G b') (by rwa [hσ])
    rwa [hσ] at this
  hi_cut b' h := by
    have := F.hi_cut (G b') (by rwa [hσ])
    rwa [hσ] at this
  continuousOn_lo s' := (F.continuousOn_lo (g s')).comp hG.continuousOn fun b' hb' ↦ by
    simp only [mem_preimage, mem_singleton_iff] at hb' ⊢; rw [hσ, hb']
  continuousOn_hi s' := (F.continuousOn_hi (g s')).comp hG.continuousOn fun b' hb' ↦ by
    simp only [mem_preimage, mem_singleton_iff] at hb' ⊢; rw [hσ, hb']
  continuousOn_cut s' i hi := (F.continuousOn_cut (g s') i hi).comp hG.continuousOn
    fun b' hb' ↦ by simp only [mem_preimage, mem_singleton_iff] at hb' ⊢; rw [hσ, hb']

variable {F hG hσ}

lemma mem_supp_pullback {b' : B'} {y : ℝ} : y ∈ (F.pullback hG hσ).supp b' ↔ y ∈ F.supp (G b') := by
  simp only [supp, pullback, mem_ofPred_eq, hσ]

lemma cutSet_pullback (b' : B') : (F.pullback hG hσ).cutSet b' = F.cutSet (G b') := by
  simp only [cutSet, pullback, hσ]

lemma height_pullback (b' : B') (y : ℝ) : (F.pullback hG hσ).height b' y = F.height (G b') y := by
  simp only [height, below, cutSet_pullback]
  simp only [pullback, hσ]
  rfl

/-- The map of total spaces `G × id`. -/
def pullbackMap : (F.pullback hG hσ).total → F.total :=
  fun p ↦ ⟨(G p.1.1, p.1.2), (mem_supp_pullback (F := F) (hG := hG) (hσ := hσ)).1 p.2⟩

lemma continuous_pullbackMap : Continuous (pullbackMap (F := F) (hG := hG) (hσ := hσ)) := by
  unfold pullbackMap
  exact ((hG.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

/-- The map of total spaces carries each sheet to the sheet over the image stratum at the same
height. -/
lemma tot_pullbackMap (p : (F.pullback hG hσ).total) :
    F.tot (pullbackMap p) = (g ((F.pullback hG hσ).tot p).1, ((F.pullback hG hσ).tot p).2) := by
  simp only [tot, pullbackMap, height_pullback, hσ]

variable (F hG hσ)

/-- Singular limits pull back. -/
theorem HasSingularLimits.pullback (hL : F.HasSingularLimits) :
    (F.pullback hG hσ).HasSingularLimits := by
  intro r' i hi b' hb'
  have hmaps : MapsTo G (σ' ⁻¹' {r'}) (σ ⁻¹' {g r'}) := fun x hx ↦ by
    simp only [mem_preimage, mem_singleton_iff] at hx ⊢; rw [hσ, hx]
  obtain ⟨j, hj, hlim⟩ := hL (g r') i hi (G b') (map_mem_closure hG hb' hmaps)
  refine ⟨j, by show j < F.ncut (g (σ' b')); rw [← hσ]; exact hj, ?_⟩
  have hGt : Tendsto G (𝓝[σ' ⁻¹' {r'}] b') (𝓝[σ ⁻¹' {g r'}] (G b')) :=
    hG.continuousWithinAt.tendsto_nhdsWithin hmaps
  have := hlim.comp hGt
  rw [hσ] at this
  exact this

/-- **Pullbacks of 1-mesh bundles** (DD Constr 4.1.57): the pullback of a 1-mesh bundle with
singular limits along a stratified map is a 1-mesh bundle with singular limits. -/
theorem IsBundle.pullback (hF : F.IsBundle) (hL : F.HasSingularLimits) :
    (F.pullback hG hσ).IsBundle ∧ (F.pullback hG hσ).HasSingularLimits := by
  have hL' := hL.pullback F hG hσ
  refine ⟨⟨hF.continuous_lo.comp hG, hF.continuous_hi.comp hG, ?_⟩, hL'⟩
  intro r' s' hrs p hp hsing
  obtain ⟨j, hj, hentr⟩ := hL'.exists_sing_lift hrs p hp hsing
  refine ⟨(s', 2 * j + 1), ⟨rfl, hentr, j, hj, rfl⟩, fun v hv hpv ↦ ?_⟩
  -- push both lifts forward to `F`
  have hc : ∀ q, F.tot (pullbackMap q) =
      (fun t : S' × ℕ ↦ (g t.1, t.2)) ((F.pullback hG hσ).tot q) :=
    tot_pullbackMap
  have hbase : Entr σ (g r') (g s') :=
    Entr.map (ψ := g) hG (fun b' ↦ hσ b') hrs
  have hsingF : F.IsSing (F.tot (pullbackMap p)) := by
    rw [hc]; exact hsing
  obtain ⟨u, -, huniq⟩ := hF.constructible (g r') (g s') hbase (pullbackMap p)
    (by simp [pullbackMap, hσ, hp]) hsingF
  have e₁ := Entr.map (ψ := fun t : S' × ℕ ↦ (g t.1, t.2)) continuous_pullbackMap hc hpv
  have e₂ := Entr.map (ψ := fun t : S' × ℕ ↦ (g t.1, t.2)) continuous_pullbackMap hc hentr
  have h₁ := huniq _ (show g v.1 = g s' by rw [hv]) (by rw [hc p]; exact e₁)
  have h₂ := huniq _ rfl (by rw [hc p]; exact e₂)
  have h₃ := h₁.trans h₂.symm
  simp only [hv, Prod.mk.injEq, true_and] at h₃
  exact Prod.ext hv h₃

/-- **Closed 1-mesh bundles pull back to closed 1-mesh bundles.** -/
theorem IsClosedBundle.pullback (hF : F.IsClosedBundle) : (F.pullback hG hσ).IsClosedBundle :=
  ⟨(hF.1.pullback F hG hσ hF.hasSingularLimits).1, fun b' ↦ by
    simpa [MeshFamily.pullback, hσ] using hF.2 (G b')⟩

end MeshFamily

end FCT.Mesh
