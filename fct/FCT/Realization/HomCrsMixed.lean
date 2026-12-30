module

public import FCT.Realization.LCTotals

/-!
# Weak faithfulness on mesh coarsenings of mixed meshes

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Rmk 4.101 and Prop 4.82 for
coarsenings of meshes of any end types. Over a homeomorphism of bases, a map of 1-mesh bundles
that is strictly increasing and surjective on fibres is a homeomorphism of total spaces, whatever
the end types of the source fibres: near an interior height of a fibre the image is bracketed by
the images of two nearby heights, as for open bundles (`MeshFamily.Hom.isOpenMap_of_fib`), and near
a closed end it is bracketed by the continuous framing bound. So the contraction of the fibres of
`ETrs` by the lift method stays among mesh coarsenings for mixed meshes too, under the hypotheses
of the lift method (locally compact stage totals of the source, `MeshTower.HasLCTotals`).

* `MeshFamily.mem_total_of_lt`, `MeshFamily.Hom.continuousAt_htAt_of_lt`,
  `MeshFamily.Hom.eventually_sub_lt_of_fib`, `MeshFamily.Hom.eventually_lt_add_of_fib`.
* **`MeshFamily.Hom.isOpenMap_of_fib_bundle`**, **`MeshFamily.Hom.exists_homeomorph_of_fib_bundle`**:
  out of any 1-mesh bundle.
* **`MeshTower.Hom.isCoarsening_of_isFibBij_bundle`**: out of a mesh bundle tower, over a
  homeomorphism of bases, a map bijective on fibres is a mesh coarsening.
* **`MeshTower.nonempty_homotopyRel_crsMshFib_lc`**, **`MeshTower.contractibleSpace_crsMshFib_lc`**.
* `n`-meshes: **`NMesh.contractibleSpace_crsMshFib_mixed`**,
  **`NMesh.contractibleSpace_crsMshFib_mixed_full`**, `NMesh.CrsTrussHomMixed`,
  `NMesh.etrsCrsMshMapMixed`, `NMesh.etrsCrsMshMapMixed_homotopyEquiv`,
  `NMesh.zerothHomotopyCrsMixedEquiv`, `NMesh.subsingleton_homotopyGroup_crs_mixed`, the
  statement `NMesh.CrsWeakEquivMixed` with **`NMesh.crsWeakEquivMixed`**,
  **`NMesh.crsWeakEquivMixed_of_allRegEndsMono`** and **`NMesh.crsWeakEquivMixed_one`**, bundled as
  `MeshCrsWeakEquivMixed` / **`meshCrsWeakEquivMixed`**, `MeshCrsWeakEquivMixedMono` /
  **`meshCrsWeakEquivMixedMono`** and `MeshCrsWeakEquivOne` / **`meshCrsWeakEquivOne`**.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Maps bijective on fibres out of bundles are homeomorphisms -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f : StratMap σ σ'}

/-- Heights strictly between the framing bounds lie in the total space. -/
lemma mem_total_of_lt {b : B} {y : ℝ} (h₁ : F.lo b < y) (h₂ : y < F.hi b) : (b, y) ∈ F.total :=
  ⟨Or.inl h₁, Or.inl h₂⟩

/-- Out of a 1-mesh bundle, the image height of a fixed height is continuous at every point of the
base over which that height lies strictly between the framing bounds. -/
lemma Hom.continuousAt_htAt_of_lt (hF : F.IsBundle) (c : Hom F F' f) {y : ℝ} {b : B}
    (h : F.lo b < y ∧ y < F.hi b) : ContinuousAt (c.htAt y) b := by
  set W : Set B := {b | F.lo b < y ∧ y < F.hi b}
  have hW : IsOpen W :=
    (isOpen_lt hF.continuous_lo continuous_const).inter
      (isOpen_lt continuous_const hF.continuous_hi)
  have hmem : ∀ b ∈ W, (b, y) ∈ F.total := fun b hb ↦ mem_total_of_lt hb.1 hb.2
  refine ContinuousOn.continuousAt ?_ (hW.mem_nhds h)
  rw [continuousOn_iff_continuous_domRestrict]
  have he : W.domRestrict (c.htAt y) = fun z : W ↦ (c.toFun ⟨(z.1, y), hmem z.1 z.2⟩).1.2 :=
    funext fun z ↦ c.htAt_eq (hmem z.1 z.2)
  rw [he]
  exact continuous_snd.comp (continuous_subtypeVal.comp (c.continuous.comp
    ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _)))

/-- **Lower bracket.** Out of a 1-mesh bundle, over a homeomorphism of bases, for a map strictly
increasing on fibres, the preimages of points near the image of `p` lie above `p` minus `ε`: by the
image of a slightly lower height if `p` is above the lower framing bound, and by the continuity of
the lower framing bound if `p` is on it. -/
lemma Hom.eventually_sub_lt_of_fib (hF : F.IsBundle) (c : Hom F F' f) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (hm : c.FibStrictMono) (p : F.total) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (c.toFun p), ∀ p' : F.total, p'.1.1 = e.symm q.1.1 → c.toFun p' = q →
      p.1.2 - ε < p'.1.2 := by
  have hπ : Continuous fun q : F'.total ↦ e.symm q.1.1 :=
    e.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  have hπp : e.symm (c.toFun p).1.1 = p.1.1 := by rw [c.fst, ← he, e.symm_apply_apply]
  have hπt : Tendsto (fun q : F'.total ↦ e.symm q.1.1) (𝓝 (c.toFun p)) (𝓝 p.1.1) :=
    hπp ▸ hπ.continuousAt
  rcases (F.lo_le_of_mem p.2).lt_or_eq with hlt | heq
  · set δ := min (ε / 2) ((p.1.2 - F.lo p.1.1) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδ₁ : δ ≤ (p.1.2 - F.lo p.1.1) / 2 := min_le_right _ _
    have hW : F.lo p.1.1 < p.1.2 - δ ∧ p.1.2 - δ < F.hi p.1.1 :=
      ⟨by linarith, by linarith [F.le_hi_of_mem p.2]⟩
    have hm₁ : (p.1.1, p.1.2 - δ) ∈ F.total := mem_total_of_lt hW.1 hW.2
    have hc₁ : ContinuousAt (fun q : F'.total ↦ c.htAt (p.1.2 - δ) (e.symm q.1.1)) (c.toFun p) :=
      ContinuousAt.comp (g := c.htAt (p.1.2 - δ)) (hπp ▸ c.continuousAt_htAt_of_lt hF hW)
        hπ.continuousAt
    have hsnd : ContinuousAt (fun q : F'.total ↦ q.1.2) (c.toFun p) :=
      (continuous_snd.comp continuous_subtypeVal).continuousAt
    have hl₁ : c.htAt (p.1.2 - δ) (e.symm (c.toFun p).1.1) < (c.toFun p).1.2 := by
      rw [hπp, c.htAt_eq hm₁]
      exact hm _ p rfl (by change p.1.2 - δ < p.1.2; linarith)
    have hW₁ : ∀ᶠ b in 𝓝 p.1.1, F.lo b < p.1.2 - δ ∧ p.1.2 - δ < F.hi b :=
      ((isOpen_lt hF.continuous_lo continuous_const).inter
        (isOpen_lt continuous_const hF.continuous_hi)).mem_nhds hW
    filter_upwards [hπt.eventually hW₁, hc₁.eventually_lt hsnd hl₁] with q hq h₁ p' hp'b hp'q
    have hn₁ : (e.symm q.1.1, p.1.2 - δ) ∈ F.total := mem_total_of_lt hq.1 hq.2
    by_contra hle
    have := c.mono p' ⟨_, hn₁⟩ hp'b (by change p'.1.2 ≤ p.1.2 - δ; linarith)
    rw [hp'q, ← c.htAt_eq hn₁] at this
    exact absurd h₁ (not_lt.2 this)
  · have hlo : ContinuousAt (fun q : F'.total ↦ F.lo (e.symm q.1.1)) (c.toFun p) :=
      (hF.continuous_lo.comp hπ).continuousAt
    have hl : p.1.2 - ε < F.lo (e.symm (c.toFun p).1.1) := by rw [hπp, heq]; linarith
    filter_upwards [continuousAt_const.eventually_lt hlo hl] with q hq p' hp'b _
    have := F.lo_le_of_mem p'.2
    rw [hp'b] at this
    linarith

/-- **Upper bracket.** Out of a 1-mesh bundle, over a homeomorphism of bases, for a map strictly
increasing on fibres, the preimages of points near the image of `p` lie below `p` plus `ε`. -/
lemma Hom.eventually_lt_add_of_fib (hF : F.IsBundle) (c : Hom F F' f) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (hm : c.FibStrictMono) (p : F.total) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (c.toFun p), ∀ p' : F.total, p'.1.1 = e.symm q.1.1 → c.toFun p' = q →
      p'.1.2 < p.1.2 + ε := by
  have hπ : Continuous fun q : F'.total ↦ e.symm q.1.1 :=
    e.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  have hπp : e.symm (c.toFun p).1.1 = p.1.1 := by rw [c.fst, ← he, e.symm_apply_apply]
  have hπt : Tendsto (fun q : F'.total ↦ e.symm q.1.1) (𝓝 (c.toFun p)) (𝓝 p.1.1) :=
    hπp ▸ hπ.continuousAt
  rcases (F.le_hi_of_mem p.2).lt_or_eq with hlt | heq
  · set δ := min (ε / 2) ((F.hi p.1.1 - p.1.2) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδ₂ : δ ≤ (F.hi p.1.1 - p.1.2) / 2 := min_le_right _ _
    have hW : F.lo p.1.1 < p.1.2 + δ ∧ p.1.2 + δ < F.hi p.1.1 :=
      ⟨by linarith [F.lo_le_of_mem p.2], by linarith⟩
    have hm₂ : (p.1.1, p.1.2 + δ) ∈ F.total := mem_total_of_lt hW.1 hW.2
    have hc₂ : ContinuousAt (fun q : F'.total ↦ c.htAt (p.1.2 + δ) (e.symm q.1.1)) (c.toFun p) :=
      ContinuousAt.comp (g := c.htAt (p.1.2 + δ)) (hπp ▸ c.continuousAt_htAt_of_lt hF hW)
        hπ.continuousAt
    have hsnd : ContinuousAt (fun q : F'.total ↦ q.1.2) (c.toFun p) :=
      (continuous_snd.comp continuous_subtypeVal).continuousAt
    have hl₂ : (c.toFun p).1.2 < c.htAt (p.1.2 + δ) (e.symm (c.toFun p).1.1) := by
      rw [hπp, c.htAt_eq hm₂]
      exact hm p _ rfl (by change p.1.2 < p.1.2 + δ; linarith)
    have hW₂ : ∀ᶠ b in 𝓝 p.1.1, F.lo b < p.1.2 + δ ∧ p.1.2 + δ < F.hi b :=
      ((isOpen_lt hF.continuous_lo continuous_const).inter
        (isOpen_lt continuous_const hF.continuous_hi)).mem_nhds hW
    filter_upwards [hπt.eventually hW₂, hsnd.eventually_lt hc₂ hl₂] with q hq h₂ p' hp'b hp'q
    have hn₂ : (e.symm q.1.1, p.1.2 + δ) ∈ F.total := mem_total_of_lt hq.1 hq.2
    by_contra hle
    have := c.mono ⟨_, hn₂⟩ p' hp'b.symm (by change p.1.2 + δ ≤ p'.1.2; linarith)
    rw [hp'q, ← c.htAt_eq hn₂] at this
    exact absurd h₂ (not_lt.2 this)
  · have hhi : ContinuousAt (fun q : F'.total ↦ F.hi (e.symm q.1.1)) (c.toFun p) :=
      (hF.continuous_hi.comp hπ).continuousAt
    have hl : F.hi (e.symm (c.toFun p).1.1) < p.1.2 + ε := by rw [hπp, ← heq]; linarith
    filter_upwards [hhi.eventually_lt continuousAt_const hl] with q hq p' hp'b _
    have := F.le_hi_of_mem p'.2
    rw [hp'b] at this
    linarith

/-- **Out of a 1-mesh bundle, over a homeomorphism of bases, a map strictly increasing and
surjective on fibres is open**, whatever the end types of the fibres. -/
theorem Hom.isOpenMap_of_fib_bundle (hF : F.IsBundle) (c : Hom F F' f) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (hm : c.FibStrictMono) (hs : c.FibSurj) : IsOpenMap c.toFun := by
  refine IsOpenMap.of_nhds_le fun p s hsp ↦ ?_
  change c.toFun ⁻¹' s ∈ 𝓝 p at hsp
  rw [nhds_subtype, mem_comap] at hsp
  obtain ⟨t, ht, hts⟩ := hsp
  rw [show p.1 = (p.1.1, p.1.2) from rfl, nhds_prod_eq] at ht
  obtain ⟨U, hU, Y, hY, hUY⟩ := mem_prod_iff.1 ht
  obtain ⟨ε, hε, hεY⟩ := Metric.mem_nhds_iff.1 hY
  have hπ : Continuous fun q : F'.total ↦ e.symm q.1.1 :=
    e.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  have hπp : e.symm (c.toFun p).1.1 = p.1.1 := by rw [c.fst, ← he, e.symm_apply_apply]
  have hπt : Tendsto (fun q : F'.total ↦ e.symm q.1.1) (𝓝 (c.toFun p)) (𝓝 p.1.1) :=
    hπp ▸ hπ.continuousAt
  filter_upwards [hπt.eventually hU, c.eventually_sub_lt_of_fib hF e he hm p hε,
    c.eventually_lt_add_of_fib hF e he hm p hε] with q hqU h₁ h₂
  have hqb : q.1.1 = f.toFun (e.symm q.1.1) := by rw [← he]; exact (e.apply_symm_apply _).symm
  obtain ⟨p', hp'b, hp'q⟩ := hs (e.symm q.1.1) q hqb
  have l := h₁ p' hp'b hp'q
  have r := h₂ p' hp'b hp'q
  have hp's : p' ∈ c.toFun ⁻¹' s := hts (hUY ⟨hp'b ▸ hqU, hεY (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩)
  rw [← hp'q]
  exact hp's

/-- **Out of a 1-mesh bundle, over a homeomorphism of bases, a map strictly increasing and
surjective on fibres is a homeomorphism of total spaces**, whatever the end types of the
fibres. -/
theorem Hom.exists_homeomorph_of_fib_bundle (hF : F.IsBundle) (c : Hom F F' f) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (hm : c.FibStrictMono) (hs : c.FibSurj) :
    ∃ e' : F.total ≃ₜ F'.total, ∀ z, e' z = c.toFun z := by
  have hbij : Function.Bijective c.toFun := by
    refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
    · have hb : p.1.1 = q.1.1 := e.injective (by rw [he, he, ← c.fst, ← c.fst, hpq])
      rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
      · exact absurd (congrArg (fun r ↦ r.1.2) hpq) (ne_of_lt (hm p q hb hlt))
      · exact Subtype.ext (Prod.ext hb heq)
      · exact absurd (congrArg (fun r ↦ r.1.2) hpq) (ne_of_gt (hm q p hb.symm hgt))
    · obtain ⟨p, -, hp⟩ := hs (e.symm q.1.1) q (by rw [← he, e.apply_symm_apply])
      exact ⟨p, hp⟩
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen c.continuous
    (c.isOpenMap_of_fib_bundle hF e he hm hs), fun _ ↦ rfl⟩

end MeshFamily

namespace MeshTower

/-- **Out of a mesh bundle tower, over a homeomorphism of bases, a map bijective on fibres is a
mesh coarsening**, whatever the end types of the fibres. -/
theorem Hom.isCoarsening_of_isFibBij_bundle : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.IsBundleTower →
    {f : StratMap σ σ'} → (h : T.Hom T' f) → (e : B ≃ₜ B') → (∀ b, e b = f.toFun b) →
    h.IsFibBij → h.IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, _, ⟨c, h⟩, e, he,
    ⟨hsm, hsu, hh⟩ => by
    obtain ⟨e', he'⟩ := c.exists_homeomorph_of_fib_bundle hF e he hsm hsu
    exact ⟨⟨e', he'⟩, Hom.isCoarsening_of_isFibBij_bundle hT h e' he' hh⟩

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **The fibres of the entrance path truss functor on mesh coarsenings out of mesh bundle towers
with locally compact stage totals contract onto each of their points, fixing that point** (DD
Rmk 4.101, with Prop 4.99 and the based form of Prop 4.102), over a homeomorphism of bases, when
the source has partial cellular models of its bases by lower sets and the target is a mesh bundle
tower with singular limits. The contraction of `MeshTower.exists_liftP_rel` stays among maps
bijective on fibres, hence among mesh coarsenings (`Hom.isCoarsening_of_isFibBij_bundle`). -/
theorem nonempty_homotopyRel_crsMshFib_lc (hT : T.IsBundleTower) (hLC : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) :
    ∀ x₀ : CrsMshFib hTf hT'f c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := CrsMshFib hTf hT'f c
  intro x₀
  have hfi : Function.Injective f.toFun := fun a b hab ↦ e.injective (by rw [he, he, hab])
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsCrsMsh_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous_lc hLC wit hcont
  have hfc : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hfc' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, hHB, -⟩ := exists_liftP_rel hC hB' hL' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hfc (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hcr : ∀ p, (H p).IsCoarsening := fun p ↦
    Hom.isCoarsening_of_isFibBij_bundle hT (H p) e he
      (hHB (fun x ↦ (hwit x).1.isFibBij hfi) p)
  have hmem : ∀ p, (H p).data ∈ CrsMshHomSp T T' f := fun p ↦ ⟨H p, hcr p, rfl⟩
  have hfib : ∀ p, (⟨_, hmem p⟩ : CrsMshHomSp T T' f) ∈ X := fun p ↦
    (etrsCrsMsh_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  let G : X × unitInterval → X := fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  have hG : Continuous G :=
    ((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x).2))
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀).2))
  · have hx : x = x₀ := hx
    change G (x, t) = x
    exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hHQ x hx t)).trans
      ((hwit x₀).2.trans (congrArg (fun y : X ↦ y.1.1) hx.symm))))

/-- **Weak faithfulness on mesh coarsenings out of mesh bundle towers with locally compact stage
totals** (DD Rmk 4.101): the nonempty fibres of the entrance path truss functor on mesh
coarsenings are contractible, under the hypotheses of `nonempty_homotopyRel_crsMshFib_lc`. -/
theorem contractibleSpace_crsMshFib_lc (hT : T.IsBundleTower) (hLC : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (hne : (CrsMshFib hTf hT'f c).Nonempty) : ContractibleSpace (CrsMshFib hTf hT'f c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_crsMshFib_lc hT hLC hC hB' hL' hTf hT'f e he c ⟨x₀, hx₀⟩
  have : Nonempty (CrsMshFib hTf hT'f c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

end MeshTower

/-! ### Mesh coarsenings of mixed `n`-meshes -/

namespace NMesh

variable {n : ℕ}

section CrsMixed

variable (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
  (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
  (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)

include hU in
/-- **Weak faithfulness on mesh coarsenings of mixed `n`-meshes** (DD Rmk 4.101): out of an
`n`-mesh with singular limits whose entrance path truss has monotone regular ends below the top
and whose stage totals are locally compact, into an `n`-mesh with singular limits, the nonempty
fibres of `ETrs` on mesh coarsenings are contractible. -/
theorem contractibleSpace_crsMshFib_mixed (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hne : (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_crsMshFib_lc hM hLC (M.hasPCells_of_regEndsMono hM hL hU) hM' hL'
    _ _ (Homeomorph.refl _) (fun _ ↦ rfl) c hne

include hU hU' in
/-- **Weak faithfulness and fullness on mesh coarsenings of mixed `n`-meshes** (DD Rmk 4.101):
for `n`-meshes with singular limits whose entrance path trusses have monotone regular ends below
the top, when the stage totals of the source are locally compact, over every endpoint-preserving
coarsening of entrance path trusses the fibre of `ETrs` on mesh coarsenings is nonempty and
contractible. -/
theorem contractibleSpace_crsMshFib_mixed_full (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsCoarsening) (hep : c.IsEndPres) :
    (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isCoarsening_etrs_of_regEndsMono M M' hM hM' hL hL' hU hU' c hc hep
  have hne : (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsCrsMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_crsMshFib_mixed M M' hM hM' hL hL' hU hLC c hne⟩

/-- The endpoint-preserving coarsenings of the entrance path trusses of two `n`-meshes with
singular limits, as a discrete space. -/
def CrsTrussHomMixed : Type :=
  {c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id //
      c.IsCoarsening ∧ c.IsEndPres}

instance : TopologicalSpace (CrsTrussHomMixed M M' hM hM' hL hL') := ⊥

instance : DiscreteTopology (CrsTrussHomMixed M M' hM hM' hL hL') := ⟨rfl⟩

/-- The entrance path truss functor on mesh coarsenings of `n`-meshes with singular limits, into
the discrete space of truss coarsenings; continuous by DD Prop 4.82
(`isLocallyConstant_etrsCrsMsh`). -/
def etrsCrsMshMapMixed :
    C(MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat), CrsTrussHomMixed M M' hM hM' hL hL')
    where
  toFun e := ⟨MeshTower.etrsCrsMsh _ _ e, MeshTower.etrsCrsMsh_isEPC _ _ (fun _ _ h ↦ h) e⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsCrsMsh
      (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
      (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') (f := StratMap.id pointStrat)
      (fun _ _ h ↦ h)).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsCrsMshMapMixed (d : CrsTrussHomMixed M M' hM hM' hL hL') :
    etrsCrsMshMapMixed M M' hM hM' hL hL' ⁻¹' {d} =
      MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

variable (hLC : M.HasLCTotals)

include hU hU' hLC in
/-- **The space of mesh coarsenings of mixed `n`-meshes is homotopy equivalent, through `ETrs`, to
the discrete set of endpoint-preserving coarsenings of their entrance path trusses**, under the
hypotheses of `contractibleSpace_crsMshFib_mixed_full` (DD Rmk 4.101 and Prop 4.82). -/
theorem etrsCrsMshMapMixed_homotopyEquiv : ∃ g : C(CrsTrussHomMixed M M' hM hM' hL hL',
      MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsCrsMshMapMixed M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsCrsMshMapMixed M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_crsMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC d.1 d.2.1
      d.2.2).2
    exact (Homeomorph.setCongr
      (preimage_etrsCrsMshMapMixed M M' hM hM' hL hL' d)).contractibleSpace

/-- **The path components of the space of mesh coarsenings of mixed `n`-meshes are the
endpoint-preserving coarsenings of their entrance path trusses**, under the hypotheses of
`contractibleSpace_crsMshFib_mixed_full`. -/
def zerothHomotopyCrsMixedEquiv :
    ZerothHomotopy (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) ≃
      CrsTrussHomMixed M M' hM hM' hL hL' :=
  zerothHomotopyEquivOfFibres (etrsCrsMshMapMixed M M' hM hM' hL hL')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ :=
        contractibleSpace_crsMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC d.1 d.2.1 d.2.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_crsMshFib_mixed_full M M' hM hM' hL hL' hU hU' hLC _
        (etrsCrsMshMapMixed M M' hM hM' hL hL' b).2.1
        (etrsCrsMshMapMixed M M' hM hM' hL hL' b).2.2).2
      have ha : a ∈ MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _
          (etrsCrsMshMapMixed M M' hM hM' hL hL' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.CrsMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyCrsMixedEquiv_mk
    (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyCrsMixedEquiv M M' hM hM' hL hL' hU hU' hLC (ZerothHomotopy.mk e) =
      etrsCrsMshMapMixed M M' hM hM' hL hL' e := rfl

include hM hM' hL hL' hU hLC in
/-- **All homotopy groups of the space of mesh coarsenings of mixed `n`-meshes vanish**, at every
base point and in every positive dimension, when the source has monotone regular ends and locally
compact stage totals. -/
theorem subsingleton_homotopyGroup_crs_mixed (N : Type w) [Nonempty N]
    (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsCrsMsh (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
        (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_crsMshFib_lc hM hLC
    (M.hasPCells_of_regEndsMono hM hL hU) hM' hL' _ _ (Homeomorph.refl _) (fun _ ↦ rfl) _
    ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsCrsMshMapMixed M M' hM hM' hL hL').continuous
    hx (fun y hy ↦ congrArg Subtype.val hy) N

/-- **`ETrs` on mesh coarsenings `M → M'` is a weak equivalence onto truss coarsenings**: the map
`ETrs` from the space of mesh coarsenings to the discrete set of endpoint-preserving coarsenings of
entrance path trusses is a homotopy equivalence and a bijection on path components, and all
homotopy groups of positive dimension of the space of mesh coarsenings vanish. -/
def CrsWeakEquivMixed : Prop :=
  (∃ g : C(CrsTrussHomMixed M M' hM hM' hL hL',
      MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsCrsMshMapMixed M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsCrsMshMapMixed M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _)) ∧
  (∃ E : ZerothHomotopy (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) ≃
      CrsTrussHomMixed M M' hM hM' hL hL',
    ∀ e, E (ZerothHomotopy.mk e) = etrsCrsMshMapMixed M M' hM hM' hL hL' e) ∧
  ∀ (N : Type) [Nonempty N] (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)),
    Subsingleton (HomotopyGroup N (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) e)

include hU hU' in
/-- **`ETrs` on mesh coarsenings of mixed `n`-meshes is a weak equivalence onto truss
coarsenings**, for `n`-meshes with singular limits whose entrance path trusses have monotone
regular ends below the top, when the source has locally compact stage totals. -/
theorem crsWeakEquivMixed (hLC : M.HasLCTotals) : CrsWeakEquivMixed M M' hM hM' hL hL' :=
  ⟨etrsCrsMshMapMixed_homotopyEquiv M M' hM hM' hL hL' hU hU' hLC,
    ⟨zerothHomotopyCrsMixedEquiv M M' hM hM' hL hL' hU hU' hLC, fun _ ↦ rfl⟩,
    fun N _ e ↦ subsingleton_homotopyGroup_crs_mixed M M' hM hM' hL hL' hU hLC N e⟩

end CrsMixed

/-- **`ETrs` on mesh coarsenings of mixed `n`-meshes is a weak equivalence onto truss coarsenings
when the source has monotone open ends at every stage** and the entrance path truss of the target
has monotone regular ends below the top: no local compactness hypothesis. -/
theorem crsWeakEquivMixed_of_allRegEndsMono (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (hR : M.AllRegEndsMono) : CrsWeakEquivMixed M M' hM hM' hL hL' :=
  crsWeakEquivMixed M M' hM hM' hL hL' (regEndsMono_etrs_of_allRegEndsMono M hM hL hR) hU'
    (M.hasLCTotals_of_allRegEndsMono hM hR)

/-- **`ETrs` on mesh coarsenings of 1-meshes of any end types is a weak equivalence onto truss
coarsenings.** -/
theorem crsWeakEquivMixed_one (M M' : NMesh 1) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
    (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits) :
    CrsWeakEquivMixed M M' hM hM' hL hL' :=
  crsWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_one _)
    M.allRegEndsMono_one

end NMesh

/-- **`ETrs` on mesh coarsenings of mixed `n`-meshes is a weak equivalence onto truss
coarsenings**: for `n`-meshes `M`, `M'` with singular limits whose entrance path trusses have
monotone regular ends below the top, when the stage totals of `M` are locally compact, the map
`ETrs` from the space of mesh coarsenings `M → M'` to the discrete set of endpoint-preserving
coarsenings of entrance path trusses is a homotopy equivalence and a bijection on path components,
and all homotopy groups of positive dimension vanish. -/
def MeshCrsWeakEquivMixed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    M.HasLCTotals → NMesh.CrsWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh coarsenings of mixed `n`-meshes is a weak equivalence onto truss coarsenings. -/
theorem meshCrsWeakEquivMixed (n : ℕ) : MeshCrsWeakEquivMixed n :=
  fun M M' hM hM' hL hL' hU hU' hLC ↦ NMesh.crsWeakEquivMixed M M' hM hM' hL hL' hU hU' hLC

/-- **`ETrs` on mesh coarsenings is a weak equivalence onto truss coarsenings for `n`-meshes whose
source has monotone open ends at every stage**, and whose target's entrance path truss has
monotone regular ends below the top. -/
def MeshCrsWeakEquivMixedMono (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits), M.AllRegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    NMesh.CrsWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh coarsenings is a weak equivalence onto truss coarsenings for `n`-meshes whose
source has monotone open ends at every stage. -/
theorem meshCrsWeakEquivMixedMono (n : ℕ) : MeshCrsWeakEquivMixedMono n :=
  fun M M' hM hM' hL hL' hR hU' ↦
    NMesh.crsWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' hU' hR

/-- **`ETrs` on mesh coarsenings of 1-meshes is a weak equivalence onto truss coarsenings**, for
1-meshes with singular limits of any end types. -/
def MeshCrsWeakEquivOne : Prop :=
  ∀ (M M' : NMesh 1) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits), NMesh.CrsWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh coarsenings of 1-meshes is a weak equivalence onto truss coarsenings. -/
theorem meshCrsWeakEquivOne : MeshCrsWeakEquivOne :=
  fun M M' hM hM' hL hL' ↦ NMesh.crsWeakEquivMixed_one M M' hM hM' hL hL'

end FCT.Mesh
