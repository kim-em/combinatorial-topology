module

public import FCT.Realization.HomCrsMsh
public import FCT.Realization.HomContractOpen

/-!
# Weak faithfulness on mesh coarsenings of open meshes and on mesh degeneracies

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Rmk 4.101 with Prop 4.99 and
Prop 4.102: the fibres of the entrance path truss functor on mesh coarsenings and on mesh
degeneracies (Term 4.59) contract onto each of their points. FCT/Realization/HomCrsMsh.lean does
mesh coarsenings of closed mesh towers; here:

* **`MeshFamily.Hom.isOpenMap_of_fib`**, **`MeshFamily.Hom.exists_homeomorph_of_fib`**: out of an
  open 1-mesh bundle, over a homeomorphism of bases, a map strictly increasing and surjective on
  fibres is a homeomorphism of total spaces (the images of two points of the fibre on either side
  of a point bracket a neighbourhood of its image). So
  **`MeshTower.Hom.isCoarsening_of_isFibBij_open`**: out of an open mesh tower, over a
  homeomorphism of bases, maps bijective on fibres are mesh coarsenings.
* **`MeshTower.nonempty_homotopyRel_crsMshFib_open`**,
  **`MeshTower.contractibleSpace_crsMshFib_open`**: weak faithfulness on mesh coarsenings, out of
  open mesh towers with partial cellular models of their bases into mesh bundle towers with
  singular limits.
* **`MeshTower.Hom.isDegeneracy_of_sameLab`**: a map surjective on fibres sending every point to the
  same stratum as a mesh degeneracy is a mesh degeneracy. With the lifts keeping surjectivity on
  fibres: **`MeshTower.nonempty_homotopyRel_degMshFib`**,
  **`MeshTower.contractibleSpace_degMshFib`** (closed towers) and
  **`MeshTower.nonempty_homotopyRel_degMshFib_open`**,
  **`MeshTower.contractibleSpace_degMshFib_open`** (open source towers).
* `n`-meshes: **`NMesh.contractibleSpace_crsMshFib_open`**, **`NMesh.contractibleSpace_degMshFib`**
  and **`NMesh.contractibleSpace_degMshFib_open`**: nonempty fibres are contractible.

The degeneracy statements are stated for source towers with locally compact stage totals
(`MeshTower.HasLCTotals`, so mixed sources are allowed: `nonempty_homotopyRel_degMshFib_lc`,
`contractibleSpace_degMshFib_lc`), with the open forms as corollaries.

The fullness half (that the fibres over truss coarsenings and degeneracies are nonempty) is
`NMesh.exists_isCoarsening_etrs` for coarsenings of closed `n`-meshes (MeshSubdiv), and
`NMesh.exists_isCoarsening_etrs_open`, `NMesh.exists_isDegeneracy_etrs` for coarsenings of open and
degeneracies of closed `n`-meshes (HomCrsDegFull). It is not formalized for degeneracies of open
`n`-meshes.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Maps bijective on fibres out of open bundles are homeomorphisms -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f : StratMap σ σ'}

/-- Membership in the total space of an open 1-mesh bundle. -/
lemma mem_total_open_iff (hF : F.IsOpenBundle) {p : B × ℝ} :
    p ∈ F.total ↔ F.lo p.1 < p.2 ∧ p.2 < F.hi p.1 := by
  change (F.lo p.1 < p.2 ∨ (F.loClosed (σ p.1) ∧ p.2 = F.lo p.1)) ∧
    (p.2 < F.hi p.1 ∨ (F.hiClosed (σ p.1) ∧ p.2 = F.hi p.1)) ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.resolve_right fun h ↦ (hF.2 p.1).1 h.1, h₂.resolve_right fun h ↦ (hF.2 p.1).2 h.1⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨Or.inl h₁, Or.inl h₂⟩

open Classical in
/-- The image height of a fixed height, as a function on the base (junk off the support). -/
def Hom.htAt (c : Hom F F' f) (y : ℝ) (b : B) : ℝ :=
  if h : (b, y) ∈ F.total then (c.toFun ⟨(b, y), h⟩).1.2 else 0

lemma Hom.htAt_eq (c : Hom F F' f) {y : ℝ} {b : B} (h : (b, y) ∈ F.total) :
    c.htAt y b = (c.toFun ⟨(b, y), h⟩).1.2 := by simp [Hom.htAt, h]

/-- Out of an open bundle, the image height of a fixed height is continuous where it is defined. -/
lemma Hom.continuousAt_htAt (hF : F.IsOpenBundle) (c : Hom F F' f) {y : ℝ} {b : B}
    (h : (b, y) ∈ F.total) : ContinuousAt (c.htAt y) b := by
  set W : Set B := {b | F.lo b < y ∧ y < F.hi b}
  have hW : IsOpen W :=
    (isOpen_lt hF.1.continuous_lo continuous_const).inter
      (isOpen_lt continuous_const hF.1.continuous_hi)
  have hmem : ∀ b ∈ W, (b, y) ∈ F.total := fun b hb ↦ (mem_total_open_iff hF).2 hb
  have hb : b ∈ W := (mem_total_open_iff hF).1 h
  refine ContinuousOn.continuousAt ?_ (hW.mem_nhds hb)
  rw [continuousOn_iff_continuous_domRestrict]
  have he : W.domRestrict (c.htAt y) = fun z : W ↦ (c.toFun ⟨(z.1, y), hmem z.1 z.2⟩).1.2 :=
    funext fun z ↦ c.htAt_eq (hmem z.1 z.2)
  rw [he]
  exact continuous_snd.comp (continuous_subtypeVal.comp (c.continuous.comp
    ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _)))

/-- **Out of an open 1-mesh bundle, over a homeomorphism of bases, a map strictly increasing and
surjective on fibres is open.** -/
theorem Hom.isOpenMap_of_fib (hF : F.IsOpenBundle) (c : Hom F F' f) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (hm : c.FibStrictMono) (hs : c.FibSurj) : IsOpenMap c.toFun := by
  refine IsOpenMap.of_nhds_le fun p s hsp ↦ ?_
  change c.toFun ⁻¹' s ∈ 𝓝 p at hsp
  set b₀ := p.1.1
  set y₀ := p.1.2
  rw [nhds_subtype, mem_comap] at hsp
  obtain ⟨t, ht, hts⟩ := hsp
  rw [show p.1 = (b₀, y₀) from rfl, nhds_prod_eq] at ht
  obtain ⟨U, hU, Y, hY, hUY⟩ := mem_prod_iff.1 ht
  obtain ⟨ε, hε, hεY⟩ := Metric.mem_nhds_iff.1 hY
  have hp := (mem_total_open_iff hF).1 p.2
  set δ := min (ε / 2) (min ((y₀ - F.lo b₀) / 2) ((F.hi b₀ - y₀) / 2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hp.1]) (by linarith [hp.2]))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδ₁ : δ ≤ (y₀ - F.lo b₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ (F.hi b₀ - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hm₁ : (b₀, y₀ - δ) ∈ F.total := (mem_total_open_iff hF).2 ⟨by
    change F.lo b₀ < y₀ - δ; linarith, by change y₀ - δ < F.hi b₀; linarith⟩
  have hm₂ : (b₀, y₀ + δ) ∈ F.total := (mem_total_open_iff hF).2 ⟨by
    change F.lo b₀ < y₀ + δ; linarith, by change y₀ + δ < F.hi b₀; linarith⟩
  -- the base point of the preimage, as a continuous function on the target
  set π : F'.total → B := fun q ↦ e.symm q.1.1
  have hπ : Continuous π :=
    e.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  have hπp : π (c.toFun p) = b₀ := by
    change e.symm (c.toFun p).1.1 = b₀
    rw [c.fst, ← he, e.symm_apply_apply]
  have hπt : Tendsto π (𝓝 (c.toFun p)) (𝓝 b₀) := hπp ▸ hπ.continuousAt
  have hc₁ : ContinuousAt (fun q ↦ c.htAt (y₀ - δ) (π q)) (c.toFun p) :=
    ContinuousAt.comp (g := c.htAt (y₀ - δ)) (hπp ▸ c.continuousAt_htAt hF hm₁) hπ.continuousAt
  have hc₂ : ContinuousAt (fun q ↦ c.htAt (y₀ + δ) (π q)) (c.toFun p) :=
    ContinuousAt.comp (g := c.htAt (y₀ + δ)) (hπp ▸ c.continuousAt_htAt hF hm₂) hπ.continuousAt
  have hsnd : ContinuousAt (fun q : F'.total ↦ q.1.2) (c.toFun p) :=
    (continuous_snd.comp continuous_subtypeVal).continuousAt
  have hl₁ : c.htAt (y₀ - δ) (π (c.toFun p)) < (c.toFun p).1.2 := by
    rw [hπp, c.htAt_eq hm₁]
    exact hm _ p rfl (by change y₀ - δ < y₀; linarith)
  have hl₂ : (c.toFun p).1.2 < c.htAt (y₀ + δ) (π (c.toFun p)) := by
    rw [hπp, c.htAt_eq hm₂]
    exact hm p _ rfl (by change y₀ < y₀ + δ; linarith)
  have hW₁ : ∀ᶠ b in 𝓝 b₀, F.lo b < y₀ - δ ∧ y₀ - δ < F.hi b :=
    ((isOpen_lt hF.1.continuous_lo continuous_const).inter
      (isOpen_lt continuous_const hF.1.continuous_hi)).mem_nhds ((mem_total_open_iff hF).1 hm₁)
  have hW₂ : ∀ᶠ b in 𝓝 b₀, F.lo b < y₀ + δ ∧ y₀ + δ < F.hi b :=
    ((isOpen_lt hF.1.continuous_lo continuous_const).inter
      (isOpen_lt continuous_const hF.1.continuous_hi)).mem_nhds ((mem_total_open_iff hF).1 hm₂)
  filter_upwards [hπt.eventually (Filter.inter_mem hU (Filter.inter_mem hW₁ hW₂)),
    hc₁.eventually_lt hsnd hl₁, hsnd.eventually_lt hc₂ hl₂] with q hq h₁ h₂
  obtain ⟨hqU, hq₁, hq₂⟩ := hq
  have hqb : q.1.1 = f.toFun (π q) := by rw [← he]; exact (e.apply_symm_apply _).symm
  obtain ⟨p', hp'b, hp'q⟩ := hs (π q) q hqb
  have hn₁ : (π q, y₀ - δ) ∈ F.total := (mem_total_open_iff hF).2 hq₁
  have hn₂ : (π q, y₀ + δ) ∈ F.total := (mem_total_open_iff hF).2 hq₂
  have hlo : y₀ - δ < p'.1.2 := by
    by_contra hle
    have := c.mono p' ⟨_, hn₁⟩ hp'b (not_lt.1 hle)
    rw [hp'q, ← c.htAt_eq hn₁] at this
    exact absurd h₁ (not_lt.2 this)
  have hhi : p'.1.2 < y₀ + δ := by
    by_contra hle
    have := c.mono ⟨_, hn₂⟩ p' hp'b.symm (not_lt.1 hle)
    rw [hp'q, ← c.htAt_eq hn₂] at this
    exact absurd h₂ (not_lt.2 this)
  have hp's : p' ∈ c.toFun ⁻¹' s := hts (hUY ⟨hp'b ▸ hqU, hεY (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩)
  rw [← hp'q]
  exact hp's

/-- **Out of an open 1-mesh bundle, over a homeomorphism of bases, a map strictly increasing and
surjective on fibres is a homeomorphism of total spaces.** -/
theorem Hom.exists_homeomorph_of_fib (hF : F.IsOpenBundle) (c : Hom F F' f) (e : B ≃ₜ B')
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
    (c.isOpenMap_of_fib hF e he hm hs), fun _ ↦ rfl⟩

end MeshFamily

namespace MeshTower

/-- **Out of an open mesh tower, over a homeomorphism of bases, a map bijective on fibres is a
mesh coarsening.** -/
theorem Hom.isCoarsening_of_isFibBij_open : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.IsOpenTower →
    {f : StratMap σ σ'} → (h : T.Hom T' f) → (e : B ≃ₜ B') → (∀ b, e b = f.toFun b) →
    h.IsFibBij → h.IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, _, ⟨c, h⟩, e, he,
    ⟨hsm, hsu, hh⟩ => by
    obtain ⟨e', he'⟩ := c.exists_homeomorph_of_fib hF e he hsm hsu
    exact ⟨⟨e', he'⟩, Hom.isCoarsening_of_isFibBij_open hT h e' he' hh⟩

/-- Mesh degeneracies are surjective on fibres. -/
theorem Hom.IsDegeneracy.isFibSurj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    {h : T.Hom T' f} → h.IsDegeneracy → h.IsFibSurj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨_, _⟩, ⟨⟨_, hs, _⟩, hh⟩ =>
    ⟨hs, Hom.IsDegeneracy.isFibSurj hh⟩

/-- **A map surjective on fibres sending every point to the same stratum as a mesh degeneracy is a
mesh degeneracy**, when the two base maps send every point to the same stratum. -/
theorem Hom.isDegeneracy_of_sameLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} →
    (∀ b, σ' (f.toFun b) = σ' (g.toFun b)) → {h : T.Hom T' f} → {k : T.Hom T' g} →
    h.SameLab k → k.IsDegeneracy → h.IsFibSurj → h.IsDegeneracy
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, hfg, ⟨_, _⟩, ⟨_, _⟩, ⟨e, a⟩,
    ⟨⟨hds, _, hde⟩, hk⟩, ⟨hcs, hh⟩ =>
    ⟨⟨fun z hz ↦ by rw [e z]; exact hds z hz, hcs, fun b ↦ by rw [hfg b]; exact hde b⟩,
      Hom.isDegeneracy_of_sameLab e a hk hh⟩

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-! ### Weak faithfulness on mesh coarsenings of open meshes -/

/-- **The fibres of the entrance path truss functor on mesh coarsenings out of open mesh towers
contract onto each of their points, fixing that point** (DD Rmk 4.101, with Prop 4.99 and the based
form of Prop 4.102, open case), over a locally compact base and a homeomorphism of bases, when the
source has partial cellular models of its bases by lower sets and the target is a mesh bundle
tower with singular limits. The contraction of `MeshTower.exists_liftP_rel` stays among maps
bijective on fibres, hence among mesh coarsenings. -/
theorem nonempty_homotopyRel_crsMshFib_open [LocallyCompactSpace B] (hT : T.IsOpenTower)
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
  have hk := Hom.isContFam_of_continuous_open hT wit hcont
  have hfc : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hfc' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, hHB, -⟩ := exists_liftP_rel hC hB' hL' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hfc (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hcr : ∀ p, (H p).IsCoarsening := fun p ↦
    Hom.isCoarsening_of_isFibBij_open hT (H p) e he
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

/-- **Weak faithfulness on mesh coarsenings, open case** (DD Rmk 4.101): the nonempty fibres of the
entrance path truss functor on mesh coarsenings out of open mesh towers are contractible, over a
locally compact base and a homeomorphism of bases, when the source has partial cellular models of
its bases by lower sets and the target is a mesh bundle tower with singular limits. -/
theorem contractibleSpace_crsMshFib_open [LocallyCompactSpace B] (hT : T.IsOpenTower)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles) (e : B ≃ₜ B')
    (he : ∀ b, e b = f.toFun b) (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (hne : (CrsMshFib hTf hT'f c).Nonempty) : ContractibleSpace (CrsMshFib hTf hT'f c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_crsMshFib_open hT hC hB' hL' hTf hT'f e he c ⟨x₀, hx₀⟩
  have : Nonempty (CrsMshFib hTf hT'f c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

/-! ### Weak faithfulness on mesh degeneracies -/

/-- The **fibre** of the entrance path truss functor on mesh degeneracies over a truss map. -/
def DegMshFib (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles)
    (c : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos) : Set (DegMshHomSp T T' f) :=
  etrsDegMsh hT hT' ⁻¹' {c}

/-- Common part of the contractions of the fibres on mesh degeneracies: a continuous family of
maps over `f`, from the inclusion to the constant map, that sends every point to the same stratum
as the base point and is surjective on fibres, contracts the fibre. -/
theorem nonempty_homotopyRel_degMshFib_of_lift (hTf : T.HasEntrBundles)
    (hT'f : T'.HasEntrBundles) (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (x₀ : DegMshFib hTf hT'f c) (wit : DegMshFib hTf hT'f c → T.Hom T' f)
    (hwit : ∀ x, (wit x).IsDegeneracy ∧ (wit x).data = x.1.1)
    (hmap : ∀ x, ETrsGen.map hTf hT'f (wit x) = c)
    (H : DegMshFib hTf hT'f c × unitInterval → T.Hom T' f) (hH : Hom.IsContFam H)
    (hHl : ∀ p, (H p).SameLab (wit x₀)) (hH0 : ∀ x, (H (x, 0)).Agree (wit x))
    (hH1 : ∀ x, (H (x, 1)).Agree (wit x₀)) (hHQ : ∀ x, x = x₀ → ∀ t, (H (x, t)).Agree (wit x₀))
    (hHS : ∀ p, (H p).IsFibSurj) :
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  have hdg : ∀ p, (H p).IsDegeneracy := fun p ↦
    Hom.isDegeneracy_of_sameLab (fun _ ↦ rfl) (hHl p) (hwit x₀).1 (hHS p)
  have hmem : ∀ p, (H p).data ∈ DegMshHomSp T T' f := fun p ↦ ⟨H p, hdg p, rfl⟩
  have hfib : ∀ p, (⟨_, hmem p⟩ : DegMshHomSp T T' f) ∈ DegMshFib hTf hT'f c := fun p ↦
    (etrsDegMsh_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  let G : DegMshFib hTf hT'f c × unitInterval → DegMshFib hTf hT'f c :=
    fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  have hG : Continuous G :=
    ((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x).2))
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀).2))
  · have hx : x = x₀ := hx
    change G (x, t) = x
    exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hHQ x hx t)).trans
      ((hwit x₀).2.trans (congrArg (fun y : DegMshFib hTf hT'f c ↦ y.1.1) hx.symm))))

/-- **The fibres of the entrance path truss functor on mesh degeneracies of closed mesh towers
contract onto each of their points, fixing that point** (DD Rmk 4.101 for degeneracies, with
Prop 4.99 and the based form of Prop 4.102), over a locally compact base, when the source has
cellular models of its bases. The contraction of `MeshTower.exists_lift_rel` stays among maps
surjective on fibres, hence among mesh degeneracies. -/
theorem nonempty_homotopyRel_degMshFib [LocallyCompactSpace B] (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos) :
    ∀ x₀ : DegMshFib (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := DegMshFib (T.hasEntrBundles_of_isClosedTower hT)
    (T'.hasEntrBundles_of_isClosedTower hT') c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsDegMsh_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous hT wit hcont
  have hfc : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hfc' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, -, hHS, -⟩ := exists_lift_rel hC hT' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hfc (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  exact nonempty_homotopyRel_degMshFib_of_lift _ _ c x₀ wit hwit hmap H hH hHl hH0 hH1 hHQ
    (hHS fun x ↦ (hwit x).1.isFibSurj)

/-- **Weak faithfulness on mesh degeneracies** (DD Rmk 4.101 for degeneracies, closed case): the
nonempty fibres of the entrance path truss functor on mesh degeneracies of closed mesh towers are
contractible, over a locally compact base, when the source has cellular models of its bases. -/
theorem contractibleSpace_degMshFib [LocallyCompactSpace B] (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos)
    (hne : (DegMshFib _ _ c).Nonempty) : ContractibleSpace (DegMshFib _ _ c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_degMshFib hT hT' hC c ⟨x₀, hx₀⟩
  have : Nonempty (DegMshFib (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

/-- **The fibres of the entrance path truss functor on mesh degeneracies out of mesh towers with
locally compact stage totals contract onto each of their points, fixing that point** (DD Rmk 4.101
for degeneracies), when the source has partial cellular models of its bases by lower sets and the
target is a mesh bundle tower with singular limits. The source may be mixed. -/
theorem nonempty_homotopyRel_degMshFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) :
    ∀ x₀ : DegMshFib hTf hT'f c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := DegMshFib hTf hT'f c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsDegMsh_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous_lc hT wit hcont
  have hfc : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hfc' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, -, hHS, -⟩ := exists_liftP_rel hC hB' hL' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hfc (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hfc' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  exact nonempty_homotopyRel_degMshFib_of_lift _ _ c x₀ wit hwit hmap H hH hHl hH0 hH1 hHQ
    (hHS fun x ↦ (hwit x).1.isFibSurj)

/-- **Weak faithfulness on mesh degeneracies out of mesh towers with locally compact stage totals**
(DD Rmk 4.101 for degeneracies): the nonempty fibres of the entrance path truss functor on mesh
degeneracies are contractible, when the source has partial cellular models of its bases by lower
sets and the target is a mesh bundle tower with singular limits. The source may be mixed. -/
theorem contractibleSpace_degMshFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (hne : (DegMshFib hTf hT'f c).Nonempty) : ContractibleSpace (DegMshFib hTf hT'f c) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K⟩ := nonempty_homotopyRel_degMshFib_lc hT hC hB' hL' hTf hT'f c ⟨x₀, hx₀⟩
  have : Nonempty (DegMshFib hTf hT'f c) := ⟨⟨x₀, hx₀⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨K.toHomotopy⟩⟩

/-- **The fibres of the entrance path truss functor on mesh degeneracies out of open mesh towers
contract onto each of their points, fixing that point** (DD Rmk 4.101 for degeneracies, open
case), over a locally compact base, when the source has partial cellular models of its bases by
lower sets and the target is a mesh bundle tower with singular limits. -/
theorem nonempty_homotopyRel_degMshFib_open [LocallyCompactSpace B] (hT : T.IsOpenTower)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) :
    ∀ x₀ : DegMshFib hTf hT'f c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) :=
  nonempty_homotopyRel_degMshFib_lc (hasLCTotals_of_isOpenTower hT) hC hB' hL' hTf hT'f c

/-- **Weak faithfulness on mesh degeneracies, open case** (DD Rmk 4.101 for degeneracies): the
nonempty fibres of the entrance path truss functor on mesh degeneracies out of open mesh towers are
contractible, over a locally compact base, when the source has partial cellular models of its
bases by lower sets and the target is a mesh bundle tower with singular limits. -/
theorem contractibleSpace_degMshFib_open [LocallyCompactSpace B] (hT : T.IsOpenTower)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos)
    (hne : (DegMshFib hTf hT'f c).Nonempty) : ContractibleSpace (DegMshFib hTf hT'f c) :=
  contractibleSpace_degMshFib_lc (hasLCTotals_of_isOpenTower hT) hC hB' hL' hTf hT'f c hne

end MeshTower

/-! ### `n`-meshes -/

namespace NMesh

variable {n : ℕ} (M M' : NMesh n)

/-- **Weak faithfulness on mesh coarsenings of open `n`-meshes with singular limits** (DD
Rmk 4.101, open case): the nonempty fibres of `ETrs` on mesh coarsenings are contractible. -/
theorem contractibleSpace_crsMshFib_open (hM : M.IsOpenTower) (hM' : M'.IsOpenTower)
    (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hne : (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_crsMshFib_open hM (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ (Homeomorph.refl _) (fun _ ↦ rfl) c hne

/-- **Weak faithfulness on mesh degeneracies of closed `n`-meshes** (DD Rmk 4.101 for
degeneracies): the nonempty fibres of `ETrs` on mesh degeneracies are contractible. -/
theorem contractibleSpace_degMshFib (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id)
    (hne : (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_degMshFib hM hM' (M.hasCells hM) c hne

/-- **Weak faithfulness on mesh degeneracies of open `n`-meshes with singular limits** (DD
Rmk 4.101 for degeneracies, open case): the nonempty fibres of `ETrs` on mesh degeneracies are
contractible. -/
theorem contractibleSpace_degMshFib_open (hM : M.IsOpenTower) (hM' : M'.IsOpenTower)
    (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hne : (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_degMshFib_open hM (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ c hne

end NMesh

end FCT.Mesh
