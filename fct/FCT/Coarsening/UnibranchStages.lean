module

public import FCT.Coarsening.JoinRegEnds
public import FCT.Mesh.PathLifts

/-!
# Unibranch stages: singular limits and coarsest refining meshes for all meshes

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700): singular limits of 1-mesh
bundles (Def 4.30), join stability of meshes (Key Lemma 5.20) and coarsest refining meshes
(Thm 5.27 with Def 5.26, Lemma 5.29) for `n`-meshes of any end types and every `n`;
`docs/ReferenceResults.md` row DD19.

`FCT.Coarsening.OpenJoin` reduces join stability, and singular limits, to one property of the
stages of a mesh tower: they are **unibranch** (`FCT.Mesh.IsUnibranch`).  Earlier this was
obtained from cellularity of the stages, which is known for open meshes, for meshes of dimension
at most two, and for meshes with monotone regular ends.  This file proves it directly, for every
bundle tower: **the total stratification of a 1-mesh bundle over a unibranch base is unibranch**
(`MeshFamily.IsBundle.isUnibranch_tot`).  Cellularity is not needed.

## Proof

Over a unibranch base the bundle has singular limits
(`IsBundle.hasSingularLimits_of_isUnibranch`), so every total stratum is a sheet: the graph of a
section, or the region strictly between two sections, over a base stratum `r`, with the bounds
continuous on the closure of `r` (`HasSingularLimits.isSheet`, through the compactification).
* A sheet over a preconnected stratum is preconnected: it is the image of `r` or of
  `r × (0, 1)`.
* Let `(b, y)` lie in the closure of the sheet, and take a box `u × (y - ε, y + ε)` inside a given
  neighbourhood.  Shrink `u` so that both bounds stay within `ε` of their values at `b` on the
  closure of `r`, and then, by unibranchness of the base, to a neighbourhood `O` of `b` meeting `r`
  in a preconnected set.  Since the bounds at `b` enclose `y`, the window `(y - ε, y + ε)` meets
  every fibre of the sheet over `O ∩ r`, so the part of the sheet in `O × (y - ε, y + ε)` is again
  a graph or a region between two continuous functions over `O ∩ r`, hence preconnected.
* Boundary-constructibility lifts (`IsBundle.isBoundaryConstructible`).

By induction along a tower all stages are unibranch (`MeshTower.forall_isUnibranch`), so all
bundle towers have singular limits.  With `MeshTower.exists_isJoinTower_of_isUnibranch` this gives
join stability and coarsest refining meshes for all meshes.

## Main declarations

* `isPreconnected_band`, `IsSheet.isPreconnected`, `IsSheet.exists_nhds`.
* `MeshFamily.HasSingularLimits.exists_isSheet`: total strata of a bundle with singular limits are
  sheets.
* **`MeshFamily.IsBundle.isUnibranch_tot`**.
* **`MeshTower.forall_isUnibranch`**, **`MeshTower.hasSingularLimits_of_isBundleTower`**.
* **`NMesh.hasSingularLimits_of_isBundleTower`**: every `n`-mesh has singular limits.
* **`NMesh.exists_isJoinTower_of_isBundleTower`** (Key Lemma 5.20, any end types, every `n`),
  `NMesh.joinStable`.
* **`NMesh.exists_coarsest_nMesh`** (Thm 5.27, any end types, every `n`) and
  **`NMesh.exists_coarsest_nMesh_transport`** (Lemma 5.29 with existence).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Relation

namespace FCT.Mesh

universe u v

/-! ### Sheets over unibranch bases -/

section Sheet

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

/-- The region strictly between two functions continuous on a preconnected set is
preconnected. -/
lemma isPreconnected_band {D : Set B} (hD : IsPreconnected D) {l w : B → ℝ}
    (hl : ContinuousOn l D) (hw : ContinuousOn w D) (hlw : ∀ x ∈ D, l x < w x) :
    IsPreconnected {p : B × ℝ | p.1 ∈ D ∧ l p.1 < p.2 ∧ p.2 < w p.1} := by
  have heq : {p : B × ℝ | p.1 ∈ D ∧ l p.1 < p.2 ∧ p.2 < w p.1} =
      (fun q : B × ℝ ↦ (q.1, l q.1 + q.2 * (w q.1 - l q.1))) '' (D ×ˢ Ioo 0 1) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hx, h1, h2⟩
      have hpos : 0 < w x - l x := by linarith
      refine ⟨(x, (t - l x) / (w x - l x)), ⟨hx, div_pos (by linarith) hpos, ?_⟩, ?_⟩
      · rw [div_lt_one hpos]; linarith
      · simp only [Prod.mk.injEq, true_and]
        rw [div_mul_cancel₀ _ hpos.ne']
        ring
    · rintro ⟨⟨x', s⟩, ⟨hx, hs0, hs1⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have := hlw x' hx
      refine ⟨hx, ?_, ?_⟩ <;> simp only <;> nlinarith
  rw [heq]
  have hfst : ContinuousOn (Prod.fst : B × ℝ → B) (D ×ˢ Ioo 0 1) := continuous_fst.continuousOn
  have hl' := hl.comp hfst fun q hq ↦ hq.1
  have hw' := hw.comp hfst fun q hq ↦ hq.1
  exact (hD.prod isPreconnected_Ioo).image _
    (hfst.prodMk (hl'.add (continuous_snd.continuousOn.mul (hw'.sub hl'))))

namespace IsSheet

variable {A : Set (B × ℝ)} {r : S} {L U : B → ℝ} {sg : Prop}

/-- **The part of a sheet in a window**: over a preconnected subset `D` of the base stratum, the
points of a sheet with height in `(a, c)` form a preconnected set, provided the window meets every
fibre over `D`. -/
lemma isPreconnected_window (h : IsSheet σ A r L U sg) {D : Set B} (hD : IsPreconnected D)
    (hDr : ∀ x ∈ D, σ x = r) {a c : ℝ} (hsg : sg → ∀ x ∈ D, a < L x ∧ L x < c)
    (hreg : ¬ sg → a < c ∧ ∀ x ∈ D, L x < c ∧ a < U x) :
    IsPreconnected {p | p ∈ A ∧ p.1 ∈ D ∧ a < p.2 ∧ p.2 < c} := by
  have hcl : ∀ x ∈ D, x ∈ closure (σ ⁻¹' {r}) := fun x hx ↦
    subset_closure (show x ∈ σ ⁻¹' {r} from hDr x hx)
  have hL : ContinuousOn L D := h.contL.mono hcl
  have hU : ContinuousOn U D := h.contU.mono hcl
  by_cases hs : sg
  · have heq : {p | p ∈ A ∧ p.1 ∈ D ∧ a < p.2 ∧ p.2 < c} = (fun x ↦ (x, L x)) '' D := by
      ext p
      constructor
      · rintro ⟨hpA, hp, -⟩
        obtain ⟨-, ⟨-, he⟩ | ⟨hn, -⟩⟩ := (h.mem_iff p).1 hpA
        · exact ⟨p.1, hp, Prod.ext rfl he.symm⟩
        · exact absurd hs hn
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(h.mem_iff _).2 ⟨hDr x hx, Or.inl ⟨hs, rfl⟩⟩, hx, (hsg hs x hx).1,
          (hsg hs x hx).2⟩
    rw [heq]
    exact hD.image _ (continuousOn_id.prodMk hL)
  · obtain ⟨hac, hb⟩ := hreg hs
    have heq : {p | p ∈ A ∧ p.1 ∈ D ∧ a < p.2 ∧ p.2 < c} =
        {p : B × ℝ | p.1 ∈ D ∧ max (L p.1) a < p.2 ∧ p.2 < min (U p.1) c} := by
      ext p
      simp only [mem_ofPred_eq, max_lt_iff, lt_min_iff]
      constructor
      · rintro ⟨hpA, hp, h3, h4⟩
        obtain ⟨-, ⟨hn, -⟩ | ⟨-, h1, h2⟩⟩ := (h.mem_iff p).1 hpA
        · exact absurd hn hs
        · exact ⟨hp, ⟨h1, h3⟩, h2, h4⟩
      · rintro ⟨hp, ⟨h1, h3⟩, h2, h4⟩
        exact ⟨(h.mem_iff p).2 ⟨hDr _ hp, Or.inr ⟨hs, h1, h2⟩⟩, hp, h3, h4⟩
    rw [heq]
    refine isPreconnected_band hD (hL.sup continuousOn_const) (hU.inf continuousOn_const)
      fun x hx ↦ ?_
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨h.reg_lt hs x (hDr x hx), (hb x hx).1⟩, (hb x hx).2, hac⟩

/-- A sheet over a preconnected stratum is preconnected. -/
lemma isPreconnected (h : IsSheet σ A r L U sg) (hr : IsPreconnected (σ ⁻¹' {r})) :
    IsPreconnected A := by
  have hcl : ∀ x ∈ σ ⁻¹' {r}, x ∈ closure (σ ⁻¹' {r}) := fun x hx ↦ subset_closure hx
  by_cases hs : sg
  · have heq : A = (fun x ↦ (x, L x)) '' (σ ⁻¹' {r}) := by
      ext p
      rw [h.mem_iff]
      constructor
      · rintro ⟨hp, ⟨-, he⟩ | ⟨hn, -⟩⟩
        · exact ⟨p.1, hp, Prod.ext rfl he.symm⟩
        · exact absurd hs hn
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, Or.inl ⟨hs, rfl⟩⟩
    rw [heq]
    exact hr.image _ (continuousOn_id.prodMk (h.contL.mono hcl))
  · have heq : A = {p : B × ℝ | p.1 ∈ σ ⁻¹' {r} ∧ L p.1 < p.2 ∧ p.2 < U p.1} := by
      ext p
      rw [h.mem_iff]
      constructor
      · rintro ⟨hp, ⟨hn, -⟩ | ⟨-, h1, h2⟩⟩
        · exact absurd hn hs
        · exact ⟨hp, h1, h2⟩
      · rintro ⟨hp, h1, h2⟩
        exact ⟨hp, Or.inr ⟨hs, h1, h2⟩⟩
    rw [heq]
    exact isPreconnected_band hr (h.contL.mono hcl) (h.contU.mono hcl) fun x hx ↦ h.reg_lt hs x hx

/-- **Sheets over unibranch bases are locally connected at their closure points.** -/
lemma exists_nhds (h : IsSheet σ A r L U sg) (hU : IsUnibranch σ) {p : B × ℝ}
    (hp : p ∈ closure A) {N : Set (B × ℝ)} (hN : N ∈ 𝓝 p) :
    ∃ O ∈ 𝓝 p, O ∩ A ⊆ N ∧ IsPreconnected (O ∩ A) := by
  obtain ⟨b, y⟩ := p
  obtain ⟨hb, hLy, hyU⟩ := h.closure_subset hp
  obtain ⟨u, hu, ε, hε, hbox⟩ := exists_box hN
  obtain ⟨wL, hwL, hnL⟩ := exists_near h.contL hb hε
  obtain ⟨wU, hwU, hnU⟩ := exists_near h.contU hb hε
  obtain ⟨O, hO, hOs, hOc⟩ := hU.exists_nhds r b hb (u ∩ wL ∩ wU)
    (inter_mem (inter_mem hu hwL) hwU)
  have hmem : ∀ q ∈ O ∩ σ ⁻¹' {r}, q ∈ u ∧ |L q - L b| < ε ∧ |U q - U b| < ε := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hOs hq
    have hqc : q ∈ closure (σ ⁻¹' {r}) := subset_closure hq.2
    exact ⟨h1, hnL q h2 hqc, hnU q h3 hqc⟩
  refine ⟨O ×ˢ Ioo (y - ε) (y + ε), prod_mem_nhds hO (Ioo_mem_nhds (by linarith) (by linarith)),
    ?_, ?_⟩
  · rintro q ⟨⟨hq1, hq2⟩, hqA⟩
    have hqr : σ q.1 = r := ((h.mem_iff q).1 hqA).1
    refine hbox q (hmem q.1 ⟨hq1, hqr⟩).1 ?_
    rw [abs_lt]
    constructor <;> linarith [hq2.1, hq2.2]
  · have heq : O ×ˢ Ioo (y - ε) (y + ε) ∩ A =
        {q | q ∈ A ∧ q.1 ∈ O ∩ σ ⁻¹' {r} ∧ y - ε < q.2 ∧ q.2 < y + ε} := by
      ext q
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hqA⟩
        exact ⟨hqA, ⟨hq1, ((h.mem_iff q).1 hqA).1⟩, hq2⟩
      · rintro ⟨hqA, ⟨hq1, -⟩, hq2⟩
        exact ⟨⟨hq1, hq2⟩, hqA⟩
    rw [heq]
    refine h.isPreconnected_window hOc (fun x hx ↦ hx.2) (fun hs x hx ↦ ?_) fun _ ↦ ?_
    · have hLU := h.sing_eq hs b hb
      have := (hmem x hx).2.1
      rw [abs_lt] at this
      constructor <;> linarith
    · refine ⟨by linarith, fun x hx ↦ ?_⟩
      have h1 := (hmem x hx).2.1
      have h2 := (hmem x hx).2.2
      rw [abs_lt] at h1 h2
      constructor <;> linarith

end IsSheet

end Sheet

/-! ### Total stratifications over unibranch bases -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}

/-- **Total strata are sheets**: in a 1-mesh bundle with singular limits, every nonempty total
stratum is a sheet over its base stratum (through the compactification, which has the same
strata). -/
theorem HasSingularLimits.exists_isSheet (hF : F.IsBundle) (hL : F.HasSingularLimits)
    {t : S × ℕ} (ht : (F.tot ⁻¹' {t}).Nonempty) :
    ∃ L U sg, IsSheet σ (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {t})) t.1 L U sg := by
  obtain ⟨hC, hLC⟩ := hF.compact hL
  have himg := image_tot_eq_image_compact ht
  have hne : (F.compact.tot ⁻¹' {F.shift t}).Nonempty := by
    obtain ⟨q, hq⟩ := ht
    obtain ⟨_, q', hq', -⟩ : ((↑) : F.compact.total → B × ℝ) '' (F.compact.tot ⁻¹' {F.shift t}) |>.Nonempty :=
      himg ▸ ⟨_, q, hq, rfl⟩
    exact ⟨q', hq'⟩
  obtain ⟨L, U, sg, hs⟩ := hLC.isSheet hC.2 hne
  exact ⟨L, U, sg, himg ▸ hs⟩

/-- **The total stratification of a 1-mesh bundle over a unibranch base is unibranch.** -/
theorem IsBundle.isUnibranch_tot (hF : F.IsBundle) (hU : IsUnibranch σ) : IsUnibranch F.tot := by
  have hL := hF.hasSingularLimits_of_isUnibranch hU
  have hind : IsInducing ((↑) : F.total → B × ℝ) := IsInducing.subtypeVal
  refine ⟨fun t ↦ ?_, fun t q hq N hN ↦ ?_, hF.isBoundaryConstructible hL hU.frontier⟩
  · rcases (F.tot ⁻¹' {t}).eq_empty_or_nonempty with he | he
    · rw [he]; exact isPreconnected_empty
    · obtain ⟨L, U', sg, hs⟩ := hL.exists_isSheet hF he
      exact hind.isPreconnected_image.1 (hs.isPreconnected (hU.isPreconnected t.1))
  · have he : (F.tot ⁻¹' {t}).Nonempty := by
      by_contra h'
      rw [not_nonempty_iff_eq_empty] at h'
      rw [h', closure_empty] at hq
      exact hq
    obtain ⟨L, U', sg, hs⟩ := hL.exists_isSheet hF he
    obtain ⟨N', hN', hN'N⟩ := (mem_nhds_subtype _ _ _).1 hN
    obtain ⟨O, hO, hON, hOc⟩ := hs.exists_nhds hU (closure_subtype.1 hq) hN'
    refine ⟨(↑) ⁻¹' O, continuous_subtypeVal.continuousAt.preimage_mem_nhds hO, ?_, ?_⟩
    · rintro x ⟨hxO, hxt⟩
      exact hN'N (hON ⟨hxO, x, hxt, rfl⟩)
    · rw [← hind.isPreconnected_image, image_preimage_inter]
      exact hOc

end MeshFamily

/-! ### Towers -/

namespace MeshTower

/-- **Every stage of a bundle tower over a unibranch base is unibranch.** -/
theorem forall_isUnibranch : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → M.IsBundleTower → IsUnibranch σ →
    M.Forall IsUnibranch
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩, hσ =>
    ⟨hF.isUnibranch_tot hσ, forall_isUnibranch T hT (hF.isUnibranch_tot hσ)⟩

/-- **Bundle towers over unibranch bases have singular limits.** -/
theorem hasSingularLimits_of_isBundleTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → M.IsBundleTower → IsUnibranch σ →
    M.HasSingularLimits
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩, hσ =>
    ⟨hF.hasSingularLimits_of_isUnibranch hσ,
      hasSingularLimits_of_isBundleTower T hT (hF.isUnibranch_tot hσ)⟩

end MeshTower

/-! ### Meshes of any end types -/

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- **Every stage of an `n`-mesh is unibranch**, for any end types. -/
theorem forall_isUnibranch (M : NMesh n) (hM : M.IsBundleTower) : M.Forall IsUnibranch :=
  MeshTower.forall_isUnibranch M hM isUnibranch_pointStrat

/-- **Every `n`-mesh has singular limits** (DD arXiv:2112.14700, Def 4.30), for any end types
and every `n`. -/
theorem hasSingularLimits_of_isBundleTower (M : NMesh n) (hM : M.IsBundleTower) :
    M.HasSingularLimits :=
  MeshTower.hasSingularLimits_of_isBundleTower M hM isUnibranch_pointStrat

/-- **Join stability of meshes** (DD arXiv:2112.14700, Key Lemma 5.20, any end types, every `n`):
two `n`-meshes with the same stages have a mesh join, which is an `n`-mesh, open if the first one
is. -/
theorem exists_isJoinTower_of_isBundleTower : ∀ {n : ℕ} (M M' : NMesh n), M.IsBundleTower →
    M'.IsBundleTower → (∀ k x, M.Mem k x ↔ M'.Mem k x) →
    ∃ J : NMesh n, J.IsBundleTower ∧ (M.IsOpenTower → J.IsOpenTower) ∧ IsJoinTower M M' J
  | 0, M, M', _, _, _ => ⟨PUnit.unit, trivial, fun _ ↦ trivial, isJoinTower_zero M M'⟩
  | _ + 1, M, M', hM, hM', hsupp => by
    obtain ⟨J, hJB, -, hjoin⟩ := exists_isJoinTower_of_isBundleTower M.trunc M'.trunc hM.trunc
      hM'.trunc
      (mem_trunc_iff hsupp)
    obtain ⟨J', hJ'B, -, hJ'O, hj⟩ := exists_isJoinTower_succ M M' hM
      (hasSingularLimits_of_isBundleTower M hM) hM' (hasSingularLimits_of_isBundleTower M' hM')
      hsupp J (forall_isUnibranch J hJB) hjoin
    exact ⟨J', hJ'B, hJ'O, hj⟩

/-- `n`-meshes of any end types are join stable, and so are open `n`-meshes: for every `o`, the
`n`-meshes that are open when `o` holds are join stable. -/
theorem joinStable (o : Prop) (n : ℕ) : JoinStable o n := fun M M' hM hMo hM' _ hs ↦
  let ⟨J, hJ, hJO, hj⟩ := exists_isJoinTower_of_isBundleTower M M' hM hM' hs
  ⟨J, hJ, fun ho ↦ hJO (hMo ho), hj⟩

variable {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Coarsest refining meshes** (DD arXiv:2112.14700, Thm 5.27 with Def 5.26, any end types,
every `n`): if a stratification `f` of the top stage has a refining `n`-mesh with support `Z`, it
has a unique coarsest one, and every other one has strictly more strata in total. -/
theorem exists_coarsest_nMesh {I : Type*} (f : Z (Fin.last n) → I)
    (hne : (refiningNMeshes Z f).Nonempty) :
    ∃ m, IsCoarsest (refiningNMeshes Z f) m ∧ ∀ b ∈ refiningNMeshes Z f, b ≠ m →
      totalCard m < totalCard b :=
  exists_coarsest_meshIf False (joinStable False n) f hne

/-- **Transport of coarsest refining meshes** (DD arXiv:2112.14700, Lemma 5.29, any end types,
every `n`, with existence): if `f` has a refining mesh with support `Z`, its coarsest refining
mesh is carried by a framed homeomorphism `Z ≅ W`, carrying the strata of `f` to those of `g`, to
the coarsest refining mesh of `g`, provided the fibres of `W` are as for a mesh support. -/
theorem exists_coarsest_nMesh_transport {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (E : FramedHomeo Z W) (hWb : FibBdd W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z'))
    (hne : (refiningNMeshes Z f).Nonempty) :
    ∃ m, IsCoarsest (refiningNMeshes Z f) m ∧
      IsCoarsest (refiningNMeshes W g) (piSetoidCongr (fun k ↦ (E.e k).toEquiv) m) :=
  exists_coarsest_meshIf_transport False (joinStable False n) E hWb hfg hne

end NMesh

end FCT.Mesh
