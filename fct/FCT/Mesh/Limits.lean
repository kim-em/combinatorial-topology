module

public import FCT.Mesh.Bundle
public import FCT.Mesh.GraphDisk
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.Order.Compact

/-!
# Singular sections extend over closures

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Def 4.1.28; this is the
"homeomorphic extension of singular sections over entrance closures" that the arXiv version used
as its definition of constructibility (arXiv Def 4.30); `docs/ReferenceResults.md` row DD14.

A family has **singular limits** (`MeshFamily.HasSingularLimits`) when each cut sheet over a base
stratum `r` converges, at every point `b` of the closure of `r`, to a cut of the fibre over `b`.
Then the cut extends continuously over the closure of `r` (`continuousOn_extendFrom_cut`), and
the extended section is a homeomorphism from the closure of `r` onto its graph
(`extendHomeomorph`), which lies in the total space.

**`MeshFamily.IsClosedBundle.hasSingularLimits`**: every closed 1-mesh bundle has singular limits.
Near `b` the cut is trapped between the continuous bounds, so it suffices that every cluster
value `y` is the cut of the unique lift.  The point `(b, y)` lies in the closure of the cut sheet
and, the fibre being closed, in the total space.  So it lies in a stratum over `σ b` reached from
the sheet, and uniqueness of lifts makes that stratum the singular lift.

`HasSingularLimits.exists_sing_lift`: in a family with singular limits, singular lifts of
fundamental-poset arrows exist, step by step along chains of formal entrance paths.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

/-- A cluster value of `f` at `b` along `A` gives a point of the closure of the graph of `f` over
`A`. -/
lemma mem_closure_graph_of_mapClusterPt {B : Type*} [TopologicalSpace B] {f : B → ℝ} {A : Set B}
    {b : B} {y : ℝ} (h : MapClusterPt y (𝓝[A] b) f) :
    (b, y) ∈ closure ((fun x ↦ (x, f x)) '' A) := by
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨x, hxV, hxA, hxU⟩ := ((mapClusterPt_iff_frequently.1 h) V hV).and_eventually
    (inter_mem_nhdsWithin A hU) |>.exists
  exact ⟨(x, f x), hUV ⟨hxU, hxV⟩, x, hxA, rfl⟩

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

namespace MeshFamily

variable (F : MeshFamily σ)

/-- **Singular limits**: each cut sheet over a stratum `r` converges, at every point `b` of the
closure of `r`, to a cut of the fibre over `b`. -/
def HasSingularLimits : Prop :=
  ∀ r i, i < F.ncut r → ∀ b ∈ closure (σ ⁻¹' {r}), ∃ j < F.ncut (σ b),
    Tendsto (F.cut r i) (𝓝[σ ⁻¹' {r}] b) (𝓝 (F.cut (σ b) j b))

variable {F}

/-- **Closed 1-mesh bundles have singular limits.** -/
theorem IsClosedBundle.hasSingularLimits (hF : F.IsClosedBundle) : F.HasSingularLimits := by
  obtain ⟨hB, hcl⟩ := hF
  intro r i hi b hb
  obtain ⟨b₀, hb₀⟩ : (σ ⁻¹' {r}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hb
    exact hb
  have hr : σ b₀ = r := hb₀
  have hi₀ : i < F.ncut (σ b₀) := hr ▸ hi
  set p : F.total := ⟨(b₀, F.cut (σ b₀) i b₀), F.cut_mem b₀ hi₀⟩
  have hp : F.tot p = (r, 2 * i + 1) := F.tot_eq_sing_iff.2 ⟨hr, hi, by simp [p, hr]⟩
  obtain ⟨u, ⟨hu, -, j, hj, hju⟩, huniq⟩ := hB.constructible r (σ b)
    (Relation.ReflTransGen.single ⟨b, hb, rfl⟩) p hr (by rw [hp]; exact ⟨i, hi, rfl⟩)
  refine ⟨j, hu ▸ hj, ?_⟩
  -- the cut is trapped near `b` between the continuous bounds
  have hlo := hB.continuous_lo.continuousAt (x := b)
  have hhi := hB.continuous_hi.continuousAt (x := b)
  refine (isCompact_Icc (a := F.lo b - 1) (b := F.hi b + 1)).tendsto_nhds_of_unique_mapClusterPt
    ?_ ?_
  · have h₁ : ∀ᶠ x in 𝓝 b, F.lo b - 1 < F.lo x := hlo.eventually (Ioi_mem_nhds (by linarith))
    have h₂ : ∀ᶠ x in 𝓝 b, F.hi x < F.hi b + 1 := hhi.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds h₂, self_mem_nhdsWithin] with x h₁ h₂
      (hx : σ x = r)
    have hix : i < F.ncut (σ x) := hx ▸ hi
    have hm := F.cut_mem x hix
    rw [hx] at hm
    exact ⟨by linarith [F.lo_le_of_mem (b := x) (y := F.cut r i x) (hx ▸ hm)],
      by linarith [F.le_hi_of_mem (b := x) (y := F.cut r i x) (hx ▸ hm)]⟩
  · intro y _ hy
    have hgraph := mem_closure_graph_of_mapClusterPt hy
    -- the closure of the graph lies between the bounds
    have hbetween : (b, y) ∈ {q : B × ℝ | F.lo q.1 ≤ q.2 ∧ q.2 ≤ F.hi q.1} := by
      refine closure_minimal ?_ ((isClosed_le (hB.continuous_lo.comp continuous_fst)
        continuous_snd).inter (isClosed_le continuous_snd
          (hB.continuous_hi.comp continuous_fst))) hgraph
      rintro _ ⟨x, hx, rfl⟩
      have hx' : σ x = r := hx
      have hm := F.cut_mem x (hx' ▸ hi)
      rw [hx'] at hm
      exact ⟨F.lo_le_of_mem (b := x) (hx' ▸ hm), F.le_hi_of_mem (b := x) (hx' ▸ hm)⟩
    have hq : (b, y) ∈ F.total := by
      obtain ⟨h₁, h₂⟩ := hbetween
      refine ⟨?_, ?_⟩
      · rcases h₁.lt_or_eq with h | h
        exacts [Or.inl h, Or.inr ⟨(hcl b).1, h.symm⟩]
      · rcases h₂.lt_or_eq with h | h
        exacts [Or.inl h, Or.inr ⟨(hcl b).2, h⟩]
    set q : F.total := ⟨(b, y), hq⟩
    have hmeet : ClosureMeets F.tot (F.tot p) (F.tot q) := by
      refine closureMeets_of_mem_closure ?_
      rw [closure_subtype]
      refine closure_mono ?_ hgraph
      rintro _ ⟨x, hx, rfl⟩
      have hx' : σ x = r := hx
      refine ⟨⟨(x, F.cut r i x), hx' ▸ F.cut_mem x (hx' ▸ hi)⟩, ?_, rfl⟩
      rw [mem_preimage, mem_singleton_iff, hp]
      exact F.tot_eq_sing_iff.2 ⟨hx', hi, rfl⟩
    have := huniq (F.tot q) rfl (Relation.ReflTransGen.single hmeet)
    have hqu : F.tot q = (σ b, 2 * j + 1) := this.trans (Prod.ext hu hju)
    exact (F.tot_eq_sing_iff.1 hqu).2.2

/-- The extension of the `i`-th cut over the closure of a base stratum. -/
def extendCut (F : MeshFamily σ) (r : S) (i : ℕ) : B → ℝ := extendFrom (σ ⁻¹' {r}) (F.cut r i)

/-- **Singular sections extend continuously over closures.** -/
theorem HasSingularLimits.continuousOn_extendCut (hF : F.HasSingularLimits) {r : S} {i : ℕ}
    (hi : i < F.ncut r) : ContinuousOn (F.extendCut r i) (closure (σ ⁻¹' {r})) :=
  continuousOn_extendFrom subset_rfl fun b hb ↦
    let ⟨_, _, h⟩ := hF r i hi b hb; ⟨_, h⟩

/-- The extended section lands on a cut of each fibre of the closure. -/
theorem HasSingularLimits.extendCut_eq (hF : F.HasSingularLimits) {r : S} {i : ℕ}
    (hi : i < F.ncut r) {b : B} (hb : b ∈ closure (σ ⁻¹' {r})) :
    ∃ j < F.ncut (σ b), F.extendCut r i b = F.cut (σ b) j b ∧
      Tendsto (F.cut r i) (𝓝[σ ⁻¹' {r}] b) (𝓝 (F.cut (σ b) j b)) := by
  obtain ⟨j, hj, h⟩ := hF r i hi b hb
  have : NeBot (𝓝[σ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  exact ⟨j, hj, h.limUnder_eq, h⟩

/-- On the stratum itself the extension is the cut. -/
lemma extendCut_eq_cut_of_continuousOn {r : S} {i : ℕ} (hi : i < F.ncut r) {b : B}
    (hb : σ b = r) : F.extendCut r i b = F.cut r i b :=
  have : NeBot (𝓝[σ ⁻¹' {r}] b) :=
    mem_closure_iff_nhdsWithin_neBot.1 (subset_closure (show b ∈ σ ⁻¹' {r} from hb))
  ((F.continuousOn_cut r i hi) b hb).limUnder_eq

/-- **The homeomorphic extension of a singular section** over the closure of its base stratum:
the closure is homeomorphic to the graph of the extended section, by the section and the
projection, and that graph lies in the total space. -/
def HasSingularLimits.extendHomeomorph (hF : F.HasSingularLimits) {r : S} {i : ℕ}
    (hi : i < F.ncut r) :
    closure (σ ⁻¹' {r}) ≃ₜ (fun b ↦ (b, F.extendCut r i b)) '' closure (σ ⁻¹' {r}) :=
  homeomorphOfInvOn (fun b ↦ (b, F.extendCut r i b)) Prod.fst
    (continuousOn_id.prodMk (hF.continuousOn_extendCut hi)) continuousOn_fst
    (mapsTo_image _ _) (by rintro _ ⟨b, hb, rfl⟩; exact hb) (fun _ _ ↦ rfl)
    (by rintro _ ⟨b, hb, rfl⟩; rfl)

theorem HasSingularLimits.graph_subset_total (hF : F.HasSingularLimits) {r : S} {i : ℕ}
    (hi : i < F.ncut r) :
    (fun b ↦ (b, F.extendCut r i b)) '' closure (σ ⁻¹' {r}) ⊆ F.total := by
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨j, hj, he, -⟩ := hF.extendCut_eq hi hb
  show F.extendCut r i b ∈ F.supp b
  rw [he]
  exact F.cut_mem b hj

/-- **Singular lifts exist** in a family with singular limits: from a singular stratum over `r`,
every arrow `r → a` of the fundamental poset of the base lifts to an arrow into a singular
stratum over `a`, step by step along its chain of formal entrance paths. -/
theorem HasSingularLimits.exists_sing_lift (hF : F.HasSingularLimits) {r a : S}
    (h : Entr σ r a) (p : F.total) (hp : σ p.1.1 = r) (hsing : F.IsSing (F.tot p)) :
    ∃ j < F.ncut a, Entr F.tot (F.tot p) (a, 2 * j + 1) := by
  induction h with
  | refl =>
    obtain ⟨i, hi, hpi⟩ := hsing
    have h1 : (F.tot p).1 = r := hp
    refine ⟨i, h1 ▸ hi, ?_⟩
    rw [show (r, 2 * i + 1) = F.tot p from Prod.ext h1.symm hpi.symm]
    exact .refl
  | @tail a a' _ hab ih =>
    obtain ⟨j, hj, hentr⟩ := ih
    obtain ⟨b, hb, hba⟩ := hab
    obtain ⟨j', hj', hlim⟩ := hF a j hj b hb
    have : NeBot (𝓝[σ ⁻¹' {a}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
    have hσb : σ b = a' := hba
    refine ⟨j', hσb ▸ hj', hentr.tail ⟨⟨(b, F.cut (σ b) j' b), F.cut_mem b hj'⟩, ?_, ?_⟩⟩
    · rw [closure_subtype]
      refine mem_closure_of_tendsto
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : σ x = a)
      refine ⟨⟨(x, F.cut a j x), hx ▸ F.cut_mem x (hx ▸ hj)⟩, ?_, rfl⟩
      exact F.tot_eq_sing_iff.2 ⟨hx, hj, rfl⟩
    · exact F.tot_eq_sing_iff.2 ⟨hσb, hσb ▸ hj', by simp [hσb]⟩

end MeshFamily

end FCT.Mesh
