module

public import FCT.Coarsening.LocPartner
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Fibre points that do not escape

Towards the flat framed Hauptvermutung for locally closed supports
(`NMesh.FlatFramedHauptvermutungLocClosed`; Dorn–Douglas, *Framed combinatorial topology*,
arXiv:2112.14700, Cor 5.6).  The local continuity of partners (`PLMatch.continuousOn_partner_loc`,
FCT/Coarsening/LocPartner.lean) needs that near each point the partners stay in a compact part of
the target stage.  Here this is derived from a closure condition on the target partitions.

* **`PLMatch.fibLocus`**: the points of the `(k+1)`-st stage in the part of a fibre point.
* **`PLMatch.NoEscape`**: over points of the `k`-th stage, the closure of this locus stays in the
  `(k+1)`-st stage.  Limits of fibre points over a point of the stage do not run into an open end
  of its fibre.  This is a closure form, at the ends of fibres, of the lifting of entrance paths in
  DD's constructible bundles; the poset form `MeshFamily.IsBundle.constructible` of the repo's
  meshes does not imply it, since it only sees the closures of strata inside the total space.
* **`PLMatch.exists_isCompact_of_noEscape`**: under `NoEscape` and local closedness of the `k`-th
  target stage, the local condition of `continuousOn_partner_loc` holds; so
  **`PLMatch.continuousOn_partner_of_noEscape`**: partners vary continuously.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric

namespace FCT.Mesh

namespace PLMatch

open PLTower MeshTower PLSecMesh NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {g : W (Fin.last n) → I}

/-- **The fibre point locus** at the level `k`: the points of the `(k+1)`-st stage lying in the
part of a fibre point. -/
def fibLocus (m : ∀ k : Fin (n + 1), Setoid (W k)) (k : ℕ) (hk : k < n) :
    Set (Fin (k + 1) → ℝ) :=
  {u | ∃ (hu : u ∈ W ⟨k + 1, by omega⟩) (w : W ⟨k + 1, by omega⟩),
    IsFibPt m k hk (Fin.init w.1) (w.1 (Fin.last k)) ∧ m ⟨k + 1, by omega⟩ ⟨u, hu⟩ w}

/-- **Fibre points do not escape**: at every level, the points of the closure of the fibre point
locus over points of the `k`-th stage lie in the `(k+1)`-st stage.  So a limit of fibre points over
a point of the stage is not an open end of its fibre. -/
def NoEscape (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (m : ∀ k : Fin (n + 1), Setoid (W k)) :
    Prop :=
  ∀ k (hk : k < n), ∀ v ∈ closure (fibLocus m k hk), Fin.init v ∈ W ⟨k, by omega⟩ →
    v ∈ W ⟨k + 1, by omega⟩

lemma norm_snoc_le {k : ℕ} {a : Fin k → ℝ} {b R : ℝ} (ha : ‖a‖ ≤ R) (hb : |b| ≤ R) :
    ‖(Fin.snoc a b : Fin (k + 1) → ℝ)‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg b).trans hb)).2 fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last, Real.norm_eq_abs] using hb
  · simpa only [Fin.snoc_castSucc] using (norm_le_pi_norm a j).trans ha

/-- **Partners stay in a compact part of the stage** when fibre points do not escape: under
`NoEscape` for the target partitions and local closedness of the `k`-th target stage, near each
point of `D` the points `(Φ x, p x)` lie in a compact subset of the `(k+1)`-st target stage.  This
is the local hypothesis of `continuousOn_partner_loc`.  The compact set is the closure of these
points near the point: over a compact part of the `k`-th stage the fibres are bounded, and the
limits are limits of fibre points over that compact part, so they lie in the stage. -/
theorem exists_isCompact_of_noEscape {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (hNE : NoEscape W m') (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    (hWk : IsLocallyClosed (W ⟨k, by omega⟩))
    {D : Set (Fin k → ℝ)} (hDZ : D ⊆ Z ⟨k, by omega⟩)
    {Φ : (Fin k → ℝ) → Fin k → ℝ} (hΦ : ContinuousOn Φ D)
    (hΦW : ∀ x ∈ D, Φ x ∈ W ⟨k, by omega⟩)
    {σ : (Fin k → ℝ) → ℝ} (hfib : ∀ x ∈ D, IsFibPt m k hk x (σ x))
    {p : (Fin k → ℝ) → ℝ} (hp : ∀ x ∈ D, Partner E m' k hk (Φ x) (Fin.snoc x (σ x)) (p x)) :
    ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∃ K : Set (Fin (k + 1) → ℝ), IsCompact K ∧
      K ⊆ W ⟨k + 1, by omega⟩ ∧ ∀ y ∈ D ∩ U, (Fin.snoc (Φ y) (p y) : Fin (k + 1) → ℝ) ∈ K := by
  intro x hx
  obtain ⟨M, hMB, -, hMW, -, -⟩ := hm'
  have hb := (NMesh.fibBdd_of_mem hMB hMW) k hk
  -- a compact part of the `k`-th stage around `Φ x`
  obtain ⟨r, hr, hC, hCe⟩ := exists_isCompact_inter_closedBall_of_isLocallyClosed hWk (hΦW x hx)
  set C := W ⟨k, by omega⟩ ∩ closedBall (Φ x) r
  -- bounded fibres over it
  obtain ⟨B₁, hB₁⟩ := hC.exists_bound_of_continuousOn (hb.2.1.mono inter_subset_left)
  obtain ⟨B₂, hB₂⟩ := hC.exists_bound_of_continuousOn (hb.2.2.mono inter_subset_left)
  obtain ⟨U, hU, hUD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hΦ x hx).preimage_mem_nhdsWithin (closedBall_mem_nhds (Φ x) hr))
  set S := {v : Fin (k + 1) → ℝ | ∃ y ∈ D ∩ U, v = Fin.snoc (Φ y) (p y)}
  have hSC : ∀ y ∈ D ∩ U, Φ y ∈ C := fun y hy ↦ ⟨hΦW y hy.1, hUD ⟨hy.2, hy.1⟩⟩
  set R := ‖Φ x‖ + r + max B₁ B₂
  have hS : S ⊆ closedBall 0 R := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff]
    obtain ⟨-, hs, -⟩ := hp y hy.1
    have hpf : p y ∈ NMesh.wfib W k hk (Φ y) := hs
    obtain ⟨hbb, hba⟩ := hb.1 _ (hΦW y hy.1)
    have h1 := csInf_le hbb hpf
    have h2 := le_csSup hba hpf
    have h3 := hB₁ _ (hSC y hy)
    have h4 := hB₂ _ (hSC y hy)
    rw [Real.norm_eq_abs, abs_le] at h3 h4
    have hΦy : ‖Φ y‖ ≤ ‖Φ x‖ + r := by
      have := (hSC y hy).2
      rw [mem_closedBall] at this
      linarith [norm_le_norm_add_const_of_dist_le this]
    have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ _ (hSC y hy))
    refine norm_snoc_le (by linarith [le_max_left B₁ B₂, norm_nonneg (Φ x)]) ?_
    rw [abs_le]
    constructor <;> linarith [le_max_left B₁ B₂, le_max_right B₁ B₂, norm_nonneg (Φ x)]
  refine ⟨U, hU, closure S, (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
    (closure_minimal hS isClosed_closedBall), fun v hv ↦ ?_, fun y hy ↦ subset_closure ⟨y, hy, rfl⟩⟩
  -- the limits lie in the stage
  have hSL : S ⊆ fibLocus m' k hk := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hv', hs, hrel⟩ := hp y hy.1
    refine ⟨hs, E.e ⟨k + 1, by omega⟩ ⟨_, hv'⟩, ?_, hrel⟩
    have hf := isFibPt_map E hZ hE hk (hDZ hy.1) hv' (hfib y hy.1)
    have hwe := snoc_map E hk (hDZ hy.1) hv'
    rw [← hwe, Fin.init_snoc, Fin.snoc_last]
    exact hf
  have hinit : Fin.init v ∈ C := by
    have hci : Continuous fun v : Fin (k + 1) → ℝ ↦ Fin.init v :=
      continuous_pi fun _ ↦ continuous_apply _
    have h := map_mem_closure hci hv
      (t := C) fun u hu ↦ by
        obtain ⟨y, hy, rfl⟩ := hu
        simpa only [Fin.init_snoc] using hSC y hy
    rwa [hC.isClosed.closure_eq] at h
  exact hNE k hk v (closure_mono hSL hv) hinit.1

/-- **Partners vary continuously when fibre points do not escape**: as `continuousOn_partner`,
without compactness of the target stages, under `NoEscape` for the target partitions and local
closedness of the `k`-th target stage (`continuousOn_partner_loc` with
`exists_isCompact_of_noEscape`). -/
theorem continuousOn_partner_of_noEscape {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (hNE : NoEscape W m') (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    (hWk : IsLocallyClosed (W ⟨k, by omega⟩))
    {D : Set (Fin k → ℝ)} (hDZ : D ⊆ Z ⟨k, by omega⟩)
    {Φ : (Fin k → ℝ) → Fin k → ℝ} (hΦ : ContinuousOn Φ D)
    (hΦW : ∀ x ∈ D, Φ x ∈ W ⟨k, by omega⟩)
    (hinv : ∀ x (hx : x ∈ D), m' ⟨k, by omega⟩ ⟨Φ x, hΦW x hx⟩ (E.e ⟨k, by omega⟩ ⟨x, hDZ hx⟩))
    {σ : (Fin k → ℝ) → ℝ} (hσ : ContinuousOn σ D) (hfib : ∀ x ∈ D, IsFibPt m k hk x (σ x))
    {p : (Fin k → ℝ) → ℝ} (hp : ∀ x ∈ D, Partner E m' k hk (Φ x) (Fin.snoc x (σ x)) (p x)) :
    ContinuousOn p D :=
  continuousOn_partner_loc hm' E hZ hE hk hDZ hΦ hΦW hinv hσ hfib hp
    (exists_isCompact_of_noEscape hm' hNE E hZ hE hk hWk hDZ hΦ hΦW hfib hp)

/-- **No escape is kept by framed homeomorphisms**: if fibre points do not escape for the source
partitions `m`, they do not for the corresponding target partitions `m'`.  A sequence of target
fibre points over points converging in the `k`-th target stage pulls back to source fibre points
over points converging in the `k`-th source stage; their fibres are bounded there, so a
subsequence converges, in the source stage by `NoEscape`, and its image is the limit. -/
theorem NoEscape.map {m : ∀ k : Fin (n + 1), Setoid (Z k)} {m' : ∀ k : Fin (n + 1), Setoid (W k)}
    (hNE : NoEscape Z m) (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hW : FramedHomeo.ProjClosed W) (hb : NMesh.FibBdd Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) : NoEscape W m' := by
  intro k hk v hv hvk
  have hE' : ∀ k a b, m k ((E.symm hZ).e k a) ((E.symm hZ).e k b) ↔ m' k a b := fun k a b ↦ by
    rw [← hE]
    simp only [FramedHomeo.symm, Homeomorph.apply_symm_apply]
  -- the preimages of the target locus lie in the source locus
  have hpre : ∀ u : W ⟨k + 1, by omega⟩, u.1 ∈ fibLocus m' k hk →
      ((E.e ⟨k + 1, by omega⟩).symm u).1 ∈ fibLocus m k hk := by
    intro u hu'
    obtain ⟨hu0, w, hf, hrel⟩ := hu'
    obtain ⟨x, t, hxt⟩ : ∃ x t, (Fin.snoc x t : Fin (k + 1) → ℝ) = w.1 :=
      ⟨_, _, Fin.snoc_init_self w.1⟩
    have hw : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ := hxt ▸ w.2
    obtain rfl : (⟨Fin.snoc x t, hw⟩ : W ⟨k + 1, by omega⟩) = w := Subtype.ext hxt
    have hx : x ∈ W ⟨k, by omega⟩ := by simpa only [Fin.init_snoc] using hW k hk _ hw
    simp only [Fin.init_snoc, Fin.snoc_last] at hf
    have hf' := isFibPt_map (E.symm hZ) hW hE' hk hx hw hf
    have hwe := snoc_map (E.symm hZ) hk hx hw
    refine ⟨((E.e ⟨k + 1, by omega⟩).symm u).2, (E.symm hZ).e ⟨k + 1, by omega⟩ ⟨_, hw⟩, ?_, ?_⟩
    · rw [← hwe, Fin.init_snoc, Fin.snoc_last]
      exact hf'
    · exact (hE' _ u ⟨_, hw⟩).2 hrel
  have hcinit : Continuous fun v : Fin (k + 1) → ℝ ↦ Fin.init v :=
    continuous_pi fun _ ↦ continuous_apply _
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hv
  have huW : ∀ i, u i ∈ W ⟨k + 1, by omega⟩ := fun i ↦ (hu i).1
  set z : ℕ → Z ⟨k + 1, by omega⟩ := fun i ↦ (E.e ⟨k + 1, by omega⟩).symm ⟨u i, huW i⟩
  have hzL : ∀ i, (z i).1 ∈ fibLocus m k hk := fun i ↦ hpre ⟨u i, huW i⟩ (hu i)
  -- the base points converge in the `k`-th source stage
  have hiW : ∀ i, Fin.init (u i) ∈ W ⟨k, by omega⟩ := fun i ↦ hW k hk _ (huW i)
  set b := (E.e ⟨k, by omega⟩).symm ⟨Fin.init v, hvk⟩
  have hzi : (fun i ↦ Fin.init (z i).1) =
      fun i ↦ ((E.e ⟨k, by omega⟩).symm ⟨Fin.init (u i), hiW i⟩).1 :=
    funext fun i ↦ (E.symm hZ).framed k hk ⟨u i, huW i⟩ (hiW i)
  have hb' : Tendsto (fun i ↦ Fin.init (z i).1) atTop (𝓝 b.1) := by
    rw [hzi]
    exact (continuous_subtypeVal.tendsto _).comp
      (((E.e ⟨k, by omega⟩).symm.continuous.tendsto _).comp
        (tendsto_subtype_rng.2 ((hcinit.tendsto v).comp hlim)))
  have hzk : ∀ i, Fin.init (z i).1 ∈ Z ⟨k, by omega⟩ := fun i ↦ hZ k hk _ (z i).2
  have hbw : Tendsto (fun i ↦ Fin.init (z i).1) atTop (𝓝[Z ⟨k, by omega⟩] b.1) :=
    tendsto_nhdsWithin_iff.2 ⟨hb', Eventually.of_forall hzk⟩
  -- the fibres over them are bounded
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_range_of_tendsto _ (((hb k hk).2.1 b.1 b.2).tendsto.comp hbw))
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_range_of_tendsto _ (((hb k hk).2.2 b.1 b.2).tendsto.comp hbw))
  obtain ⟨C₃, hC₃⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hb')
  set R := max C₃ (max C₁ C₂)
  have hzR : ∀ i, (z i).1 ∈ closedBall (0 : Fin (k + 1) → ℝ) R := by
    intro i
    rw [mem_closedBall_zero_iff, ← Fin.snoc_init_self (z i).1]
    have h1 := hC₁ _ ⟨i, rfl⟩
    have h2 := hC₂ _ ⟨i, rfl⟩
    have h3 := hC₃ _ ⟨i, rfl⟩
    simp only [comp_apply, Real.norm_eq_abs, abs_le] at h1 h2 h3
    have hl : (z i).1 (Fin.last k) ∈ NMesh.wfib Z k hk (Fin.init (z i).1) := by
      show (Fin.snoc (Fin.init (z i).1) ((z i).1 (Fin.last k)) : Fin (k + 1) → ℝ) ∈
        Z ⟨k + 1, by omega⟩
      rw [Fin.snoc_init_self]
      exact (z i).2
    obtain ⟨hbb, hba⟩ := (hb k hk).1 _ (hzk i)
    have h4 := csInf_le hbb hl
    have h5 := le_csSup hba hl
    refine norm_snoc_le ((h3).trans (le_max_left _ _)) ?_
    rw [abs_le]
    constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂, le_max_right C₃ (max C₁ C₂)]
  obtain ⟨z', -, φ, hφ, hz'⟩ := tendsto_subseq_of_bounded isBounded_closedBall hzR
  -- the limit lies in the source stage, and its image is `v`
  have hz'c : z' ∈ closure (fibLocus m k hk) :=
    mem_closure_of_tendsto hz' (Eventually.of_forall fun i ↦ hzL (φ i))
  have hz'b : Fin.init z' = b.1 :=
    tendsto_nhds_unique ((hcinit.tendsto z').comp hz') (hb'.comp hφ.tendsto_atTop)
  have hz'Z := hNE k hk z' hz'c (by rw [hz'b]; exact b.2)
  have hE1 : Tendsto (fun i ↦ (E.e ⟨k + 1, by omega⟩ (z (φ i))).1) atTop
      (𝓝 (E.e ⟨k + 1, by omega⟩ ⟨z', hz'Z⟩).1) :=
    (continuous_subtypeVal.tendsto _).comp (((E.e _).continuous.tendsto _).comp
      (tendsto_subtype_rng.2 hz'))
  have hE2 : (fun i ↦ (E.e ⟨k + 1, by omega⟩ (z (φ i))).1) = u ∘ φ := funext fun i ↦ by
    simp only [z, Homeomorph.apply_symm_apply, comp_apply]
  rw [hE2] at hE1
  rw [tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) hE1]
  exact (E.e _ _).2

end PLMatch

end FCT.Mesh
