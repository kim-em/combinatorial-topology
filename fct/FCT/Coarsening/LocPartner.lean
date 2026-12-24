module

public import FCT.Coarsening.PLMatch
public import FCT.Coarsening.LocClosed

/-!
# Partners over non-compact stages

Local forms of the continuity of partners (FCT/Coarsening/PLMatch.lean), towards the flat framed
Hauptvermutung for locally closed supports (`NMesh.FlatFramedHauptvermutungLocClosed`; DD
arXiv:2112.14700, Cor 5.6).  The compact forms take a compact `(k+1)`-st target stage; here it is
enough that, near each point, the points `(Φ x, p x)` stay in a compact part of that stage.

* **`PLSecMesh.continuousOn_of_rel_of_subset`**: partners of isolated points along continuous data
  vary continuously when the points `(Φ x, p x)` lie in one compact part of the stage.
* **`PLSecMesh.continuousOn_of_rel_loc`**: the same when this holds near each point.
* **`PLMatch.continuousOn_partner_loc`**: partners along a framed homeomorphism vary continuously,
  under the same local condition.

Some local condition of this kind is needed: local closedness of the target stage alone does not
keep the closed graph argument inside the stage, since a limit of isolated points can sit at an
open end of a fibre.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter

namespace FCT.Mesh

namespace PLSecMesh

open MeshTower

/-- **Partners of isolated points vary continuously, inside a compact part of the stage**: in an
`n`-mesh bundle tower, let `u x` be isolated over `c x` and `p x` lie over `Φ x` in the stratum of
`(c x, u x)`, with `Φ x` and `c x` in one stratum, for `x` in a set `D`.  If `Φ`, `c`, `u` are
continuous on `D` and the points `(Φ x, p x)` lie in a compact subset `K` of the `(k+1)`-st stage,
then `p` is continuous on `D`.  As for `continuousOn_of_rel`, the graph of `p` is closed: its
limit points over `D` lie in `K`, so in the stage. -/
theorem continuousOn_of_rel_of_subset {n : ℕ} {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {M : NMesh n} (hM : M.IsBundleTower)
    (hMW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ W k)
    {k : ℕ} (hk : k < n) {K : Set (Fin (k + 1) → ℝ)} (hK : IsCompact K)
    (hKW : K ⊆ W ⟨k + 1, by omega⟩) {D : Set (Fin k → ℝ)}
    {Φ c : (Fin k → ℝ) → Fin k → ℝ} {u p : (Fin k → ℝ) → ℝ} (hΦ : ContinuousOn Φ D)
    (hc : ContinuousOn c D) (hu : ContinuousOn u D) (hiso : ∀ x ∈ D, IsoPt M k ((), c x) (u x))
    (hrel : ∀ x ∈ D, M.Rel k ((), Φ x) ((), c x))
    (hp : ∀ x ∈ D, M.Rel (k + 1) ((), Fin.snoc (Φ x) (p x)) ((), Fin.snoc (c x) (u x)))
    (hpK : ∀ x ∈ D, (Fin.snoc (Φ x) (p x) : Fin (k + 1) → ℝ) ∈ K) :
    ContinuousOn p D := by
  classical
  have hmem : ∀ v : Fin (k + 1) → ℝ, M.Mem (k + 1) ((), v) ↔ v ∈ W ⟨k + 1, by omega⟩ :=
    hMW ⟨k + 1, by omega⟩
  set Kc := (fun v : Fin (k + 1) → ℝ ↦ v (Fin.last k)) '' K
  have hKc : IsCompact Kc := hK.image (continuous_apply _)
  have : CompactSpace Kc := isCompact_iff_compactSpace.1 hKc
  have hpKc : ∀ x ∈ D, p x ∈ Kc := fun x hx ↦
    ⟨_, hpK x hx, by simp only [Fin.snoc_last]⟩
  let F : D → Kc := fun x ↦ ⟨p x.1, hpKc x.1 x.2⟩
  suffices hF : Continuous F by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp hF
  refine continuous_of_isClosed_graph ?_
  -- the two points over a point of the graph
  let α : D × Kc → PUnit.{1} × (Fin (k + 1) → ℝ) := fun q ↦ ((), Fin.snoc (c q.1.1) (u q.1.1))
  let β : D × Kc → PUnit.{1} × (Fin (k + 1) → ℝ) := fun q ↦ ((), Fin.snoc (Φ q.1.1) q.2.1)
  have hα : Continuous α := continuous_const.prodMk
    (Continuous.finSnoc (hc.domRestrict.comp continuous_fst) (hu.domRestrict.comp continuous_fst))
  have hβ : Continuous β := continuous_const.prodMk
    (Continuous.finSnoc (hΦ.domRestrict.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd))
  have hgr : ∀ q ∈ F.graph, β q = ((), Fin.snoc (Φ q.1.1) (p q.1.1)) := by
    intro q hq
    have hq : F q.1 = q.2 := hq
    simp only [β, ← hq, F]
  -- finitely many strata
  have hfin : (range pointStrat.{0, 0}).Finite :=
    (Set.finite_singleton PUnit.unit).subset (by rintro _ ⟨b, rfl⟩; rfl)
  obtain ⟨t, ht⟩ := M.exists_finset_rel hfin (k + 1)
  let A : PUnit.{1} × (Fin (k + 1) → ℝ) → Set (D × Kc) := fun r ↦
    {q | q ∈ F.graph ∧ M.Rel (k + 1) r (α q)}
  have hcov : F.graph ⊆ ⋃ r ∈ (t : Set _), A r := by
    intro q hq
    obtain ⟨y, hy, hr⟩ := ht _ (hp q.1.1 q.1.2).mem.2
    exact mem_iUnion₂.2 ⟨y, hy, hq, hr.symm⟩
  have hKcl : IsClosed {z : PUnit.{1} × (Fin (k + 1) → ℝ) | z.2 ∈ K} :=
    hK.isClosed.preimage continuous_snd
  rw [← closure_subset_iff_isClosed]
  refine (closure_mono hcov).trans ?_
  rw [t.finite_toSet.closure_biUnion]
  refine iUnion₂_subset fun r _ q hq ↦ ?_
  obtain ⟨q₀, hq₀, hr₀⟩ := closure_nonempty_iff.1 ⟨q, hq⟩
  set R := {z | M.Rel (k + 1) r z}
  have hAR : ∀ q' ∈ A r, α q' ∈ R ∧ β q' ∈ R := by
    rintro q' ⟨hq', hr'⟩
    refine ⟨hr', ?_⟩
    show M.Rel (k + 1) r (β q')
    rw [hgr q' hq']
    exact hr'.trans (hp q'.1.1 q'.1.2).symm
  have hαq : α q ∈ closure R := map_mem_closure hα hq fun q' hq' ↦ (hAR q' hq').1
  have hβq : β q ∈ closure R := map_mem_closure hβ hq fun q' hq' ↦ (hAR q' hq').2
  -- the limit points stay in the stage
  have hβK : (β q).2 ∈ K := by
    have h := map_mem_closure hβ hq (t := {z | z.2 ∈ K}) fun q' hq' ↦ by
      show (β q').2 ∈ K
      rw [hgr q' hq'.1]
      exact hpK q'.1.1 q'.1.2
    rw [hKcl.closure_eq] at h
    exact h
  have hαW : (α q).2 ∈ W ⟨k + 1, by omega⟩ := (hmem _).1 (hp q.1.1 q.1.2).mem.2
  -- the stratum `R` is that of an isolated point
  have hrm : M.Mem (k + 1) r := hr₀.mem.1
  have hisoR : IsoPt M k (r.1, Fin.init r.2) (r.2 (Fin.last k)) := by
    have e : (r.1, Fin.snoc (Fin.init r.2) (r.2 (Fin.last k))) = r :=
      Prod.ext rfl (Fin.snoc_init_self r.2)
    refine (isoPt_congr M k (r.1, Fin.init r.2) ((), c q₀.1.1) _ _ ?_).2 (hiso _ q₀.1.2)
    rw [e]
    exact hr₀
  have hab := rel_of_mem_closure M hM k ⟨r, hrm⟩ ⟨β q, (hmem _).2 (hKW hβK)⟩
    ⟨α q, (hmem _).2 hαW⟩ hisoR hβq hαq (by
      simp only [β, α, Fin.init_snoc]
      exact hrel q.1.1 q.1.2)
  -- partners are unique
  have hpq := hp q.1.1 q.1.2
  have hisoΦ : IsoPt M k ((), Φ q.1.1) (p q.1.1) :=
    (isoPt_congr M k _ _ _ _ hpq).2 (hiso _ q.1.2)
  have e := hisoΦ q.2.1 (hab.trans hpq.symm)
  show F q.1 = q.2
  exact Subtype.ext e.symm

/-- **Partners of isolated points vary continuously, locally**: as
`continuousOn_of_rel_of_subset`, when near each point of `D` the points `(Φ x, p x)` lie in a
compact part of the `(k+1)`-st stage.  For a compact stage this always holds
(`continuousOn_of_rel`). -/
theorem continuousOn_of_rel_loc {n : ℕ} {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {M : NMesh n} (hM : M.IsBundleTower)
    (hMW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ W k)
    {k : ℕ} (hk : k < n) {D : Set (Fin k → ℝ)}
    {Φ c : (Fin k → ℝ) → Fin k → ℝ} {u p : (Fin k → ℝ) → ℝ} (hΦ : ContinuousOn Φ D)
    (hc : ContinuousOn c D) (hu : ContinuousOn u D) (hiso : ∀ x ∈ D, IsoPt M k ((), c x) (u x))
    (hrel : ∀ x ∈ D, M.Rel k ((), Φ x) ((), c x))
    (hp : ∀ x ∈ D, M.Rel (k + 1) ((), Fin.snoc (Φ x) (p x)) ((), Fin.snoc (c x) (u x)))
    (hloc : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∃ K : Set (Fin (k + 1) → ℝ), IsCompact K ∧
      K ⊆ W ⟨k + 1, by omega⟩ ∧ ∀ y ∈ D ∩ U, (Fin.snoc (Φ y) (p y) : Fin (k + 1) → ℝ) ∈ K) :
    ContinuousOn p D := by
  intro x hx
  obtain ⟨U, hU, K, hK, hKW, hpK⟩ := hloc x hx
  have h := continuousOn_of_rel_of_subset hM hMW hk hK hKW (hΦ.mono inter_subset_left)
    (hc.mono inter_subset_left) (hu.mono inter_subset_left) (fun y hy ↦ hiso y hy.1)
    (fun y hy ↦ hrel y hy.1) (fun y hy ↦ hp y hy.1) hpK
  exact (h x ⟨hx, mem_of_mem_nhds hU⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin D hU)

end PLSecMesh

namespace PLMatch

open PLTower MeshTower PLSecMesh NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {g : W (Fin.last n) → I}

/-- **Partners vary continuously, locally**: as `continuousOn_partner`, without compactness of the
target stage, when near each point of `D` the points `(Φ x, p x)` lie in a compact part of the
`(k+1)`-st target stage (`PLSecMesh.continuousOn_of_rel_loc`). -/
theorem continuousOn_partner_loc {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    {D : Set (Fin k → ℝ)} (hDZ : D ⊆ Z ⟨k, by omega⟩)
    {Φ : (Fin k → ℝ) → Fin k → ℝ} (hΦ : ContinuousOn Φ D)
    (hΦW : ∀ x ∈ D, Φ x ∈ W ⟨k, by omega⟩)
    (hinv : ∀ x (hx : x ∈ D), m' ⟨k, by omega⟩ ⟨Φ x, hΦW x hx⟩ (E.e ⟨k, by omega⟩ ⟨x, hDZ hx⟩))
    {σ : (Fin k → ℝ) → ℝ} (hσ : ContinuousOn σ D) (hfib : ∀ x ∈ D, IsFibPt m k hk x (σ x))
    {p : (Fin k → ℝ) → ℝ} (hp : ∀ x ∈ D, Partner E m' k hk (Φ x) (Fin.snoc x (σ x)) (p x))
    (hloc : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∃ K : Set (Fin (k + 1) → ℝ), IsCompact K ∧
      K ⊆ W ⟨k + 1, by omega⟩ ∧ ∀ y ∈ D ∩ U, (Fin.snoc (Φ y) (p y) : Fin (k + 1) → ℝ) ∈ K) :
    ContinuousOn p D := by
  classical
  obtain ⟨M, hMB, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  let c : (Fin k → ℝ) → Fin k → ℝ := fun x ↦
    if hx : x ∈ Z ⟨k, by omega⟩ then (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1 else x
  let u : (Fin k → ℝ) → ℝ := fun x ↦
    if hv : (Fin.snoc x (σ x) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ then
      (E.e ⟨k + 1, by omega⟩ ⟨_, hv⟩).1 (Fin.last k) else 0
  have hc : ∀ x (hx : x ∈ D), c x = (E.e ⟨k, by omega⟩ ⟨x, hDZ hx⟩).1 := fun x hx ↦ by
    simp only [c, hDZ hx, ↓reduceDIte]
  have hu : ∀ x (hx : x ∈ D), u x =
      (E.e ⟨k + 1, by omega⟩ ⟨_, (hfib x hx).1⟩).1 (Fin.last k) := fun x hx ↦ by
    simp only [u, (hfib x hx).1, ↓reduceDIte]
  have hcu : ∀ x (hx : x ∈ D), (Fin.snoc (c x) (u x) : Fin (k + 1) → ℝ) =
      (E.e ⟨k + 1, by omega⟩ ⟨_, (hfib x hx).1⟩).1 := fun x hx ↦ by
    rw [hc x hx, hu x hx]
    exact snoc_map E hk (hDZ hx) (hfib x hx).1
  refine continuousOn_of_rel_loc (c := c) (u := u) hMB hMW hk hΦ ?_ ?_ (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hloc
  · rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict c = fun x : D ↦ (E.e ⟨k, by omega⟩ ⟨x.1, hDZ x.2⟩).1 :=
      funext fun x ↦ hc x.1 x.2
    rw [this]
    exact continuous_subtypeVal.comp ((E.e _).continuous.comp
      (continuous_subtypeVal.subtype_mk _))
  · rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict u = fun x : D ↦
        (E.e ⟨k + 1, by omega⟩ ⟨_, (hfib x.1 x.2).1⟩).1 (Fin.last k) :=
      funext fun x ↦ hu x.1 x.2
    rw [this]
    refine (continuous_apply _).comp (continuous_subtypeVal.comp ((E.e _).continuous.comp
      (Continuous.subtype_mk ?_ _)))
    exact Continuous.finSnoc (A := fun _ ↦ ℝ) continuous_subtypeVal hσ.domRestrict
  · have hf := isFibPt_map E hZ hE hk (hDZ hx) (hfib x hx).1 (hfib x hx)
    rw [← hc x hx, ← hu x hx] at hf
    exact ((isFibPt_iff_isoPt hMW hk).1 hf).2
  · rw [hc x hx]
    exact rel_of_stageSetoid hMW (hinv x hx)
  · obtain ⟨_, h⟩ := rel_of_partner hMW (hp x hx)
    rw [hcu x hx]
    exact h

end PLMatch

end FCT.Mesh
