module

public import FCT.Coarsening.LocNE
public import FCT.Coarsening.LocSecTower

/-!
# Partners over section towers with open or closed fibre ends

Towards the flat framed Hauptvermutung for locally closed supports
(`NMesh.FlatFramedHauptvermutungLocClosed`; Dorn–Douglas, *Framed combinatorial topology*,
arXiv:2112.14700, Cor 5.6): the partner functions of the compact proof (`PLMatch.exists_partner`,
FCT/Coarsening/PLMatch.lean) for the section towers with open or closed fibre ends of
FCT/Coarsening/LocSecTower.lean.

In the compact proof the positions relative to a section tower are the strata of a refining mesh
(`PLSecMesh.mem_refiningNMeshes`), so they refine the coarsest refining mesh.  For section towers
with open fibre ends this argument fails: a section may run, over a stratum of positions, into an
open end of the fibres over a point of its closure (for a triangulation of `[0,1] × [0,1)` this
happens at every vertex on the open top edge), and then no mesh has that section as a cut.  Here
that positions refine the partitions is a hypothesis (`PLTower.SecTowerOC.PosRefines`); by
**`PLTower.SecTowerOC.PosRefines.of_top`** it is needed at the top stage only (strata project to
strata, **`MeshTower.rel_of_rel_snoc`**).

* `PLTower.SecTowerOC.SameOrder`, `SameEnds`, `PosRefines`: the sections are in the same order
  and the fibre ends of the same types over points of the same position, and points of the same
  position lie in the same part.
* **`PLTower.SecTowerOC.exists_eq_of_isFibPt`**: fibre points are section values (an open gap
  between section values has a single position).
  **`PLTower.SecTowerOC.isFibPt_iff_of_pc_eq`**: whether a section value is a fibre point depends
  only on the position of the base point.
* **`PLMatch.isFibPt_of_mem_closure`**: in a stage of a mesh, limits of fibre points are fibre
  points.  **`PLMatch.isFibPt_of_mem_closure_fibSet`**: when fibre points do not escape, the base
  points over which a continuous section is a fibre point form a closed subset of the stage.
* **`PLLocFin.exists_space_eq_inter`**: the polyhedron of a finite complex cut by a convex
  polyhedron is the polyhedron of a finite complex.
* **`PLTower.SecTowerOC.exists_pc_fns`** (positions are given by signs) and
  **`PLTower.SecTowerOC.exists_fibSet_inter_eq`**: the part of the fibre-point set of a section in
  a convex polyhedron that misses the frontier of the stage is the polyhedron of a finite complex.
* **`PLTower.SecTowerOC.exists_partner`**: the partner functions are piecewise linear on the
  fibre-point sets: continuous by `PLMatch.continuousOn_partner_of_noEscape`, and on each piece of a
  shell cover of the stage (`PLLocFin.exists_shellCover`) a continuous selection of target section
  values (`PLFibPt.isPLOn_of_select`).
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter

namespace FCT.Mesh

namespace MeshTower

/-- **Strata project to strata**: two points of the `(k+1)`-st stage in one stratum lie over points
of one stratum of the `k`-th stage. -/
theorem rel_of_rel_snoc : {n : ℕ} → {B : Type*} → [TopologicalSpace B] → {S : Type*} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x z : B × (Fin k → ℝ)) → (t t' : ℝ) →
    M.Rel (k + 1) (x.1, Fin.snoc x.2 t) (z.1, Fin.snoc z.2 t') → M.Rel k x z
  | 0, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | _ + 1, _, _, _, _, ⟨F, T⟩, 0, x, z, t, t', h => by
    obtain ⟨b, e⟩ := x
    obtain ⟨b', e'⟩ := z
    obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : e' = Fin.elim0 := Subsingleton.elim _ _
    simp only [PLSecMesh.snoc_elim0] at h
    obtain ⟨hx, hz, h⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 h
    rw [rel_zero] at h
    exact congrArg Prod.fst h
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, x, z, t, t', h => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    simp only at h ⊢
    rw [← Fin.cons_snoc_eq_snoc_cons y w t, ← Fin.cons_snoc_eq_snoc_cons y' w' t'] at h
    obtain ⟨hx, hz, h⟩ := (rel_cons F T (k + 1) _ _ _ _ _ _).1 h
    exact (rel_cons F T k _ _ _ _ _ _).2 ⟨hx, hz, rel_of_rel_snoc T k _ _ t t' h⟩

end MeshTower

namespace PLMatch

open PLTower MeshTower PLSecMesh NMesh

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Limits of fibre points are fibre points** in a stage of a mesh: the fibre points of the stage
partitions of a refining mesh are closed in the stage (`PLFibPt.isClosed_isoPt`). -/
theorem isFibPt_of_mem_closure {I : Type*} {f : Z (Fin.last n) → I}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : m ∈ refiningNMeshes Z f) {k : ℕ} (hk : k < n)
    {v : Fin (k + 1) → ℝ} (hv : v ∈ Z ⟨k + 1, by omega⟩)
    (hcl : v ∈ closure {u : Fin (k + 1) → ℝ | IsFibPt m k hk (Fin.init u) (u (Fin.last k))}) :
    IsFibPt m k hk (Fin.init v) (v (Fin.last k)) := by
  obtain ⟨M, hM, -, hMZ, hmM, -⟩ := hm
  obtain rfl : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k) := funext hmM
  have hfin : (range pointStrat.{0, 0}).Finite :=
    (Set.finite_singleton PUnit.unit).subset (by rintro _ ⟨b, rfl⟩; rfl)
  have hA := isClosed_isoPt M hM hfin k
  let g : Z ⟨k + 1, by omega⟩ → M.Stage (k + 1) := fun v ↦
    ⟨((), v.1), (hMZ ⟨k + 1, by omega⟩ v.1).2 v.2⟩
  have hg : Continuous g := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have hsub : (⟨v, hv⟩ : Z _) ∈
      closure (g ⁻¹' {x | IsoPt M k (x.1.1, Fin.init x.1.2) (x.1.2 (Fin.last k))}) := by
    rw [closure_subtype]
    refine closure_mono (fun u hu ↦ ?_) hcl
    have h := (isFibPt_iff_isoPt hMZ hk).1 hu
    rw [Fin.snoc_init_self] at h
    exact ⟨⟨u, h.1⟩, h.2, rfl⟩
  rw [(hA.preimage hg).closure_eq] at hsub
  rw [isFibPt_iff_isoPt hMZ hk, Fin.snoc_init_self]
  exact ⟨hv, hsub⟩

/-- **The fibre-point set of a section is closed in the stage** when fibre points do not escape:
a point of the stage in the closure of the set of base points over which a continuous section is
a fibre point lies in that set.  The limit of the section points lies in the next stage by
`NoEscape`, and there it is a fibre point by `isFibPt_of_mem_closure`. -/
theorem isFibPt_of_mem_closure_fibSet {I : Type*} {f : Z (Fin.last n) → I}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : m ∈ refiningNMeshes Z f) (hNE : NoEscape Z m)
    {k : ℕ} (hk : k < n) {g : (Fin k → ℝ) → ℝ} (hg : ContinuousOn g (Z ⟨k, by omega⟩))
    {x : Fin k → ℝ}
    (hx : x ∈ closure {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (g x)})
    (hxZ : x ∈ Z ⟨k, by omega⟩) : IsFibPt m k hk x (g x) := by
  set D := {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (g x)}
  set φ : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun x ↦ Fin.snoc x (g x)
  have hφ : ContinuousOn φ (Z ⟨k, by omega⟩) :=
    ContinuousOn.finSnoc (π := fun _ ↦ ℝ) continuousOn_id hg
  have hv : φ x ∈ closure (φ '' D) :=
    ((hφ x hxZ).mono fun y (hy : y ∈ D) ↦ hy.1).mem_closure_image hx
  have hsF : φ '' D ⊆ {u : Fin (k + 1) → ℝ | IsFibPt m k hk (Fin.init u) (u (Fin.last k))} := by
    rintro _ ⟨y, (hy : y ∈ D), rfl⟩
    simpa only [φ, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using hy.2
  have hsL : φ '' D ⊆ fibLocus m k hk := by
    rintro _ ⟨y, (hy : y ∈ D), rfl⟩
    exact ⟨hy.2.1, ⟨_, hy.2.1⟩, hsF ⟨y, hy, rfl⟩, Setoid.refl' _ _⟩
  have hvZ : φ x ∈ Z ⟨k + 1, by omega⟩ :=
    hNE k hk _ (closure_mono hsL hv) (by simpa only [φ, Fin.init_snoc] using hxZ)
  have := isFibPt_of_mem_closure hm hk hvZ (closure_mono hsF hv)
  simpa only [φ, Fin.init_snoc, Fin.snoc_last] using this

end PLMatch

namespace PLLocFin

/-- **A finite complex cut by a convex polyhedron**: the intersection of the polyhedron of a finite
complex with a convex polyhedron is the polyhedron of a finite complex (the simplices of a
subdivision on which the inequalities of the polyhedron do not change sign). -/
theorem exists_space_eq_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∩ P := by
  obtain ⟨K', hK'K, hK', hsub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty
      (J := Unit) hK (C := fun _ ↦ P) fun _ ↦ hP
  refine ⟨K'.restrictConvexHull P, hK'.subset fun s hs ↦
    (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hs).1, ?_⟩
  rw [Geometry.SimplicialComplex.space_restrictConvexHull fun s hs hne ↦ hsub s hs () hne,
    hK'K.space_eq]

end PLLocFin

namespace PLTower.SecTowerOC

open PLSecMesh PLMatch NMesh MeshTower

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {N : ℕ → ℕ}

variable (T : SecTowerOC n Z N) in
/-- The sections are in the same order over points of the same position. -/
def SameOrder : Prop :=
  ∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
    y ∈ Z ⟨k, by omega⟩ → pc T.σ N k x = pc T.σ N k y →
      ∀ i ≤ N k, ∀ j ≤ N k, (T.σ k i x ≤ T.σ k j x ↔ T.σ k i y ≤ T.σ k j y)

variable (T : SecTowerOC n Z N) in
/-- The fibre ends have the same types over points of the same position. -/
def SameEnds : Prop :=
  ∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
    y ∈ Z ⟨k, by omega⟩ → pc T.σ N k x = pc T.σ N k y →
      (T.loC k x ↔ T.loC k y) ∧ (T.hiC k x ↔ T.hiC k y)

variable (T : SecTowerOC n Z N) in
/-- **Positions refine the partitions `m`**: points of a stage with the same position lie in the
same part.  For section towers with closed fibres and `m` the coarsest refining mesh this is
`PLSecMesh.rel_of_pc_eq`. -/
def PosRefines (m : ∀ k : Fin (n + 1), Setoid (Z k)) : Prop :=
  ∀ (k : Fin (n + 1)) (x y : Z k), pc T.σ N k x.1 = pc T.σ N k y.1 → m k x y

variable {T : SecTowerOC n Z N}

lemma sec_le {k : ℕ} (hk : k < n) {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N k) : T.σ k i x ≤ T.σ k j x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (T.mono k hk j (by omega) x hx)

/-- **Fibre points are section values** when positions refine the partitions: otherwise a fibre
point lies in an open gap between section values, where all points have the same position. -/
theorem exists_eq_of_isFibPt {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hpos : T.PosRefines m)
    {k : ℕ} (hk : k < n) {x : Fin k → ℝ} {t : ℝ} (ht : IsFibPt m k hk x t) :
    ∃ j ≤ N k, T.σ k j x = t := by
  classical
  obtain ⟨h, hiso⟩ := ht
  have hs := (T.supp k hk _).1 h
  rw [Fin.init_snoc, Fin.snoc_last] at hs
  by_contra hne
  simp only [not_exists, not_and] at hne
  have htN : t < T.σ k (N k) x := lt_of_le_of_ne hs.2.2.1 fun e ↦ hne _ le_rfl e.symm
  have ht0 : T.σ k 0 x < t := lt_of_le_of_ne hs.2.1 fun e ↦ hne _ (Nat.zero_le _) e
  set A := ((Finset.range (N k + 1)).filter fun j ↦ t < T.σ k j x).image fun j ↦ T.σ k j x
  have hA : A.Nonempty := ⟨_, Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), htN⟩)⟩
  have htb : t < A.min' hA := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.1 (A.min'_mem hA)
    rw [← he]; exact (Finset.mem_filter.1 hj).2
  have hb : ∀ j ≤ N k, t < T.σ k j x → A.min' hA ≤ T.σ k j x := fun j hj htj ↦
    A.min'_le _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), htj⟩))
  set t' := (t + A.min' hA) / 2
  have htt' : t < t' := by simp only [t']; linarith
  have ht'b : t' < A.min' hA := by simp only [t']; linarith
  have ht'N : t' < T.σ k (N k) x := ht'b.trans_le (hb _ le_rfl htN)
  have h' : (Fin.snoc x t' : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := by
    rw [T.supp k hk, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hs.1, (ht0.trans htt').le, ht'N.le, fun e ↦ absurd e (ht0.trans htt').ne',
      fun e ↦ absurd e ht'N.ne⟩
  have hpc : pc T.σ N (k + 1) (Fin.snoc x t') = pc T.σ N (k + 1) (Fin.snoc x t) := by
    simp only [pc_succ, Fin.init_snoc, Fin.snoc_last]
    congr 1
    refine cnt_congr fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (hne j hj) with hlt | hgt
    · exact ⟨iff_of_true (hlt.trans htt') hlt, iff_of_true (hlt.trans htt').le hlt.le⟩
    · have := hb j hj hgt
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
  have := hiso t' h' (hpos ⟨k + 1, by omega⟩ ⟨_, h'⟩ ⟨_, h⟩ hpc)
  linarith

/-- The point of a section over a point of the stage lies in the next stage unless it is an open
end of the fibre. -/
lemma snoc_sec_mem_iff {k : ℕ} (hk : k < n) {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {j : ℕ}
    (hj : j ≤ N k) :
    (Fin.snoc x (T.σ k j x) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ ↔
      (T.σ k j x = T.σ k 0 x → T.loC k x) ∧ (T.σ k j x = T.σ k (N k) x → T.hiC k x) := by
  rw [T.supp k hk, Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hx, sec_le hk hx (Nat.zero_le j) hj, sec_le hk hx hj le_rfl, h⟩⟩

/-- **Being a fibre point is determined by position**: when positions refine the stage partitions
`m` of a refining mesh, over two points of the same position the value of a section is a fibre
point either at both or at neither. -/
theorem isFibPt_iff_of_pc_eq (hT : T.SameOrder) (hTe : T.SameEnds) {I : Type*}
    {f : Z (Fin.last n) → I} {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    (hm : m ∈ refiningNMeshes Z f) (hpos : T.PosRefines m) {k : ℕ} (hk : k < n)
    {x y : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) (hy : y ∈ Z ⟨k, by omega⟩)
    (hxy : pc T.σ N k x = pc T.σ N k y) {j : ℕ} (hj : j ≤ N k) :
    IsFibPt m k hk x (T.σ k j x) ↔ IsFibPt m k hk y (T.σ k j y) := by
  have hp := hT k hk x hx y hy hxy
  have heq : ∀ i ≤ N k, (T.σ k j x = T.σ k i x ↔ T.σ k j y = T.σ k i y) := fun i hi ↦ by
    rw [le_antisymm_iff, le_antisymm_iff, hp j hj i hi, hp i hi j hj]
  obtain ⟨hlo, hhi⟩ := hTe k hk x hx y hy hxy
  have hmem : (Fin.snoc x (T.σ k j x) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ ↔
      (Fin.snoc y (T.σ k j y) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := by
    rw [snoc_sec_mem_iff hk hx hj, snoc_sec_mem_iff hk hy hj, heq 0 (Nat.zero_le _),
      heq (N k) le_rfl, hlo, hhi]
  by_cases hxm : (Fin.snoc x (T.σ k j x) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩
  · have hym := hmem.1 hxm
    obtain ⟨M, -, -, hMZ, hmM, -⟩ := hm
    obtain rfl : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k) := funext hmM
    have hpc : pc T.σ N (k + 1) (Fin.snoc x (T.σ k j x)) =
        pc T.σ N (k + 1) (Fin.snoc y (T.σ k j y)) := by
      simp only [pc_succ, Fin.init_snoc, Fin.snoc_last, hxy]
      congr 1
      exact cnt_congr fun i hi ↦ ⟨(Pat.lt_iff (h := fun i ↦ T.σ k i x)
        (h' := fun i ↦ T.σ k i y) hp hi hj), hp i hi j hj⟩
    have hr := rel_of_stageSetoid hMZ (hpos ⟨k + 1, by omega⟩ ⟨_, hxm⟩ ⟨_, hym⟩ hpc)
    rw [isFibPt_iff_isoPt hMZ, isFibPt_iff_isoPt hMZ]
    exact and_congr (iff_of_true hxm hym) (isoPt_congr M k _ _ _ _ hr)
  · exact iff_of_false (fun h ↦ hxm h.1) fun h ↦ hxm (hmem.2 h.1)

/-- A point strictly inside the lowest gap of finitely many values. -/
lemma exists_lowGap {g : ℕ → ℝ} {N : ℕ} (h0 : ∀ i ≤ N, g 0 ≤ g i) (hlt : g 0 < g N) :
    ∃ t, g 0 < t ∧ t < g N ∧ ∀ i ≤ N, (g i < t ↔ g i ≤ g 0) ∧ (g i ≤ t ↔ g i ≤ g 0) := by
  classical
  set A := ((Finset.range (N + 1)).filter fun j ↦ g 0 < g j).image g
  have hA : A.Nonempty := ⟨_, Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), hlt⟩)⟩
  have htb : g 0 < A.min' hA := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.1 (A.min'_mem hA)
    rw [← he]; exact (Finset.mem_filter.1 hj).2
  have hb : ∀ j ≤ N, g 0 < g j → A.min' hA ≤ g j := fun j hj htj ↦
    A.min'_le _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), htj⟩))
  refine ⟨(g 0 + A.min' hA) / 2, by linarith, by linarith [hb N le_rfl hlt], fun i hi ↦ ?_⟩
  rcases (h0 i hi).lt_or_eq with h | h
  · have := hb i hi h
    exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
  · rw [← h]
    exact ⟨iff_of_true (by linarith) le_rfl, iff_of_true (by linarith) le_rfl⟩

/-- **Positions refine a refining mesh once they do at the top**: if points of the top stage with
the same position lie in one stratum of a refining mesh `m`, so do points of every stage.  Over two
points of a stage with the same position there are points of the next stage with the same position
(on the lowest section if the fibres are points, else strictly inside the lowest gap), and strata
project to strata (`MeshTower.rel_of_rel_snoc`). -/
theorem PosRefines.of_top (hT : T.SameOrder) (hTe : T.SameEnds) {I : Type*}
    {f : Z (Fin.last n) → I} {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    (hm : m ∈ refiningNMeshes Z f)
    (htop : ∀ x y : Z (Fin.last n), pc T.σ N n x.1 = pc T.σ N n y.1 → m (Fin.last n) x y) :
    T.PosRefines m := by
  obtain ⟨M, -, -, hMZ, hmM, -⟩ := hm
  obtain rfl : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k) := funext hmM
  have key : ∀ j (hj : j ≤ n), ∀ x y : Fin j → ℝ, x ∈ Z ⟨j, by omega⟩ → y ∈ Z ⟨j, by omega⟩ →
      pc T.σ N j x = pc T.σ N j y → M.Rel j ((), x) ((), y) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      intro x y hx hy hxy
      exact rel_of_stageSetoid hMZ (htop ⟨x, hx⟩ ⟨y, hy⟩ hxy)
    | of_succ j hj ih =>
      intro x y hx hy hxy
      have hp := hT j hj x hx y hy hxy
      obtain ⟨hlo, hhi⟩ := hTe j hj x hx y hy hxy
      -- points above with the same position
      obtain ⟨tx, ty, hmx, hmy, hpc⟩ : ∃ tx ty,
          (Fin.snoc x tx : Fin (j + 1) → ℝ) ∈ Z ⟨j + 1, by omega⟩ ∧
          (Fin.snoc y ty : Fin (j + 1) → ℝ) ∈ Z ⟨j + 1, by omega⟩ ∧
          pc T.σ N (j + 1) (Fin.snoc x tx) = pc T.σ N (j + 1) (Fin.snoc y ty) := by
        have h0x : ∀ i ≤ N j, T.σ j 0 x ≤ T.σ j i x := fun i hi ↦ sec_le hj hx (Nat.zero_le i) hi
        have h0y : ∀ i ≤ N j, T.σ j 0 y ≤ T.σ j i y := fun i hi ↦ sec_le hj hy (Nat.zero_le i) hi
        rcases (h0x (N j) le_rfl).lt_or_eq with hlt | heq
        · have hlt' : T.σ j 0 y < T.σ j (N j) y := by
            rw [← not_le, ← hp (N j) le_rfl 0 (Nat.zero_le _), not_le]; exact hlt
          obtain ⟨tx, h1, h2, h3⟩ := exists_lowGap (g := fun i ↦ T.σ j i x) h0x hlt
          obtain ⟨ty, h1', h2', h3'⟩ := exists_lowGap (g := fun i ↦ T.σ j i y) h0y hlt'
          refine ⟨tx, ty, ?_, ?_, ?_⟩
          · rw [T.supp j hj, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hx, h1.le, h2.le, fun e ↦ absurd e h1.ne', fun e ↦ absurd e h2.ne⟩
          · rw [T.supp j hj, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hy, h1'.le, h2'.le, fun e ↦ absurd e h1'.ne', fun e ↦ absurd e h2'.ne⟩
          · simp only [pc_succ, Fin.init_snoc, Fin.snoc_last, hxy]
            congr 1
            refine cnt_congr fun i hi ↦ ?_
            have h4 := hp i hi 0 (Nat.zero_le _)
            rw [(h3 i hi).1, (h3' i hi).1, (h3 i hi).2, (h3' i hi).2]
            exact ⟨h4, h4⟩
        · -- the fibres are points, closed at both ends
          have heq' : T.σ j 0 y = T.σ j (N j) y :=
            le_antisymm (h0y (N j) le_rfl) ((hp (N j) le_rfl 0 (Nat.zero_le _)).1 heq.ge)
          obtain ⟨a, ha⟩ := (M.mem_iff_exists_snoc hj () x).1 ((hMZ ⟨j, by omega⟩ x).2 hx)
          have ha' := (T.supp j hj _).1 ((hMZ ⟨j + 1, by omega⟩ _).1 ha)
          rw [Fin.init_snoc, Fin.snoc_last] at ha'
          have ha0 : a = T.σ j 0 x := le_antisymm (heq ▸ ha'.2.2.1) ha'.2.1
          have hlx := ha'.2.2.2.1 ha0
          have hhx := ha'.2.2.2.2 (ha0.trans heq)
          refine ⟨T.σ j 0 x, T.σ j 0 y, (snoc_sec_mem_iff hj hx (Nat.zero_le _)).2
            ⟨fun _ ↦ hlx, fun _ ↦ hhx⟩, (snoc_sec_mem_iff hj hy (Nat.zero_le _)).2
            ⟨fun _ ↦ hlo.1 hlx, fun _ ↦ hhi.1 hhx⟩, ?_⟩
          simp only [pc_succ, Fin.init_snoc, Fin.snoc_last, hxy]
          congr 1
          exact cnt_congr fun i hi ↦ ⟨(Pat.lt_iff (h := fun i ↦ T.σ j i x)
            (h' := fun i ↦ T.σ j i y) hp hi (Nat.zero_le _)), hp i hi 0 (Nat.zero_le _)⟩
      have h := ih _ _ hmx hmy hpc
      exact MeshTower.rel_of_rel_snoc M j ((), x) ((), y) tx ty h
  intro k x y hxy
  exact Or.inr (key k.1 (by omega) x.1 y.1 x.2 y.2 hxy)

/-- **Positions are given by signs**: the position of a point of the `k`-th stage of a section
tower with open or closed fibre ends is determined by the signs at that point of finitely many
functions, piecewise linear on the stage.  As `PLFibPt.exists_pc_fns`. -/
theorem exists_pc_fns (T : SecTowerOC n Z N) : ∀ k ≤ n,
    ∃ (m : ℕ) (φ : ℕ → (Fin k → ℝ) → ℝ), (∀ i < m, TauCeti.IsPLOn (φ i) (St Z k)) ∧
      ∀ x ∈ St Z k, ∀ y ∈ St Z k, (∀ i < m, PLFibPt.SgnEq (φ i x) (φ i y)) →
        pc T.σ N k x = pc T.σ N k y
  | 0, _ => ⟨0, fun _ _ ↦ 0, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ ↦ rfl⟩
  | k + 1, hk => by
    obtain ⟨m, φ, hφ, hpc⟩ := exists_pc_fns T k (by omega)
    have hinit : MapsTo (fun v : Fin (k + 1) → ℝ ↦ Fin.init v) (St Z (k + 1))
        (Z ⟨k, by omega⟩) := fun v hv ↦
      ((T.supp k (by omega) v).1 ((mem_St (by omega)).1 hv)).1
    have hinit' : MapsTo (fun v : Fin (k + 1) → ℝ ↦ Fin.init v) (St Z (k + 1)) (St Z k) :=
      fun v hv ↦ (mem_St (by omega)).2 (hinit hv)
    refine ⟨m + (N k + 1), fun i v ↦ if i < m then φ i (Fin.init v) else
      v (Fin.last k) - T.σ k (i - m) (Fin.init v), fun i hi ↦ ?_, fun x hx y hy h ↦ ?_⟩
    · by_cases him : i < m
      · simp only [him, ite_true]
        exact (hφ i him).comp' (isPLOn_init _) hinit'
      · simp only [him, ite_false]
        exact (isPLOn_last _).sub
          ((T.pl k (by omega) (i - m) (by omega)).comp' (isPLOn_init _) hinit)
    · rw [pc_succ, pc_succ, hpc _ (hinit' hx) _ (hinit' hy) fun i hi ↦ by
        simpa only [hi, ite_true] using h i (by omega)]
      congr 1
      refine cnt_congr fun i hi ↦ ?_
      have := h (m + i) (by omega)
      simp only [show ¬ (m + i < m) by omega, ite_false, Nat.add_sub_cancel_left, PLFibPt.SgnEq,
        sub_pos, sub_nonneg] at this
      exact this

/-- **The fibre-point set of a section, cut by a polyhedron missing the frontier, is polyhedral**:
under the hypotheses of `isFibPt_iff_of_pc_eq`, when fibre points do not escape, for a convex
polyhedron `P` with `closure (Z k) ∩ P ⊆ Z k`, the points of `P` over which the `j`-th section is
a fibre point form the polyhedron of a finite complex.  Triangulate `closure (Z k) ∩ P`
(`PLLocFin.exists_space_eq_inter`) so that positions are constant on open simplices
(`exists_pc_fns`, `PLFibPt.exists_subdivision_sgnEq`); the set is a union of positions and closed in
the stage (`PLMatch.isFibPt_of_mem_closure_fibSet`), so it is the union of the closed simplices
whose interiors it contains. -/
theorem exists_fibSet_inter_eq (hT : T.SameOrder) (hTe : T.SameEnds) {I : Type*}
    {f : Z (Fin.last n) → I} {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    (hm : m ∈ refiningNMeshes Z f) (hpos : T.PosRefines m) (hNE : NoEscape Z m) {k : ℕ}
    (hk : k < n) {j : ℕ} (hj : j ≤ N k) {P : Set (Fin k → ℝ)} (hP : TauCeti.IsConvexPolyhedron P)
    (hPZ : closure (Z ⟨k, by omega⟩) ∩ P ⊆ Z ⟨k, by omega⟩) :
    ∃ L : Geometry.SimplicialComplex ℝ (Fin k → ℝ), L.faces.Finite ∧
      L.space = {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} ∩ P := by
  classical
  set D := {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} with hDdef
  obtain ⟨K, hK, hKs, -⟩ := T.cells ⟨k, by omega⟩
  obtain ⟨K₁, hK₁, hK₁s⟩ := PLLocFin.exists_space_eq_inter hK hP
  rw [hKs] at hK₁s
  have hSt : St Z k = Z ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
  have hK₁Z : K₁.space ⊆ Z ⟨k, by omega⟩ := hK₁s ▸ hPZ
  obtain ⟨M, φ, hφ, hpc⟩ := exists_pc_fns T k hk.le
  obtain ⟨K₂, hK₂K, hK₂, hsg⟩ := PLFibPt.exists_subdivision_sgnEq hK₁ (m := M) (φ := φ)
    fun i hi ↦ (hφ i hi).mono (hSt ▸ hK₁Z)
  have hK₂s : K₂.space = K₁.space := hK₂K.space_eq
  have hsZ : ∀ s ∈ K₂.faces, convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ K₁.space :=
    fun s hs ↦ hK₂s ▸ Geometry.SimplicialComplex.convexHull_subset_space hs
  -- the open simplices lie in single positions
  have hcls : ∀ s ∈ K₂.faces, ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))),
      ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))), x ∈ D → y ∈ D := by
    intro s hs x hx y hy hxD
    have hxZ := hK₁Z (hsZ s hs (intrinsicInterior_subset hx))
    have hyZ := hK₁Z (hsZ s hs (intrinsicInterior_subset hy))
    have hxy : pc T.σ N k x = pc T.σ N k y :=
      hpc x (hSt ▸ hxZ) y (hSt ▸ hyZ) (hsg s hs x hx y hy)
    exact ⟨hyZ, (isFibPt_iff_of_pc_eq hT hTe hm hpos hk hxZ hyZ hxy hj).1 hxD.2⟩
  set Fs : Set (Finset (Fin k → ℝ)) :=
    {s | s ∈ K₂.faces ∧ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))) ⊆ D}
  have hFs : Fs.Finite := hK₂.subset fun s hs ↦ hs.1
  obtain ⟨L, hL, hLs⟩ := PLCyl.exists_space_eq_biUnion hFs.toFinset
  refine ⟨L, hL, hLs.trans ?_⟩
  ext x
  simp only [mem_iUnion, exists_prop, mem_inter_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨hs, hsD⟩ := hFs.mem_toFinset.1 hs
    have hxK := hsZ s hs hxs
    have hxZ := hK₁Z hxK
    have hxc : x ∈ closure D := closure_mono hsD
      (PLCyl.convexHull_subset_closure_intrinsicInterior (K₂.nonempty_of_mem_faces hs) hxs)
    refine ⟨⟨hxZ, isFibPt_of_mem_closure_fibSet hm hNE hk (T.pl k hk j hj).continuousOn hxc hxZ⟩,
      ?_⟩
    rw [hK₁s] at hxK
    exact hxK.2
  · rintro ⟨hx, hxP⟩
    have hxK₂ : x ∈ K₂.space := by
      rw [hK₂s, hK₁s]
      exact ⟨subset_closure hx.1, hxP⟩
    obtain ⟨s, ⟨hs, hxs⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hxK₂
    exact ⟨s, hFs.mem_toFinset.2 ⟨hs, fun y hy ↦ hcls s hs x hxs y hy hx⟩,
      intrinsicInterior_subset hxs⟩

/-- **The partner functions over section towers with open or closed fibre ends** (a building block
for DD arXiv:2112.14700, Cor 5.6, locally closed supports): as `PLMatch.exists_partner`, without
compactness.  Let `T` and `T''` be section towers with open or closed fibre ends on the source and
the target, with sections in the same order and fibre ends of the same types over points of the
same position, whose positions refine refining meshes `m` and `m'` corresponding under the framed
homeomorphism `E`, with fibre points that do not escape, the source stage locally closed, and `Φ`
piecewise linear on `Z k` with `Φ x` in the part of the image of `x`.  Then over the set `D` of
points `x` over which the `j`-th source section is a fibre point of `m`, the partners over `Φ x`
form a piecewise linear function on `D`.  It is continuous
(`PLMatch.continuousOn_partner_of_noEscape`), and on the pieces of a shell cover of the stage, where
`D` is the polyhedron of a finite complex (`exists_fibSet_inter_eq`), its values are target section
values over `Φ x` (`exists_eq_of_isFibPt`), so `PLFibPt.isPLOn_of_select` applies there and the
pieces glue (`isPLOn_of_locallyFinite_isPLOn`). -/
theorem exists_partner {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {N'' : ℕ → ℕ}
    (hT : T.SameOrder) (hTe : T.SameEnds) {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    (hm : m ∈ refiningNMeshes Z f) (hpos : T.PosRefines m) (hNE : NoEscape Z m)
    {T'' : SecTowerOC n W N''} {m' : ∀ k : Fin (n + 1), Setoid (W k)}
    (hm' : m' ∈ refiningNMeshes W g) (hpos'' : T''.PosRefines m') (hNE' : NoEscape W m')
    (E : FramedHomeo Z W) (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ}
    (hk : k < n) (hZl : IsLocallyClosed (Z ⟨k, by omega⟩))
    {Φ : (Fin k → ℝ) → Fin k → ℝ} (hΦ : TauCeti.IsPLOn Φ (Z ⟨k, by omega⟩))
    (hΦW : MapsTo Φ (Z ⟨k, by omega⟩) (W ⟨k, by omega⟩))
    (hinv : ∀ (x : Fin k → ℝ) (hx : x ∈ Z ⟨k, by omega⟩),
      m' ⟨k, by omega⟩ ⟨Φ x, hΦW hx⟩ (E.e ⟨k, by omega⟩ ⟨x, hx⟩))
    {j : ℕ} (hj : j ≤ N k) :
    ∃ p : (Fin k → ℝ) → ℝ,
      TauCeti.IsPLOn p {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} ∧
      ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → IsFibPt m k hk x (T.σ k j x) →
        Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) (p x) := by
  classical
  obtain ⟨M₀, -, -, hMZ, -, -⟩ := id hm
  have hZ := projClosed_of_mem hMZ
  have hWl : IsLocallyClosed (W ⟨k, by omega⟩) := (E.isLocallyClosed_iff _).1 hZl
  set D := {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} with hD
  have hex : ∀ x ∈ D, ∃! s, Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) s :=
    fun x hx ↦ existsUnique_partner hm' E hZ hE hk hx.1 hx.2.1 hx.2 (hΦW hx.1) (hinv x hx.1)
  let p : (Fin k → ℝ) → ℝ := fun x ↦
    if h : ∃ s, Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) s then h.choose else 0
  have hp : ∀ x ∈ D, Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) (p x) := by
    intro x hx
    have h := (hex x hx).exists
    simp only [p, h, ↓reduceDIte]
    exact h.choose_spec
  have hDZ : D ⊆ Z ⟨k, by omega⟩ := fun x hx ↦ hx.1
  have hcont : ContinuousOn p D :=
    continuousOn_partner_of_noEscape hm' hNE' E hZ hE hk hWl hDZ (hΦ.continuousOn.mono hDZ)
      (fun x hx ↦ hΦW hx.1) (fun x hx ↦ hinv x hx.1)
      ((T.pl k hk j hj).continuousOn.mono hDZ) (fun x hx ↦ hx.2) hp
  refine ⟨p, ?_, fun x hx hfx ↦ hp x ⟨hx, hfx⟩⟩
  obtain ⟨ι, P, hP, -, hPZ, hlf, hcov⟩ := PLLocFin.exists_shellCover hZl
  refine isPLOn_of_locallyFinite_isPLOn hP (fun x hx ↦ hlf x hx.1)
    (fun x hx ↦ hcov hx.1) fun i ↦ ?_
  obtain ⟨L, hL, hLs⟩ := exists_fibSet_inter_eq hT hTe hm hpos hNE hk hj (hP i) (hPZ i)
  rw [← hD] at hLs
  have hLD : L.space ⊆ D := hLs ▸ inter_subset_left
  rw [← hLs]
  refine PLFibPt.isPLOn_of_select hL (m := N'' k + 1) (v := fun i x ↦ T''.σ k i (Φ x))
    (fun i hi ↦ ?_) (hcont.mono hLD) fun x hx ↦ ?_
  · exact ((T''.pl k hk i (by omega)).comp' hΦ hΦW).mono (hLD.trans hDZ)
  · have hxD := hLD hx
    have hf := isFibPt_of_partner hm' E hZ hE hk hxD.1 hxD.2.1 hxD.2 (hp x hxD)
    obtain ⟨i, hi, e⟩ := exists_eq_of_isFibPt hpos'' hk hf
    exact ⟨i, by omega, e.symm⟩

end PLTower.SecTowerOC

end FCT.Mesh
