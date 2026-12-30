module

public import FCT.Coarsening.PLSecMesh
public import FCT.Coarsening.PLPattern
public import FCT.Coarsening.JoinRegEnds
public import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

/-!
# Fibre points of the coarsest refining mesh over a section tower

A building block for the flat framed Hauptvermutung (Dorn–Douglas, *Framed combinatorial
topology*, arXiv:2112.14700, Cor 5.6) in every dimension.  Over a cylindrical section tower whose
positions refine the coarsest refining mesh `m` of `f` (`PLSecMesh.exists_secTower_coarsest`),
the set `D j` of base points over which the `j`-th section is a fibre point of `m` is closed and a
finite union of closed simplices, the form of the prescribed parts in `PLPattern.exists_transfer`.

* **`MeshFamily.IsBundle.isClosed_cut`**: in a 1-mesh bundle over a base with finitely many strata
  the cut points form a closed subset of the total space.  A limit of cut points lies in the
  closure of one singular sheet, and by constructibility (DD arXiv Def 4.30) its stratum is the
  unique lift of the base entrance path, which is singular.
  **`MeshFamily.IsBundle.tot_eq_of_mem_closure`**: two points of the closure of a cut sheet over
  the same base stratum lie in the same stratum.
* `PLSecMesh.isoPt_zero`, `PLSecMesh.isoPt_cons`, **`PLSecMesh.isClosed_isoPt`**: in a bundle
  tower over a base with finitely many strata, the isolated fibre points of each stage form a
  closed subset of the stage (by induction along `consHomeo`).
  **`PLSecMesh.rel_of_mem_closure`**: two points of the closure of the stratum of an isolated
  fibre point, over points of one stratum of the stage below, lie in one stratum.
  **`PLSecMesh.exists_rel_snoc`**: over every point of the base stratum of an isolated fibre point
  there is a point of its stratum.
* **`PLFibPt.isClosed_isFibPt`**, **`PLFibPt.isClosed_fibSet`**: for a refining mesh with closed
  stages, the fibre points form a closed subset of `ℝᵏ⁺¹`, and the base points over which a
  continuous section is a fibre point form a closed subset of `ℝᵏ`.
* `PLFibPt.SgnEq`, **`PLFibPt.exists_pc_fns`**: the position of a point of a stage of a section
  tower is determined by the signs of finitely many piecewise linear functions.
  **`PLFibPt.exists_subdivision_sgnEq`**: finitely many piecewise linear functions on a compact
  polyhedron have constant signs on the open simplices of a subdivision.
* **`PLFibPt.exists_fibSet_eq_biUnion`**, **`PLFibPt.exists_fibSet_eq`**: under the hypotheses of
  `PLSecMesh.isFibPt_iff_of_pc_eq`, with closed stages, the set of base points over which a section
  is a fibre point of the coarsest refining mesh is a finite union of closed simplices in the
  stage: the stage intersected with finitely many convex polyhedra, and the polyhedron of a finite
  complex.
* **`PLFibPt.isPLOn_of_select`**: on a compact polyhedron, a continuous function equal at each
  point to one of finitely many piecewise linear functions is piecewise linear.
-/

@[expose] public section

noncomputable section

open Set Function

namespace FCT.Mesh

universe u v

/-! ### Cut points of 1-mesh bundles are closed -/

/-- **The cut points of a 1-mesh bundle are closed**: over a base with finitely many strata, the
cut points form a closed subset of the total space.  A limit point of cut points lies in the
closure of one singular sheet; its stratum is reached from that sheet along a lift of an entrance
path of the base, so it is the unique such lift, which is singular. -/
theorem MeshFamily.IsBundle.isClosed_cut {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} {F : MeshFamily σ} (hF : F.IsBundle) (hfin : (range σ).Finite) :
    IsClosed {p : F.total | p.1.2 ∈ F.cutSet p.1.1} := by
  classical
  have hU : {p : F.total | p.1.2 ∈ F.cutSet p.1.1} =
      ⋃ u ∈ {u | u ∈ range F.tot ∧ F.IsSing u}, F.tot ⁻¹' {u} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop]
    rw [← F.isSing_tot_iff]
    exact ⟨fun h ↦ ⟨_, ⟨⟨p, rfl⟩, h⟩, rfl⟩, fun ⟨u, ⟨_, hu⟩, e⟩ ↦ e ▸ hu⟩
  have hfin' : {u | u ∈ range F.tot ∧ F.IsSing u}.Finite :=
    (F.finite_range_tot hfin).subset fun u hu ↦ hu.1
  rw [← closure_subset_iff_isClosed, hU, hfin'.closure_biUnion]
  intro q hq
  obtain ⟨u, ⟨⟨p, rfl⟩, hu⟩, hq⟩ := mem_iUnion₂.1 hq
  -- the base entrance path
  have hbase : q.1.1 ∈ closure (σ ⁻¹' {σ p.1.1}) := by
    refine map_mem_closure (f := fun p : F.total ↦ p.1.1) continuous_subtypeVal.fst hq
      fun p' hp' ↦ ?_
    exact congrArg Prod.fst hp'
  obtain ⟨w, ⟨-, -, hw⟩, huniq⟩ := hF.constructible _ _
    (Relation.ReflTransGen.single (closureMeets_of_mem_closure hbase)) p rfl hu
  have hq' : F.tot q = w := huniq (F.tot q) rfl
    (Relation.ReflTransGen.single (closureMeets_of_mem_closure hq))
  exact mem_iUnion₂.2 ⟨F.tot q, ⟨⟨q, rfl⟩, hq' ▸ hw⟩, rfl⟩

/-- **Lifts from a cut sheet are unique**: two points of the closure of the sheet of a cut point
of a 1-mesh bundle over the same base stratum lie in the same stratum (constructibility). -/
theorem MeshFamily.IsBundle.tot_eq_of_mem_closure {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} {F : MeshFamily σ} (hF : F.IsBundle) {p q q' : F.total}
    (hp : p.1.2 ∈ F.cutSet p.1.1) (hq : q ∈ closure (F.tot ⁻¹' {F.tot p}))
    (hq' : q' ∈ closure (F.tot ⁻¹' {F.tot p})) (hs : σ q.1.1 = σ q'.1.1) : F.tot q = F.tot q' := by
  have hbase : q.1.1 ∈ closure (σ ⁻¹' {σ p.1.1}) :=
    map_mem_closure (f := fun p : F.total ↦ p.1.1) continuous_subtypeVal.fst hq fun p' hp' ↦
      congrArg Prod.fst hp'
  obtain ⟨w, -, huniq⟩ := hF.constructible _ _
    (Relation.ReflTransGen.single (closureMeets_of_mem_closure hbase)) p rfl
    ((F.isSing_tot_iff p).2 hp)
  rw [huniq (F.tot q) rfl (Relation.ReflTransGen.single (closureMeets_of_mem_closure hq)),
    huniq (F.tot q') hs.symm (Relation.ReflTransGen.single (closureMeets_of_mem_closure hq'))]

namespace PLSecMesh

open MeshTower

/-! ### Isolated fibre points of bundle towers are closed -/

lemma isoPt_zero {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (F : MeshFamily σ) (T : MeshTower n F.tot) (b : B) (x : Fin 0 → ℝ) (t : ℝ)
    (h : (b, t) ∈ F.total) :
    IsoPt (n := n + 1) (σ := σ) ⟨F, T⟩ 0 (b, x) t ↔ t ∈ F.cutSet b := by
  obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _
  simp only [IsoPt, snoc_elim0]
  rw [← F.forall_height_eq_iff h]
  refine ⟨fun H s hs hst ↦ H s ((rel_cons F T 0 _ _ _ _ _ _).2 ⟨hs, h, ?_⟩), fun H s hs ↦ ?_⟩
  · rw [rel_zero]; exact Prod.ext rfl hst
  · obtain ⟨hs', _, hr⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 hs
    rw [rel_zero] at hr
    exact H s hs' (congrArg Prod.snd hr)

lemma isoPt_cons {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (F : MeshFamily σ) (T : MeshTower n F.tot) (k : ℕ) (b : B) (y : ℝ) (w : Fin k → ℝ) (t : ℝ)
    (h : (b, y) ∈ F.total) :
    IsoPt (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) t ↔
      IsoPt T k (⟨(b, y), h⟩, w) t := by
  refine forall_congr' fun s ↦ ?_
  change Rel (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 2) (b, Fin.snoc (Fin.cons y w) s)
    (b, Fin.snoc (Fin.cons y w) t) → s = t ↔ _
  rw [← Fin.cons_snoc_eq_snoc_cons y w s, ← Fin.cons_snoc_eq_snoc_cons y w t]
  exact imp_congr_left ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨h, h, hr⟩⟩

/-- **Isolated fibre points of a bundle tower are closed**: over a base with finitely many strata,
the points of the `(k+1)`-st stage that are isolated in their fibre within their stratum form a
closed subset of the stage. -/
theorem isClosed_isoPt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → M.IsBundleTower → (range σ).Finite → (k : ℕ) →
    IsClosed {x : M.Stage (k + 1) | IsoPt M k (x.1.1, Fin.init x.1.2) (x.1.2 (Fin.last k))}
  | 0, _, _, _, _, _, _, _, _ => by
    convert isClosed_empty using 1
    exact eq_empty_of_forall_notMem fun x _ ↦ x.2.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, hM, hfin, 0 => by
    rw [← (consHomeo F T 0).isClosed_preimage]
    have e : (consHomeo F T 0) ⁻¹' {x : Stage (n := _ + 1) (σ := σ) ⟨F, T⟩ 1 |
        IsoPt (n := _ + 1) (σ := σ) ⟨F, T⟩ 0 (x.1.1, Fin.init x.1.2) (x.1.2 (Fin.last 0))} =
        T.stageZeroHomeo ⁻¹' {p : F.total | p.1.2 ∈ F.cutSet p.1.1} := by
      ext a
      simp only [mem_preimage, mem_ofPred_eq, consHomeo_val]
      exact isoPt_zero F T _ _ _ a.1.1.2
    rw [e, T.stageZeroHomeo.isClosed_preimage]
    exact hM.1.isClosed_cut hfin
  | _ + 1, B, _, _, σ, ⟨F, T⟩, hM, hfin, k + 1 => by
    rw [← (consHomeo F T (k + 1)).isClosed_preimage]
    have e : (consHomeo F T (k + 1)) ⁻¹' {x : Stage (n := _ + 1) (σ := σ) ⟨F, T⟩ (k + 2) |
        IsoPt (n := _ + 1) (σ := σ) ⟨F, T⟩ (k + 1) (x.1.1, Fin.init x.1.2)
          (x.1.2 (Fin.last (k + 1)))} =
        {x : T.Stage (k + 1) | IsoPt T k (x.1.1, Fin.init x.1.2) (x.1.2 (Fin.last k))} := by
      ext a
      obtain ⟨⟨⟨⟨b, y⟩, hp⟩, v⟩, ha⟩ := a
      simp only [mem_preimage, mem_ofPred_eq, consHomeo_val]
      have hv : (Fin.cons y v : Fin (k + 2) → ℝ) =
          Fin.snoc (Fin.cons y (Fin.init v)) (v (Fin.last k)) := by
        rw [← Fin.cons_snoc_eq_snoc_cons, Fin.snoc_init_self]
      rw [hv, Fin.init_snoc, Fin.snoc_last]
      exact isoPt_cons F T k b y _ _ hp
    rw [e]
    exact isClosed_isoPt T hM.2 (F.finite_range_tot hfin) k

lemma init_cons_snoc {k : ℕ} (y : ℝ) (v : Fin (k + 1) → ℝ) :
    (Fin.cons y v : Fin (k + 2) → ℝ) = Fin.snoc (Fin.cons y (Fin.init v)) (v (Fin.last k)) := by
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.snoc_init_self]

/-- **Lifts from an isolated stratum are unique, flattened**: in a bundle tower, two points of the
`(k+1)`-st stage in the closure of the stratum of an isolated fibre point, over points of the same
stratum of the `k`-th stage, lie in the same stratum (constructibility of each family, along
`consHomeo`). -/
theorem rel_of_mem_closure : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → M.IsBundleTower → (k : ℕ) → (x a b : M.Stage (k + 1)) →
    IsoPt M k (x.1.1, Fin.init x.1.2) (x.1.2 (Fin.last k)) →
    a.1 ∈ closure {z | M.Rel (k + 1) x.1 z} → b.1 ∈ closure {z | M.Rel (k + 1) x.1 z} →
    M.Rel k (a.1.1, Fin.init a.1.2) (b.1.1, Fin.init b.1.2) → M.Rel (k + 1) a.1 b.1
  | 0, _, _, _, _, _, _, _, x, _, _, _, _, _, _ => x.2.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, hM, 0, x, a, b, hx, ha, hb, hab => by
    obtain ⟨x', rfl⟩ := (consHomeo F T 0).surjective x
    obtain ⟨a', rfl⟩ := (consHomeo F T 0).surjective a
    obtain ⟨b', rfl⟩ := (consHomeo F T 0).surjective b
    rw [closure_rel_succ_cons, closure_rel_zero] at ha hb
    simp only [consHomeo_val] at hx hab ⊢
    have hx' : x'.1.1.1.2 ∈ F.cutSet x'.1.1.1.1 := (isoPt_zero F T _ _ _ x'.1.1.2).1 hx
    have hab' := (rel_zero (n := _ + 1) (σ := σ) ⟨F, T⟩ _ _).1 hab
    refine (rel_cons F T 0 _ _ _ _ _ _).2 ⟨a'.1.1.2, b'.1.1.2, (rel_zero _ _ _).2 ?_⟩
    exact hM.1.tot_eq_of_mem_closure (p := x'.1.1) (q := a'.1.1) (q' := b'.1.1) hx' ha hb hab'
  | _ + 1, B, _, _, σ, ⟨F, T⟩, hM, k + 1, x, a, b, hx, ha, hb, hab => by
    obtain ⟨x', rfl⟩ := (consHomeo F T (k + 1)).surjective x
    obtain ⟨a', rfl⟩ := (consHomeo F T (k + 1)).surjective a
    obtain ⟨b', rfl⟩ := (consHomeo F T (k + 1)).surjective b
    rw [closure_rel_succ_cons] at ha hb
    simp only [consHomeo_val] at hx hab ⊢
    rw [init_cons_snoc, Fin.init_snoc, Fin.snoc_last, isoPt_cons F T k _ _ _ _ x'.1.1.2] at hx
    rw [init_cons_snoc, init_cons_snoc, Fin.init_snoc, Fin.init_snoc] at hab
    obtain ⟨_, _, hab⟩ := (rel_cons F T k _ _ _ _ _ _).1 hab
    refine (rel_cons F T (k + 1) _ _ _ _ _ _).2 ⟨a'.1.1.2, b'.1.1.2, ?_⟩
    exact rel_of_mem_closure T hM.2 k x' a' b' hx ha hb hab

/-- **A singular stratum has a point over every base point of its base stratum, flattened**: in
a tower, over every point of the `k`-th stage in the same stratum as the base point of an isolated
fibre point, some point of the `(k+1)`-st stage lies in the stratum of the isolated point (the
cut of the same index). -/
theorem exists_rel_snoc : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (b : B) → (v : Fin (k + 1) → ℝ) →
    M.Mem (k + 1) (b, v) → IsoPt M k (b, Fin.init v) (v (Fin.last k)) →
    (y : B × (Fin k → ℝ)) → M.Rel k (b, Fin.init v) y →
    ∃ t, M.Rel (k + 1) (b, v) (y.1, Fin.snoc y.2 t)
  | 0, _, _, _, _, _, _, _, _, hv, _, _, _ => hv.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, 0, b, v, hv, hiso, y, hy => by
    obtain ⟨b', y'⟩ := y
    have hv0 : (b, v 0) ∈ F.total := hv.1
    have hc : v 0 ∈ F.cutSet b := (isoPt_zero F T b _ (v 0) hv0).1 hiso
    obtain ⟨i, hi, hci⟩ := F.mem_cutSet.1 hc
    have hs : σ b = σ b' := (rel_zero (n := _ + 1) (σ := σ) ⟨F, T⟩ _ _).1 hy
    have hi' : i < F.ncut (σ b') := hs ▸ hi
    have hmem : (b', F.cut (σ b') i b') ∈ F.total := F.cut_mem b' hi'
    refine ⟨F.cut (σ b') i b', ?_⟩
    have ev : v = Fin.cons (v 0) Fin.elim0 := funext fun j ↦ Fin.cases rfl (fun j ↦ j.elim0) j
    obtain rfl : y' = Fin.elim0 := Subsingleton.elim _ _
    change Rel (n := _ + 1) (σ := σ) ⟨F, T⟩ 1 (b, v) (b', Fin.snoc Fin.elim0 (F.cut (σ b') i b'))
    rw [ev, snoc_elim0]
    refine (rel_cons F T 0 _ _ _ _ _ _).2 ⟨hv0, hmem, (rel_zero _ _ _).2 ?_⟩
    change F.tot ⟨_, hv0⟩ = F.tot ⟨_, hmem⟩
    rw [F.tot_eq_sing_iff.2 ⟨rfl, hi, hci.symm⟩, eq_comm, F.tot_eq_sing_iff.2 ⟨hs.symm, ?_, ?_⟩]
    · exact hs ▸ hi
    · simp only [hs]
  | _ + 1, B, _, _, σ, ⟨F, T⟩, k + 1, b, v, hv, hiso, y, hy => by
    obtain ⟨a, u, rfl⟩ : ∃ a u, v = Fin.cons a u := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    obtain ⟨b', a', u', rfl⟩ := exists_cons y
    obtain ⟨ha, hu⟩ := (mem_cons F T (k + 1) b a u).1 hv
    rw [init_cons_snoc, Fin.init_snoc, Fin.snoc_last, isoPt_cons F T k b a _ _ ha] at hiso
    rw [init_cons_snoc, Fin.init_snoc] at hy
    obtain ⟨_, ha', hy⟩ := (rel_cons F T k _ _ _ _ _ _).1 hy
    obtain ⟨t, ht⟩ := exists_rel_snoc T k ⟨(b, a), ha⟩ u hu hiso _ hy
    refine ⟨t, ?_⟩
    change Rel (n := _ + 1) (σ := σ) ⟨F, T⟩ (k + 2) (b, Fin.cons a u)
      (b', Fin.snoc (Fin.cons a' u') t)
    rw [← Fin.cons_snoc_eq_snoc_cons]
    exact (rel_cons F T (k + 1) _ _ _ _ _ _).2 ⟨ha, ha', ht⟩

end PLSecMesh

namespace PLFibPt

open PLTower MeshTower PLSecMesh

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-! ### Fibre points of refining meshes are closed -/

/-- **The fibre points of a refining mesh are closed**: for a refining `n`-mesh with a closed
`(k+1)`-st stage, the points `v` of that stage such that `v` is the only point of its fibre in its
stratum form a closed subset of `ℝᵏ⁺¹`. -/
theorem isClosed_isFibPt {I : Type*} {f : Z (Fin.last n) → I}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : m ∈ NMesh.refiningNMeshes Z f) {k : ℕ}
    (hk : k < n) (hZ : IsClosed (Z ⟨k + 1, by omega⟩)) :
    IsClosed {v : Fin (k + 1) → ℝ | IsFibPt m k hk (Fin.init v) (v (Fin.last k))} := by
  obtain ⟨M, hM, -, hMZ, hmM, -⟩ := hm
  obtain rfl : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k) := funext hmM
  have hfin : (range pointStrat.{0, 0}).Finite :=
    (Set.finite_singleton PUnit.unit).subset (by rintro _ ⟨b, rfl⟩; rfl)
  have hA := isClosed_isoPt M hM hfin k
  let g : Z ⟨k + 1, by omega⟩ → M.Stage (k + 1) := fun v ↦
    ⟨((), v.1), (hMZ ⟨k + 1, by omega⟩ v.1).2 v.2⟩
  have hg : Continuous g := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have e : {v : Fin (k + 1) → ℝ | IsFibPt (fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k)) k hk
      (Fin.init v) (v (Fin.last k))} = Subtype.val ''
        (g ⁻¹' {x | IsoPt M k (x.1.1, Fin.init x.1.2) (x.1.2 (Fin.last k))}) := by
    ext v
    rw [mem_ofPred_eq, isFibPt_iff_isoPt hMZ, Fin.snoc_init_self]
    constructor
    · rintro ⟨hv, hiso⟩
      exact ⟨⟨v, hv⟩, hiso, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
  rw [e]
  exact (hA.preimage hg).trans hZ

/-- **The base points over which a section is a fibre point are closed**: for a refining `n`-mesh
with closed `k`-th and `(k+1)`-st stages and a function `g` continuous on the `k`-th stage, the
points `x` of the stage such that `g x` is a fibre point over `x` form a closed set. -/
theorem isClosed_fibSet {I : Type*} {f : Z (Fin.last n) → I}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : m ∈ NMesh.refiningNMeshes Z f) {k : ℕ}
    (hk : k < n) (hZk : IsClosed (Z ⟨k, by omega⟩)) (hZ : IsClosed (Z ⟨k + 1, by omega⟩))
    {g : (Fin k → ℝ) → ℝ} (hg : ContinuousOn g (Z ⟨k, by omega⟩)) :
    IsClosed {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (g x)} := by
  have hφ : ContinuousOn (fun x : Fin k → ℝ ↦ (Fin.snoc x (g x) : Fin (k + 1) → ℝ))
      (Z ⟨k, by omega⟩) := ContinuousOn.finSnoc (π := fun _ ↦ ℝ) continuousOn_id hg
  have := hφ.preimage_isClosed_of_isClosed hZk (isClosed_isFibPt hm hk hZ)
  convert this using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, Fin.init_snoc, Fin.snoc_last]

/-! ### Positions are constant on the open simplices of a triangulation -/

/-- Two real numbers have the same sign. -/
def SgnEq (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (0 ≤ a ↔ 0 ≤ b)

/-- **Positions are given by signs**: the position of a point of the `k`-th stage of a section tower
is determined by the signs at that point of finitely many functions, piecewise linear on the
stage (the differences between a coordinate and the sections below it). -/
theorem exists_pc_fns {N : ℕ → ℕ} (T : SecTower n Z N) : ∀ k ≤ n,
    ∃ (m : ℕ) (φ : ℕ → (Fin k → ℝ) → ℝ), (∀ i < m, TauCeti.IsPLOn (φ i) (St Z k)) ∧
      ∀ x ∈ St Z k, ∀ y ∈ St Z k, (∀ i < m, SgnEq (φ i x) (φ i y)) →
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
      simp only [show ¬ (m + i < m) by omega, ite_false, Nat.add_sub_cancel_left, SgnEq,
        sub_pos, sub_nonneg] at this
      exact this

/-- **Constant signs on open simplices**: finitely many functions, piecewise linear on the
polyhedron of a finite complex `K`, have constant signs on the open simplices of a finite
subdivision of `K`. -/
theorem exists_subdivision_sgnEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {m : ℕ}
    {φ : ℕ → E → ℝ} (hφ : ∀ i < m, TauCeti.IsPLOn (φ i) K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, K'.IsSubdivision K ∧ K'.faces.Finite ∧
      ∀ s ∈ K'.faces, ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)),
        ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)), ∀ i < m, SgnEq (φ i x) (φ i y) := by
  classical
  have hsig : TauCeti.IsPLOn (fun x (j : Fin m) ↦ φ j x) K.space :=
    FCT.Geometry.isPLOn_pi_fin fun j ↦ hφ j j.2
  obtain ⟨K₁, h₁, hK₁, hA₁⟩ := hsig.exists_isSubdivision_eqOn hK
  choose! A₁ hA₁ using hA₁
  let a₁ : Finset E → Fin m → E →ᴬ[ℝ] ℝ := fun s j ↦
    (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).toContinuousAffineMap.comp (A₁ s)
  have ha₁ : ∀ s ∈ K₁.faces, ∀ j : Fin m,
      EqOn (φ j) (a₁ s j) (convexHull ℝ (s : Set E)) := fun s hs j x hx ↦ by
    have := congrFun (hA₁ s hs hx) j
    simpa [a₁] using this
  have : Finite K₁.faces := hK₁.to_subtype
  obtain ⟨K₂, h₂, hK₂, hsg₂⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_forall_nonneg_or_forall_nonpos hK₁
      (ι := K₁.faces × Fin m) fun q ↦ a₁ q.1 q.2
  refine ⟨K₂, h₂.trans h₁, hK₂, fun s hs x hx y hy i hi ↦ ?_⟩
  obtain ⟨t₁, ht₁, hst⟩ := h₂.exists_convexHull_subset hs
  have hc : PLCyl.Cmp (convexHull ℝ (s : Set E)) (ContinuousAffineMap.const ℝ E (0 : ℝ))
      (a₁ t₁ ⟨i, hi⟩) := by
    rcases hsg₂ s hs (⟨t₁, ht₁⟩, ⟨i, hi⟩) with h | h
    · exact Or.inl fun z hz ↦ by simpa using h z hz
    · exact Or.inr fun z hz ↦ by simpa using h z hz
  have ex := ha₁ t₁ ht₁ ⟨i, hi⟩ (hst (intrinsicInterior_subset hx))
  have ey := ha₁ t₁ ht₁ ⟨i, hi⟩ (hst (intrinsicInterior_subset hy))
  simp only at ex ey
  have h1 := hc.lt_iff hx hy
  have h2 := hc.le_iff hx hy
  rw [SgnEq, ex, ey]
  exact ⟨h1, h2⟩

/-! ### The prescribed parts are finite unions of polyhedra -/

/-- **The fibre-point set of a section is a union of closed simplices**: under the hypotheses of
`PLSecMesh.isFibPt_iff_of_pc_eq`, with closed stages, the set of points of the `k`-th stage over
which the `j`-th section is a fibre point of the coarsest refining mesh is the union of the convex
hulls of finitely many finite subsets of the stage.  It is a union of positions and closed
(`isClosed_fibSet`), and positions are constant on the open simplices of a triangulation of the
stage (`exists_pc_fns`, `exists_subdivision_sgnEq`), so it is the union of the closed simplices
whose interiors it contains. -/
theorem exists_fibSet_eq_biUnion {N : ℕ → ℕ} {T : SecTower n Z N} (hT : SameOrder T) {I : Type*}
    {f : Z (Fin.last n) → I}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (NMesh.refiningNMeshes Z f) m)
    (hZ : ∀ k, IsClosed (Z k)) {k : ℕ} (hk : k < n) {j : ℕ} (hj : j ≤ N k) :
    ∃ S : Finset (Finset (Fin k → ℝ)),
      (∀ s ∈ S, convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ Z ⟨k, by omega⟩) ∧
      {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} =
        ⋃ s ∈ S, convexHull ℝ (s : Set (Fin k → ℝ)) := by
  classical
  set D := {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} with hDdef
  have hD : IsClosed D :=
    isClosed_fibSet hm.mem hk (hZ _) (hZ _) (T.pl k hk j hj).continuousOn
  obtain ⟨K, hK, hKs⟩ := T.poly k hk
  have hSt : St Z k = Z ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
  obtain ⟨M, φ, hφ, hpc⟩ := exists_pc_fns T k hk.le
  obtain ⟨K', hK'K, hK', hsg⟩ := exists_subdivision_sgnEq hK (m := M) (φ := φ) fun i hi ↦ by
    rw [hKs, ← hSt]; exact hφ i hi
  have hK's : K'.space = Z ⟨k, by omega⟩ := hK'K.space_eq.trans hKs
  have hsZ : ∀ s ∈ K'.faces, convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ Z ⟨k, by omega⟩ :=
    fun s hs ↦ hK's ▸ Geometry.SimplicialComplex.convexHull_subset_space hs
  -- the open simplices lie in single positions
  have hcls : ∀ s ∈ K'.faces, ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))),
      ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))), x ∈ D → y ∈ D := by
    intro s hs x hx y hy hxD
    have hxZ := hsZ s hs (intrinsicInterior_subset hx)
    have hyZ := hsZ s hs (intrinsicInterior_subset hy)
    have hxy : pc T.σ N k x = pc T.σ N k y :=
      hpc x (hSt ▸ hxZ) y (hSt ▸ hyZ) (hsg s hs x hx y hy)
    exact ⟨hyZ, (isFibPt_iff_of_pc_eq hT hlab hm hk hxZ hyZ hxy hj).1 hxD.2⟩
  set Fs : Set (Finset (Fin k → ℝ)) :=
    {s | s ∈ K'.faces ∧ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))) ⊆ D}
  have hFs : Fs.Finite := hK'.subset fun s hs ↦ hs.1
  refine ⟨hFs.toFinset, fun s hs ↦ hsZ s (hFs.mem_toFinset.1 hs).1, ?_⟩
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hx
    obtain ⟨s, ⟨hs, hxs⟩, -⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior (hK's ▸ hx.1 : x ∈ K'.space)
    exact ⟨s, hFs.mem_toFinset.2 ⟨hs, fun y hy ↦ hcls s hs x hxs y hy hx⟩,
      intrinsicInterior_subset hxs⟩
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨hs, hsD⟩ := hFs.mem_toFinset.1 hs
    exact closure_minimal hsD hD
      (PLCyl.convexHull_subset_closure_intrinsicInterior (K'.nonempty_of_mem_faces hs) hxs)

/-- **The fibre-point set of a section is polyhedral** (a building block for
DD arXiv:2112.14700, Cor 5.6, every `n`): under the hypotheses of
`PLSecMesh.isFibPt_iff_of_pc_eq`, with closed stages, the set `D` of points of the `k`-th stage over
which the `j`-th section is a fibre point of the coarsest refining mesh is the stage intersected
with the union of finitely many convex polyhedra (the form of the prescribed parts in
`PLPattern.exists_transfer`), and it is the polyhedron of a finite simplicial complex. -/
theorem exists_fibSet_eq {N : ℕ → ℕ} {T : SecTower n Z N} (hT : SameOrder T) {I : Type*}
    {f : Z (Fin.last n) → I}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (NMesh.refiningNMeshes Z f) m)
    (hZ : ∀ k, IsClosed (Z k)) {k : ℕ} (hk : k < n) {j : ℕ} (hj : j ≤ N k) :
    (∃ P : Finset (Set (Fin k → ℝ)), (∀ C ∈ P, TauCeti.IsConvexPolyhedron C) ∧
      {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} =
        Z ⟨k, by omega⟩ ∩ ⋃₀ (P : Set (Set (Fin k → ℝ)))) ∧
    ∃ L : Geometry.SimplicialComplex ℝ (Fin k → ℝ), L.faces.Finite ∧
      L.space = {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} := by
  classical
  obtain ⟨S, hSZ, hS⟩ := exists_fibSet_eq_biUnion hT hlab hm hZ hk hj
  refine ⟨⟨S.image fun s : Finset (Fin k → ℝ) ↦ convexHull ℝ (↑s : Set (Fin k → ℝ)),
    fun C hC ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hC
    exact s.finite_toSet.isConvexPolyhedron_convexHull
  · rw [hS, Finset.coe_image, sUnion_image]
    refine (inter_eq_right.2 (iUnion₂_subset hSZ)).symm.trans ?_
    rfl
  · obtain ⟨L, hL, hLs⟩ := PLCyl.exists_space_eq_biUnion S
    exact ⟨L, hL, hLs.trans hS.symm⟩

/-! ### Continuous selections of piecewise linear functions -/

/-- **A continuous selection of piecewise linear functions is piecewise linear**: on the polyhedron
of a finite complex, a continuous function equal at each point to one of finitely many piecewise
linear functions is piecewise linear.  Subdivide so that the functions are affine and pairwise
comparable on each simplex; there the selection is one of them (`PLCyl.exists_eqOn_of_select`). -/
theorem isPLOn_of_select {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {m : ℕ}
    {v : ℕ → E → ℝ} (hv : ∀ i < m, TauCeti.IsPLOn (v i) K.space) {u : E → ℝ}
    (hu : ContinuousOn u K.space) (hsel : ∀ x ∈ K.space, ∃ i < m, u x = v i x) :
    TauCeti.IsPLOn u K.space := by
  classical
  have hsig : TauCeti.IsPLOn (fun x (j : Fin m) ↦ v j x) K.space :=
    FCT.Geometry.isPLOn_pi_fin fun j ↦ hv j j.2
  obtain ⟨K₁, h₁, hK₁, hA₁⟩ := hsig.exists_isSubdivision_eqOn hK
  choose! A₁ hA₁ using hA₁
  let a₁ : Finset E → Fin m → E →ᴬ[ℝ] ℝ := fun s j ↦
    (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).toContinuousAffineMap.comp (A₁ s)
  have ha₁ : ∀ s ∈ K₁.faces, ∀ j : Fin m,
      EqOn (v j) (a₁ s j) (convexHull ℝ (s : Set E)) := fun s hs j x hx ↦ by
    have := congrFun (hA₁ s hs hx) j
    simpa [a₁] using this
  have : Finite K₁.faces := hK₁.to_subtype
  obtain ⟨K₂, h₂, hK₂, hsg₂⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_forall_nonneg_or_forall_nonpos hK₁
      (ι := K₁.faces × Fin m × Fin m) fun q ↦ a₁ q.1 q.2.2 - a₁ q.1 q.2.1
  refine (Geometry.SimplicialComplex.isPLOn_space_iff_exists_isSubdivision hK).2
    ⟨K₂, h₂.trans h₁, hK₂, fun s hs ↦ ?_⟩
  obtain ⟨t₁, ht₁, hst⟩ := h₂.exists_convexHull_subset hs
  have hsK : convexHull ℝ (s : Set E) ⊆ K.space :=
    (h₂.trans h₁).space_eq ▸ Geometry.SimplicialComplex.convexHull_subset_space hs
  have hcmp : ∀ i j : Fin m, PLCyl.Cmp (convexHull ℝ (s : Set E)) (a₁ t₁ i) (a₁ t₁ j) := by
    intro i j
    rcases hsg₂ s hs (⟨t₁, ht₁⟩, i, j) with h | h
    · exact Or.inl fun z hz ↦ by simpa using h z hz
    · exact Or.inr fun z hz ↦ by simpa using h z hz
  obtain ⟨i, hi⟩ := PLCyl.exists_eqOn_of_select (K₂.nonempty_of_mem_faces hs) hcmp (hu.mono hsK)
    fun z hz ↦ by
      obtain ⟨i, hi, e⟩ := hsel z (hsK hz)
      exact ⟨⟨i, hi⟩, e.trans (ha₁ t₁ ht₁ ⟨i, hi⟩ (hst hz))⟩
  exact ⟨a₁ t₁ i, hi⟩

end PLFibPt

end FCT.Mesh
