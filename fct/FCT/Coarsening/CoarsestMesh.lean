module

public import FCT.Coarsening.Coarsest
public import FCT.Coarsening.JoinTower

/-!
# Coarsest refining closed meshes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering): Term 5.2.21, Def 5.2.22 and
Thm 5.2.23 (canonical meshes of tame stratifications), for closed `n`-meshes;
`docs/ReferenceResults.md` row DD10.

## Setting

The support of an `n`-mesh is recorded stagewise: `Z k ⊆ ℝ^k` is the `k`-th stage space, for
`k ≤ n`, and a closed `n`-mesh `M` has support `Z` when its flattened stages
(`MeshTower.Mem`) are the sets `Z k`.  The strata of its `k`-th stage partition `Z k`
(`NMesh.stageSetoid`).  A stratification `f` of the top stage `Z n` is refined by `M` when the top
partition refines `f` (Term 5.2.21).  `NMesh.refiningClosedMeshes Z f` is the set of towers of
partitions given by the closed `n`-meshes with support `Z` refining `f`, ordered levelwise as in
`exists_isCoarsest_pi`.

## Main declarations

* `MeshTower.exists_finset_rel`: each stage of a tower over a finite base has finitely many strata.
* **`NMesh.stageSetoid_sup`**: the levelwise join of the partitions of two closed `n`-meshes with
  the same support is the partition of a closed `n`-mesh with that support (Key Lemma 5.2.13,
  `NMesh.exists_isJoinTower`).
* **`NMesh.exists_coarsest_closedMesh`** (Thm 5.2.23 for closed meshes): if `f` has a refining
  closed `n`-mesh with support `Z`, it has a unique coarsest one, and every other one has strictly
  more strata in total.
-/

@[expose] public section

noncomputable section

open Set Relation

namespace FCT.Mesh

universe u v

namespace MeshTower

/-- **Finitely many strata in each stage**: a tower over a finite base has, in each stage, a
finite set of points meeting every stratum. -/
theorem exists_finset_rel : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (range σ).Finite → (k : ℕ) →
    ∃ t : Finset (B × (Fin k → ℝ)), ∀ x, M.Mem k x → ∃ y ∈ t, M.Rel k x y
  | _, B, _, _, σ, M, hfin, 0 => by
    classical
    refine ⟨hfin.toFinset.attach.image fun s ↦ ((hfin.mem_toFinset.1 s.2).choose, Fin.elim0),
      fun x _ ↦ ?_⟩
    have hs : σ x.1 ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨σ x.1, hs⟩), ?_⟩
    rw [rel_zero]
    exact (hfin.mem_toFinset.1 hs).choose_spec.symm
  | 0, _, _, _, _, _, _, _ + 1 => ⟨∅, fun _ h ↦ h.elim⟩
  | _ + 1, _, _, _, _, ⟨F, T⟩, hfin, k + 1 => by
    classical
    obtain ⟨t, ht⟩ := exists_finset_rel T (F.finite_range_tot hfin) k
    refine ⟨t.image fun a ↦ (a.1.1.1, Fin.cons a.1.1.2 a.2), fun x hx ↦ ?_⟩
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨h, hm⟩ := (mem_cons F T k b y w).1 hx
    obtain ⟨z, hz, hr⟩ := ht _ hm
    exact ⟨_, Finset.mem_image_of_mem _ hz, (rel_cons F T k _ _ _ _ _ _).2 ⟨h, z.1.2, hr⟩⟩

end MeshTower

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- The partition of a subset `Z` of the `k`-th stage given by the strata of `M`. -/
def stageSetoid (M : NMesh n) (k : ℕ) (Z : Set (Fin k → ℝ)) : Setoid Z where
  r x y := x = y ∨ M.Rel k (PUnit.unit, x.1) (PUnit.unit, y.1)
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr h.symm,
    fun h h' ↦ by
      rcases h with rfl | h
      · exact h'
      · rcases h' with rfl | h'
        · exact Or.inr h
        · exact Or.inr (h.trans h')⟩

/-- On points of the stage, the partition is the stratification. -/
lemma stageSetoid_iff {M : NMesh n} {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hZ : ∀ v ∈ Z, M.Mem k (PUnit.unit, v)) (x y : Z) :
    M.stageSetoid k Z x y ↔ M.Rel k (PUnit.unit, x.1) (PUnit.unit, y.1) := by
  refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ Rel.refl (hZ _ x.2)) id, Or.inr⟩

/-- The towers of partitions of the stages `Z` given by the **closed `n`-meshes with support `Z`
refining `f`** (DD Term 5.2.21, Def 5.2.22). -/
def refiningClosedMeshes (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) : Set (∀ k : Fin (n + 1), Setoid (Z k)) :=
  {r | ∃ M : NMesh n, M.IsClosedTower ∧
    (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k (PUnit.unit, v) ↔ v ∈ Z k) ∧
    (∀ k, r k = M.stageSetoid k (Z k)) ∧ r (Fin.last n) ≤ Setoid.ker f}

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

lemma finite_stageSetoid {M : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k (PUnit.unit, v) ↔ v ∈ Z k)
    (k : Fin (n + 1)) : Finite (Quotient (M.stageSetoid k (Z k))) := by
  classical
  have hfin : (range pointStrat.{0, 0}).Finite :=
    (Set.finite_singleton PUnit.unit).subset (by rintro _ ⟨b, rfl⟩; rfl)
  obtain ⟨t, ht⟩ := M.exists_finset_rel hfin k
  set r := M.stageSetoid k (Z k)
  have hS : (⋃ a ∈ t, {c : Quotient r | ∃ h : a.2 ∈ Z k, c = Quotient.mk r ⟨a.2, h⟩}).Finite :=
    t.finite_toSet.biUnion fun a _ ↦ Set.Subsingleton.finite fun c ⟨_, hc⟩ c' ⟨_, hc'⟩ ↦
      hc.trans hc'.symm
  refine Set.finite_univ_iff.1 (hS.subset fun c _ ↦ ?_)
  induction c using Quotient.inductionOn with
  | h x =>
    obtain ⟨y, hy, hr⟩ := ht _ ((hMZ k x.1).2 x.2)
    have hy' : y.2 ∈ Z k := (hMZ k y.2).1 hr.mem.2
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨y, hy, hy', Quotient.sound ?_⟩
    exact Or.inr hr

/-- Two `n`-meshes with the same stagewise support have the same stages. -/
lemma mem_iff_of_support {M M' : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k (PUnit.unit, v) ↔ v ∈ Z k)
    (hM'Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k (PUnit.unit, v) ↔ v ∈ Z k) :
    ∀ k x, M.Mem k x ↔ M'.Mem k x := by
  have hpt : ∀ {k : ℕ} (x : PUnit.{1} × (Fin k → ℝ)), x = (PUnit.unit, x.2) := fun _ ↦ rfl
  intro k x
  by_cases hk : k ≤ n
  · rw [hpt x, hMZ ⟨k, Nat.lt_succ_of_le hk⟩, hM'Z ⟨k, Nat.lt_succ_of_le hk⟩]
  · exact iff_of_false (fun h ↦ hk h.le) fun h ↦ hk h.le

/-- **The partitions of a mesh join are the joins of the partitions**: if `J` is the mesh join of
two `n`-meshes with support `Z`, it has support `Z`, and its stage partitions are the levelwise
joins. -/
theorem stageSetoid_sup_of_isJoinTower {M M' J : NMesh n} (hjoin : IsJoinTower M M' J)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k (PUnit.unit, v) ↔ v ∈ Z k)
    (hM'Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k (PUnit.unit, v) ↔ v ∈ Z k) :
    (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), J.Mem k (PUnit.unit, v) ↔ v ∈ Z k) ∧
      ∀ k : Fin (n + 1),
        M.stageSetoid k (Z k) ⊔ M'.stageSetoid k (Z k) = J.stageSetoid k (Z k) := by
  have hJZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), J.Mem k (PUnit.unit, v) ↔ v ∈ Z k :=
    fun k v ↦ (hjoin.mem _ _).trans (hMZ k v)
  refine ⟨hJZ, fun k ↦ Setoid.ext fun x y ↦ ?_⟩
  rw [Setoid.sup_eq_eqvGen, stageSetoid_iff (fun v hv ↦ (hJZ k v).2 hv),
    hjoin.rel _ _ _ ((hMZ k x.1).2 x.2) ((hMZ k y.1).2 y.2)]
  change EqvGen _ x y ↔ _
  -- move the generated relation from `Z k` to the whole stage
  set φ : Z k → PUnit.{1} × (Fin k → ℝ) := fun v ↦ (PUnit.unit, v.1)
  have hφ : Function.Injective φ := fun a c h ↦ Subtype.ext (congrArg Prod.snd h)
  have hR : ∀ a c, (M.Rel k (φ a) (φ c) ∨ M'.Rel k (φ a) (φ c)) ↔
      (M.Rel k (φ a) (φ c) ∨ M'.Rel k (φ a) (φ c)) := fun _ _ ↦ Iff.rfl
  have hrange : ∀ z z', (M.Rel k z z' ∨ M'.Rel k z z') → (∃ a, φ a = z) ∧ ∃ c, φ c = z' := by
    rintro z z' (h | h)
    · exact ⟨⟨⟨z.2, (hMZ k _).1 h.mem.1⟩, rfl⟩, ⟨⟨z'.2, (hMZ k _).1 h.mem.2⟩, rfl⟩⟩
    · exact ⟨⟨⟨z.2, (hM'Z k _).1 h.mem.1⟩, rfl⟩, ⟨⟨z'.2, (hM'Z k _).1 h.mem.2⟩, rfl⟩⟩
  rw [show ((PUnit.unit, x.1) : PUnit.{1} × (Fin k → ℝ)) = φ x from rfl,
    show ((PUnit.unit, y.1) : PUnit.{1} × (Fin k → ℝ)) = φ y from rfl,
    eqvGen_map_iff hφ hR hrange x y]
  -- the subtype relations differ from the stage relations only by equality
  constructor
  · intro h
    induction h with
    | rel a c h =>
      rcases h with h | h
      · exact h.elim (fun h ↦ h ▸ EqvGen.refl _) fun h ↦ EqvGen.rel _ _ (Or.inl h)
      · exact h.elim (fun h ↦ h ▸ EqvGen.refl _) fun h ↦ EqvGen.rel _ _ (Or.inr h)
    | refl => exact EqvGen.refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel a c h =>
      rcases h with h | h
      · exact EqvGen.rel _ _ (Or.inl (Or.inr h))
      · exact EqvGen.rel _ _ (Or.inr (Or.inr h))
    | refl => exact EqvGen.refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂

/-- **The join of two refining closed meshes is a refining closed mesh** (DD arXiv:2112.14700,
Key Lemma 5.20, for closed meshes): the levelwise join of the partitions of two closed
`n`-meshes with support `Z` is the partition of a closed `n`-mesh with support `Z`. -/
theorem stageSetoid_sup {M M' : NMesh n} (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k (PUnit.unit, v) ↔ v ∈ Z k)
    (hM'Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k (PUnit.unit, v) ↔ v ∈ Z k) :
    ∃ J : NMesh n, J.IsClosedTower ∧
      (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), J.Mem k (PUnit.unit, v) ↔ v ∈ Z k) ∧
      ∀ k : Fin (n + 1),
        M.stageSetoid k (Z k) ⊔ M'.stageSetoid k (Z k) = J.stageSetoid k (Z k) := by
  obtain ⟨J, hJ, hjoin⟩ := exists_isJoinTower M M' hM hM' (mem_iff_of_support hMZ hM'Z)
  exact ⟨J, hJ, stageSetoid_sup_of_isJoinTower hjoin hMZ hM'Z⟩

/-- **Coarsest refining closed meshes** (DD Thm 5.2.23 for closed meshes, with Def 5.2.22): if a
stratification `f` of the top stage has a refining closed `n`-mesh with support `Z`, it has a
unique coarsest one, and every other refining closed `n`-mesh with support `Z` has strictly more
strata in total. -/
theorem exists_coarsest_closedMesh {I : Type*} (f : Z (Fin.last n) → I)
    (hne : (refiningClosedMeshes Z f).Nonempty) :
    ∃ m, IsCoarsest (refiningClosedMeshes Z f) m ∧ ∀ b ∈ refiningClosedMeshes Z f, b ≠ m →
      totalCard m < totalCard b := by
  refine exists_isCoarsest_pi ?_ ?_ hne
  · rintro r ⟨M, -, hMZ, hr, -⟩ k
    rw [hr k]
    exact finite_stageSetoid hMZ k
  · rintro r ⟨M, hM, hMZ, hr, hrf⟩ s ⟨M', hM', hM'Z, hs, hsf⟩
    obtain ⟨J, hJ, hJZ, he⟩ := stageSetoid_sup hM hM' hMZ hM'Z
    refine ⟨J, hJ, hJZ, fun k ↦ ?_, ?_⟩
    · rw [Pi.sup_apply, hr, hs, he]
    · rw [Pi.sup_apply]
      exact sup_le hrf hsf

end NMesh

end FCT.Mesh
