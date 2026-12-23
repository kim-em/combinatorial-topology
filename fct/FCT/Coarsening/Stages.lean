module

public import FCT.Coarsening.CoarsestMesh
public import Mathlib.Data.Fin.Tuple.Take

/-!
# The stages of a mesh are the projections of its top stage

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700): the support of an `n`-mesh
determines all its stages, which are the images of the support under the projections
`ℝⁿ → ℝᵏ` onto the first `k` coordinates; `docs/ReferenceResults.md` row DD10.

The coarsest refining closed meshes of `FCT.Coarsening.CoarsestMesh` compare towers through their
flattened stages `MeshTower.Mem M k`, with the support fixed stage by stage.  This file shows that
fixing the top stage is equivalent, so coarsest refining meshes of DD arXiv Thm 5.27 can be stated
with the top support alone.

## Main declarations

* **`MeshTower.mem_iff_exists_snoc`**: each stage is the projection of the next.
* **`MeshTower.mem_iff_exists_top`**: each stage is the projection of the top stage.
* **`MeshTower.mem_iff_of_top`**: towers with the same top stage have the same stages.
* `NMesh.stages Z`: the projections of `Z ⊆ ℝⁿ`; `NMesh.mem_stages_iff`.
* **`NMesh.eq_stages_of_mem`**: a stagewise support with a refining closed mesh is the tower of
  projections of its top stage.
* **`NMesh.mem_refiningClosedMeshes_stages_iff`**: refining closed meshes with support the
  projections of `Z` are the refining closed meshes with top stage `Z`.
* **`NMesh.exists_coarsest_closedMesh_top`**: coarsest refining closed meshes, with the top
  support alone (DD arXiv Thm 5.27, closed meshes).
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Mesh

universe u v

namespace MeshTower

/-- **Each stage is the projection of the next**: below the top, a point lies in the `k`-th stage
exactly when some point above it lies in the `(k+1)`-st. -/
theorem mem_iff_exists_snoc : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → {k : ℕ} → k < n → (b : B) → (w : Fin k → ℝ) →
    (M.Mem k (b, w) ↔ ∃ a, M.Mem (k + 1) (b, Fin.snoc w a))
  | 0, _, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, _, ⟨F, T⟩, 0, _, b, w => by
    obtain ⟨a, ha⟩ := (F.fib b).nonempty
    refine iff_of_true (mem_zero _ _) ⟨a, ?_, mem_zero _ _⟩
    exact ha
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, hk, b, w => by
    obtain ⟨y, u, rfl⟩ : ∃ y u, w = Fin.cons y u :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    simp_rw [← Fin.cons_snoc_eq_snoc_cons, mem_cons]
    constructor
    · rintro ⟨h, hT⟩
      obtain ⟨a, ha⟩ := (mem_iff_exists_snoc T (by omega) _ u).1 hT
      exact ⟨a, h, ha⟩
    · rintro ⟨a, h, ha⟩
      exact ⟨h, (mem_iff_exists_snoc T (by omega) _ u).2 ⟨a, ha⟩⟩

theorem mem_iff_exists_top_aux {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} (M : MeshTower n σ) (b : B) :
    ∀ (d k : ℕ) (hk : k + d = n) (w : Fin k → ℝ),
      M.Mem k (b, w) ↔ ∃ v : Fin n → ℝ, M.Mem n (b, v) ∧ Fin.take k (by omega) v = w
  | 0, k, hk, w => by
    subst hk
    simp only [Nat.add_zero, Fin.take_eq_self, exists_eq_right]
  | d + 1, k, hk, w => by
    rw [M.mem_iff_exists_snoc (by omega)]
    simp_rw [mem_iff_exists_top_aux M b d (k + 1) (by omega)]
    constructor
    · rintro ⟨a, v, hv, he⟩
      refine ⟨v, hv, ?_⟩
      have := congrArg Fin.init he
      rw [Fin.init_snoc] at this
      rw [← this]
      rfl
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v ⟨k, by omega⟩, v, hv, ?_⟩
      exact Fin.take_succ_eq_snoc k (by omega) v

/-- **Each stage is the projection of the top stage.** -/
theorem mem_iff_exists_top {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (M : MeshTower n σ) {k : ℕ} (hk : k ≤ n) (b : B) (w : Fin k → ℝ) :
    M.Mem k (b, w) ↔ ∃ v : Fin n → ℝ, M.Mem n (b, v) ∧ Fin.take k hk v = w :=
  mem_iff_exists_top_aux M b (n - k) k (by omega) w

/-- **Towers with the same top stage have the same stages.** -/
theorem mem_iff_of_top {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    {S' : Type v} {σ' : B → S'} {M : MeshTower n σ} {M' : MeshTower n σ'}
    (h : ∀ x, M.Mem n x ↔ M'.Mem n x) (k : ℕ) (x : B × (Fin k → ℝ)) :
    M.Mem k x ↔ M'.Mem k x := by
  by_cases hk : k ≤ n
  · rw [M.mem_iff_exists_top hk, M'.mem_iff_exists_top hk]
    simp_rw [h]
  · exact iff_of_false (fun h ↦ hk h.le) fun h ↦ hk h.le

end MeshTower

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- The stages of `Z ⊆ ℝⁿ`: its projections onto the first `k` coordinates. -/
def stages (Z : Set (Fin n → ℝ)) (k : Fin (n + 1)) : Set (Fin k → ℝ) :=
  Fin.take k (Nat.lt_succ_iff.1 k.2) '' Z

lemma stages_last (Z : Set (Fin n → ℝ)) : stages Z (Fin.last n) = Z := by
  simp [stages]

/-- A mesh with top stage `Z` has stages the projections of `Z`. -/
theorem mem_stages_iff {M : NMesh n} {Z : Set (Fin n → ℝ)} (hM : ∀ v, M.Mem n ((), v) ↔ v ∈ Z)
    (k : Fin (n + 1)) (v : Fin k → ℝ) : M.Mem k ((), v) ↔ v ∈ stages Z k := by
  rw [M.mem_iff_exists_top (Nat.lt_succ_iff.1 k.2)]
  simp_rw [hM]
  rfl

/-- **A stagewise support with a refining closed mesh is the tower of projections of its top
stage.** -/
theorem eq_stages_of_mem {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
    {f : Z (Fin.last n) → I} {r : ∀ k, Setoid (Z k)} (hr : r ∈ refiningClosedMeshes Z f)
    (k : Fin (n + 1)) : Z k = stages (Z (Fin.last n)) k := by
  obtain ⟨M, -, hMZ, -⟩ := hr
  ext v
  rw [← hMZ k v]
  exact mem_stages_iff (hMZ (Fin.last n)) k v

/-- **Supports of refining closed meshes are projection closed.** -/
theorem init_mem_of_mem {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
    {f : Z (Fin.last n) → I} {r : ∀ k, Setoid (Z k)} (hr : r ∈ refiningClosedMeshes Z f)
    {k : ℕ} (hk : k < n) {v : Fin (k + 1) → ℝ} (hv : v ∈ Z ⟨k + 1, by omega⟩) :
    Fin.init v ∈ Z ⟨k, by omega⟩ := by
  obtain ⟨M, -, hMZ, -⟩ := hr
  rw [← hMZ]
  refine (M.mem_iff_exists_snoc hk _ _).2 ⟨v (Fin.last k), ?_⟩
  rw [Fin.snoc_init_self]
  exact (hMZ ⟨k + 1, by omega⟩ v).2 hv

/-- **Fixing the top support** (the stagewise supports are the projections): the refining
closed meshes with support the projections of `Z` are the closed meshes with top stage `Z`. -/
theorem mem_refiningClosedMeshes_stages_iff {Z : Set (Fin n → ℝ)} {I : Type*}
    {f : stages Z (Fin.last n) → I} {r : ∀ k, Setoid (stages Z k)} :
    r ∈ refiningClosedMeshes (stages Z) f ↔ ∃ M : NMesh n, M.IsClosedTower ∧
      (∀ v, M.Mem n ((), v) ↔ v ∈ Z) ∧ (∀ k, r k = M.stageSetoid k (stages Z k)) ∧
      r (Fin.last n) ≤ Setoid.ker f := by
  constructor
  · rintro ⟨M, hM, hMZ, hr, hf⟩
    refine ⟨M, hM, fun v ↦ ?_, hr, hf⟩
    rw [show M.Mem n ((), v) ↔ M.Mem (Fin.last n) ((), v) from Iff.rfl, hMZ, stages_last]
  · rintro ⟨M, hM, hMZ, hr, hf⟩
    exact ⟨M, hM, mem_stages_iff hMZ, hr, hf⟩

/-- **Coarsest refining closed meshes with a fixed top support** (DD arXiv Thm 5.27, closed
meshes): if a stratification `f` of `Z ⊆ ℝⁿ` has a refining closed `n`-mesh with top stage `Z`, it
has a unique coarsest one, and every other one has strictly more strata in total. -/
theorem exists_coarsest_closedMesh_top {Z : Set (Fin n → ℝ)} {I : Type*}
    (f : stages Z (Fin.last n) → I) (hne : ∃ M : NMesh n, M.IsClosedTower ∧
      (∀ v, M.Mem n ((), v) ↔ v ∈ Z) ∧
      M.stageSetoid n (stages Z (Fin.last n)) ≤ Setoid.ker f) :
    ∃ m, IsCoarsest (refiningClosedMeshes (stages Z) f) m ∧
      ∀ b ∈ refiningClosedMeshes (stages Z) f, b ≠ m → totalCard m < totalCard b := by
  obtain ⟨M, hM, hMZ, hf⟩ := hne
  exact exists_coarsest_closedMesh f
    ⟨fun k ↦ M.stageSetoid k (stages Z k), mem_refiningClosedMeshes_stages_iff.2
      ⟨M, hM, hMZ, fun _ ↦ rfl, hf⟩⟩

end NMesh

end FCT.Mesh
