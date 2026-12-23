module

public import FCT.Coarsening.Transport

/-!
# Relative joins of 1-meshes

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), joins of meshes: the join of
a mesh with the restriction of a mesh with larger support, for `n = 1` over the point;
`docs/ReferenceResults.md` row DD10.

Let `F` be a 1-mesh with support `Z` and `F'` a 1-mesh whose support contains `Z`.  The strata of
`F'` cut out a partition of `Z` (`meshSetoid Z F'`), and the relative join is its join with the
strata of `F`.

## Main declarations

* **`MeshFamily.height_eq_height_iff`**: two points lie in the same stratum of a 1-mesh family
  exactly when they are equal, or neither is a cut and no cut lies between them.
* `MeshFamily.restrictMesh`: the cuts of `F'` in `Z`, as a 1-mesh with support `Z`, when every
  closed end of `Z` is a cut of `F'`; `meshSetoid_restrictMesh`.
* **`exists_relJoin_mesh1`**: under that condition the relative join is the partition of a 1-mesh
  with support `Z`.  **`exists_relJoin_openMesh1`**: in particular when `Z` is open.
* **`Tests.not_relJoin_closed`**: without the condition it fails.  The closed 1-mesh on `[0, 1]`
  joined with the uncut open 1-mesh on `(-1, 2)` gives the trivial partition of `[0, 1]`, which is
  the partition of no 1-mesh, because closed ends are cut.  So the relative join of a mesh whose
  support has a closed end need not be a mesh.
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} (F : MeshFamily σ)

lemma card_filter_lt_le {C : Finset ℝ} {y y' : ℝ} (h : y ≤ y') :
    (C.filter (· < y)).card ≤ (C.filter (· < y')).card :=
  Finset.card_le_card fun c hc ↦ by
    simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.trans_le h⟩

lemma card_filter_lt_lt {C : Finset ℝ} {y y' c : ℝ} (hc : c ∈ C) (h₁ : y ≤ c) (h₂ : c < y') :
    (C.filter (· < y)).card < (C.filter (· < y')).card := by
  refine Finset.card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.trans_le (h₁.trans h₂.le)⟩
  · have := (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hc, h₂⟩))).2
    linarith

lemma height_eq_height_iff_of_le (b : B) {y y' : ℝ} (hyy' : y ≤ y') :
    F.height b y = F.height b y' ↔ y = y' ∨
      (y ∉ F.cutSet b ∧ y' ∉ F.cutSet b ∧ ∀ c ∈ F.cutSet b, c < y ∨ y' < c) := by
  classical
  rw [height_eq_card, height_eq_card]
  set C := F.cutSet b
  constructor
  · intro h
    rcases hyy'.lt_or_eq with hlt | heq
    · right
      by_cases hy : y ∈ C
      · have := card_filter_lt_lt hy le_rfl hlt
        split_ifs at h <;> omega
      · by_cases hy' : y' ∈ C
        · have := card_filter_lt_le (C := C) hyy'
          split_ifs at h; omega
        · refine ⟨hy, hy', fun c hc ↦ ?_⟩
          by_contra hn
          push Not at hn
          rcases hn.2.lt_or_eq with h₂ | rfl
          · have := card_filter_lt_lt hc hn.1 h₂
            simp only [hy, hy', ite_false] at h
            omega
          · exact hy' hc
    · exact Or.inl heq
  · rintro (rfl | ⟨hy, hy', hc⟩)
    · rfl
    · simp only [hy, hy', ite_false]
      congr 2
      refine congrArg Finset.card (Finset.filter_congr ?_)
      exact fun c hc' ↦ by
        rcases hc c hc' with h | h
        · exact ⟨fun _ ↦ h.trans_le hyy', fun _ ↦ h⟩
        · exact ⟨fun h' ↦ absurd (h'.trans_le hyy') (not_lt.2 h.le),
            fun h' ↦ absurd (h'.trans h) (lt_irrefl _)⟩

/-- **Strata of 1-mesh families in coordinates**: two points of the fibre lie in the same stratum
exactly when they are equal, or neither is a cut and no cut lies between them. -/
theorem height_eq_height_iff (b : B) (y y' : ℝ) :
    F.height b y = F.height b y' ↔ y = y' ∨
      (y ∉ F.cutSet b ∧ y' ∉ F.cutSet b ∧ ∀ c ∈ F.cutSet b, c < min y y' ∨ max y y' < c) := by
  rcases le_total y y' with h | h
  · rw [height_eq_height_iff_of_le F b h, min_eq_left h, max_eq_right h]
  · rw [eq_comm, height_eq_height_iff_of_le F b h, min_eq_right h, max_eq_left h, eq_comm]
    tauto

end MeshFamily

/-! ### Relative joins -/

section RelJoin

variable {Z : Set ℝ} {F F' : MeshFamily pointStrat.{0, 0}}

open Classical in
/-- The cuts of `F'` in the support `Z` of `F`, as a 1-mesh with support `Z`, when every closed
end of `Z` is a cut of `F'`. -/
def restrictMesh (hF : F.supp PUnit.unit = Z)
    (hend : ∀ x, IsLeast Z x ∨ IsGreatest Z x → x ∈ F'.cutSet PUnit.unit) : Mesh1 where
  supp := Z
  cut := (F'.cutSet PUnit.unit).filter (· ∈ Z)
  ordConnected := hF ▸ (F.fib PUnit.unit).ordConnected
  nonempty := hF ▸ (F.fib PUnit.unit).nonempty
  bddBelow := hF ▸ (F.fib PUnit.unit).bddBelow
  bddAbove := hF ▸ (F.fib PUnit.unit).bddAbove
  cut_subset _ hc := (Finset.mem_filter.1 hc).2
  isLeast_mem x hx := Finset.mem_filter.2 ⟨hend x (Or.inl hx), hx.1⟩
  isGreatest_mem x hx := Finset.mem_filter.2 ⟨hend x (Or.inr hx), hx.1⟩

/-- **The restriction of `F'` to `Z` is the partition of `restrictMesh`.** -/
theorem meshSetoid_restrictMesh (hF : F.supp PUnit.unit = Z)
    (hend : ∀ x, IsLeast Z x ∨ IsGreatest Z x → x ∈ F'.cutSet PUnit.unit) :
    meshSetoid Z (MeshFamily.const pointStrat (restrictMesh hF hend)) =
      meshSetoid Z F' := by
  classical
  have hZ : Z.OrdConnected := hF ▸ (F.fib PUnit.unit).ordConnected
  ext y y'
  change MeshFamily.height _ _ _ = MeshFamily.height _ _ _ ↔ F'.height _ _ = F'.height _ _
  rw [MeshFamily.height_eq_height_iff, MeshFamily.height_eq_height_iff,
    MeshFamily.cutSet_const]
  simp only [restrictMesh, Finset.mem_filter, y.2, y'.2, and_true]
  refine or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · intro h c hc
    by_contra hn
    push Not at hn
    have hcZ : c ∈ Z := by
      rcases le_total (y : ℝ) y' with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hn
        exact hZ.out y.2 y'.2 hn
      · rw [min_eq_right hle, max_eq_left hle] at hn
        exact hZ.out y'.2 y.2 hn
    rcases h c ⟨hc, hcZ⟩ with h | h
    · exact absurd hn.1 (not_le.2 h)
    · exact absurd hn.2 (not_le.2 h)
  · exact fun h c hc ↦ h c hc.1

/-- **Relative joins of 1-meshes** (for `n = 1` over the point): if the support `Z` of `F` lies
in the support of `F'`, and every closed end of `Z` is a cut of `F'`, then the join of the strata
of `F` with the restrictions to `Z` of the strata of `F'` is the partition of a 1-mesh with
support `Z`. -/
theorem exists_relJoin_mesh1 (hF : F.supp PUnit.unit = Z)
    (hend : ∀ x, IsLeast Z x ∨ IsGreatest Z x → x ∈ F'.cutSet PUnit.unit) :
    ∃ J : MeshFamily pointStrat.{0, 0}, J.supp PUnit.unit = Z ∧
      meshSetoid Z F ⊔ meshSetoid Z F' = meshSetoid Z J := by
  rw [← meshSetoid_restrictMesh hF hend]
  exact meshSetoid_sup hF (MeshFamily.supp_const _ _)

/-- **Relative joins of open 1-meshes**: if `F` is open, the relative join of `F` with any 1-mesh
whose support contains that of `F` is the partition of a 1-mesh with the support of `F`. -/
theorem exists_relJoin_openMesh1 (hF : F.supp PUnit.unit = Z) (hO : (F.fib PUnit.unit).IsOpen) :
    ∃ J : MeshFamily pointStrat.{0, 0}, J.supp PUnit.unit = Z ∧
      meshSetoid Z F ⊔ meshSetoid Z F' = meshSetoid Z J := by
  refine exists_relJoin_mesh1 hF fun x hx ↦ ?_
  have ho := (F.fib PUnit.unit).isOpen_iff.1 hO
  rw [MeshFamily.fib_supp, hF] at ho
  rcases hx with hx | hx
  · have : (F.fib PUnit.unit).lo = x := by
      rw [Mesh1.lo, MeshFamily.fib_supp, hF]; exact hx.csInf_eq
    exact absurd (this ▸ hx.1) ho.1
  · have : (F.fib PUnit.unit).hi = x := by
      rw [Mesh1.hi, MeshFamily.fib_supp, hF]; exact hx.csSup_eq
    exact absurd (this ▸ hx.1) ho.2

end RelJoin

/-! ### Checks -/

namespace Tests

/-- The closed 1-mesh on `[0, 1]`, cut only at its ends. -/
def closedUnit : Mesh1 where
  supp := Icc 0 1
  cut := {0, 1}
  ordConnected := ordConnected_Icc
  nonempty := ⟨0, by simp⟩
  bddBelow := bddBelow_Icc
  bddAbove := bddAbove_Icc
  cut_subset := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  isLeast_mem x hx := by
    rw [hx.unique (isLeast_Icc zero_le_one)]; simp
  isGreatest_mem x hx := by
    rw [hx.unique (isGreatest_Icc zero_le_one)]; simp

/-- The uncut open 1-mesh on `(-1, 2)`. -/
def bigOpen : Mesh1 where
  supp := Ioo (-1) 2
  cut := ∅
  ordConnected := ordConnected_Ioo
  nonempty := ⟨0, by norm_num⟩
  bddBelow := bddBelow_Ioo
  bddAbove := bddAbove_Ioo
  cut_subset := by simp
  isLeast_mem x hx := by
    have := hx.2 (show (x + -1) / 2 ∈ Ioo (-1 : ℝ) 2 from
      ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
    linarith [hx.1.1]
  isGreatest_mem x hx := by
    have := hx.2 (show (x + 2) / 2 ∈ Ioo (-1 : ℝ) 2 from
      ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
    linarith [hx.1.2]

/-- **The relative join of a mesh with a closed end need not be a mesh.**  The closed 1-mesh on
`[0, 1]` joined with the restriction of the uncut open 1-mesh on `(-1, 2)` is the trivial
partition of `[0, 1]`, which is the partition of no 1-mesh with support `[0, 1]`. -/
theorem not_relJoin_closed :
    ∃ F F' : MeshFamily pointStrat.{0, 0}, F.supp PUnit.unit = Icc 0 1 ∧
      Icc 0 1 ⊆ F'.supp PUnit.unit ∧
      ¬ ∃ J : MeshFamily pointStrat.{0, 0}, J.supp PUnit.unit = Icc 0 1 ∧
        meshSetoid (Icc 0 1) F ⊔ meshSetoid (Icc 0 1) F' = meshSetoid (Icc 0 1) J := by
  refine ⟨MeshFamily.const pointStrat closedUnit, MeshFamily.const pointStrat bigOpen,
    MeshFamily.supp_const _ _, ?_, ?_⟩
  · rw [MeshFamily.supp_const]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨J, hJ, he⟩
    have htop : meshSetoid (Icc 0 1) (MeshFamily.const pointStrat bigOpen) = ⊤ := by
      refine eq_top_iff.2 fun y y' _ ↦ ?_
      change MeshFamily.height _ _ _ = MeshFamily.height _ _ _
      rw [MeshFamily.height_eq_height_iff, MeshFamily.cutSet_const]
      exact Or.inr ⟨Finset.notMem_empty _, Finset.notMem_empty _, fun c hc ↦ absurd hc
        (Finset.notMem_empty _)⟩
    rw [htop, sup_top_eq] at he
    have h0 : (0 : ℝ) ∈ J.cutSet PUnit.unit := by
      have := (J.fib PUnit.unit).isLeast_mem 0 (by
        rw [MeshFamily.fib_supp, hJ]; exact isLeast_Icc zero_le_one)
      rwa [MeshFamily.fib_cut] at this
    have hrel : meshSetoid (Icc 0 1) J ⟨0, by simp⟩ ⟨1 / 2, by norm_num⟩ := by
      rw [← he]; trivial
    change J.height _ _ = J.height _ _ at hrel
    rw [MeshFamily.height_eq_height_iff] at hrel
    rcases hrel with h | ⟨h, -⟩
    · norm_num at h
    · exact h h0

end Tests

end FCT.Mesh
