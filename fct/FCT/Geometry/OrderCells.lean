module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Dual cells of an order complex

For a partial order `P`, a point `x` of the realisation `|Δ P|` of the order complex has a finite
nonempty chain as support, so a least support vertex `leastVertex x`.  The **dual cell** of
`p : P` is the set of points whose least support vertex is `p`; it is the union of the open
simplices of the chains with least element `p`.  With the entrance convention (`x ≤ y` when `y`
is a face of `x`, `docs/Conventions.md` §4), the dual cell of `p` realises the cell `p`: its
closure is the realisation of the full subcomplex on `Ici p`, the cells of `p` and of its faces.

The cells of a set `A ⊆ P` (`cellsOf A`) are the union of the dual cells of its elements.  They
commute with intersection, union and complement.  For an upper set (a closed set of cells) they
are the realisation of the full subcomplex on `A` (`cellsOf_eq_spanned`), hence closed, and
compact when `P` is finite; for a lower set (open) they are open.

## Main declarations

* `leastVertex x`, `leastVertex_mem`, `leastVertex_le`, `eq_leastVertex`.
* `dualCell p`, `cellsOf A`, `spanned A`; `mem_cellsOf`, `cellsOf_inter`, `cellsOf_compl`,
  `cellsOf_union`, `cellsOf_mono`, `cellsOf_image_preimage`.
* `cellsOf_eq_spanned` (upper sets), `isClosed_spanned`, `isClosed_cellsOf`, `isOpen_cellsOf`,
  `isCompact_spanned`.
* `spanned_Ici_subset_closure_dualCell`, `closure_dualCell`: the closure of a dual cell.

Only `TauCeti` is imported: this file is written to move to Tau Ceti unchanged.
-/

@[expose] public section

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P]

/-- The geometric realisation of the order complex of `P`. -/
abbrev OrdReal (P : Type*) [PartialOrder P] := AbstractSimplicialComplex.Realization (orderComplex P)

namespace OrdReal

/-- The support of a point of `|Δ P|` is a nonempty finite chain. -/
lemma support_isChain (x : OrdReal P) : IsChain (· ≤ ·) (x.val.support : Set P) :=
  (mem_orderComplex_iff.1 (AbstractSimplicialComplex.support_mem _ x)).2

lemma exists_least (x : OrdReal P) : ∃ p ∈ x.val.support, ∀ q ∈ x.val.support, p ≤ q := by
  obtain ⟨m, hm⟩ := x.val.support.exists_minimal (AbstractSimplicialComplex.support_nonempty _ x)
  refine ⟨m, hm.prop, fun q hq => ?_⟩
  rcases (support_isChain x).total (by exact_mod_cast hm.prop) (by exact_mod_cast hq) with h | h
  · exact h
  · exact (hm.eq_of_le hq h).ge

/-- The least vertex of the support of a point. -/
noncomputable def leastVertex (x : OrdReal P) : P := (exists_least x).choose

lemma leastVertex_mem (x : OrdReal P) : leastVertex x ∈ x.val.support :=
  (exists_least x).choose_spec.1

lemma leastVertex_le (x : OrdReal P) {q : P} (hq : q ∈ x.val.support) : leastVertex x ≤ q :=
  (exists_least x).choose_spec.2 q hq

lemma eq_leastVertex (x : OrdReal P) {p : P} (hp : p ∈ x.val.support)
    (h : ∀ q ∈ x.val.support, p ≤ q) : p = leastVertex x :=
  le_antisymm (h _ (leastVertex_mem x)) (leastVertex_le x hp)

end OrdReal

open OrdReal

/-- The **dual cell** of `p`: the points whose least support vertex is `p`. -/
noncomputable def dualCell (p : P) : Set (OrdReal P) := {x | leastVertex x = p}

/-- The **cells** of a set `A ⊆ P`: the union of the dual cells of its elements. -/
noncomputable def cellsOf (A : Set P) : Set (OrdReal P) := leastVertex ⁻¹' A

/-- The realisation of the full subcomplex on `A`: the points supported in `A`. -/
def spanned (A : Set P) : Set (OrdReal P) := {x | (x.val.support : Set P) ⊆ A}

lemma mem_dualCell_iff {p : P} {x : OrdReal P} :
    x ∈ dualCell p ↔ p ∈ x.val.support ∧ ∀ q ∈ x.val.support, p ≤ q :=
  ⟨fun h => h ▸ ⟨leastVertex_mem x, fun _ => leastVertex_le x⟩,
    fun h => (eq_leastVertex x h.1 h.2).symm⟩

@[simp] lemma mem_cellsOf {A : Set P} {x : OrdReal P} : x ∈ cellsOf A ↔ leastVertex x ∈ A :=
  Iff.rfl

lemma cellsOf_eq_iUnion (A : Set P) : cellsOf A = ⋃ p ∈ A, dualCell p := by
  ext x; simp [dualCell]

@[simp] lemma cellsOf_singleton (p : P) : cellsOf {p} = dualCell p := rfl

lemma existsUnique_dualCell (x : OrdReal P) : ∃! p, x ∈ dualCell p := ⟨_, rfl, fun _ h => h.symm⟩

lemma dualCell_disjoint {p q : P} (h : p ≠ q) : Disjoint (dualCell p) (dualCell q) :=
  Set.disjoint_left.2 fun _ hp hq => h (hp.symm.trans hq)

lemma vertex_mem_dualCell (p : P) :
    AbstractSimplicialComplex.vertex (orderComplex P) p ∈ dualCell p := by
  classical
  exact mem_dualCell_iff.2 ⟨by simp, by simp⟩

lemma cellsOf_inter (A A' : Set P) : cellsOf (A ∩ A') = cellsOf A ∩ cellsOf A' := rfl
lemma cellsOf_union (A A' : Set P) : cellsOf (A ∪ A') = cellsOf A ∪ cellsOf A' := rfl
lemma cellsOf_compl (A : Set P) : cellsOf Aᶜ = (cellsOf A)ᶜ := rfl
lemma cellsOf_diff (A A' : Set P) : cellsOf (A \ A') = cellsOf A \ cellsOf A' := rfl
lemma cellsOf_mono {A A' : Set P} (h : A ⊆ A') : cellsOf A ⊆ cellsOf A' := fun _ hx => h hx
@[simp] lemma cellsOf_univ : cellsOf (univ : Set P) = univ := rfl
@[simp] lemma cellsOf_empty : cellsOf (∅ : Set P) = ∅ := rfl

lemma cellsOf_subset_cellsOf_iff {A A' : Set P} : cellsOf A ⊆ cellsOf A' ↔ A ⊆ A' := by
  classical
  refine ⟨fun h p hp => ?_, cellsOf_mono⟩
  have := h (show _ ∈ cellsOf A from (vertex_mem_dualCell p).symm ▸ hp)
  rwa [mem_cellsOf, vertex_mem_dualCell p] at this

lemma cellsOf_injective : Function.Injective (cellsOf : Set P → Set (OrdReal P)) :=
  fun _ _ h => (cellsOf_subset_cellsOf_iff.1 h.le).antisymm (cellsOf_subset_cellsOf_iff.1 h.ge)

/-- On an upper set the cells are the realisation of the full subcomplex. -/
lemma cellsOf_eq_spanned {A : Set P} (hA : IsUpperSet A) : cellsOf A = spanned A := by
  ext x
  exact ⟨fun h q hq => hA (leastVertex_le x hq) h, fun h => h (leastVertex_mem x)⟩

lemma spanned_subset_cellsOf (A : Set P) : spanned A ⊆ cellsOf A :=
  fun x h => h (leastVertex_mem x)

lemma spanned_mono {A A' : Set P} (h : A ⊆ A') : spanned A ⊆ spanned A' :=
  fun _ hx => hx.trans h

/-- The full subcomplex on `A`, as a precomplex. -/
def spannedComplex (A : Set P) : PreAbstractSimplicialComplex P where
  faces := {σ | σ ∈ orderComplex P ∧ (σ : Set P) ⊆ A}
  isRelLowerSet_faces := fun {_} hσ =>
    ⟨(mem_orderComplex_iff.1 hσ.1).1, fun _ hτσ hτ => ⟨(orderComplex P).isRelLowerSet_faces.mem_of_le hσ.1 hτσ hτ,
      (Finset.coe_subset.2 hτσ).trans hσ.2⟩⟩

lemma spanned_eq_setOf_support_mem (A : Set P) :
    spanned A = {x : OrdReal P | x.val.support ∈ spannedComplex A} := by
  ext x
  exact ⟨fun h => ⟨AbstractSimplicialComplex.support_mem _ x, h⟩, fun h => h.2⟩

lemma isClosed_spanned (A : Set P) : IsClosed (spanned A) := by
  rw [spanned_eq_setOf_support_mem]
  exact AbstractSimplicialComplex.isClosed_setOf_support_mem _

lemma isCompact_spanned [Finite P] (A : Set P) : IsCompact (spanned A) :=
  (isClosed_spanned A).isCompact

/-- The cells of a closed (upward closed) set are closed. -/
lemma isClosed_cellsOf {A : Set P} (hA : IsUpperSet A) : IsClosed (cellsOf A) :=
  cellsOf_eq_spanned hA ▸ isClosed_spanned A

/-- The cells of an open (downward closed) set are open. -/
lemma isOpen_cellsOf {A : Set P} (hA : IsLowerSet A) : IsOpen (cellsOf A) := by
  rw [← isClosed_compl_iff, ← cellsOf_compl]
  exact isClosed_cellsOf hA.compl

/-! ### The closure of a dual cell -/

/-- Every point supported in `Ici p` is a limit of points of the dual cell of `p`: slide it
towards the vertex `p`. -/
lemma spanned_Ici_subset_closure_dualCell (p : P) : spanned (Ici p) ⊆ closure (dualCell p) := by
  classical
  intro x hx
  have hσ : insert p x.val.support ∈ orderComplex P := by
    have hle : ∀ a ∈ insert p x.val.support, p ≤ a := fun a ha =>
      (Finset.mem_insert.1 ha).elim (fun h => h.ge) (fun h => hx h)
    refine mem_orderComplex_iff'.2 ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
    rcases Finset.mem_insert.1 ha with ha' | ha'
    · exact Or.inl (ha' ▸ hle b hb)
    rcases Finset.mem_insert.1 hb with hb' | hb'
    · exact Or.inr (hb' ▸ hle a ha)
    exact (support_isChain x).total (by exact_mod_cast ha') (by exact_mod_cast hb')
  let σ : TauCeti.SetLike.Face (orderComplex P) := ⟨_, hσ⟩
  have hxs : x.val ∈ convexHull ℝ (σ.val.image (fun v => Finsupp.single v (1 : ℝ)) :
      Set (P →₀ ℝ)) := by
    rw [Finset.coe_image]
    exact AbstractSimplicialComplex.mem_standardSimplex_iff.2 ⟨AbstractSimplicialComplex.Realization.nonneg _ x,
      AbstractSimplicialComplex.Realization.sum_eq_one _ x, Finset.subset_insert _ _⟩
  have hbs : Finsupp.single p (1 : ℝ) ∈ convexHull ℝ
      (σ.val.image (fun v => Finsupp.single v (1 : ℝ)) : Set (P →₀ ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, Finset.mem_insert_self _ _, rfl⟩))
  let γ : ℝ → OrdReal P := fun s => AbstractSimplicialComplex.faceInclusion _ σ
    (AbstractSimplicialComplex.StandardSimplex.lineMap ⟨_, hxs⟩ ⟨_, hbs⟩
      (projIcc 0 1 zero_le_one s))
  have hγ : Continuous γ :=
    (AbstractSimplicialComplex.continuous_faceInclusion _ σ).comp
      ((AbstractSimplicialComplex.StandardSimplex.continuous_lineMap _ _).comp continuous_projIcc)
  have h0 : γ 0 = x := by
    apply Subtype.ext
    simp [γ]
  have hpos : γ '' Ioi 0 ⊆ dualCell p := by
    rintro _ ⟨s, hs, rfl⟩
    set t := projIcc (0 : ℝ) 1 zero_le_one s with ht_def
    have ht : 0 < (t : ℝ) := by
      rw [ht_def, coe_projIcc]
      exact lt_max_of_lt_right (lt_min one_pos hs)
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hval (w : P) :
        (γ s).val w = (1 - t) * x.val w + t * Finsupp.single p (1 : ℝ) w := by
      simp only [γ, AbstractSimplicialComplex.faceInclusion_val]
      exact AbstractSimplicialComplex.StandardSimplex.lineMap_apply _ _ _ w
    refine mem_dualCell_iff.2 ⟨?_, fun q hq => ?_⟩
    · rw [Finsupp.mem_support_iff, hval, Finsupp.single_eq_same]
      have := AbstractSimplicialComplex.Realization.nonneg _ x p
      have : 0 ≤ (1 - (t : ℝ)) * x.val p := mul_nonneg (by linarith) this
      linarith
    · rw [Finsupp.mem_support_iff, hval] at hq
      by_cases hqp : q = p
      · exact hqp.ge
      have : x.val q ≠ 0 := by
        intro h
        apply hq
        simp [h, Ne.symm hqp]
      exact hx (Finsupp.mem_support_iff.2 this)
  rw [← h0]
  exact closure_mono hpos (hγ.continuousWithinAt.mem_closure_image (by simp))

lemma closure_dualCell (p : P) : closure (dualCell p) = spanned (Ici p) := by
  refine (closure_minimal ?_ (isClosed_spanned _)).antisymm (spanned_Ici_subset_closure_dualCell p)
  rw [← cellsOf_eq_spanned (IsUpperSet.Ici p)]
  intro x hx
  exact (show leastVertex x = p from hx).ge

end FCT.Geometry
