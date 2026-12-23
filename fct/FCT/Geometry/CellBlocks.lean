module

public import FCT.Geometry.IntegralTruss
public import FCT.Geometry.BlockShelling
public import FCT.Geometry.BlockDepth

/-!
# Framed regular cells are truss blocks

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Ch. 3 (Thm 3.1) and §3.2.

* **`FrCellComplex.isCell_iff_isBlock`** (Thm 3.1 on objects, for the underlying posets): a
  finite poset is the cellular poset of an `n`-framed regular cell exactly when it is the total
  poset of an `n`-truss block over a point.  Truss translation (`FrCellComplex.exists_isBlock`)
  gives one direction and the proframed complex translation (`STower.toFrCellComplex`) the other.
* **`FrCellComplex.isShellable_Ioi`** (Cor 3.36): in a framed regular cell complex the boundary
  `X^{>x}` of every cell is empty or pure and shellable, since the closed cell is the total poset
  of a truss block (purity and shellability steps of DD Lemma 3.27, `STower.isShellable_boundary`).  The PL cellularity
  half of Cor 3.36 is part of the definition of `FrCellComplex` here.
* **`FrCellComplex.isShellable_Ici`** (Cor 3.36, closed cells): the closed cell `X^{≥x}` of
  every cell is pure and shellable, the cone with apex `x` on the boundary shelling
  (`IsFacetList.cone`); `FrCellComplex.IsCell.isShellable` for a framed regular cell.
* `isPure_orderComplex_of_orderIso`, `isShellable_orderComplex_of_orderIso`: purity and
  shellability of order complexes are invariant under order isomorphism.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set FCT.Truss
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff')
open PreAbstractSimplicialComplex (IsPure)

/-! ### Order complexes under order isomorphisms -/

section Transport

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

lemma map_mem_orderComplex (e : P ≃o Q) {σ : Finset P} :
    σ.map e.toEquiv.toEmbedding ∈ orderComplex Q ↔ σ ∈ orderComplex P := by
  simp only [mem_orderComplex_iff', Finset.map_nonempty, Finset.forall_mem_map,
    Equiv.toEmbedding_apply]
  exact and_congr_right fun _ => forall₂_congr fun a _ => forall₂_congr fun b _ => by
    rw [show e.toEquiv a = e a from rfl, show e.toEquiv b = e b from rfl, e.le_iff_le,
      e.le_iff_le]

lemma map_symm_map (e : P ≃o Q) (σ : Finset Q) :
    (σ.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = σ := by
  rw [Finset.map_map]
  convert Finset.map_refl
  ext x
  simp

lemma isPure_orderComplex_of_orderIso (e : P ≃o Q) {d : ℕ}
    (h : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) :
    IsPure (orderComplex Q).toPreAbstractSimplicialComplex d := by
  rw [PreAbstractSimplicialComplex.isPure_iff] at h ⊢
  intro σ hσ
  obtain ⟨τ, hτ, hστ, hc⟩ := h _ ((map_mem_orderComplex e.symm).2 hσ)
  refine ⟨τ.map e.toEquiv.toEmbedding, (map_mem_orderComplex e).2 hτ, ?_, by rw [Finset.card_map, hc]⟩
  rw [← map_symm_map e σ]
  exact Finset.map_subset_map.2 hστ

lemma isShellable_orderComplex_of_orderIso [DecidableEq P] [DecidableEq Q] (e : P ≃o Q) {d : ℕ}
    (h : IsShellable (orderComplex P).toPreAbstractSimplicialComplex d) :
    IsShellable (orderComplex Q).toPreAbstractSimplicialComplex d := by
  obtain ⟨t, F, hinj, hF, hcov, hsh⟩ := h
  let f := e.toEquiv.toEmbedding
  refine ⟨t, fun j => (F j).map f, fun i j hij => hinj (Finset.map_injective f hij),
    fun j => ⟨(map_mem_orderComplex e).2 (hF j).1, by rw [Finset.card_map, (hF j).2]⟩,
    fun σ hσ => ?_, fun i j hij => ?_⟩
  · obtain ⟨j, hj⟩ := hcov _ ((map_mem_orderComplex e.symm).2 hσ)
    refine ⟨j, ?_⟩
    rw [← map_symm_map e σ]
    exact Finset.map_subset_map.2 hj
  · obtain ⟨k, hk, hsub, hc⟩ := hsh i j hij
    refine ⟨k, hk, ?_, ?_⟩
    · rw [← Finset.map_inter, ← Finset.map_inter]
      exact Finset.map_subset_map.2 hsub
    · rw [← Finset.map_inter, Finset.card_map, hc]

end Transport

namespace FrCellComplex

/-- A framed regular cell is order isomorphic to its closed cell at the bottom. -/
def iciIso {X : Type*} [PartialOrder X] {x₀ : X} (hx₀ : ∀ y, x₀ ≤ y) : Ici x₀ ≃o X where
  toFun := Subtype.val
  invFun y := ⟨y, hx₀ y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Framed regular cells give truss blocks** (DD Thm 3.1 on objects, via Constr 3.30):
the cellular poset of an `n`-framed regular cell is order isomorphic to the total poset of an
`n`-truss block over a point. -/
theorem exists_isBlock_of_isCell {n : ℕ} (C : FrCellComplex.{u} n) (hC : C.IsCell) :
    ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F), T.IsBlock ∧
      Nonempty (F ≃o C.X) := by
  obtain ⟨x₀, hx₀⟩ := hC
  obtain ⟨F, T, hT, ⟨e⟩⟩ :=
    exists_isBlock (C.subcell x₀) (C.subcell_isCollapsible x₀) ⟨_, C.subcell_bot x₀⟩
  exact ⟨F, T, hT, ⟨e.trans (iciIso hx₀)⟩⟩

/-- **Framed regular cells and truss blocks have the same posets** (DD Thm 3.1 on objects, for
the underlying posets): a poset is order isomorphic to the cellular poset of an `n`-framed
regular cell exactly when it is order isomorphic to the total poset of an `n`-truss block over a
point. -/
theorem isCell_iff_isBlock {n : ℕ} (P : Type u) [PartialOrder P] :
    (∃ C : FrCellComplex.{u} n, C.IsCell ∧ Nonempty (C.X ≃o P)) ↔
      ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F), T.IsBlock ∧
        Nonempty (F ≃o P) := by
  constructor
  · rintro ⟨C, hC, ⟨e⟩⟩
    obtain ⟨F, T, hT, ⟨e'⟩⟩ := exists_isBlock_of_isCell C hC
    exact ⟨F, T, hT, ⟨e'.trans e⟩⟩
  · rintro ⟨F, T, ⟨hT, x₀, hx₀⟩, ⟨e⟩⟩
    exact ⟨STower.toFrCellComplex T hT, ⟨x₀, hx₀⟩, ⟨e⟩⟩

/-- The boundary of the bottom of a closed cell is order isomorphic to the boundary of the cell. -/
def ioiIso {X : Type*} [PartialOrder X] {F : Type*} [PartialOrder F] {c : X} (e : F ≃o Ici c) :
    Ioi (e.symm ⟨c, le_rfl⟩) ≃o Ioi c where
  toFun y := ⟨(e y.1).1, by
    have := e.strictMono y.2
    rw [e.apply_symm_apply] at this
    exact this⟩
  invFun z := ⟨e.symm ⟨z.1, z.2.le⟩, e.symm.strictMono (show (⟨c, le_rfl⟩ : Ici c) < ⟨z.1, z.2.le⟩
    from z.2)⟩
  left_inv y := by simp
  right_inv z := by simp
  map_rel_iff' {a b} := by
    change (e a.1).1 ≤ (e b.1).1 ↔ a.1 ≤ b.1
    exact e.le_iff_le

/-- **The boundaries of framed regular cells are shellable** (DD Cor 3.36): in an `n`-framed
regular cell complex the boundary `X^{>x}` of every cell is empty, or its order complex is pure
of some dimension `d` and shellable. -/
theorem isShellable_Ioi {n : ℕ} (C : FrCellComplex.{u} n) [DecidableEq C.X] (c : C.X) :
    Ioi c = ∅ ∨ ∃ d : ℕ, IsPure (orderComplex (Ioi c)).toPreAbstractSimplicialComplex d ∧
      IsShellable (orderComplex (Ioi c)).toPreAbstractSimplicialComplex d := by
  classical
  obtain ⟨F, T, ⟨hT, -⟩, ⟨e₀⟩⟩ :=
    exists_isBlock (C.subcell c) (C.subcell_isCollapsible c) ⟨_, C.subcell_bot c⟩
  let e : (F : Type u) ≃o Ici c := e₀
  have hx : ∀ y, e.symm ⟨c, le_rfl⟩ ≤ y := fun y =>
    e.le_iff_le.1 (by rw [e.apply_symm_apply]; exact (e y).2)
  have : Finite F := T.finite_top
  rcases Nat.eq_zero_or_pos (totalDim (T.dimSig (e.symm ⟨c, le_rfl⟩))) with h0 | hpos
  · left
    have hco := STower.coheight_eq T hT (e.symm ⟨c, le_rfl⟩)
    have hB : Order.coheight (T.proj (e.symm ⟨c, le_rfl⟩)) = 0 :=
      Order.coheight_eq_zero.2 fun _ _ => le_of_eq (Subsingleton.elim _ _)
    rw [hB, h0] at hco
    simp only [CharP.cast_eq_zero, add_zero, Order.coheight_eq_zero] at hco
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have hlt := (ioiIso e).symm ⟨z, hz⟩ |>.2
    exact hlt.not_ge (hco (hx _))
  · right
    obtain ⟨d, hd⟩ : ∃ d, totalDim (T.dimSig (e.symm ⟨c, le_rfl⟩)) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    obtain ⟨h₁, h₂⟩ := STower.isShellable_boundary T hT hx hd
    exact ⟨d, isPure_orderComplex_of_orderIso (ioiIso e) h₁,
      isShellable_orderComplex_of_orderIso (ioiIso e) h₂⟩

/-- **Closed cells of framed regular cell complexes are shellable** (DD Cor 3.36): the order
complex of the closed cell `X^{≥x}` of every cell is pure of some dimension `d` and shellable, a
cone with apex `x` on the shelling of its boundary. -/
theorem isShellable_Ici {n : ℕ} (C : FrCellComplex.{u} n) [DecidableEq C.X] (c : C.X) :
    ∃ d : ℕ, IsPure (orderComplex (Ici c)).toPreAbstractSimplicialComplex d ∧
      IsShellable (orderComplex (Ici c)).toPreAbstractSimplicialComplex d := by
  classical
  obtain ⟨F, T, ⟨hT, -⟩, ⟨e₀⟩⟩ :=
    exists_isBlock (C.subcell c) (C.subcell_isCollapsible c) ⟨_, C.subcell_bot c⟩
  let e : (F : Type u) ≃o Ici c := e₀
  have hx : ∀ y, e.symm ⟨c, le_rfl⟩ ≤ y := fun y =>
    e.le_iff_le.1 (by rw [e.apply_symm_apply]; exact (e y).2)
  obtain ⟨L, hL⟩ := STower.exists_isFacetList_boundary T hT _ hx
  obtain ⟨h₁, h₂⟩ := hL.cone.isShellable
  exact ⟨_, isPure_orderComplex_of_orderIso ((iciIso hx).trans e) h₁,
    isShellable_orderComplex_of_orderIso ((iciIso hx).trans e) h₂⟩

/-- **Framed regular cells are shellable**: the order complex of a framed regular cell is pure
and shellable. -/
theorem IsCell.isShellable {n : ℕ} {C : FrCellComplex.{u} n} [DecidableEq C.X] (hC : C.IsCell) :
    ∃ d : ℕ, IsPure (orderComplex C.X).toPreAbstractSimplicialComplex d ∧
      IsShellable (orderComplex C.X).toPreAbstractSimplicialComplex d := by
  classical
  obtain ⟨x₀, hx₀⟩ := hC
  obtain ⟨d, h₁, h₂⟩ := C.isShellable_Ici x₀
  exact ⟨d, isPure_orderComplex_of_orderIso (iciIso hx₀) h₁,
    isShellable_orderComplex_of_orderIso (iciIso hx₀) h₂⟩

end FrCellComplex

end FCT.Geometry
