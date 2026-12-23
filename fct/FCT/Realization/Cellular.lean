module

public import FCT.Realization.EntranceTruss
public import FCT.Geometry.OrderCells

/-!
# Cellular models of stratified spaces

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Def B.10 (entrance path posets),
used for Obs 4.108 and Obs 4.121 (the entrance path truss of a classifying mesh); `docs/ReferenceResults.md`
row DD6.

A **cellular model** of a stratified space `(X, τ)` by a poset `P` is a homeomorphism
`φ : X ≃ₜ |Δ P|` carrying the strata of `τ` to the dual cells of `P`, through an injective
labelling `ι : P → I` (`τ x = ι (leastVertex (φ x))`).  Classifying meshes of closed trusses are
built stage by stage together with such a model (FCT/Realization/CMsh.lean).

* **`CellModel.closureMeets_iff`**: the closure of the stratum `ι a` meets the stratum `ι b`
  exactly when `a ≤ b`, since the closure of a dual cell is the full subcomplex on its upper set.
* **`CellModel.entr_iff`**: so chains of formal entrance paths are the order of `P`, the
  entrance path order is antisymmetric (`CellModel.isEntrAntisymm`), and
* **`CellModel.fposIso`**: the entrance path poset of `τ` is `P`.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Geometry

namespace FCT.Mesh

universe u v w

/-- A **cellular model** of `(X, τ)` by `P`: a homeomorphism onto `|Δ P|` carrying strata to dual
cells through an injective labelling. -/
structure CellModel {X : Type u} [TopologicalSpace X] {I : Type v} (τ : X → I) (P : Type w)
    [PartialOrder P] where
  /-- The homeomorphism onto the realization. -/
  φ : X ≃ₜ OrdReal P
  /-- The label of the stratum realizing a cell. -/
  ι : P → I
  injective : Function.Injective ι
  label : ∀ x, τ x = ι (OrdReal.leastVertex (φ x))

namespace CellModel

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {P : Type w}
  [PartialOrder P] (M : CellModel τ P)

/-- The vertex of a cell, as a point of `X`. -/
def pt (a : P) : X := M.φ.symm (AbstractSimplicialComplex.vertex _ a)

lemma leastVertex_pt (a : P) : OrdReal.leastVertex (M.φ (M.pt a)) = a := by
  rw [pt, Homeomorph.apply_symm_apply]; exact vertex_mem_dualCell a

lemma label_pt (a : P) : τ (M.pt a) = M.ι a := by rw [M.label, M.leastVertex_pt]

lemma preimage_label (a : P) : τ ⁻¹' {M.ι a} = M.φ ⁻¹' dualCell a := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, M.label, M.injective.eq_iff]
  rfl

lemma nonempty_iff {i : I} : (τ ⁻¹' {i}).Nonempty ↔ ∃ a, M.ι a = i := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (M.label x).symm.trans hx⟩
  · rintro ⟨a, rfl⟩
    exact ⟨M.pt a, M.label_pt a⟩

lemma closure_preimage_label (a : P) :
    closure (τ ⁻¹' {M.ι a}) = M.φ ⁻¹' spanned (Ici a) := by
  rw [M.preimage_label, ← M.φ.preimage_closure, closure_dualCell]

/-- **Formal entrance paths between cells are the order.** -/
theorem closureMeets_iff {a b : P} : ClosureMeets τ (M.ι a) (M.ι b) ↔ a ≤ b := by
  constructor
  · rintro ⟨x, hx, hxb⟩
    rw [M.closure_preimage_label] at hx
    rw [M.preimage_label] at hxb
    have hb : b ∈ (M.φ x).val.support := hxb ▸ OrdReal.leastVertex_mem _
    exact hx hb
  · intro hab
    refine ⟨M.pt b, ?_, M.label_pt b⟩
    rw [M.closure_preimage_label]
    intro c hc
    rw [pt, Homeomorph.apply_symm_apply] at hc
    simp only [AbstractSimplicialComplex.support_vertex, Finset.coe_singleton,
      mem_singleton_iff] at hc
    exact hc ▸ hab

lemma exists_of_closureMeets {i j : I} (h : ClosureMeets τ i j) :
    ∃ a b, M.ι a = i ∧ M.ι b = j ∧ a ≤ b := by
  obtain ⟨a, rfl⟩ := M.nonempty_iff.1 h.nonempty_left
  obtain ⟨b, rfl⟩ := M.nonempty_iff.1 h.nonempty_right
  exact ⟨a, b, rfl, rfl, M.closureMeets_iff.1 h⟩

/-- **Chains of formal entrance paths out of a cell** end at the cells above it. -/
theorem entr_iff {a : P} {j : I} : Entr τ (M.ι a) j ↔ ∃ b, M.ι b = j ∧ a ≤ b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨a, rfl, le_rfl⟩
    | tail _ hjk ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      obtain ⟨b', c, hb', rfl, hbc⟩ := M.exists_of_closureMeets hjk
      obtain rfl := M.injective hb'
      exact ⟨c, rfl, hab.trans hbc⟩
  · rintro ⟨b, rfl, hab⟩
    exact .single (M.closureMeets_iff.2 hab)

theorem entr_label_iff {a b : P} : Entr τ (M.ι a) (M.ι b) ↔ a ≤ b := by
  rw [M.entr_iff]
  exact ⟨fun ⟨c, hc, hac⟩ ↦ M.injective hc ▸ hac, fun h ↦ ⟨b, rfl, h⟩⟩

/-- Entrance paths out of an empty stratum are trivial. -/
lemma eq_of_entr_of_not {i j : I} (h : Entr τ i j) (hi : ∀ a, M.ι a ≠ i) : j = i :=
  h.eq_of_closureMeets fun _ hv ↦ absurd (M.nonempty_iff.1 hv.nonempty_left) (by simpa using hi)

include M in
/-- **The entrance path order of a regular cell stratification is antisymmetric.** -/
theorem isEntrAntisymm : IsEntrAntisymm τ := by
  intro i j hij hji
  by_cases hi : ∃ a, M.ι a = i
  · obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl, hab⟩ := M.entr_iff.1 hij
    obtain rfl := le_antisymm hab (M.entr_label_iff.1 hji)
    rfl
  · push Not at hi
    exact (M.eq_of_entr_of_not hij hi).symm

include M in
lemma fact : Fact (IsEntrAntisymm τ) := ⟨M.isEntrAntisymm⟩

/-- The cell of a nonempty stratum. -/
def cell (t : FPos τ) : P := OrdReal.leastVertex (M.φ t.2.some)

lemma ι_cell (t : FPos τ) : M.ι (M.cell t) = t.1 :=
  (M.label _).symm.trans t.2.some_mem

lemma cell_eq {t : FPos τ} {a : P} (h : M.ι a = t.1) : M.cell t = a :=
  M.injective ((M.ι_cell t).trans h.symm)

/-- The nonempty stratum of a cell. -/
def stratum (a : P) : FPos τ := ⟨M.ι a, M.nonempty_iff.2 ⟨a, rfl⟩⟩

/-- **The entrance path poset of a regular cell stratification is the poset of cells.** -/
def fposIso [Fact (IsEntrAntisymm τ)] : FPos τ ≃o P where
  toFun := M.cell
  invFun := M.stratum
  left_inv t := Subtype.ext (M.ι_cell t)
  right_inv a := M.cell_eq rfl
  map_rel_iff' {s t} := by
    rw [FPos.le_def, ← M.ι_cell s, ← M.ι_cell t, M.entr_label_iff]
    rfl

@[simp] lemma fposIso_apply [Fact (IsEntrAntisymm τ)] (t : FPos τ) : M.fposIso t = M.cell t :=
  rfl

@[simp] lemma fposIso_symm_apply [Fact (IsEntrAntisymm τ)] (a : P) :
    M.fposIso.symm a = M.stratum a := rfl

end CellModel

end FCT.Mesh
