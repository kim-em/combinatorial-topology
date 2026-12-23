module

public import FCT.Mesh.MixedReal

/-!
# Tests: half-open, varying-endpoint and successive-collapse meshes

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Rmk 4.53;
`docs/ReferenceResults.md` row DD5.

Three mixed truss towers over the point, and their classifying meshes (`CMshGen`), which are
`n`-meshes (`isBundleTower_CMshGen`), regular cell stratifications at every stage (`forall_isCellular_CMshGen`) and
with Euclidean strata (`NMesh.forall_isEuclideanStrat`).

* `halfOpen`: the half-open 1-truss `𝕋(2, 0)`, a singular element followed by a regular one,
  realized as a half-open interval.
* `varying`: over `halfOpen`, the half-open fibre `𝕋(2, 0)` over the regular element collapses to
  the closed point `𝕋(1, 0)` over the singular element (the bordism `collapse`).  Informally the
  realization is a triangle without its hypotenuse: the upper end of the fibre is open over the
  open edge, and the fibre degenerates to a closed point over the corner.  (The shape of the
  realization is not checked in Lean; the fibres are those of the truss, by construction.)
* `successive`: over `varying`, the same collapse pulled back along the projection to the base,
  so the third fibre collapses over the corner too: two successive collapses at one point.

Also `Tests.Mixed.fibreStratum_halfOpen`: the strata of a half-open fibre `[0, 1)` with its lower
end cut are `{0}` and the open interval `(0, 1)` (the regular stratum next to a closed end is
open).  And an audit related to DD Rmk 4.84: isomorphisms among degeneracies, or among coarsenings, of
1-trusses are balanced (`OneTrussStr.Hom.isBalanced_of_isSingular_inverse`,
`isBalanced_of_isRegular_inverse`), while unrestricted 1-truss isomorphisms need not be
(`Tests.Mixed.unbalanced_iso`).
-/

@[expose] public section

noncomputable section

open Set FCT.Truss FCT.Truss.Bundle FCT.Truss.Coord FCT.Truss.LSTower

namespace FCT.Mesh.Tests.Mixed

/-- The half-open 1-truss: a singular element followed by a regular one. -/
def halfOpen : Truss.Tower 1 (PartOrd.of PUnit.{1}) :=
  Tower.ofBundle (B := PartOrd.of PUnit.{1}) (E := PartOrd.of (Coord 2 0)) (pointBundle (str 2 0))

/-- The face order of `𝕋(2, 0)` is the chain `regular < singular`; this is its identification
with the walking arrow `0 < 1`. -/
def toChain : Coord 2 0 →o Fin 2 where
  toFun a := if a.idx.val = 0 then 1 else 0
  monotone' := by
    intro a b h
    revert a b
    decide

/-- A half-open fibre collapsing to a point. -/
theorem isBordism_collapse : IsBordism (str 2 0) (str 1 0) (fun _ _ ↦ True) := by
  decide

/-- The collapse bordism `𝕋(2, 0) ⇸ 𝕋(1, 0)`. -/
def collapse : Bordism (str 2 0) (str 1 0) := Bordism.ofIsBordism isBordism_collapse

/-- The varying-endpoint bundle over the half-open 1-truss. -/
def varyingBundle : Bundle (Coord 2 0) (PullTotal (collageBundle collapse) toChain) :=
  (collageBundle collapse).pullback toChain

/-- The varying-endpoint 2-truss. -/
def varying : Truss.Tower 2 (PartOrd.of PUnit.{1}) :=
  ⟨PartOrd.of (Coord 2 0), pointBundle (str 2 0),
    Tower.ofBundle (B := PartOrd.of (Coord 2 0))
      (E := PartOrd.of (PullTotal (collageBundle collapse) toChain)) varyingBundle⟩

/-- The projection of the varying-endpoint total poset to the walking arrow. -/
def toChain₂ : PullTotal (collageBundle collapse) toChain →o Fin 2 :=
  toChain.comp varyingBundle.proj

/-- The successive-collapse 3-truss. -/
def successive : Truss.Tower 3 (PartOrd.of PUnit.{1}) :=
  ⟨PartOrd.of (Coord 2 0), pointBundle (str 2 0),
    ⟨PartOrd.of (PullTotal (collageBundle collapse) toChain), varyingBundle,
      Tower.ofBundle (B := PartOrd.of (PullTotal (collageBundle collapse) toChain))
        (E := PartOrd.of (PullTotal (collageBundle collapse) toChain₂))
        ((collageBundle collapse).pullback toChain₂)⟩⟩

theorem isBundleTower_halfOpen : (CMshGen halfOpen).IsBundleTower := isBundleTower_CMshGen _

theorem isBundleTower_varying : (CMshGen varying).IsBundleTower := isBundleTower_CMshGen _

theorem isBundleTower_successive : (CMshGen successive).IsBundleTower := isBundleTower_CMshGen _

/-- The half-open mesh is cellular. -/
theorem forall_isCellular_halfOpen : (CMshGen halfOpen).Forall IsCellular :=
  forall_isCellular_CMshGen _

/-- The varying-endpoint 2-mesh is cellular at both stages. -/
theorem forall_isCellular_varying : (CMshGen varying).Forall IsCellular :=
  forall_isCellular_CMshGen _

/-- The successive-collapse 3-mesh is regular cell stratifications at every stage. -/
theorem forall_isCellular_successive : (CMshGen successive).Forall IsCellular :=
  forall_isCellular_CMshGen _

/-- The strata of the successive-collapse 3-mesh are Euclidean. -/
theorem forall_isEuclideanStrat_successive : (CMshGen successive).Forall IsEuclideanStrat :=
  NMesh.forall_isEuclideanStrat _

/-! ### Fibre strata of a half-open fibre -/

/-- The half-open fibre `[0, 1)` with its closed lower end cut, as a family over the point. -/
def halfOpenFamily : MeshFamily pointStrat.{0, 0} where
  lo _ := 0
  hi _ := 1
  loClosed _ := True
  hiClosed _ := False
  ncut _ := 1
  cut _ _ _ := 0
  lo_le_hi _ := zero_le_one
  closed_of_eq _ h := absurd h zero_ne_one
  cut_lt _ {i j} hij hj := by omega
  cut_mem _ _ _ := ⟨Or.inr ⟨trivial, rfl⟩, Or.inl zero_lt_one⟩
  lo_cut _ _ := ⟨one_pos, rfl⟩
  hi_cut _ h := h.elim
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

/-- **The strata of a half-open fibre**: the closed end `{0}` and the open interval `(0, 1)`. -/
theorem fibreStratum_halfOpen :
    halfOpenFamily.fibreStratum PUnit.unit 1 = {0} ∧
      halfOpenFamily.fibreStratum PUnit.unit 2 = Ioo 0 1 := by
  have hcut : ∀ y : ℝ, y ∈ halfOpenFamily.cutSet PUnit.unit ↔ y = 0 := by
    intro y
    rw [MeshFamily.mem_cutSet]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, one_pos, h.symm⟩⟩
  have hsupp : ∀ y : ℝ, y ∈ halfOpenFamily.supp PUnit.unit ↔ 0 ≤ y ∧ y < 1 := by
    intro y
    simp only [MeshFamily.supp, halfOpenFamily, mem_ofPred_eq, false_and, or_false, true_and]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.elim le_of_lt fun h ↦ h.ge, h₂⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨h₁.lt_or_eq.imp_right Eq.symm, h₂⟩⟩
  have hheight : ∀ y : ℝ, 0 ≤ y → halfOpenFamily.height PUnit.unit y = if y = 0 then 1 else 2 := by
    intro y hy
    have hb : halfOpenFamily.below PUnit.unit y = if 0 < y then 1 else 0 := by
      unfold MeshFamily.below
      split_ifs with h
      · rw [Finset.card_eq_one]; exact ⟨0, by ext i; simp [halfOpenFamily, h]⟩
      · rw [Finset.card_eq_zero]; ext i; simp [halfOpenFamily, h]
    unfold MeshFamily.height
    rw [hb]
    by_cases h0 : y = 0
    · subst h0; simp [hcut]
    · have hp : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
      simp [hcut, h0, hp]
  constructor
  · ext y
    simp only [MeshFamily.fibreStratum, mem_ofPred_eq, mem_singleton_iff, hsupp]
    constructor
    · rintro ⟨⟨h₁, -⟩, h⟩
      rw [hheight y h₁] at h
      by_contra h0
      simp [h0] at h
    · rintro rfl
      exact ⟨⟨le_rfl, one_pos⟩, by rw [hheight 0 le_rfl]; simp⟩
  · ext y
    simp only [MeshFamily.fibreStratum, mem_ofPred_eq, mem_Ioo, hsupp]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h⟩
      rw [hheight y h₁] at h
      refine ⟨lt_of_le_of_ne h₁ fun h0 ↦ ?_, h₂⟩
      simp [← h0] at h
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁.le, h₂⟩, by rw [hheight y h₁.le]; simp [h₁.ne']⟩

/-! ### Audit of conservativity for degeneracies and coarsenings (Rmk 4.84) -/

/-- The single singular point and the single regular element, as 1-trusses. -/
def toOpenPoint : OneTrussStr.Hom (str 1 0) (str 1 1) where
  toFun a := ⟨a.idx⟩
  face_mono := by intro a b h; revert a b; decide
  frame_mono := by intro a b h; revert a b; decide

/-- The inverse of `toOpenPoint`. -/
def toClosedPoint : OneTrussStr.Hom (str 1 1) (str 1 0) where
  toFun a := ⟨a.idx⟩
  face_mono := by intro a b h; revert a b; decide
  frame_mono := by intro a b h; revert a b; decide

/-- **Isomorphisms of 1-trusses need not be balanced**: 1-truss maps carry no dimension
condition, so the closed point and the open point are isomorphic as 1-trusses.  Their meshes, a
point and an open interval, are not homeomorphic, so conservativity (DD Prop 4.83) has to be
read as a statement about balanced isomorphisms. -/
theorem unbalanced_iso :
    (∀ a, toClosedPoint.toFun (toOpenPoint.toFun a) = a) ∧
      (∀ a, toOpenPoint.toFun (toClosedPoint.toFun a) = a) ∧ ¬ toOpenPoint.IsBalanced := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ ?_⟩
  have := h.1 ⟨0⟩ rfl
  exact absurd this (by decide)

end FCT.Mesh.Tests.Mixed

namespace FCT.Truss.OneTrussStr.Hom

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S}

/-- **Isomorphisms in the categories of degeneracies are balanced** (used by DD Rmk 4.84): a
singular map with a singular inverse is balanced. -/
theorem isBalanced_of_isSingular_inverse {F : Hom X Y} {G : Hom Y X} (hF : F.IsSingular)
    (hG : G.IsSingular) (hGF : ∀ a, G.toFun (F.toFun a) = a) : F.IsBalanced := by
  refine ⟨hF, fun a ha ↦ ?_⟩
  rcases fin2_eq_zero_or_one (Y.dim (F.toFun a)) with h | h
  · have := hG _ h
    rw [hGF] at this
    exact absurd (ha.symm.trans this) (by decide)
  · exact h

/-- **Isomorphisms in the categories of coarsenings are balanced** (used by DD Rmk 4.84): a
regular map with a regular inverse is balanced. -/
theorem isBalanced_of_isRegular_inverse {F : Hom X Y} {G : Hom Y X} (hF : F.IsRegular)
    (hG : G.IsRegular) (hGF : ∀ a, G.toFun (F.toFun a) = a) : F.IsBalanced := by
  refine ⟨fun a ha ↦ ?_, hF⟩
  rcases fin2_eq_zero_or_one (Y.dim (F.toFun a)) with h | h
  · exact h
  · have := hG _ h
    rw [hGF] at this
    exact absurd (ha.symm.trans this) (by decide)

end FCT.Truss.OneTrussStr.Hom
