module

public import FCT.ManifoldDiagram.CombCell
public import FCT.ManifoldDiagram.ConeInvariance
public import FCT.ManifoldDiagram.ApexSplit

/-!
# Combinatorial cell diagrams: the converse duality and an example

The other direction of MD arXiv:2208.13758, Obs. 2.4.12, and a concrete combinatorial cell
diagram (MD Defn. 2.4.10).

* **`LSTower.isCombMDiag_iff_of_isIso`**: combinatorial manifold diagrams (MD Defn. 2.2.10) are
  invariant under isomorphisms of labelled towers (`IsCombMDiag.of_isIso`).
* **`LSTower.isCombMDiag_relabel_iff`**: and under relabelling along order isomorphisms.
* `LSTower.dualP_dualP`: the double dual `A††` is `A†` read back over `B`, relabelled along
  `P ≃o Pᵒᵈᵒᵈ` (the base `Bᵒᵈᵒᵈ` is `B` by definition), so `isCombMDiag_dualP_dualP_iff`.
* **`LSTower.isCombMDiag_iff_isCombCellDiag_dualP`** (MD Obs. 2.4.12, converse form): `A` is a
  combinatorial manifold diagram iff `A†` is a combinatorial cell diagram.
* **`Torus.isCombCellDiag_dualP_splitAt_planar_cap`**, `…_cup`: the duals of the cap and the cup
  with their apex as its own stratum are combinatorial cell diagrams, closed `2`-trusses whose
  apex is a closed cell of dimension `2`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory OrderDual

universe u u₁ u₂

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-! ### Invariance of combinatorial manifold diagrams -/

/-- **Combinatorial manifold diagrams are carried along isomorphisms.** -/
theorem IsCombMDiag.of_isIso {A D : LSTower B n P} (h : A.IsCombMDiag) {c : Coarsening A D}
    (hc : c.IsIso) : D.IsCombMDiag := by
  obtain ⟨hS, hO, hN, hC⟩ := h
  have hO' : D.tower.IsFibOpen := c.isCoarsening.isFibOpen hO
  refine ⟨c.isStrat_tgt hS, hO', hN.of_isIso hc, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := c.surjective y
  exact (D.isCombConicalAt_iff hO' _).2
    ((c.coneCrit_iff x).2 ((A.isCombConicalAt_iff hO x).1 (hC x)))

/-- **Combinatorial manifold diagrams are invariant under isomorphism.** -/
theorem isCombMDiag_iff_of_isIso {A D : LSTower B n P} {c : Coarsening A D} (hc : c.IsIso) :
    A.IsCombMDiag ↔ D.IsCombMDiag := by
  obtain ⟨d, hd⟩ := hc.exists_inv
  exact ⟨fun h => h.of_isIso hc, fun h => h.of_isIso hd⟩

/-- **Combinatorial manifold diagrams are invariant under relabelling along order
isomorphisms.** -/
theorem isCombMDiag_relabel_iff (A : LSTower B n Q) (e : Q ≃o P) :
    (A.relabel e.toHom').IsCombMDiag ↔ A.IsCombMDiag := by
  have hR : A.IsCompRefining e.toHom' := fun _ _ h =>
    (e.injective (SameComp.label_eq (g := (A.relabel e.toHom').label.obj) h)).symm
  have hS : (A.relabel e.toHom').IsStrat ↔ A.IsStrat := by
    refine ⟨fun h => ?_, fun h => h.relabel (isCQuot_orderIso e)⟩
    have := h.relabel (φ := e.symm.toHom') (isCQuot_orderIso e.symm)
    rwa [relabel_relabel_symm] at this
  have hN := isNormal_relabel_iff hR
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨hS.1 h1, h2, hN.1 h3, fun x => ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨hS.2 h1, h2, hN.2 h3, fun x => ?_⟩⟩
  · exact (A.isCombConicalAt_iff h2 x).2 ((coneCrit_relabel_of_injective A e.injective x).1
      (((A.relabel e.toHom').isCombConicalAt_iff h2 x).1 (h4 x)))
  · exact ((A.relabel e.toHom').isCombConicalAt_iff h2 x).2
      ((coneCrit_relabel_of_injective A e.injective x).2 ((A.isCombConicalAt_iff h2 x).1 (h4 x)))

/-! ### The double dual -/

/-- **The double dual is the dual read back over `B`**, relabelled along `P ≃o Pᵒᵈᵒᵈ` (the base
`Bᵒᵈᵒᵈ` is `B` by definition). -/
theorem dualP_dualP (A : LSTower B n P) :
    A.dualP.dualP = (A.dualP.undualP.relabel (OrderIso.dualDual P).toHom' :
      LSTower (PartOrd.of (PartOrd.of Bᵒᵈ)ᵒᵈ) n Pᵒᵈᵒᵈ) := by
  change LSTower.mk _ A.tower.dual.dual _ = LSTower.mk _ A.tower.dual.undual _
  rw [STower.dual_eq_undual A.tower.dual]
  rfl

/-- **`A††` is a combinatorial manifold diagram iff `A` is.** -/
theorem isCombMDiag_dualP_dualP_iff (A : LSTower B n P) :
    A.dualP.dualP.IsCombMDiag ↔ A.IsCombMDiag := by
  have h : (A.dualP.undualP.relabel (OrderIso.dualDual P).toHom').IsCombMDiag ↔ A.IsCombMDiag :=
    (isCombMDiag_relabel_iff _ _).trans (isCombMDiag_iff_of_isIso A.toDualUndualP_isIso).symm
  rw [dualP_dualP]
  exact h

/-- **Duality of combinatorial manifold and cell diagrams, converse form** (MD Obs. 2.4.12): a
poset-labelled tower is a combinatorial manifold diagram iff its dual is a combinatorial cell
diagram (normalized with degeneracies, `IsDNormal`). -/
theorem isCombMDiag_iff_isCombCellDiag_dualP (A : LSTower B n P) :
    A.IsCombMDiag ↔ A.dualP.IsCombCellDiag :=
  (A.isCombMDiag_dualP_dualP_iff).symm.trans
    (A.dualP.isCombCellDiag_iff_isCombMDiag_dualP).symm

/-- **The dual of a combinatorial manifold diagram is a combinatorial cell diagram.** -/
theorem IsCombMDiag.isCombCellDiag_dualP {A : LSTower B n P} (h : A.IsCombMDiag) :
    A.dualP.IsCombCellDiag :=
  (A.isCombMDiag_iff_isCombCellDiag_dualP).1 h

end LSTower

/-! ### Concrete cell diagrams: the duals of the cap and the cup -/

namespace Torus

open LSTower

/-- **The dual of the cap with its apex as its own stratum is a combinatorial cell diagram**
(MD Defn. 2.4.10): a closed `2`-truss whose apex is a closed `2`-cell. -/
theorem isCombCellDiag_dualP_splitAt_planar_cap :
    ((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.dualP.IsCombCellDiag :=
  isCombMDiag_ccs_splitAt_planar_cap.isCombCellDiag_dualP

/-- **The dual of the cup with its apex as its own stratum is a combinatorial cell diagram.** -/
theorem isCombCellDiag_dualP_splitAt_planar_cup :
    ((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.dualP.IsCombCellDiag :=
  isCombMDiag_ccs_splitAt_planar_cup.isCombCellDiag_dualP

/-- **The apex of the dual cap is a closed cell of dimension `2`**: it is regular at both levels,
so the cell diagram is not degenerate. -/
theorem dimSig_dualP_splitAt_planar_cap_apex :
    ((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.dualP.tower.dimSig
      (toDual (planarApex 2 0)) = fun _ => 1 := by
  refine (STower.dimSig_dual _ (toDual (planarApex 2 0))).trans ?_
  funext i
  have h0 : (planar capPiece).tower.dimSig (planarApex 2 0) i = 0 := (apex_planarCone 2 0).2 i
  change 1 - (planar capPiece).tower.dimSig (planarApex 2 0) i = 1
  rw [h0]
  rfl

end Torus

end FCT.Truss
