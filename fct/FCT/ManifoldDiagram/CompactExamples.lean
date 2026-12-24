module

public import FCT.ManifoldDiagram.ClosedCube
public import FCT.ManifoldDiagram.ClosedRealize

/-!
# Compact framed conicality of realized closed diagrams: closed cube, closed cap, cup, torus

MD (arXiv:2208.13758) Thm. 2.3.8
(`IsClosedNormalizedOf.isCompactCombMDiag_iff_compactFramedConicalAt`) applied to concrete closed trusses, through their realizations (DD arXiv:2112.14700, Thm. 5.4,
`NMesh.compactFramedConicalAt_realStrat_iff`), as `RealExamples` does for the open case.

* **`STower.isLowerEmbOver_completion`**, `LSTower.completionEmb`: a fibrewise-open tower is a
  lower subtower of its cubical completion (Wei, Constr. 3.4); hence
  **`LSTower.isCompactCombConicalAt_completion_iff`**: at an old cell, the completion is compact
  combinatorially conical iff the open tower is combinatorially conical (MD Defn. 2.2.9).
* `LSTower.closedNF A`: the closed normal form of a fibrewise-open tower, the endpoint-preserving
  normal form of the component splitting of its completion; stratified, DD-normalized and
  fibrewise closed.  **`LSTower.not_isCompactCombMDiag_closedNF`**: if `A` is not combinatorially
  conical at some cell, its closed normal form is not a compact combinatorial manifold diagram.
* Examples (in `FCT.Truss.Torus`, the towers of `FCT.Tangle` read over `FPos pointStrat` by
  `LSTower.rebase NMesh.pointFPosIso`):
  - **`compactFramedConicalAt_real_closedCube`**: the realized closed cube `𝕋̄ⁿ` (its component
    splitting) is compact framed conical at every point (MD Defn. 2.1.11).
  - **`exists_not_compactFramedConicalAt_real_closed_planar_cap`**, `…_cup`: the realized closed
    normal forms of the Boolean planar cap and cup have a point that is not compact framed conical.
  - **`exists_not_compactFramedConicalAt_real_closed_birth`**,
    **`exists_not_compactFramedConicalAt_real_closed_movie`**: likewise for the birth of the torus
    and the normal form of the torus movie.

Positive closed normal forms from completions (`LSTower.isCompactCombMDiag_closedNF`, the completion
of `𝕋 × A` as `𝕋̄ × Ā`) are in `CompletionCons`.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

universe u u₁ v₁

namespace STower

variable {B : PartOrd.{u}}

/-- **A fibrewise-open tower is a lower subtower of its cubical completion**: at every level the
inclusion of the old cells is an order embedding onto a lower set keeping dimensions. -/
theorem isLowerEmbOver_completion : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F),
    T.IsFibOpen → T.IsLowerEmbOver T.completion.tower OrderHom.id T.completion.incl
  | 0, _, base, _ => ⟨rfl, fun _ _ h => h, fun _ _ _ _ => ⟨_, rfl⟩⟩
  | _ + 1, _, snoc T p, hT => by
    set c := T.completion
    refine ⟨c.incl, isLowerEmbOver_completion T hT.1,
      ⟨p.stageIncl c.retr c.incl c.retr_incl, fun _ => rfl, fun x s t h => ?_⟩, rfl,
      ⟨fun f g h => ?_, p.isLowerSet_range_stageIncl c.retr_incl
        (isLowerSet_range_completion_incl T hT.1) hT.2, fun f =>
        Bundle.stage_dim_stageIncl p c.retr_incl f⟩⟩
    · obtain ⟨s, rfl⟩ := s
      obtain ⟨t, ht⟩ := t
      exact (Bundle.stage_fLE_stageIncl p c.retr_incl (f := s) (g := t) ht.symm).2 h
    · exact (p.stageRetr c.retr).monotone h

end STower

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **The inclusion of a fibrewise-open labelled tower into its completion**, a labelled lower
embedding. -/
def completionEmb (A : LSTower B n C) (hO : A.tower.IsFibOpen) : LowerEmb A A.completion :=
  ⟨A.tower.completion.incl, STower.isLowerEmbOver_completion _ hO,
    A.tower.completion.incl_label A.label⟩

variable {P : Type u₁} [PartialOrder P]

/-- **At an old cell, the completion of a fibrewise-open tower is compact combinatorially conical
iff the tower is combinatorially conical** (MD Defn. 2.2.15, Defn. 2.2.9). -/
theorem isCompactCombConicalAt_completion_iff {A : LSTower B n P} (hO : A.tower.IsFibOpen)
    (x : A.top) :
    A.completion.IsCompactCombConicalAt (A.tower.completion.incl x) ↔ A.IsCombConicalAt x :=
  ((completionEmb A hO).isCompactCombConicalAt_iff x).trans
    (A.isCompactCombConicalAt_iff_of_isFibOpen hO x)

/-- **The closed normal form** of a tower: the endpoint-preserving normal form of the component
splitting of its cubical completion. -/
def closedNF (A : LSTower B n P) : LSTower B n (Comp A.completion.labelHom) :=
  A.completion.ccs.epnf.tgt

lemma isStrat_closedNF (A : LSTower B n P) : A.closedNF.IsStrat :=
  A.completion.ccs.epnf.isStrat_tgt A.completion.isStrat_ccs

lemma isEPNormal_closedNF (A : LSTower B n P) : A.closedNF.IsEPNormal :=
  isEPNormal_epnf _

lemma isFibClosed_closedNF (A : LSTower B n P) : A.closedNF.tower.IsFibClosed :=
  (isEPTop_epnf A.completion.ccs).1.isFibClosed (A.tower.completion_isFibClosed)

/-- **A closed normal form with a non-conical old cell is not a compact combinatorial manifold
diagram**: compact combinatorial conicality passes along the endpoint-preserving normal form, the
component splitting and the inclusion of the open tower. -/
theorem not_isCompactCombMDiag_closedNF {A : LSTower B n P} (hO : A.tower.IsFibOpen) {x : A.top}
    (hx : ¬ A.IsCombConicalAt x) : ¬ A.closedNF.IsCompactCombMDiag := fun h => by
  apply hx
  refine (isCompactCombConicalAt_completion_iff hO x).1 ?_
  refine (isCompactCombConicalAt_ccs_iff A.completion _).1 ?_
  exact ((isEPTop_epnf A.completion.ccs).1.isCompactCombConicalAt_iff _).1 (h.2.2.2 _)

end LSTower

end FCT.Truss

namespace FCT.Mesh.NMesh

open FCT.Truss

variable {n : ℕ} {P : Type} [PartialOrder P]

/-- **The realization of a closed normal form with a non-conical old cell is not compact framed
conical everywhere** (MD arXiv:2208.13758, Thm. 2.3.8, applied to `LSTower.closedNF A`). -/
theorem exists_not_compactFramedConicalAt_real_closedNF
    {A : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P} (hO : A.tower.IsFibOpen) {x : A.top}
    (hx : ¬ A.IsCombConicalAt x) :
    ∃ z, ¬ CompactFramedConicalAt (realSupp A.closedNF) (realStrat A.closedNF) z :=
  exists_not_compactFramedConicalAt_realStrat A.isStrat_closedNF A.isEPNormal_closedNF
    A.isFibClosed_closedNF (LSTower.not_isCompactCombMDiag_closedNF hO hx)

/-- **The same for towers over `pointPoset`** (the towers of `FCT.Tangle`), read over
`FPos pointStrat` by `LSTower.rebase NMesh.pointFPosIso`: a cell where the cone criterion fails
gives a point of the realized closed normal form that is not compact framed conical. -/
theorem exists_not_compactFramedConicalAt_realPt_closedNF
    {A : LSTower pointPoset.{0} (n + 1) P} (hO : A.tower.IsFibOpen) {x : A.top}
    (hx : ¬ A.ConeCrit x) :
    ∃ z, ¬ CompactFramedConicalAt (realSupp (A.rebase pointFPosIso).closedNF)
      (realStrat (A.rebase pointFPosIso).closedNF) z := by
  have hO' := STower.IsFibOpen.rebase pointFPosIso hO
  exact exists_not_compactFramedConicalAt_real_closedNF hO' (x := x) fun h => hx
    ((LSTower.coneCrit_rebase_iff _ A x).1
      (((A.rebase pointFPosIso).isCombConicalAt_iff hO' x).1 h))

end FCT.Mesh.NMesh

namespace FCT.Truss.Torus

open FCT.Mesh NMesh Coord Zig LSTower

instance : Subsingleton (PartOrd.of (FPos pointStrat.{0, 0})) :=
  ⟨MeshFamily.fpos_pointStrat_subsingleton⟩

/-- **The realized closed cube is compact framed conical at every point** (MD Defn. 2.1.11,
Thm. 2.3.8): its component splitting is a compact combinatorial manifold diagram
(`isCompactCombMDiag_ccs_closedCube`). -/
theorem compactFramedConicalAt_real_closedCube {P : Type} [PartialOrder P]
    (K : PartOrd.of (FPos pointStrat.{0, 0}) ⥤ P) (n : ℕ)
    (z : realSupp (closedCube K n).ccs (Fin.last n)) :
    CompactFramedConicalAt (realSupp (closedCube K n).ccs) (realStrat (closedCube K n).ccs) z :=
  (isCompactCombMDiag_ccs_closedCube K n).compactFramedConicalAt_realStrat z

/-- **The realized closed planar cap with its Boolean strata is not compact framed conical
everywhere**: the apex, which shares its stratum with the arc, stays non-conical in the closed
normal form. -/
theorem exists_not_compactFramedConicalAt_real_closed_planar_cap :
    ∃ z, ¬ CompactFramedConicalAt (realSupp ((planar capPiece).rebase pointFPosIso).closedNF)
      (realStrat ((planar capPiece).rebase pointFPosIso).closedNF) z :=
  exists_not_compactFramedConicalAt_realPt_closedNF
    (Boundary.isFibOpen_tower (intervals 2 0) capPiece) not_coneCrit_planar_cap

/-- **The realized closed planar cup with its Boolean strata is not compact framed conical
everywhere.** -/
theorem exists_not_compactFramedConicalAt_real_closed_planar_cup :
    ∃ z, ¬ CompactFramedConicalAt (realSupp ((planar cupPiece).rebase pointFPosIso).closedNF)
      (realStrat ((planar cupPiece).rebase pointFPosIso).closedNF) z :=
  exists_not_compactFramedConicalAt_realPt_closedNF
    (Boundary.isFibOpen_tower (intervals 0 2) cupPiece) not_coneCrit_planar_cup

/-- **The realized closed birth of the torus with its Boolean strata is not compact framed
conical everywhere.** -/
theorem exists_not_compactFramedConicalAt_real_closed_birth :
    ∃ z, ¬ CompactFramedConicalAt (realSupp (birth.rebase pointFPosIso).closedNF)
      (realStrat (birth.rebase pointFPosIso).closedNF) z :=
  exists_not_compactFramedConicalAt_realPt_closedNF
    (Boundary.isFibOpen_tower (slabBoundary _ _) birthDiagram) not_coneCrit_birthApex

/-- **The realized closed torus movie with its Boolean strata is not compact framed conical
everywhere**: the birth point is not conical. -/
theorem exists_not_compactFramedConicalAt_real_closed_movie :
    ∃ z, ¬ CompactFramedConicalAt (realSupp (movie.rebase pointFPosIso).closedNF)
      (realStrat (movie.rebase pointFPosIso).closedNF) z := by
  obtain ⟨-, ⟨x, -, hx⟩, -⟩ := not_isCombMDiag_ccs_movie
  exact exists_not_compactFramedConicalAt_realPt_closedNF isFibOpen_movie hx

end FCT.Truss.Torus
