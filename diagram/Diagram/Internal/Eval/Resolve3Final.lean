module

public import Diagram.Internal.Eval.Resolve3Typed
public import Diagram.Internal.Eval.MergeCoverTyped

/-!
# Diagram.Internal.Eval.Resolve3Final — the resolution theorem in dimension 3 (PLAN §7.1 K1)

**Checked, locally typed 3-cells without weak units in their slices resolve, and evaluate to one
value in every Gray model.** The classification of their cones is K2's `cone3_classify_typed`;
the resolution of the source is the 2-dimensional theorem (`source_resolves`); the resolution
from both is `Cell.resolve3H?_isSome_of_typed3`.

The hypotheses are typing (`LocalTyped P 3`, `UF3`) and checks on the presentation:

* lawful labels and normal, unit-free atomic cones (`LabelLawful`, `ConesNormal`, `ConesUF`);
* declared boundaries: typed (`BdTyped`), matching the atomic cones (`AtomBdry`, `AtomCone`,
  `Atom1Letter`), and readable for 3-generators (`hB3`);
* tags (`Tagged`, `Tagged3`, `Tagged3Bwd`) and apexes (`Apex3`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing CategoryTheory GrayCategory

universe w₃ w₂ v u

variable {P : CheckedPres}

/-- **The resolution theorem in dimension 3.** -/
theorem Cell.resolve3H?_isSome_final (hL : LabelLawful P.sig) (hC : ConesNormal P)
    (hCU : ConesUF P) (hBd : BdTyped P) (hA : AtomBdry P) (hA1 : Atom1Letter P)
    (hAC : AtomCone P) (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome)
    (hS : Bd3Single P) (hT : Tagged P)
    (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) (hX : Apex3 P) {s t : Diag 2} (c : Cell P 3 s t)
    (ht : LocalTyped P 3 c.code) (hU : UF3 P c.code) : (Cell.resolve3H? c).isSome :=
  Cell.resolve3H?_isSome_of_typed3 ⟨hL, conesNondeg_of_lawful hL, hC, hBd, hA, hA1, hAC⟩ hT hT3
    hT3b hX c ht hU
    (cone3_classify_typed hL hC hCU hB3 hS ((isOk_unit_iff _).mp c.ok) ht hU)

/-- **Evaluation of checked, typed 3-cells is well defined in every Gray model**: under the
hypotheses of `Cell.resolve3H?_isSome_final`, a cell has exactly one resolution, so one value. -/
theorem eval3_wellDefined_final (hL : LabelLawful P.sig) (hC : ConesNormal P)
    (hCU : ConesUF P) (hBd : BdTyped P) (hA : AtomBdry P) (hA1 : Atom1Letter P)
    (hAC : AtomCone P) (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome)
    (hS : Bd3Single P) (hT : Tagged P)
    (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) (hX : Apex3 P) {s t : Diag 2} (c : Cell P 3 s t)
    (ht : LocalTyped P 3 c.code) (hU : UF3 P c.code) :
    ∃ r : Resolution3H c, ∀ r' : Resolution3H c, r' = r ∧
      ∀ {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 P B),
        HEq (evalCell3H G r') (evalCell3H G r) := by
  obtain ⟨r, -⟩ := Option.isSome_iff_exists.mp
    (Cell.resolve3H?_isSome_final hL hC hCU hBd hA hA1 hAC hB3 hS hT hT3 hT3b hX c ht hU)
  exact ⟨r, fun r' => ⟨Resolution3H.ext_tagged hT r' r, fun G => evalCell3H_unique G hT r' r⟩⟩

end Diagram.Internal.Eval
