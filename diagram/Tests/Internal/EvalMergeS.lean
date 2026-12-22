import Tests.Internal.EvalResolve3H
import Tests.Internal.EvalMergeVal
import Diagram.Internal.Eval.MergeValS
import Diagram.Internal.Eval.Shift4

/-!
# Contractions and merge cospans in a Gray-enriched sesquicategory (K1-eval, `n = 4`)

The values of contractions, sorts, merge cospans and cospan steps of 3-diagrams in a
`GraySesquiI`, through the interchanger `ι` of 2-cells along a 0-cell.

* **`EH`.** The contraction `a ; b` into one height, with the left event first, has a value in
  every `GraySesquiI`; so does the merge cospan of the half braid. The interchange contraction and
  the half braid, resolved into cospan steps, have values in the Gray-enriched sesquicategory of
  every Gray category (`StrictGray4`) and in `Shift4`, independent of the resolution.
* **θ beside a bead.** The merge cospan of a 3-generator next to a passive event has a value in
  every `GraySesquiI`.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EckmannHiltonTest K1EvalCtrTest K1EvalResolve3HTest K1EvalMergeValTest

namespace K1EvalMergeSTest

universe w₄ w₃ w₂ v u

section Sesqui

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B]

/-- The contraction of `a ; b`, left event first: the interchanger `ι` in context, from `a`
then `b` to the canonical order `b` then `a` of the merged height. -/
noncomputable example (G : Gens2S EH B) :
    G.evalSeqTo 0 0 [] [] [(0, 1), (0, 2)] (by decide) rfl ≅
      G.evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl :=
  G.ctrIso (c := cab) (hs := [[(0, 1)], [(0, 2)]]) (by decide +kernel) rfl

/-- The contraction of `b ; a`, right event first: an identity. -/
noncomputable example (G : Gens2S EH B) :
    G.evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl ≅
      G.evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl :=
  G.ctrIso (c := ⟨0, (0, 1), (0, 2), false⟩) (hs := [[(0, 2)], [(0, 1)]])
    (by decide +kernel) rfl

/-- The sort of the merge cone of θ beside a bead, as a reordering. -/
noncomputable example (G : Gens3S Bead3 B) :=
  G.sortIso (a := 0) (b := 0) (diagram% Bead3 (a a)).cospans (m := mθ) rfl
    (MergeG.sorts_of_disjoint (by decide +kernel))

/-- The value of the merge cospan of θ beside a bead. -/
noncomputable example (G : Gens3S Bead3 B) := G.mergeVal okθ rfl

/-- The value of the half braid. -/
noncomputable example (G : Gens3S EH B) (r : Resolution3H halfBraidCell) := G.evalCell3H r

/-- It does not depend on the resolution. -/
example (G : Gens3S EH B) (r r' : Resolution3H halfBraidCell) :
    HEq (G.evalCell3H r) (G.evalCell3H r') :=
  G.evalCell3H_unique (tagged_of_taggedB EH (by decide +kernel)) r r'

end Sesqui

/-! ## In the Gray-enriched sesquicategory of a Gray category, and in `Shift4` -/

section Gray

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (o : B)
  (α β : 𝟙 o ⟶ 𝟙 o)

/-- The interchange contraction of the scalars of a Gray category, in `StrictGray4`. -/
noncomputable example (r : Resolution3H interchangeCell) := (G3 o α β).toSesqui.evalCell3H r

/-- The half braid of the scalars of a Gray category, in `StrictGray4`. -/
noncomputable example (r : Resolution3H halfBraidCell) := (G3 o α β).toSesqui.evalCell3H r

end Gray

/-- The half braid in `Shift4`. -/
noncomputable example (r : Resolution3H halfBraidCell) :=
  (Shift4.gens4 EH fun _ => 0).toGens3S.evalCell3H r

end K1EvalMergeSTest
