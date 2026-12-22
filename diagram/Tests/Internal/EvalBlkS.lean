import Diagram.Internal.Eval.BlkS
import Diagram.Internal.Eval.Shift4
import Tests.Internal.EvalGrayCoh

/-!
# The block interchanger in a Gray-enriched sesquicategory (K1-eval, `n = 4`)

On the scalars of `EH` (`a`, `b`), with values in any `GraySesquiI`:

* the block interchanger of `a` with the block `[b]` goes from `a ; b` to `b ; a` (`Gens2S.blk`);
* the block interchanger of `a` with `[b, b]` is the swap past the first `b`, then past the
  second (`Gens2S.blk_append`, an equation of 3-cells);
* naturality in the block is an invertible 4-cell (`Gens2S.blkNat`), and so is the braid
  (`Gens2S.blkBraid`), here with the block interchanger of `b` with `[a]` as the 3-cell.

The same 4-cells exist in `Shift4`.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EckmannHiltonTest K1EvalCtrTest K1EvalGrayCohTest

namespace K1EvalBlkSTest

universe w₄ w₃ w₂ v u

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens2S EH B)

/-- The block interchanger of `a` with `[b]`: from `a` then `b` to `b` then `a`. -/
noncomputable example :
    G.evalSeqTo 0 0 [] [] [(0, 1), (0, 2)] (by decide) rfl ≅
      G.evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl :=
  G.blk (U := []) (R := []) hst hU hx hS hS (b := 0) (L := [(0, 2)]) (by decide) rfl

/-- `a` past `[b, b]` is `a` past the first `b`, then past the second. -/
example := G.blk_append (U := []) (R := []) (R₁ := []) (Z := []) hst hU hx hS hS
  (b := 0) (L₁ := [(0, 2)]) (L₂ := [(0, 2)]) (by decide) rfl (by decide) rfl

/-- Naturality in the block, for the identity 3-cell on `[b]`: an invertible 4-cell. -/
noncomputable example := G.blkNat (U := []) (R := []) (Z := []) hst hU hx hS hS
  (b := 0) (L := [(0, 2)]) (L' := [(0, 2)]) (by decide) rfl (by decide) rfl (𝟙 _)

/-- The braid 4-cell for `a` past `[b] ++ [a]` against `[a] ++ [b]`, with the block
interchanger of `b` with `[a]` on the word between. -/
noncomputable example := G.blkBraid (U := []) (R := []) (R₁ := []) (R₁' := []) (Z := []) hst
  hU hx hS hS (b := 0) (L₁ := [(0, 2)]) (L₂ := [(0, 1)]) (L₁' := [(0, 1)]) (L₂' := [(0, 2)])
  (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl
  (G.blk (U := []) (R := []) (i := 2) (by decide) hU hx hS hS (b := 0) (L := [(0, 1)])
    (by decide) rfl).hom

/-- The braid 4-cell in `Shift4`. -/
noncomputable example :=
  let G := (Shift4.gens4 EH fun _ => 0).toGens3S.toGens2S
  G.blkBraid (U := []) (R := []) (R₁ := []) (R₁' := []) (Z := []) hst
    hU hx hS hS (b := 0) (L₁ := [(0, 2)]) (L₂ := [(0, 1)]) (L₁' := [(0, 1)]) (L₂' := [(0, 2)])
    (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl
    (G.blk (U := []) (R := []) (i := 2) (by decide) hU hx hS hS (b := 0) (L := [(0, 1)])
      (by decide) rfl).hom

end K1EvalBlkSTest
