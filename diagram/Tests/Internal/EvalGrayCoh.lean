import Diagram.Internal.Eval.GrayCoh
import Tests.Internal.EvalCtr

/-!
# Gray coherence for interchangers of events (K1-eval)

On the scalars of `EH` (`a ↦ α`, `b ↦ β` in any Gray category):

* the block interchanger of `a` with the block `[b]` goes from `a ; b` to `b ; a`;
* the block interchanger of `a` with `[b, b]` is the swap past the first `b`, then past the
  second (`blk_append`);
* it is natural in the block (`blk_nat`), and satisfies the braid relation (`blk_braid`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EckmannHiltonTest K1EvalCtrTest

namespace K1EvalGrayCohTest

universe w₃ w₂ v u

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (o : B)
  (α β : 𝟙 o ⟶ 𝟙 o)

theorem hst : bd2 EH .cell 1 = some (idx, idx) := by decide
theorem hU : wEnd EH 0 [] = some 0 := rfl
theorem hx : idx.src.gen.id = 0 := by decide
theorem hS : wEnd EH 0 idx.cospans = some 0 := by decide

/-- The event lists of the block interchanger of `a` with `[b]`. -/
example : Gens2G.ord1 [] 1 idx [(0, 2)] = [(0, 1), (0, 2)] := by decide
example : Gens2G.ord2 [] 1 idx [(0, 2)] = [(0, 2), (0, 1)] := by decide

/-- The block interchanger of `a` with `[b]`: from `a` then `b` to `b` then `a`. -/
noncomputable example :
    (G2 o α β).evalSeqTo 0 0 [] [] [(0, 1), (0, 2)] (by decide) rfl ≅
      (G2 o α β).evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl :=
  (G2 o α β).blk (U := []) (R := []) hst hU hx hS hS (b := 0) (L := [(0, 2)]) (by decide) rfl

/-- `a` past `[b, b]` is `a` past the first `b`, then past the second. -/
example := (G2 o α β).blk_append (U := []) (R := []) (R₁ := []) (Z := []) hst hU hx hS hS
  (b := 0) (L₁ := [(0, 2)]) (L₂ := [(0, 2)]) (by decide) rfl (by decide) rfl

/-- Naturality in the block, for the identity 3-cell on `[b]`. -/
example := (G2 o α β).blk_nat (U := []) (R := []) (Z := []) hst hU hx hS hS
  (b := 0) (L := [(0, 2)]) (L' := [(0, 2)]) (by decide) rfl (by decide) rfl (𝟙 _)

/-- The braid relation for `a` past `[b] ++ [a]` against `[a] ++ [b]`, with the block
interchanger of `b` with `[a]` on the word between. -/
example := (G2 o α β).blk_braid (U := []) (R := []) (R₁ := []) (R₁' := []) (Z := []) hst hU hx
  hS hS (b := 0) (L₁ := [(0, 2)]) (L₂ := [(0, 1)]) (L₁' := [(0, 1)]) (L₂' := [(0, 2)])
  (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl
  ((G2 o α β).blk (U := []) (R := []) (i := 2) (by decide) hU hx hS hS (b := 0) (L := [(0, 1)])
    (by decide) rfl).hom

end K1EvalGrayCohTest
