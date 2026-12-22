import Diagram.Internal.Eval.Resolve3H
import Diagram.Internal.Eval.Window
import Diagram.Internal.Eval.Sides
import Tests.Internal.EvalCtr
import Tests.Internal.EvalResolve3

/-!
# 3-diagrams with interchanger steps (K1-eval)

* **`EH`.** The interchange contraction `a ; b ⇛ side` and the half braid `a ; b ⇛ b ; a`
  (contract, then expand) resolve into cospan steps (`Cell.resolve3H?`). The half braid is the
  contraction with the left event first (a forward cone, kept by the backward leg), then the
  expansion with the right event first (a backward cone, kept by the forward leg). Their
  values exist in any Gray category, and do not depend on the resolution.
* **A 3-generator next to an interchanger.** On `a a` with `α ⇛ β`, the 3-generator applied to the
  first bead and then the contraction of the two beads form a checked 3-cell, which resolves into
  a step of one 3-cell in each leg and a contraction step.
* **`Mon`.** The associator cell resolves into one step: a 3-cell on two heights, in each leg.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EckmannHiltonTest K1EvalCtrTest

namespace K1EvalResolve3HTest

/-! ## Eckmann–Hilton -/

example : tagged3B EH = true := by decide +kernel

/-- The interchange contraction as a checked 3-cell. -/
def interchangeCell : Cell EH 3 ab side := ⟨interchange, by decide, by decide⟩

/-- It reads as one cospan: a contraction with the left event first, and an identity. -/
example : (Cell.resolve3H? interchangeCell).map (fun r => (r.hs, r.L)) =
    some ([[(0, 1)], [(0, 2)]], [⟨[cab.toMergeG], []⟩]) := by decide +kernel

/-- The half braid: the contraction, then the expansion into `b ; a`. -/
example : (Cell.resolve3H? halfBraidCell).map (fun r => (r.hs, r.L, steps3Apply EH r.hs r.L)) =
    some ([[(0, 1)], [(0, 2)]],
      [⟨[cab.toMergeG], []⟩, ⟨[], [⟨0, 2, true, [.ev 0 1 1, .ev 0 2 0]⟩]⟩],
      [[(0, 2)], [(0, 1)]]) := by decide +kernel

/-- `resolve3` does not read the half braid: its cospans are not 3-generators. -/
example : Cell.resolve3? halfBraidCell = none := by decide +kernel

universe w₃ w₂ v u

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (o : B)
  (α β : 𝟙 o ⟶ 𝟙 o)

theorem bd3Ev?_EH (i : Nat) : bd3Ev? EH i = none := by
  have : bd3 EH .cell i = none := by
    rcases i with _ | _ | _ | i
    · decide
    · decide
    · decide
    · exact bd3_none EH (by show 3 ≤ _; omega)
  simp [bd3Ev?, this]

/-- The scalars in a Gray category; `EH` has no 3-generators. -/
def G3 : Gens3 EH B where
  toGens2G := G2 o α β
  hom3 i _ hd := absurd hd (by rw [bd3Ev?_EH]; simp)

/-- The value of the half braid in a Gray category. -/
noncomputable example (r : Resolution3H halfBraidCell) := evalCell3H (G3 o α β) r

/-- It does not depend on the resolution. -/
example (r r' : Resolution3H halfBraidCell) :
    HEq (evalCell3H (G3 o α β) r) (evalCell3H (G3 o α β) r') :=
  evalCell3H_unique _ (tagged_of_taggedB EH (by decide +kernel)) r r'

/-! ## A 3-generator next to an interchanger -/

diagram_signature Bead3 where
  object x
  arrow a : x -> x
  cell α β : a => a
  cell θ : α => β

/-- `α` on the first letter of `a a`, then on the second. -/
def beads : Diag 2 := diagram% Bead3 ((α a) ; (a α))

/-- `θ` on the first bead, then the contraction of the two beads. -/
def genThenCtr : Diag 3 :=
  Diag.mk beads ((ev3Code Bead3 (0, 0, 4)).toList ++
    ((Ctr.code Bead3 ⟨0, (0, 3), (1, 2), true⟩).map fun r => ⟨r, Rew.id 2⟩).toList)

example : genThenCtr.check Bead3.sig = .ok () := by decide +kernel

/-- As a checked 3-cell, into the height with both beads. -/
def genThenCtrCell : Cell Bead3 3 beads (Diag.mk (diagram% Bead3 (a a))
    ((heightsCode Bead3 [[(0, 3), (1, 2)]]).getD [])) := ⟨genThenCtr, by decide +kernel, by decide +kernel⟩

example : (Cell.resolve3H? genThenCtrCell).map (fun r => r.L) =
    some [⟨[⟨0, 1, false, [.cell 0 4 [0]]⟩], [⟨0, 1, true, [.cell 0 4 [0]]⟩]⟩,
      ⟨[(⟨0, (0, 3), (1, 2), true⟩ : Ctr).toMergeG], []⟩] := by decide +kernel

/-- The backward cones of the atomic 3-cones read as their generators (`Tagged3Bwd`). -/
example : tagged3BwdB Bead3 = true := by decide +kernel
example : tagged3BwdB K1EvalMonTest.Mon = true := by decide +kernel

/-- The apex check (`Apex3`, `Eval.Window`) holds on both presentations. -/
example : apex3B Bead3 = true := by decide +kernel
example : apex3B K1EvalMonTest.Mon = true := by decide +kernel

/-- The boundaries of the 3-generators read (`Bd3Read`, K2's `hB3`) with one event per height
(`Bd3Single`), and the sides of the 3-dimensional declarations resolve into heights
(`SidesResolve`). -/
example : bd3ReadB Bead3 = true := by decide +kernel
example : bd3ReadB K1EvalMonTest.Mon = true := by decide +kernel
example : bd3SingleB Bead3 = true := by decide +kernel
example : bd3SingleB K1EvalMonTest.Mon = true := by decide +kernel
example : sidesResolveB K1EvalMonTest.Mon = true := by decide +kernel

/-- The reader recovers `θ`'s cone, with its source height, from its code. -/
example : ((ev3Code Bead3 (0, 0, 4)).bind fun c =>
    (show List (Cone (Rew 1)) from c.fwd).head?.bind (readMergeG Bead3 false)) =
    some ⟨0, 1, false, [.cell 0 4 [0]]⟩ := by decide +kernel

/-! ## The associator -/

example : (Cell.resolve3H? K1EvalResolve3Test.assocCell).map (fun r => r.L) =
    some [⟨[⟨0, 2, false, [.cell 0 4 [0, 1]]⟩], [⟨0, 2, true, [.cell 0 4 [0, 1]]⟩]⟩] := by
  decide +kernel

end K1EvalResolve3HTest
