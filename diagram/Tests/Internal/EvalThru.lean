import Diagram.Internal.Eval.ThruVal
import Diagram.Internal.Contract
import Tests.Internal.EvalIchg4

/-!
# A 3-cell through a contraction (K1-eval, `n = 4`)

On `beads` (the 2-diagram `(α a) ; (a α)` of `Bead3`), `θ` on the second bead then the
contraction of the two heights (`LS`), and the contraction then `θ` inside the merged height
(`LT`), are 3-diagrams with the same source and target. Both read back as their steps, and K4's
contraction of each gives the cones of a well-formed 4-diagram. Its cospan is neither a
4-event nor an interchanger of steps. In any `GraySesquiI`, the two lists of steps have a
4-cell between their values: the naturality of the block interchanger in the value of `θ`
(`Gens3S.thruVal`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Internal.Contract CategoryTheory
open K1EvalResolve3HTest K1EvalIchg4Test

namespace K1EvalThruTest

universe w₄ w₃ w₂ v u

/-- The contraction of the two heights after `θ`: `α` at `0`, `β` at `1`. -/
def cS : Ctr := ⟨0, (0, 2), (1, 3), true⟩

/-- The contraction of the two heights before `θ`: `α` at `0` and at `1`. -/
def cT : Ctr := ⟨0, (0, 2), (1, 2), true⟩

/-- `θ` on the second event of the merged height. -/
def θB : MStep :=
  ⟨[⟨0, 1, false, [.ev 0 2 0, .cell 1 4 [0]]⟩], [⟨0, 1, true, [.ev 0 2 0, .cell 1 4 [0]]⟩]⟩

/-- `θ` on the second bead, then the contraction. -/
def LS : List MStep := [θAt 1 1, ⟨[cS.toMergeG], []⟩]

/-- The contraction, then `θ` on the merged height. -/
def LT : List MStep := [⟨[cT.toMergeG], []⟩, θB]

/-- The 3-diagrams of the two orders. -/
def YS : Diag 3 := Diag.mk beads ((LS.mapM (MStep.code Bead3)).getD [])
def YT : Diag 3 := Diag.mk beads ((LT.mapM (MStep.code Bead3)).getD [])

example : YS.check Bead3.sig = .ok () := by decide +kernel
example : YT.check Bead3.sig = .ok () := by decide +kernel
example : resolve3H Bead3 0 0 W H (show DiagN (Diag 2) (Rew 2) from YS).cospans = some LS := by
  decide +kernel
example : resolve3H Bead3 0 0 W H (show DiagN (Diag 2) (Rew 2) from YT).cospans = some LT := by
  decide +kernel

/-- The cospan of K4's contractions of the two orders. -/
def C4 : Option (Cospan (Rew 3)) :=
  match contractBase Bead3.sig YS 0 2, contractBase Bead3.sig YT 0 2 with
  | .ok f, .ok b => some ⟨f, b⟩
  | _, _ => none

-- The 4-diagram is well formed; its cospan is not a 4-event, and neither candidate
-- interchanger of steps is typed.
#guard (C4.map fun c => (Diag.mk YS [c] : Diag 4).check Bead3.sig) == some (.ok ())
#guard (C4.map (decodeEv4 Bead3)) == some none
example : ¬ Ichg4OK Bead3 0 0 W H LS ⟨0, true⟩ := by decide +kernel
example : ¬ Ichg4OK Bead3 0 0 W H LS ⟨0, false⟩ := by decide +kernel

/-! ## The value -/

/-- The block of `α` and `β`. -/
def Sα : Diag 1 := diagram% Bead3 (a)

/-- The word after the block. -/
def Ra : Word := Sα.cospans

theorem hstα : bd2 Bead3 .cell 2 = some (Sα, Sα) := by decide +kernel
theorem hstβ : bd2 Bead3 .cell 3 = some (Sα, Sα) := by decide +kernel

example : W = [] ++ Sα.cospans ++ Ra := by decide +kernel

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S Bead3 B)

/-- **The 4-cell from the value of `LS` to the value of `LT`**, in any `GraySesquiI`. -/
noncomputable example :=
  G.thruVal (a := 0) (b := 0) (x := 0) (y := 0) (k := 0) (i₂ := 2) (i₃ := 3) (U := []) (R := Ra)
    (Z := Ra) (hst₁ := hstα) (hU := rfl) (hx := by decide +kernel) (hS := by decide +kernel)
    (hT := by decide +kernel) (hL := by decide +kernel) (hZ := by decide +kernel)
    (hL' := by decide +kernel) (hZ' := by decide +kernel) (e₀ := (0, 0, 4))
    (h₀ := by decide +kernel) (hap := by decide +kernel) (hs := H)
    (hE := by decide +kernel) (hF := by decide +kernel) (σ := LS) (τ := LT)
    (hσ := by decide +kernel) (hτ := by decide +kernel) (pY := G.evalSeqTo_congr rfl _ _ _ _)
    (G.thru_src (hst₃ := hstβ) (e₁ := rfl) (p₁ := ((1, 2), 0)) (p₁' := ((1, 3), 0))
      (q₁ := ((1, 3), 1)) (q₂ := ((0, 2), 0)) (h₁ := by decide +kernel)
      (hK₁ := by decide +kernel) (hK₁' := by decide +kernel) (hc₁ := by decide +kernel)
      (hb₁ := by decide +kernel) (ha₁ := by decide +kernel) (hW₁ := by decide +kernel)
      (hEb₁ := by decide +kernel) (hpost₁ := by decide +kernel) (hFZ₁ := by decide +kernel)
      (e₂ := rfl) (h₂ := by decide +kernel) (kx := 0) (ky := 1)
      (hb₂ := by decide +kernel) (ha₂ := by decide +kernel) (hxy := by decide)
      (hK₂ := by decide +kernel) (hc₂ := by decide +kernel) (hK₂' := by decide +kernel)
      (hq := by decide) (hW₂ := by decide +kernel) (hFZ₂ := by decide +kernel) ..)
    (G.thru_tgt (hst₂ := hstα) (e₂ := rfl) (q₁ := ((1, 2), 1)) (q₂ := ((0, 2), 0))
      (p₁ := ((1, 2), 1)) (p₂ := ((0, 2), 0)) (p₁' := ((1, 3), 1)) (p₂' := ((0, 2), 0))
      (h₂ := by decide +kernel) (kx := 0) (ky := 1) (hb₂ := by decide +kernel)
      (ha₂ := by decide +kernel) (hxy := by decide) (hK₂ := by decide +kernel)
      (hc₂ := by decide +kernel) (hK₂' := by decide +kernel) (hq := by decide)
      (hW₂ := by decide +kernel) (hFZ₂ := by decide +kernel) (e₁ := rfl)
      (h₁ := by decide +kernel) (hK₁ := by decide +kernel) (hp := by decide)
      (hK₁' := by decide +kernel) (hp' := by decide) (hc₁ := by decide +kernel)
      (hb₁ := by decide +kernel) (ha₁ := by decide +kernel) (hW₁ := by decide +kernel)
      (hEb₁ := by decide +kernel) (hpost₁ := by decide +kernel) (hFZ₁ := by decide +kernel) ..)

end K1EvalThruTest
