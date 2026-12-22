import Tests.Internal.EvalResolve3H
import Diagram.Internal.Eval.GrayCohS
import Diagram.Internal.Eval.Shift4

/-!
# The interchanger of two 3-events in a Gray-enriched sesquicategory (K1-eval, `n = 4`)

`θ` on the first bead of `beads` (the events `[(0, 2), (1, 2)]` on `a a`), and `θ` on the
second bead: the second 3-event lies right of
the target stretch of the first, so the two can be applied in either order (`pair_ok₂`,
`pair_ok₁`), ending at the same event list (`pair_end`). Their values in the two orders are
related by an invertible 4-cell (`Gens2S.ichgEv3`), in every Gray-enriched sesquicategory and in
`Shift4`.
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory
open K1EvalResolve3HTest

namespace K1EvalGrayCohSTest

universe w₄ w₃ w₂ v u

/-- The declared boundary of `θ`. -/
def dθ : Bd3 Bead3 := (bd3Ev? Bead3 4).get (by decide +kernel)

theorem hdθ : bd3Ev? Bead3 4 = some dθ := (Option.some_get _).symm

/-- `θ` on the first bead. -/
theorem h₁ : ev3At Bead3 dθ 0 0 (diagram% Bead3 (a a)).cospans [(0, 2), (1, 2)] (0, 0, 4) := by
  decide +kernel

/-- `θ` on the second bead, after the first. -/
theorem h₂ : ev3At Bead3 dθ 0 0 (diagram% Bead3 (a a)).cospans
    (ev3ApplyAt Bead3 dθ [(0, 2), (1, 2)] (0, 0, 4)) (1, 1, 4) := by decide +kernel

/-- The second 3-event is right of the target stretch of the first. -/
theorem hj : (0, 0, 4).1 + dθ.es'.length ≤ (1, 1, 4).1 := by decide +kernel

/-- In the other order, `θ` on the second bead comes first. -/
example : pairE₂' dθ (1, 1, 4) = (1, 1, 4) := by decide +kernel

/-- Both orders end at both beads `β`. -/
example : ev3ApplyAt Bead3 dθ (ev3ApplyAt Bead3 dθ [(0, 2), (1, 2)] (0, 0, 4)) (1, 1, 4) =
    [(0, 3), (1, 3)] := by decide +kernel

/-- The interchanger of the two 3-events, in a Gray-enriched sesquicategory. -/
noncomputable example {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    (G : Gens3S Bead3 B) :=
  G.ichgEv3 h₁ h₂ hj rfl (G.hom3 4 dθ hdθ) (G.hom3 4 dθ hdθ)

/-- The interchanger of the two 3-events, in `Shift4`. -/
noncomputable example :=
  (Shift4.gens4 Bead3 fun _ => 0).toGens3S.ichgEv3 h₁ h₂ hj rfl
    ((Shift4.gens4 Bead3 fun _ => 0).hom3 4 dθ hdθ) ((Shift4.gens4 Bead3 fun _ => 0).hom3 4 dθ hdθ)

end K1EvalGrayCohSTest
