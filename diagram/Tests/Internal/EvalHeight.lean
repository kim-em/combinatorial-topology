import Diagram.Internal.Eval
import Tests.Internal.Contract

/-!
# Several events per height (K1-eval)

Contraction of the two beads `(α b) ; (a β)` (`Tests/Internal/Contract.lean`, RV Example 1)
gives one height holding both events.  Its cospan is the merged code `heightCode` of the height
`[(0, α), (1, β)]`, and `resolveH` reads it back.  Its value (the events applied right to left,
`β` then `α`) equals the value of the uncontracted diagram (`α` then `β`), by the interchanger:
contraction preserves evaluation here.  The left-to-right schedule of the height, `α` then
`β` at its shifted offset, is the uncontracted list, and has the same value (`steps_sched`).
For a resolution of any checked cell, the separation hypothesis holds for every height
(`ResolutionH.steps_sched`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory K4ContractTest

namespace K1EvalHeightTest

/-- The contracted beads. -/
def contracted : Option (List (Cospan (Rew 1))) :=
  (Rew.check Beads.sig beadsW beads).toOption.map Diag.cospans

example : contracted.map List.length = some 1 := by decide +kernel

/-- The contracted cospan is the merged code of the height `[(0, α), (1, β)]`. -/
example : contracted = heightsCode Beads [[(0, 3), (1, 4)]] := by decide +kernel

/-- `resolveH` reads one height with both events from the contracted diagram, and one event per
height from the uncontracted one. -/
example : contracted.bind (resolveH Beads 0 0 (diagram% Beads (a b)).cospans) =
    some [[(0, 3), (1, 4)]] := by decide +kernel
example : resolveH Beads 0 0 (diagram% Beads (a b)).cospans beads.cospans = some [[(0, 3)], [(1, 4)]] := by
  decide +kernel

/-- A one-event height has the code of its event. -/
example : heightsCode Beads [[(0, 3)], [(1, 4)]] = seqCode Beads [(0, 3), (1, 4)] := by decide

theorem hα : bd2 Beads .cell 3 = some (diagram% Beads (a), diagram% Beads (a)) := by decide
theorem hβ : bd2 Beads .cell 4 = some (diagram% Beads (b), diagram% Beads (b)) := by decide

universe w v u
variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 Beads B)

theorem ok₁ : seqOK Beads 0 0
    ([] ++ (diagram% Beads (a)).cospans ++ [] ++ (diagram% Beads (b)).cospans ++ []) [(0, 3), (1, 4)] :=
  Gens2.interchange_ok₁ (U := []) (M := []) (V := []) (x := 0) (y := 0) (z := 0) (t := 0) hα hβ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem ok₂ : seqOK Beads 0 0
    ([] ++ (diagram% Beads (a)).cospans ++ [] ++ (diagram% Beads (b)).cospans ++ []) (flat [[(0, 3), (1, 4)]]) :=
  Gens2.interchange_ok₂ (U := []) (M := []) (V := []) (x := 0) (y := 0) (z := 0) (t := 0) hα hβ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The uncontracted beads (one event per height) and the contracted beads (one height) have
equal values in every strict 2-category. -/
theorem contract_value : G.evalSeq 0 0 _ (flat [[(0, 3)], [(1, 4)]]) ok₁ ≫
      eqToHom (G.evalW_congr (Gens2.interchange_tgt hα hβ) _ _) =
    G.evalSeq 0 0 _ (flat [[(0, 3), (1, 4)]]) ok₂ :=
  G.evalSeq_interchange (U := []) (M := []) (V := []) (x := 0) (y := 0) (z := 0) (t := 0) hα hβ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ok₁ ok₂

/-- The height as a schedule: its blocks are disjoint, and the left-to-right schedule places `β`
at its offset after `α`. -/
example : Sep Beads [(0, 3), (1, 4)] := by decide
example : sched Beads (evOf [(0, 3), (1, 4)]) (gapOf Beads [(0, 3), (1, 4)])
    (baseOf [(0, 3), (1, 4)]) (fun _ => false) [0, 1] = [(0, 3), (1, 4)] := by decide

/-- Every typed schedule of the height has the value of `flat`. -/
example (W : Word) (σ : List Nat) (hσ : σ.Perm [0, 1]) :
    Steps G 0 0 W (sched Beads (evOf [(0, 3), (1, 4)]) (gapOf Beads [(0, 3), (1, 4)])
      (baseOf [(0, 3), (1, 4)]) (fun _ => false) σ) (flat [[(0, 3), (1, 4)]]) :=
  steps_sched G (by decide) hσ

/-- For any checked cell over `Beads`, `Sep` holds for every height of a resolution, with no
side condition (`ResolutionH.steps_sched`). -/
example {s t : Diag 1} (c : Cell Beads 2 s t) (r : ResolutionH c) {es : List Event}
    (he : es ∈ r.hs) (W : Word) (σ : List Nat) (hσ : σ.Perm (List.range es.length)) :
    Steps G 0 0 W (sched Beads (evOf es) (gapOf Beads es) (baseOf es) (fun _ => false) σ)
      es.reverse :=
  r.steps_sched G (atomBdry_of_atomBdryB Beads (by decide +kernel)) he hσ

end K1EvalHeightTest
