import Diagram.Widget
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Diagram editor: the block commands of PLAN §8.4 at a marker inside a block

Headless tests of what the panel offers at a marker inside a `diagram conventional` block
(`Diagram.Widget.Edit`, "Block commands in a monoidal block"): besides the steps that lower to a
tactic line, the commands `insert`, `insert_unit`, `fold`, `whisker` and `reassociate`, each found
by running its renderings as a step of the block itself (`blockCandidates`, `blockStepFor?`) and
kept only if it leaves the goal of its tactic line (`whisker` and `reassociate` have none: they
are kept when they check and change the goal).

* R1 (`braiding_leftUnitor_aux₂`) rebuilt from the panel alone, starting with `insert` on the
  strand below the crossing: the steps assemble into a block that proves it.
* `insert_unit` with `#k` among the four unit laws of `Bimonoid` above `S`.
* `fold` beside `apply ←`; `whisker`; `reassociate` (also `reassociate action` over an action).
* A rejected insertion is explained (`select/ambiguous`), as #540 explains rejected rewrites.

The same moves through a real Lean server and the real InfoView are `blockR1` in
`widget/test/protocol.mjs` and the `BlockR1` section of `widget/test/browser.mjs`.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj
open scoped HopfObj
open Lean Elab Tactic Diagram.Widget
open Diagram.Templates

set_option linter.unusedTactic false

namespace Diagram.Tests.Widget.BlockCommands

/-- Fail with a message unless `b`. -/
def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- The header of a block `using template`. -/
def header (template : String) : TacticM (Ident × Array Term) := do
  let .ok hdr := parseBlockHeader (← getEnv) s!"diagram conventional using {template}"
    | throwError "header"
  return hdr

/-- The candidates for `sel` at a marker inside a block `using template`: kind, tactic line and
block step. -/
def blockCands (template : String) (rules : Array String) (sel : Selection) :
    TacticM (Array (String × String × Option String)) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  let cs ← suggestFor g t rules.size sel
  let bs ← blockCandidates g (← header template) t sel cs
  return bs.map fun (a, r, b) => (a.kind, r.tactic, b)

/-- The block steps offered for `sel`. -/
def blockSteps (template : String) (rules : Array String) (sel : Selection) :
    TacticM (Array String) :=
  return (← blockCands template rules sel).filterMap (·.2.2)

/-- Run `text` as a step of a block `using template` on the main goal. -/
def runStep (template : String) (text : String) : TacticM Unit := do
  let (t, args) ← header template
  let .ok stx := Parser.runParserCategory (← getEnv) `diagramConvStep text | throwError "parse {text}"
  let cx ← Diagram.Tactic.Block.blockCtx t args
  let C? ← Diagram.Tactic.Block.actingCat?
  discard <| Diagram.Tactic.Block.evalStep cx C? none ⟨stx⟩ false

/-- Drive a block from the panel: for each selection, accept the candidate whose block step is
the given one, by running that step as a step of the block.  Then the block of the accepted
steps, ending with `close`, proves the original goal (checked by `checkTactic`, then run). -/
def driveBlock (template : String) (rules : Array String) (moves : Array (Selection × String)) :
    TacticM Unit := do
  let s₀ ← saveState
  let g₀ ← getMainGoal
  for (sel, want) in moves do
    let bs ← blockSteps template rules sel
    unless bs.contains want do throwError "no block step `{want}` for {repr sel}: {bs}"
    runStep template want
  s₀.restore
  let text := blockScript template (moves.map (·.2) |>.push "close")
  let r ← g₀.withContext <| Term.withoutErrToSorry <| checkTactic g₀ text
  check r.ok s!"checkTactic: {r.error?}"
  check r.after.isEmpty "the block closes the goal"
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic text | throwError "parse block"
  evalTactic stx

section R1

variable {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The strand below the crossing of R1: the registry's inverse pairs as `insert` steps named by
the crossing; the marker's unapplied `Iso.hom_inv_id` is a rejected near miss. -/
example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  run_tac do
    let rules := #["Iso.hom_inv_id"]
    let sel : Selection := { side := "lhs", boundary? := some 1, wire? := some 0 }
    let cs ← blockCands "BraidedMonoidal" rules sel
    let ins := cs.filter (·.1 == "insert")
    check (ins.map (·.2.2) == #[
      some "lhs insert ← (Iso.hom_inv_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)",
      some "lhs insert ← (Iso.hom_inv_id (β_ (𝟙_ C) X)) below ((β_ X (𝟙_ C)).hom)",
      some "lhs insert ← (Iso.inv_hom_id (β_ (𝟙_ C) X)) below ((β_ X (𝟙_ C)).hom)",
      some "lhs insert ← (Iso.inv_hom_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)"]) s!"{ins}"
    check (ins[0]!.2.1 == "diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0")
      s!"{ins[0]!}"
    -- inverse pairs are no unit laws: no `insert_unit`
    check (!cs.any (·.1 == "insertUnit")) s!"{cs}"
    let g ← getMainGoal
    let t ← g.withContext (ruleTable rules)
    let all ← suggestAll g t rules.size sel
    let rj := all.rejected.map fun (a, r, w) => (a.kind, r.tactic, w.code)
    check (rj == #[("insert", "diagram_insert lhs [← Iso.hom_inv_id] at 1 wire 0",
      "select/ambiguous")]) s!"{rj}"
  exact braiding_leftUnitor_aux₂ X

/-- R1 from the panel alone: `insert` on the strand, the hexagon by `fold`, the naturality of the
marker, the cancellation. -/
example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  run_tac do
    let nat := "BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom"
    driveBlock "BraidedMonoidal" #[nat, "Iso.hom_inv_id"] #[
      ({ side := "lhs", boundary? := some 1, wire? := some 0 },
        "lhs insert ← (Iso.hom_inv_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)"),
      ({ side := "lhs", layers := #[1, 2] }, "lhs fold BraidedMonoidal.hexagon_forward"),
      ({ side := "lhs", layers := #[1] }, s!"lhs apply ← ({nat})"),
      ({ side := "lhs", layers := #[1, 2] }, "lhs apply Iso.hom_inv_id")]

/-- Beside each `apply ← r` the panel offers `fold r`, checked to leave the same goal. -/
example (X : C) :
    ((β_ X (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((λ_ X).hom ▷ 𝟙_ C) = (ρ_ X).hom ▷ 𝟙_ C := by
  diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0
  run_tac do
    let bs ← blockSteps "BraidedMonoidal" #[] { side := "lhs", layers := #[1, 2] }
    check (bs.contains "lhs apply ← BraidedMonoidal.hexagon_forward") s!"{bs}"
    check (bs.contains "lhs fold BraidedMonoidal.hexagon_forward") s!"{bs}"
  exact (by diagram_rw lhs [← BraidedMonoidal.hexagon_forward]
            diagram_rw lhs [← BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom]
            diagram_rw lhs [Iso.hom_inv_id]
            diagram_close)

end R1

section Units

variable {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- `insert_unit`: above `S` four unit laws of `Bimonoid` fit, so each is `#k`, in the registry's
order, beside its `insert ← r`; the counit law proves the goal. -/
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  run_tac do
    let cs ← blockCands "Bimonoid" #[] { side := "lhs", boundary? := some 0, wire? := some 0 }
    let us := cs.filter (·.1 == "insertUnit") |>.map (·.2.2)
    check (us == #[some "lhs insert_unit above (S) #1", some "lhs insert_unit above (S) #2",
      some "lhs insert_unit above (S) #3", some "lhs insert_unit above (S) #4"]) s!"{us}"
  run_tac driveBlock "Bimonoid" #[] #[
    ({ side := "lhs", boundary? := some 0, wire? := some 0 }, "lhs insert_unit above (S) #4")]

/-- Over `ComonoidObject` only its two counit laws are unit laws of the block. -/
example {A : C} [BimonObj A] (S : A ⟶ A) :
    S = Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom ≫ S := by
  run_tac driveBlock "ComonoidObject" #[] #[
    ({ side := "lhs", boundary? := some 0, wire? := some 0 }, "lhs insert_unit above (S) #2")]

/-- `whisker`: offered for any selection when an outer strand passes beside every layer. -/
example {A : C} [MonObj A] (X : C) :
    X ◁ (η[A] ▷ A ≫ μ[A]) = X ◁ (λ_ A).hom := by
  run_tac driveBlock "MonoidObject" #[] #[
    ({ side := "lhs", layers := #[1] }, "whisker"),
    ({ side := "lhs", layers := #[1, 2] }, "lhs apply MonoidObject.one_mul")]

/-- No outer strand: no `whisker`; a side already in its canonical display: no `reassociate`. -/
example {A : C} [MonObj A] (f : A ⟶ A) : f ≫ f = f ≫ f := by
  run_tac do
    let bs ← blockSteps "MonoidObject" #[] { side := "lhs", layers := #[1] }
    check (!bs.contains "whisker" && !bs.contains "lhs reassociate") s!"{bs}"
  rfl

end Units

section Hopf

variable {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- R3's left branch from the panel, as in the §8.4 sketch: `fold`, then two `apply`. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  run_tac driveBlock "HopfMonoid" #["IsComonHom.hom_comul f", "HopfObj.antipode_left B",
      "IsComonHom.hom_counit f"] #[
    ({ side := "lhs", layers := #[1, 2, 4] }, "lhs fold (IsComonHom.hom_comul f)"),
    ({ side := "lhs", layers := #[2, 3, 4] }, "lhs apply (HopfObj.antipode_left B)"),
    ({ side := "lhs", layers := #[1, 2] }, "lhs apply (IsComonHom.hom_counit f)")]

end Hopf

section Action

open MonoidalLeftAction

variable {C D : Type} [Category C] [MonoidalCategory C] [Category D] [MonoidalLeftAction C D]
  {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- R4 `mul_smul` as in the §8.4 sketch: after the exchange, `rhs reassociate action`. -/
example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  run_tac do
    let bs ← blockSteps "ModuleObject" #[] { side := "rhs", layers := #[3] }
    check (bs == #["rhs exchange f past (A ⊴ₗ γ)", "rhs reassociate action"]) s!"{bs}"
  exact Mod.scalarRestriction f M |>.mul_smul

end Action

end Diagram.Tests.Widget.BlockCommands
