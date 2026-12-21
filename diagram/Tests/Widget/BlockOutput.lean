import Diagram.Widget
import Tests.Template.Telescope

/-!
# Diagram editor: the conventional block as an alternative output

The editor's default output is one tactic line per action (`EditAction.toTactic`, unchanged).
`EditAction.toBlockStep` renders the same actions as steps of a conventional `diagram` block and
`blockScript` assembles them; here the planned actions of the C3 smoke test and of R3's left
branch are rendered both ways, and the block is elaborated (by the editor's own `checkTactic`, and
for real).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Lean Elab Tactic Diagram.Widget

set_option linter.unusedTactic false

namespace Diagram.Tests.Widget.Block

universe v₁ v₂ u₁ u₂

def act (kind side : String) (i j : Nat) (rule := 0) (symm := false) : EditAction :=
  { kind, side, i, j, rule, symm }

def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- Render `acts` both ways, check the texts, check the block with the editor's `checkTactic`,
then run it on the main goal. -/
def renderAndRun (header : String) (rules : Array String) (acts : Array EditAction)
    (lines : Array String) (steps : Array String) : TacticM Unit := do
  let g ← getMainGoal
  let mode ← goalMode g
  let ls ← acts.mapM fun a => match a.toTactic mode rules with
    | .ok t => pure t | .error e => throwError "toTactic: {e}"
  check (ls == lines) s!"tactic lines {ls}"
  let ss ← acts.mapM fun a => match a.toBlockStep mode rules with
    | .ok t => pure t | .error e => throwError "toBlockStep: {e}"
  check (ss == steps) s!"block steps {ss}"
  let text := blockScript header ss
  let r ← g.withContext <| Term.withoutErrToSorry <| checkTactic g text
  check r.ok s!"checkTactic: {r.error?}"
  check r.after.isEmpty "the block closes the goal"
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic text | throwError "parse"
  evalTactic stx

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

open Diagram.Tests.Template in
/-- C3: one rewrite by the template law and `close`. -/
example (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  run_tac (renderAndRun "LaxTensor F" #["LaxTensor.slide"]
    #[act "rewrite" "lhs" 1 3, act "close" "lhs" 0 0]
    #["diagram_rw lhs [LaxTensor.slide] at 1 3", "diagram_close"]
    #["lhs apply LaxTensor.slide at 1..3", "close"])

/-- R3, left branch: an exchange, rewrites in both directions with rule terms, and `close`. -/
example {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
    {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  run_tac (renderAndRun "Diagram.Templates.HopfMonoid"
    #["IsComonHom.hom_comul f", "HopfObj.antipode_left B", "IsComonHom.hom_counit f"]
    #[act "exchange" "lhs" 3 3, act "rewrite" "lhs" 1 3 0 true, act "rewrite" "lhs" 2 4 1,
      act "rewrite" "lhs" 1 2 2, act "close" "lhs" 0 0]
    #["diagram_exchange lhs at 3", "diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3",
      "diagram_rw lhs [HopfObj.antipode_left B] at 2 4",
      "diagram_rw lhs [IsComonHom.hom_counit f] at 1 2", "diagram_close"]
    #["lhs exchange at 3..4", "lhs apply ← (IsComonHom.hom_comul f) at 1..3",
      "lhs apply (HopfObj.antipode_left B) at 2..4", "lhs apply (IsComonHom.hom_counit f) at 1..2",
      "close"])

/-- Kinds outside the block grammar are refused (the tactic line stays available). -/
example : True := by
  run_tac do
    for a in #[act "slide" "lhs" 1 1, { act "pattern" "lhs" 0 0 with occ? := some 2 },
        act "insert" "lhs" 0 0, act "collect" "lhs" 1 2] do
      check (a.toBlockStep "monoidal" #["r"] matches .error _) s!"{a.kind} refused"
    check ((act "close" "lhs" 0 0).toBlockStep "action" #[] matches .error _) "action refused"
    check (blockScript "T a" #["close"] "  " == "diagram conventional using T a\n    close")
      "indentation"
  trivial

end Diagram.Tests.Widget.Block
