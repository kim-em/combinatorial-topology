import Diagram.Widget
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Diagram editor: block steps in action blocks, and the palette over an action

Headless tests of what the panel does at a marker inside a `diagram conventional` block over a
monoidal left action (`Diagram.Widget.Edit`, "Block steps over an action"):

* `lawsAt` (T0's palette) checks the registered laws on a range of action layers by the action
  rewrite `rwA` and replays them as `action_rw`;
* every candidate's block step is the first rendering that, run as a step of the block itself,
  leaves the goal of its tactic line (`actionBlockStep?`);
* the block steps chosen this way for R4's `one_smul` and `mul_smul` assemble into blocks that
  prove them.

The same moves through a real Lean server and the real InfoView are `blockR4` in
`widget/test/protocol.mjs` and the `BlockR4` section of `widget/test/browser.mjs`.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open Lean Elab Tactic Diagram.Widget
open Diagram.Templates

set_option linter.unusedTactic false

namespace Diagram.Tests.Widget.ActionBlockSteps

/-- Fail with a message unless `b`. -/
def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError "check failed: {msg}"

/-- The checked candidates for `sel` with their block steps in a block `using template`. -/
def blockCandidates (template : String) (rules : Array String) (sel : Selection) :
    TacticM (Array (String × Option String)) := do
  let g ← getMainGoal
  let t ← g.withContext (ruleTable rules)
  let .ok hdr := parseBlockHeader (← getEnv) s!"diagram conventional using {template}"
    | throwError "header"
  let cs ← suggestFor g t rules.size sel
  cs.mapM fun (a, r) => return (r.tactic, ← actionBlockStep? g hdr t a r)

/-- Drive a block from the panel: for each selection, accept the candidate whose block step is
the given one (advancing the goal by its tactic line).  Then the block of the accepted steps,
ending with `close`, proves the original goal (checked by `checkTactic`, then run for real). -/
def driveBlock (template : String) (rules : Array String) (moves : Array (Selection × String)) :
    TacticM Unit := do
  let s₀ ← saveState
  let g₀ ← getMainGoal
  for (sel, want) in moves do
    let cs ← blockCandidates template rules sel
    let some (tac, _) := cs.find? (·.2 == some want)
      | throwError "no candidate with block step `{want}` for {sel.side} {sel.layers}: {cs}"
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | throwError "parse {tac}"
    evalTactic stx
  s₀.restore
  let text := blockScript template (moves.map (·.2) |>.push "close")
  let r ← g₀.withContext <| Term.withoutErrToSorry <| checkTactic g₀ text
  check r.ok s!"checkTactic: {r.error?}"
  check r.after.isEmpty "the block closes the goal"
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic text | throwError "parse block"
  evalTactic stx

variable {C D : Type} [Category C] [MonoidalCategory C] [Category D] [MonoidalLeftAction C D]
  {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]

/-- `lawsAt` over an action: the module law on the right side of `mul_smul`, after the
exchange, is found and checked by `rwA` and replayed as `action_rw`. -/
example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  action_exchange rhs at 3
  run_tac do
    let p ← Diagram.Tactic.Template.paletteAt (← getMainGoal) true 4 5
    check (p.layers == 5) s!"layers {p.layers}"
    check (p.entries.map (·.script) == #["action_rw rhs [ModuleObject.assoc_flip] at 4 5"])
      s!"palette {p.entries.map (·.script)}"
    -- a range that no law rewrites
    let q ← Diagram.Tactic.Template.paletteAt (← getMainGoal) true 2 3
    check q.entries.isEmpty s!"palette 2..3 {q.entries.map (·.script)}"
  action_rw rhs [ModObj.assoc_flip M] at 4 5
  action_collect lhs at 1 2
  action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2
  action_scalar_exchange lhs at 1 1
  action_close

/-- The candidates and their block steps at the start of `mul_smul`: the exchange of rhs layer 3
with the scalar `f` below it reads `exchange f past (A ⊴ₗ γ)`; `close` has no block step. -/
example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  run_tac do
    let cs ← blockCandidates "ModuleObject" #["ModObj.assoc_flip M"] { side := "rhs", layers := #[3] }
    check (cs == #[("action_exchange rhs at 3", some "rhs exchange f past (A ⊴ₗ γ)")]) s!"{cs}"
    let cs ← blockCandidates "ModuleObject" #[] { side := "lhs", layers := #[1, 2] }
    check (cs == #[("action_collect lhs at 1 2", some "lhs collect scalars")]) s!"{cs}"
  action_exchange rhs at 3
  action_rw rhs [ModObj.assoc_flip M] at 4 5
  action_collect lhs at 1 2
  action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2
  action_scalar_exchange lhs at 1 1
  action_close

/-- R4 `one_smul` from the panel: collect, the monoid law under the action, the module law. -/
example (M : D) [ModObj B M] :
    η[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) = (λₗ M).hom := by
  run_tac driveBlock "ModuleObject" #["IsMonHom.one_hom f", "ModObj.one_smul M"] #[
    ({ side := "lhs", layers := #[1, 2] }, "lhs collect scalars"),
    ({ side := "lhs", layers := #[1, 2], scalar? := some 1 },
      "lhs apply (IsMonHom.one_hom f) under action"),
    ({ side := "lhs", layers := #[1, 2] }, "lhs apply (ModObj.one_smul M)")]

/-- R4 `mul_smul` from the panel, with the registry's laws only (no marker rules). -/
example (M : D) [ModObj B M] :
    μ[A] ⊵ₗ M ≫ (f ⊵ₗ M ≫ γ[B,M]) =
      (αₗ A A M).hom ≫ A ⊴ₗ (f ⊵ₗ M ≫ γ[B,M]) ≫ (f ⊵ₗ M ≫ γ[B,M]) := by
  run_tac driveBlock "ModuleObject" #[] #[
    ({ side := "rhs", layers := #[3] }, "rhs exchange f past (A ⊴ₗ γ)"),
    ({ side := "rhs", layers := #[4, 5] }, "rhs apply ModuleObject.assoc_flip"),
    ({ side := "lhs", layers := #[1, 2] }, "lhs collect scalars"),
    ({ side := "lhs", layers := #[1, 2], scalar? := some 1 }, "lhs apply MonHom.mul_hom under action"),
    ({ side := "lhs", layers := #[1], scalar? := some 1 }, "lhs exchange under action")]

/-- The block header of a marker is read from the text: the nearest enclosing
`diagram conventional using …` line, also after `case … =>`; none for a marker outside a block. -/
example : True := by
  run_tac do
    let doc := "theorem t : x := by\n  case left => diagram conventional using HopfMonoid F\n" ++
      "    lhs apply foo\n\n    diagram? [bar]\n    close\n  diagram? [baz]\n"
    let fm := FileMap.ofString doc
    let at_ (l c : Nat) : Lsp.Range := ⟨⟨l, c⟩, ⟨l, c + 8⟩⟩
    check (blockHeader? fm (at_ 4 4) == some "diagram conventional using HopfMonoid F") "inside"
    check (blockHeader? fm (at_ 6 2) == none) "outside"
    let .ok (t, args) := parseBlockHeader (← getEnv) "diagram conventional using HopfMonoid F"
      | throwError "parse"
    check (t.getId == `HopfMonoid && args.size == 1) "parsed header"
  trivial

end Diagram.Tests.Widget.ActionBlockSteps
