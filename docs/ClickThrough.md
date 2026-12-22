# Judging demos in VS Code: a click-through for R3, R4 and R6

This is the click path for PLAN §11.1 item 1 (read an existing proof as diagrams) and item 4 (edit
a proof from the diagram panel) on Kim's Hopf-algebra proofs R3 and R6 and the module-object proof
R4. Every file below is ready; nothing has to be typed except where a step says so. What each
step should show is checked headlessly by `diagram/widget/test/protocol.mjs` (part `demos`, the
panel's server calls and the typed errors) and `widget/test/browser.mjs` (the real InfoView in
Chromium, clicking the buttons). If VS Code shows something else, that is a finding.

## 0. Setup (done before you open anything)

The checkout is `/home/kmorrsn/combinatorial-topology/impl` (branch `main`). It has been built with

```
cd /home/kmorrsn/combinatorial-topology/impl/diagram
lake exe cache get && LAKE_RESTORE_ARTIFACTS=true lake build Diagram DiagramWidget Tests
```

The InfoView bundle is committed, so no Node is needed. Open the folder
`/home/kmorrsn/combinatorial-topology/impl/diagram` in VS Code (File → Open Folder) with the
Lean 4 extension, and open the InfoView (`Ctrl+Shift+Enter`) if it is not shown. Each file takes
about half a minute to elaborate the first time; wait until the orange bar in the gutter is gone.

All paths below are relative to that folder. The panels are:

- **Diagram proof reader**: in the `Read*.lean` files (`show_panel_widgets
  [Diagram.Widget.DiagramReader]` at the top). It shows the tactic block around the cursor, each
  step with its goal *before* and *after* as string diagrams. The current step has a blue bar; a
  step that changes no layer is marked *(structural only)*. Clicking a step's code moves the
  cursor there. **structure** shows each side as written (associators as thin grey layers);
  **expand all** opens every step.
- **Diagram editor**: in the `Edit*.lean` files, while the cursor is on the marker line
  `diagram? [rules]  -- EDIT`. It shows the goal at the marker as a diagram. Click a box to select
  that layer; shift-click a second box to select the range between; ctrl-click to add one layer.
  The line under the diagram says what is selected (`Selected lhs layers 2..4`). Below it are the
  checked steps for the selection, each with an **Insert** button and the goal after it. Insert
  writes the step above the marker, and the panel moves on to the new goal. **Undo last step**
  removes it again (Ctrl+Z works too). Only steps that check are listed; a rule that does not
  apply is left out.

## 1. R3 `HopfObj.hom_antipode`

### Read (`Tests/Demos/ReadR3.lean`: the Mathlib proof, verbatim)

1. Put the cursor on line 57, `rw [← IsComonHom.hom_comul f]`, in the first branch.
2. The reader shows `tactic block, lines 51–61 (6 steps)`. The current step is
   `slice_lhs 1 2 => …`. Before: `Δ ≫ ((f ⊗ₘ f) ≫ 𝒮 ▷ B) ≫ μ = ε ≫ η`; after:
   `((f ≫ Δ) ≫ 𝒮 ▷ B) ≫ μ = ε ≫ η`. In the diagram, `f` has moved from the two output strands
   of `Δ` to its one input strand.
3. The first step, `simp only [comp_whiskerRight, Category.assoc]`, and the third,
   `slice_lhs 2 3 => …` (`rw [← tensorHom_def]`), are marked *(structural only)*.
4. Click `slice_lhs 2 4 => …` (line 58, `rw [antipode_left]`). Before:
   `((f ≫ Δ) ≫ 𝒮 ▷ B) ≫ μ`; after: `f ≫ ε ≫ η`. The antipode bubble `Δ, 𝒮 ▷ B, μ` is gone.

### Edit (`Tests/Demos/EditR3.lean`: the re-proof, with a marker)

1. Put the cursor on line 38, `diagram? [HopfObj.antipode_left B, HopfObj.antipode_right B, …]`.
   The editor shows the goal `f ≫ Δ ≫ 𝒮 ▷ B ≫ μ = ε ≫ η`; the left side has the boxes
   `f, Δ, 𝒮, μ` (top to bottom).
2. Click `Δ`, then shift-click `μ`: `Selected lhs layers 2..4`. The first offered step is
   `diagram_rw lhs [HopfObj.antipode_left B]` (the rule found by its pattern, no layer
   numbers). The positional form `… at 2 4` and the template's own law follow.
3. **Swapped antipode ports.** `HopfObj.antipode_right B` is in the marker's rules but is not
   offered: its source `Δ ≫ B ◁ 𝒮 ≫ μ` needs `𝒮` on the right port. To see the reason, replace
   line 39, `diagram_contract_antipode`, by `diagram_rw lhs [HopfObj.antipode_right B]`. Lean
   reports at that line: `diagram: no occurrence of Δ ≫ B ◁ 𝒮 ≫ μ that can be exposed by
   exchanges of independent layers`. Ctrl+Z.
4. Click **Insert** on `diagram_rw lhs [HopfObj.antipode_left B]`. The line appears above the
   marker; the panel shows `f ≫ ε ≫ η = ε ≫ η`. Click **Undo last step**, then Insert again.
5. Delete the old line `diagram_contract_antipode` below the marker. The proof checks, and the
   checks at the bottom (`#assert_same_statement`, `#audit_forbidden`, `#print axioms`) stay
   green. The patch is one line replaced.

### Edit as a readable script (`Tests/Demos/EditBlockR3.lean`)

The same proof as `Tests/Demos/R3.lean`: one `diagram conventional using HopfMonoid` block per
branch. Here the marker is a step of the left block, so Insert writes block steps.

1. Put the cursor on line 38 (the marker, inside the block).
2. Click `Δ`, then shift-click `μ`. The note *Block steps (the marker is inside `diagram
   conventional`)* appears, and the first offered step is `lhs apply (HopfObj.antipode_left B)`,
   with the button **Insert step**.
3. Click **Insert step**. The script line `lhs apply (HopfObj.antipode_left B)` appears above the
   marker; delete the old copy below it. Every line of the block is still a named law, with no
   layer number.
4. Invalid edit: change that line to `lhs apply (HopfObj.antipode_right B)`. Lean reports
   `diagram [select/no-match]: no occurrence of the source of (HopfObj.antipode_right B) on lhs`.
   Ctrl+Z.
5. To finish a block built this way, delete the marker line; the block's `close` checks.

## 2. R4 `Mod.scalarRestriction` and `Mod.scalarRestriction_hom`

### Read (`Tests/Demos/ReadR4.lean`)

1. Put the cursor on line 62, `slice_rhs 2 3 => rw [action_exchange]`, in `theorem mul_smul`.
2. The reader shows `tactic block, lines 62–69 (6 steps)`. The diagrams have the action strand
   of `M` on the right, and the scalars `μ`, `f` as boxes on the `A`/`B` strands to its left.
   After this step the right side is `(αₗ A A M).hom ≫ (f ⊵ₗ (A ⊙ₗ M) ≫ B ⊴ₗ (f ⊵ₗ M ≫ γ)) ≫ γ`:
   the outer `f` now acts before the inner action.
3. Click `slice_rhs 4 6 => rw [ModObj.assoc_flip]` (line 65): the two actions are regrouped
   into `(αₗ B B M).inv ≫ μ ⊵ₗ M`.

### Edit (`Tests/Demos/EditR4.lean`, `mul_smul`)

1. Put the cursor on line 49, `diagram? [ModObj.assoc_flip M, IsMonHom.mul_hom f]`. The editor
   shows the action goal; the right side has the boxes `(αₗ A A M).hom, f, γ, f, γ`.
2. Click the right side's third box (`γ`, the inner action `A ⊴ₗ γ`): `Selected rhs layers 3..3`.
   The one offered step is `action_exchange rhs at 3`, which moves `f` past the inner action.
   (A range such as 3..4 offers nothing: the exchange is offered on a single layer.)
3. Invalid edit: replace line 50, `action_exchange rhs at 3`, by
   `action_rw rhs [ModObj.assoc_flip M] at 3 4`. Lean reports
   `action: layers 3..4  A ⊴ₗ γ ≫ f ⊵ₗ M  do not match  ?m.… ⊴ₗ γ ≫ γ`: the law needs `f` moved
   first. Ctrl+Z.
4. Click **Insert** on `action_exchange rhs at 3`, then delete the old line 50 below the
   marker. The proof checks.
5. The readable form is `Tests/Demos/R4.lean`: action-mode blocks that name no layer, e.g.
   `rhs exchange f past (A ⊴ₗ γ[B,M])`, `lhs collect scalars`,
   `lhs apply (IsMonHom.mul_hom f) under action`. The editor writes no block steps for action
   goals yet, so these lines are typed.

## 3. R6 `HopfObj.mul_antipode₂` (Mathlib: 80 lines, 22 slices)

### Read (`Tests/Demos/ReadR6.lean`)

1. Put the cursor on line 127, `rw [← BraidedCategory.hexagon_forward]`.
2. The reader shows `tactic block, lines 105–184 (34 steps)`; the current one is
   `slice_lhs 5 7 => …`, the forward hexagon read backwards, which fuses two crossings into one.
3. Scroll down to the two `antipode_right` contractions: `slice_lhs 5 9 => …` (line 145) and
   `slice_lhs 1 3 => …` (line 174). Each shows its goal before and after.

### Edit (`Tests/Demos/EditR6.lean`)

1. Put the cursor on line 82, `diagram? [HopfObj.antipode_left A, HopfObj.antipode_right A]`,
   before the second contraction (`x₁ S x₂`). The left side has the boxes `Δ, ε, 𝒮, μ`.
2. Click `Δ`, ctrl-click `𝒮`, ctrl-click `μ`: `Selected lhs layers {1, 3, 4}`. The first offered
   step is `diagram_rw lhs [HopfObj.antipode_right A]`; `antipode_left` is not offered (swapped
   ports).
3. Invalid edit: replace line 83, `diagram_contract_antipode`, by
   `diagram_rw lhs [HopfObj.antipode_left A]`. Lean reports `diagram: no occurrence of
   Δ ≫ 𝒮 ▷ A ≫ μ that can be exposed by exchanges of independent layers`. Ctrl+Z.
4. Click **Insert** on `diagram_rw lhs [HopfObj.antipode_right A]` and delete
   `diagram_contract_antipode` below the marker: the named law replaces the shortcut, and
   `diagram_close` still closes the goal.
5. The readable form is `Tests/Demos/R6.lean`, where both contractions are
   `lhs apply (HopfObj.antipode_right A)`.

## What is and is not checked

- Checked headlessly, in CI: every goal, layer list, offered step and typed error message quoted
  above (`protocol.mjs`, part `demos`); clicking **Insert step** inside a block in the real
  InfoView (`browser.mjs`, which ends with exactly `Tests/Widget/ReplayBlockR3.lean`); every file
  builds and replays without the editor (`scripts/replay.sh Tests/Demos/*.lean`).
- Not checked by a machine: VS Code itself (the extension's InfoView, themes, Ctrl+Z across
  inserted lines). `diagram/docs-notes/U1-editor.md` lists what still needs a human.
- Measurements and the reader checklist (crossing direction, each antipode application, the role
  of `f` in R4) are in `docs/ProofComparison.md`.
