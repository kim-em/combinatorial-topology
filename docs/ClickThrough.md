# Judging demos in VS Code: a click-through for R3, R4, R6, R7 and the braided module

This is the click path for PLAN §11.1 item 1 (read an existing proof as diagrams) and item 4 (edit
a proof from the diagram panel) on Kim's Hopf-algebra proofs R3, R6 and R7, the module-object proof
R4 and the braided module test derived from R4 and R5. Every file below is ready; nothing has to be typed except where a step says so. What each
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
  removes it again (Ctrl+Z works too). Only steps that check have an Insert button. A near miss
  that does not check (a rule of the marker, or a template law whose boxes match the selection)
  is listed below them under *Rejected*, struck through and greyed out, with its error code and
  the reason; it cannot be inserted. Inside a `diagram conventional` block the buttons read
  **Insert step** and write block steps, including the block commands `insert`, `insert_unit`,
  `fold`, `whisker` and `reassociate` (section 6).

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
3. **Swapped antipode ports.** `HopfObj.antipode_right B` is in the marker's rules but has no
   Insert button: its source `Δ ≫ B ◁ 𝒮 ≫ μ` needs `𝒮` on the right port. Under *Rejected* the
   panel shows `diagram_rw lhs [HopfObj.antipode_right B] at 2 4` struck through, with
   ``[type/port] `HopfObj.antipode_right B` expects port 1 of `𝒮` at wire 2, found wire 1``.
   Typed by hand: replace line 39, `diagram_contract_antipode`, by
   `diagram_rw lhs [HopfObj.antipode_right B]`. Lean reports at that line: `diagram: no
   occurrence of Δ ≫ B ◁ 𝒮 ≫ μ that can be exposed by exchanges of independent layers`. Ctrl+Z.
4. Click **Insert** on `diagram_rw lhs [HopfObj.antipode_left B]`. The line appears above the
   marker; the panel shows `f ≫ ε ≫ η = ε ≫ η`. Click **Undo last step**, then Insert again.
5. Delete the old line `diagram_contract_antipode` below the marker. The proof checks, and the
   checks at the bottom (`#assert_same_statement`, `#audit_forbidden`, `#print axioms`) stay
   green. The patch is one line replaced.

### Edit as a readable script (`Tests/Demos/EditBlockR3.lean`)

The branches of `Tests/Demos/R3.lean`, as one `diagram conventional using HopfMonoid` block per
branch after `diagram_convolution around f` (`R3.lean` itself is one block, with `convolution
inverses around f` and its two cases). Here the marker is a step of the left block, so Insert
writes block steps.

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
   `rhs exchange f past (A ⊴ₗ γ[B,M])`, `rhs collect scalars f f`,
   `lhs apply (IsMonHom.mul_hom f) under action`. In `Tests/Demos/EditBlockR4.lean` the marker
   is the first step of `mul_smul`'s block: selecting the right side's layer 3 offers the block
   steps `rhs exchange f past (A ⊴ₗ γ)` and `rhs reassociate action` (the sketch's next line),
   each with **Insert step**.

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
   step is `diagram_rw lhs [HopfObj.antipode_right A]`. `antipode_left` (swapped ports) is
   under *Rejected*: ``[type/port] `HopfObj.antipode_left A` expects port 1 of `𝒮` at wire 1,
   found wire 2``.
3. Invalid edit: replace line 83, `diagram_contract_antipode`, by
   `diagram_rw lhs [HopfObj.antipode_left A]`. Lean reports `diagram: no occurrence of
   Δ ≫ 𝒮 ▷ A ≫ μ that can be exposed by exchanges of independent layers`. Ctrl+Z.
4. Click **Insert** on `diagram_rw lhs [HopfObj.antipode_right A]` and delete
   `diagram_contract_antipode` below the marker: the named law replaces the shortcut, and
   `diagram_close` still closes the goal.
5. The readable form is `Tests/Demos/R6.lean`, where both contractions are
   `lhs apply (HopfObj.antipode_right A)`.

## 4. R7 `HopfObj.antipode_comul₂` (Mathlib: 52 lines, 14 slices)

### Read (`Tests/Demos/ReadR7.lean`)

1. Put the cursor on line 126, `rw [← BraidedCategory.hexagon_reverse_assoc, …`.
2. The reader shows `tactic block, lines 108–159 (18 steps)`; the current one is
   `slice_lhs 6 10 => …`. Before, the left side has the boxes
   `Δ, Δ, Δ, 𝒮, (β_ A A).hom, (β_ A A).hom, μ, 𝒮, μ`; after,
   `Δ, Δ, Δ, 𝒮, μ, (β_ A A).hom, 𝒮, μ`: the *reverse* hexagon read backwards fused the two
   crossings into one crossing of `q₂` with `p₂ · S q₁`. The second and fourth steps
   (`slice_lhs 7 8`, `slice_lhs 9 10`) are marked *(structural only)*.
3. Scroll to `slice_lhs 3 7 => …` (line 134, with `rw [antipode_right]` on line 138): the
   contraction of `p₂ S q₁`. After it the left side is `Δ, Δ, ε, η, (β_ A A).hom, 𝒮, μ`.

### Edit as a readable script (`Tests/Demos/EditR7.lean`)

The same proof as `Tests/Demos/R7.lean`, with the marker as a step of the `antipode_comul₂` block.

1. Put the cursor on line 88, `diagram? [HopfObj.antipode_left A, HopfObj.antipode_right A]`.
   The editor shows the left side `Δ, Δ, Δ, 𝒮, 𝒮, μ, (β_ A A).hom, μ` (top to bottom).
2. Click the third `Δ`, ctrl-click the first `𝒮`, ctrl-click the first `μ`:
   `Selected lhs layers {3, 4, 6}` (this is `p₂ S q₁`). The first offered step is
   `lhs apply (HopfObj.antipode_right A)`, with **Insert step**. `antipode_left` is under
   *Rejected*, since the antipode is on the right port: ``[type/port] `HopfObj.antipode_left A`
   expects port 1 of `𝒮` at wire 1, found wire 2``.
3. Invalid edit: change line 89 to `lhs apply (HopfObj.antipode_left A)`. Lean reports
   `diagram [select/no-match]: no occurrence of the source of (HopfObj.antipode_left A) on lhs`,
   `no occurrence of Δ ≫ 𝒮 ▷ A ≫ μ that can be exposed by exchanges of independent layers`.
   Ctrl+Z.
4. Click **Insert step**, then delete the old line 89 below the marker; delete the marker to
   finish. The checks at the bottom stay green.

## 5. The braided module (PLAN §8.4, derived from R4 and R5)

`Tests/Demos/BraidedModule.lean` is the script; `Tests/Demos/EditBraidedModule.lean` is the same
script with the R5 morphism law of `Tests/Demos/R5.lean` copied in (as
`R5_tensorHom_mul_hom_explicit`), so that both panes are in one file. Open it, then
View → Editor Layout → Split Down, so the file is shown twice: use the top pane for the R5 law
and the bottom pane for the action equation. The InfoView follows the pane with the cursor.

### The R5 pane: the morphism law of `h = f ⊗ₘ g`

1. Put the cursor on line 47, `diagram? [braiding_naturality_right, braiding_naturality_left]`.
   The crossing of the multiplication has been expanded (`tensorμ_unfold`); the right side has
   the boxes `f, g, f, g, (β_ W Y).hom, μ, μ`.
2. Click the second `f` (layer 3), ctrl-click the crossing (layer 5):
   `Selected rhs layers {3, 5}`. The first offered step is `rhs apply braiding_naturality_right`:
   `f` slides up through the crossing. (The first `g`, layer 2, with the crossing offers
   `rhs apply braiding_naturality_left`, the next line of the script.)
3. Invalid edit (no symmetry): change line 48 to `rhs apply braiding_inv_naturality_right`. Lean
   reports `diagram [select/no-match]: no occurrence of the source of
   braiding_inv_naturality_right on rhs`: the crossing is `β`, not `β⁻¹`. Ctrl+Z.

### The action pane: the action equation

1. In the other pane, put the cursor on line 78, `diagram? [ModObj.assoc_flip X]`. The editor
   shows the action goal: the left side `μ, f ⊗ₘ g, γ`; the right side
   `(αₗ (A ⊗ B) (A ⊗ B) X).hom, f ⊗ₘ g, f ⊗ₘ g, γ, γ` (`h` has just been exchanged past the
   inner action).
2. Click the right side's fourth box, shift-click the fifth: `Selected rhs layers 4..5`. The
   marker is a step of the action block, so the offered step is the block step
   `rhs apply (ModObj.assoc_flip X)` (the next script line), with **Insert step**; it is checked
   as a step of the block and as the tactic `action_rw rhs [ModObj.assoc_flip X] at 4 5`.
3. Read on: `rhs collect scalars`, then the multiplication of `A' ⊗ B'` is written out
   (`tensor_mul_def`, the shuffle with the crossing `β_ B' A'`), and
   `rhs apply ← (R5_tensorHom_mul_hom_explicit f g) under action` moves `h` through it, using the
   law of the R5 pane. `close` closes the action equation.

## 6. Block commands from the panel: R1 rebuilt by clicking (harness fixture)

`widget/test/fixtures/BlockR1.lean` holds R1 (`braiding_leftUnitor_aux₂`) and two smaller goals,
each a block whose only step is the marker. Inside a block the panel offers the block commands
of PLAN §8.4, each run as a step of the block and kept only if it leaves the goal of its tactic
line (`whisker` and `reassociate`, which have none, when they check and change the goal).

1. Click the strand below the crossing (`Selected lhs strand 0 below layer 1`). The first offered
   step is `lhs insert ← (Iso.hom_inv_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)`. The marker's
   unapplied `Iso.hom_inv_id` is under *Rejected*: `[select/ambiguous]`, it does not determine
   what to insert.
2. Insert it; select layers 1..2: beside `lhs apply ← BraidedMonoidal.hexagon_forward` the panel
   offers `lhs fold BraidedMonoidal.hexagon_forward`. Then layer 1, the naturality rule of the
   marker (`lhs apply ← (…braiding_naturality_right X (λ_ (𝟙_ C)).hom)`), and layers 1..2,
   `lhs apply Iso.hom_inv_id`. Delete the marker: `close` checks.
3. `X ◁ (η ▷ A ≫ μ) = X ◁ (λ_ A).hom`: any selection offers `whisker`, then
   `lhs apply MonoidObject.one_mul`.
4. `S = Δ ≫ A ◁ ε ≫ (ρ_ A).hom ≫ S` over `Bimonoid`: the strand above `S` offers
   `lhs insert_unit above (S) #1` … `#4`, one per unit law that fits; `#4` is the counit law.

The result is exactly `Tests/Widget/ReplayBlockR1.lean` (protocol part `blockR1`, browser
section `BlockR1`). `focus`/`slice` and `convolution inverses around f` open nested steps, so the
panel does not offer them; they are typed.

## What is and is not checked

- Checked headlessly, in CI: every goal, layer list, offered step and typed error message quoted
  above (`protocol.mjs`, part `demos`); clicking **Insert step** inside a block in the real
  InfoView (`browser.mjs`, which ends with exactly `Tests/Widget/ReplayBlockR3.lean`,
  `ReplayBlockR4.lean` and `ReplayBlockR1.lean`); the rejected moves quoted above; every file
  builds and replays without the editor (`scripts/replay.sh Tests/Demos/*.lean`).
- Also checked headlessly: if you type in a file while its panel is shown, the panel's next
  **Insert** is refused with `edit/stale-version`, the file is left exactly as you typed it, and
  the panel takes a new view by itself (`protocol.mjs`, parts `r3` and `integrity`;
  `browser.mjs`, R3). A manual edit of an earlier line of the script, goals that the InfoView has
  not refreshed yet, a stale marker position and malformed requests are refused with the codes of
  `docs/Syntax.md` ("Stale views and malformed requests").
- Also checked headlessly and in the real InfoView: if you click **Insert** and then, before the
  step is inserted, click the diagram again, move the cursor or type, the panel says at once that
  the insertion was cancelled (`limit/cancelled`) and never inserts it later (`browser.mjs`, which
  also times that message; `protocol.mjs`, part `cancel`). A file you cannot write to shows
  **Edits are unavailable** before you click anything; its moves are still listed and can be
  copied (`protocol.mjs`, part `readonly`; `browser.mjs`). Two atoms that print alike (the same
  morphism at two implicit objects) and long Unicode names are covered by
  `widget/test/fixtures/Labels.lean` (`protocol.mjs`, part `labels`; `browser.mjs`;
  `Tests/Widget/Labels.lean`).
- Not checked by a machine: VS Code itself (the extension's InfoView, themes, Ctrl+Z across
  inserted lines). `diagram/docs-notes/U1-editor.md` lists what still needs a human.
- Measurements and the reader checklist (crossing direction, each antipode application, the role
  of `f` in R4) are in `docs/ProofComparison.md`.
