# Judging demos: click path for PLAN §11.1 items 1 (Read) and 4 (Edit)

All files are ready; nothing needs to be typed except where a step below says so. Open the
folder `diagram/` in VS Code with the Lean 4 extension, after
`lake exe cache get && LAKE_RESTORE_ARTIFACTS=true lake build Diagram DiagramWidget Tests`
(the InfoView bundle is committed; no Node is needed). Mathlib `3b556f815b81`, Lean `v4.38.0-rc2`.

| File | What it is |
|---|---|
| `R2.lean`, `R3.lean`, `R4.lean`, `R6.lean`, `R7.lean` | the readable scripts (`diagram conventional` blocks); audited, replayed in CI |
| `ReadR3.lean`, `ReadR4.lean`, `ReadR6.lean` | the Mathlib proofs verbatim, with the proof reader panel on (item 1) |
| `EditR3.lean`, `EditR4.lean`, `EditR6.lean` | the saved re-proofs with the editor marker `diagram? […]` before the step to change (item 4) |

What is verified headless: every file builds and replays; the quoted error messages are the
actual ones for the typed invalid edits. What the panels show follows `docs-notes/U1-editor.md`
(reader, editor, palette and Insert/Undo); this lane has not driven them in VS Code, so a
mismatch there is a finding for U1.

Measurements and the reader checklist (crossing direction, each antipode application, the role
of `f` in R4) are in `docs/ProofComparison.md`. Step-by-step walkthroughs of the scripts, readable
without Lean, are in `docs/reader-trial/`.

## Item 1: Read (R3, R4, R6)

1. Open `ReadR3.lean`. The InfoView shows the **Proof reader** panel (from
   `show_panel_widgets [Diagram.Widget.DiagramReader]` at the top).
2. Put the cursor anywhere inside `theorem hom_antipode`. The panel lists its tactic steps, each with
   its goals before and after as string diagrams. Steps that only reassociate (`simp only
   [comp_whiskerRight, Category.assoc]`, `rw [← tensorHom_def]`) are marked *structural only*.
3. Nontrivial move: click the code of `rw [← IsComonHom.hom_comul f]` (first branch). The editor
   jumps to it; in the panel, compare the goal before (`… ≫ (f ▷ A ≫ B ◁ f) …`) with the goal after
   (`f ≫ Δ ≫ …`): `f` has moved through `Δ`. Its theorem is `IsComonHom.hom_comul`, and the
   occurrence is the slice `slice_lhs 1 2` around it. Then click `rw [antipode_left]`: the before
   goal contains `Δ ≫ 𝒮 ▷ B ≫ μ`, the after goal `ε ≫ η`.
4. Tick **structure** to see each side as written (associators as thin grey layers, crossings drawn).
5. `ReadR4.lean`: cursor in `theorem mul_smul`. The panel shows the action strand of `M` with the
   scalars `μ ⊵ₗ M` and `f ⊵ₗ M` on the left. Click `slice_rhs 2 3 => rw [action_exchange]`: in the
   after goal, `f` sits below the inner action `A ⊴ₗ γ`. Click `slice_rhs 4 6 => rw [ModObj.assoc_flip]`.
6. `ReadR6.lean`: cursor in `theorem mul_antipode₂` (80 lines). Follow the steps down to the
   `BraidedCategory.hexagon_forward` rewrite and the two `antipode_right` contractions. Each step
   shows its two goals.

## Item 4: Edit (R3, R4, R6), with one invalid edit

R3 (`EditR3.lean`):

1. Put the cursor on the line `diagram? [HopfObj.antipode_left B, …]  -- EDIT` (left branch). The
   **Diagram editor** panel shows the goal `f ≫ Δ ≫ 𝒮 ▷ B ≫ μ = ε ≫ η`.
2. Click `Δ`, then shift-click `μ`, which selects `Δ, 𝒮 ▷ B, μ`. The panel offers the checked step
   `diagram_rw lhs [HopfObj.antipode_left B]` (the named pattern) and its positional form, each with
   the goal after it (`f ≫ ε ≫ η`).
3. **Swapped antipode ports.** `HopfObj.antipode_right B` is also in the marker's palette but is
   *not* offered: its source `Δ ≫ B ◁ 𝒮 ≫ μ` needs `𝒮` on the right port. To see the explanation,
   replace the next line `diagram_contract_antipode` with `diagram_rw lhs [HopfObj.antipode_right B]`.
   Lean reports at that line:
   `diagram: no occurrence of Δ ≫ B ◁ 𝒮 ≫ μ that can be exposed by exchanges of independent layers`.
   Ctrl+Z restores the line. The panel never changes the file for a rejected step.
4. Click **Insert** on `diagram_rw lhs [HopfObj.antipode_left B]`. The line is inserted above the
   marker, and the panel moves to the new goal `f ≫ ε ≫ η`. **Undo last step** removes it again
   (Ctrl+Z also undoes it, and Ctrl+Shift+Z redoes it). Insert it once more.
5. This is the changed interior step: the inserted named rewrite replaces the next line,
   `diagram_contract_antipode`. Delete that line. The minimal patch is one line replaced. The proof
   checks again, and `#assert_same_statement`/`#audit_forbidden` at the bottom stay green.
6. Optional: select `f, ε` and insert `diagram_rw lhs [IsComonHom.hom_counit f]`, then delete the
   old line.

R4 (`EditR4.lean`, `mul_smul`; right-side editing under the action):

1. Cursor on `diagram? [ModObj.assoc_flip M, IsMonHom.mul_hom f]  -- EDIT`. The right side shows
   `αₗ, A ⊴ₗ f ⊵ₗ M, A ⊴ₗ γ, f ⊵ₗ M, γ`.
2. Select rhs layers 3–4 (`A ⊴ₗ γ`, `f ⊵ₗ M`). The panel offers `action_exchange rhs at 3`, with `f`
   moved below the inner action. That is the next line of the saved proof.
3. Invalid edit: replace that line with `action_rw rhs [ModObj.assoc_flip M] at 3 4`. Lean reports
   `action: layers 3..4  A ⊴ₗ γ ≫ f ⊵ₗ M  do not match  ?m ⊴ₗ γ ≫ γ`, because the law needs `f`
   moved first. Ctrl+Z.
4. Equivalent route: `R4.lean` proves the same law as a block in action mode,
   `rhs exchange f past (A ⊴ₗ γ[B,M])` … `close`, with no layer numbers.

R6 (`EditR6.lean`, `mul_antipode₂`):

1. Cursor on `diagram? [HopfObj.antipode_left A, HopfObj.antipode_right A]  -- EDIT`, before the second
   contraction (`x₁ S x₂`).
2. Select the layers `Δ, A ◁ 𝒮, μ` of `x`. The panel offers `diagram_rw lhs [HopfObj.antipode_right A]`
   and not `antipode_left` (swapped ports).
3. Invalid edit: replace the next line `diagram_contract_antipode` with
   `diagram_rw lhs [HopfObj.antipode_left A]`. Lean reports
   `diagram: no occurrence of Δ ≫ 𝒮 ▷ A ≫ μ that can be exposed by exchanges of independent layers`.
   Ctrl+Z.
4. Insert the offered `diagram_rw lhs [HopfObj.antipode_right A]` and delete `diagram_contract_antipode`.
   The named rule replaces the shortcut, a one-line patch. `diagram_close` still closes the goal.
5. Equivalent route: `R6.lean` proves `mul_antipode₂` as a block that names both contractions
   `apply (HopfObj.antipode_right A)`. Its last example checks that `antipode_left` there is
   refused.

## Replay without the frontend (item 5)

`cd diagram && ../scripts/replay.sh Tests/Demos/*.lean` elaborates every file in a fresh `lean`
process. Delete the marker line from an `Edit*.lean` file and the proof still replays, since the
marker is a no-op.

## Known gaps

- The editor panel lists only steps that check. A rejected rule (for example swapped antipode
  ports) is left out silently. The explanation comes from Lean when the step is typed (step 3 of
  each item), with the goal and the file unchanged.
- A marker written as a tactic inserts layer tactics (`diagram_rw … at i j`, `action_* … at i j`).
  Written as a step of a `diagram conventional` block, the marker inserts block steps instead
  (`lhs apply (HopfObj.antipode_left B)`; tested on R3 in `widget/test/fixtures/BlockR3.lean`).
  Block steps exist for monoidal and bicategory goals only: in an action block (R4) the panel
  offers no step, and the action-mode commands are typed.
