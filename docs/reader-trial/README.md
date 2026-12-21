# Reader walkthroughs of the judging demos (M4)

These files walk through the judging demos for a reader who did not write the proofs. You can
read them at your own pace, on GitHub or next to the Lean files. PLAN §11.1 item 6 asks a reader
to identify three things in the proofs: the crossing direction, each antipode application, and
the role of `f` in the module proof. PLAN §11.3 asks a reader to explain the result from the UI
before release. The walkthroughs answer both, with a pointer for every answer.

## Files

| File | Demo | Mathlib declarations |
|---|---|---|
| [R3.md](R3.md) | a Hopf morphism commutes with the antipodes | `HopfObj.hom_antipode` |
| [R4.md](R4.md) | restriction of scalars along a monoid morphism | `Mod.scalarRestriction`, `Mod.scalarRestriction_hom` |
| [R6.md](R6.md) | the antipode reverses products | `HopfObj.mul_antipode₁`, `mul_antipode₂`, `mul_antipode` |
| [R2.md](R2.md) | the bimonoid laws (used by R6 and R7) | `Bimon.one_comul`, `mul_counit`, `compatibility` |
| [R7.md](R7.md) | the antipode reverses coproducts (the mirror of R6) | `HopfObj.antipode_comul₁`, `antipode_comul₂`, `antipode_comul` |
| [self-test.md](self-test.md) | optional, before R4 and R6: questions on comment-free copies of the proofs, with folded answers | — |

Each walkthrough has the same parts:

1. **What the theorem says:** the statement in words, and the proof strategy.
2. **Reading the Mathlib proof in the panel:** the click path in the verbatim Mathlib proof
   (`Tests/Demos/ReadR*.lean`), as file, line and the step to click.
3. **The script, step by step:** one entry per line of the readable script
   (`Tests/Demos/R*.lean`). Each entry gives the move the line makes, the diagram after it, and why
   the step is legitimate.
4. **Checks:** the statement and audit checks, and the invalid edits that Lean rejects.
5. **Reader checklist:** the three questions, with the answer and where in the walkthrough it is
   shown.

## Diagrams without Lean

There is no image export of the panel. Each step instead shows the diagram as its **layer
table**, the decomposition the panel draws, as `diagram_show` (`action_show` for R4) prints it.
- Layers are listed from top to bottom, in the order the morphisms are applied.
- Wires are numbered from the left.
- `f ▷ X` and `X ◁ f` are `f` whiskered on the right and on the left.
- `φ ⊵ₗ d` is a scalar acting on a module strand (R4).

To print a table in Lean, put `diagram_show` (or `action_show`) between two tactic steps of a
layer-tactic proof, such as the re-proofs in `Tests/Reproofs/`.

Every link of the form `file:line` is followed by the text of that line. The CI guard
`compare_metrics.py --check` fails if the line no longer contains that text.

## Opening the files in Lean

Open the folder `diagram/` in VS Code with the Lean 4 extension, after running
`lake exe cache get && LAKE_RESTORE_ARTIFACTS=true lake build Diagram DiagramWidget Tests`. No Node
is needed. `Tests/Demos/README.md` has the same setup, and adds the editing walkthrough (§11.1
item 4: the editor marker `diagram?`, one valid and one invalid edit each for R3, R4 and R6).
What the panels show follows `docs-notes/U1-editor.md`. A mismatch between a walkthrough and the
panel is a UI finding.

## Reader checklist at a glance

| Question | R2 | R3 | R4 | R6 | R7 |
|---|---|---|---|---|---|
| Crossing direction | [one positive crossing, folded into `tensorμ`](R2.md#reader-checklist) | none | none | [forward hexagon: `x₂` moves right twice](R6.md#reader-checklist) | [reverse hexagon: `S q₂` moves left twice](R7.md#reader-checklist) |
| Antipode applications | none | [two: `antipode_left B`, `antipode_right A`](R3.md#reader-checklist) | none | [three: `antipode_left`, then `antipode_right` twice](R6.md#reader-checklist) | [three: `antipode_left`, then `antipode_right` twice](R7.md#reader-checklist) |
| Role of `f` | — | [moved out of each bubble by the bimonoid laws of `f`](R3.md#reader-checklist) | [changes scalars; removed by `one_hom`, doubled by `mul_hom`](R4.md#reader-checklist) | — | — |

Measurements for the same proofs (lines, positional selectors, timing) are in
[`docs/ProofComparison.md`](../ProofComparison.md). Its §2 lists the same checklist items with
line numbers.
