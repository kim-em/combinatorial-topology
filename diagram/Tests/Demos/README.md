# Judging demos: files for PLAN §11.1 items 1 (Read) and 4 (Edit)

All files are ready. Open the folder `diagram/` in VS Code with the Lean 4 extension, after
`lake exe cache get && LAKE_RESTORE_ARTIFACTS=true lake build Diagram DiagramWidget Tests`
(the InfoView bundle is committed; no Node is needed). Mathlib `3b556f815b81`, Lean `v4.38.0-rc2`.

| File | What it is |
|---|---|
| `R2.lean`, `R3.lean`, `R4.lean`, `R6.lean`, `R7.lean` | the readable scripts (`diagram conventional` blocks); audited, replayed in CI |
| `ReadR3.lean`, `ReadR4.lean`, `ReadR6.lean` | the Mathlib proofs verbatim, with the proof reader panel on (item 1) |
| `EditR3.lean`, `EditR4.lean`, `EditR6.lean` | the saved re-proofs with the editor marker `diagram? […]` before the step to change (item 4) |
| `EditBlockR3.lean` | the R3 script with the marker as a step of a block: the editor inserts block steps |

The click path for Kim (exact lines, what to click and what should appear, and one invalid edit
per proof) is `docs/ClickThrough.md`; `widget/test/protocol.mjs` (part `demos`) checks what it
says the panels show, and the quoted error messages.

Measurements and the reader checklist (crossing direction, each antipode application, the role
of `f` in R4) are in `docs/ProofComparison.md`. Step-by-step walkthroughs of the scripts, readable
without Lean, are in `docs/reader-trial/`.

## Replay without the frontend (item 5)

`cd diagram && ../scripts/replay.sh Tests/Demos/*.lean` elaborates every file in a fresh `lean`
process. Delete the marker line from an `Edit*.lean` file and the proof still replays, since the
marker is a no-op.

## Known gaps

- The editor panel lists only steps that check. A rejected rule (for example swapped antipode
  ports) is left out silently. The explanation comes from Lean when the step is typed (the invalid
  edit of each proof in `docs/ClickThrough.md`).
- A marker written as a tactic inserts layer tactics (`diagram_rw … at i j`, `action_* … at i j`).
  Written as a step of a `diagram conventional` block, the marker inserts block steps instead
  (`lhs apply (HopfObj.antipode_left B)`; `EditBlockR3.lean`, and the harness fixture
  `widget/test/fixtures/BlockR3.lean`).
  Block steps exist for monoidal and bicategory goals only: in an action block (R4) the panel
  offers no step, and the action-mode commands are typed.
