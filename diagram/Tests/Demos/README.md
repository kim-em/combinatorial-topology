# Judging demos: files for PLAN §11.1 items 1 (Read) and 4 (Edit)

All files are ready. Open the folder `diagram/` in VS Code with the Lean 4 extension, after
`lake exe cache get && LAKE_RESTORE_ARTIFACTS=true lake build Diagram DiagramWidget Tests`
(the InfoView bundle is committed; no Node is needed). Mathlib `3b556f815b81`, Lean `v4.38.0-rc2`.

| File | What it is |
|---|---|
| `R1.lean` … `R8.lean`, `BraidedModule.lean`, `AntipodeUnique.lean` | the readable scripts (`diagram conventional` blocks); audited, replayed in CI |
| `ReadR3.lean`, `ReadR4.lean`, `ReadR6.lean`, `ReadR7.lean` | the Mathlib proofs verbatim, with the proof reader panel on (item 1) |
| `EditR3.lean`, `EditR4.lean`, `EditR6.lean` | the saved re-proofs with the editor marker `diagram? […]` before the step to change (item 4) |
| `EditBlockR3.lean`, `EditR7.lean` | the R3 and R7 scripts with the marker as a step of a block: the editor inserts block steps |
| `EditBraidedModule.lean` | the braided module script and the R5 morphism law in one file, with a marker in each |

The click path for Kim (exact lines, what to click and what should appear, and one invalid edit
per proof) is `docs/ClickThrough.md`; `widget/test/protocol.mjs` (part `demos`) checks what it
says the panels show, and the quoted error messages.

Measurements and the reader checklist (crossing direction, each antipode application, the role
of `f` in R4 and in the braided module) are in `docs/ProofComparison.md`. Step-by-step walkthroughs of the scripts, readable
without Lean, are in `docs/reader-trial/`.

## Replay without the frontend (item 5)

`cd diagram && ../scripts/replay.sh Tests/Demos/*.lean` elaborates every file in a fresh `lean`
process. Delete the marker line from an `Edit*.lean` file and the proof still replays, since the
marker is a no-op.

## Known gaps

- The editor panel lists the steps that check, each with an Insert button. A near miss that does
  not check (for example swapped antipode ports, a law that needs a missing instance, an
  insertion rule that does not fit the strand) is listed below them, greyed out with no Insert
  button, with its error code and the reason (``[type/port] `HopfObj.antipode_right B` expects
  port 1 of `𝒮` at wire 2, found wire 1``). The server refuses to insert it.
- A marker written as a tactic inserts layer tactics (`diagram_rw … at i j`, `action_* … at i j`).
  Written as a step of a `diagram conventional` block, the marker inserts block steps instead
  (`lhs apply (HopfObj.antipode_left B)`; `EditBlockR3.lean`, `EditR7.lean`, and the harness
  fixture `widget/test/fixtures/BlockR3.lean`). This works in action blocks too (R4, the braided
  module): the panel offers `exchange f past (t)`, `collect scalars`, `apply r under action`,
  `exchange under action` and `apply r`, each checked as a step of the block
  (`EditBlockR4.lean`, the fixture `BlockR4.lean`).
- Inside a block the panel also offers the block commands of PLAN §8.4, each checked as a step of
  the block: `insert ← r below (t)` / `above (t)` on a strand (R1 and `AntipodeUnique.lean`
  insert an inverse pair or a counit/unit pair this way), `insert_unit above (t) #k` for a unit
  law of the block's template, `fold r` beside each `apply ← r`, `whisker` when a strand passes
  beside every layer, and `side reassociate` (`reassociate action` over an action, as in R4's
  `mul_smul`). The fixture `widget/test/fixtures/BlockR1.lean` rebuilds R1 from the panel alone,
  starting with `insert`. `focus`/`slice` and `convolution inverses around f` (R3's block, with
  its cases `left` and `right`) open nested steps, so the panel does not offer them: they are
  typed.
