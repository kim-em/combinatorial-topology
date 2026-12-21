# Classroom-scale reader trial (M4): facilitator guide

**Status: needs Kim.** Everything a session needs is prepared here. The trial itself needs
people: recruiting the readers, getting their consent, and running the sessions.

PLAN §11.1 item 6 asks for a reader checklist that identifies three things: the crossing
direction, each antipode application, and the role of `f` in the module proof. PLAN §11.3
requires an independent reader to explain the result from the UI before release. This trial
tests both, with readers who did not write the proofs.

## Files

| File | For | Content |
|---|---|---|
| `README.md` (this file) | facilitator | setup, protocol, what to record |
| `participant.md` | readers | instructions and the questions (no answers) |
| `rubric.md` | facilitator | scoring, per question and overall |
| `answer-key.md` | facilitator only | expected answers, with the UI evidence for each |
| `../../diagram/Tests/ReaderTrial/Trial.lean` | readers | the trial file: three proofs with their comments removed and the reader panel enabled |

CI builds the trial file (it is a `Tests` module). Its proofs are copies of the R6 and R4
re-proofs, so the answers do not depend on later edits to those files.

## Readers

- **Number:** 3 to 6 readers, run one at a time.
- **Background:** they have seen monoidal categories, string diagrams and Hopf monoids (for
  example in a graduate course), and can read Lean statements. They need not use Lean
  regularly.
- **Independence:** readers must not be authors of this repository and must not have seen the
  re-proofs with their comments (`Tests/Reproofs/R6MulAntipode.lean`,
  `Tests/Reproofs/R4ScalarRestriction.lean`).
- **Consent:** get consent before the session for notes and, if used, screen recording. Store
  results anonymised (`reader-1`, `reader-2`, …).

## Setup (once per machine, about 20 minutes)

1. Install VS Code with the Lean 4 extension, and clone the repository.
2. Run `cd diagram && lake exe cache get && lake build Tests.ReaderTrial.Trial`.
3. Open `diagram/Tests/ReaderTrial/Trial.lean`. Put the cursor inside `part1` and check that the
   InfoView shows the **Diagram reader** panel, with one entry per tactic step and diagrams
   before and after each step.
4. Close every other file. The reader should not have the re-proof sources open.

## Session protocol (40 to 50 minutes)

1. **Intro (5 min).** Read the first section of `participant.md` aloud. Show the panel once on
   `part2a`, step 1 only: where a step is listed, how to see the diagrams before and after, and
   the *structure* toggle. Do not explain any mathematics.
2. **Part 1 (20 min)** and **Part 2 (15 min).** The reader answers the questions in
   `participant.md` aloud and points at the panel. Write down:
   - the answer;
   - what they pointed at (panel, diagram, layer label, or the Lean source text);
   - any help you gave.

   Give no hints for the first 3 minutes of a question. After that, the only allowed hint is
   "look at the step's before and after diagrams". Record each hint.
3. **Debrief (5 min).** Ask:
   - "Which step was hardest to read, and why?"
   - "Was there anything the diagrams showed that the Lean text did not, or the other way
     round?"

## What to record

For each reader, fill in a copy of the sheet below. Return the sheets anonymised as
`docs/reader-trial/results/reader-N.md`, or send them to the M4 lane, which will summarise
them against `rubric.md`.

```
reader: reader-N         date:            facilitator:
background (one line):
Q   answer (short)   evidence (panel/diagram/source)   hints   minutes   score (rubric)
1.1
1.2
1.3
1.4
2.1
2.2
2.3
debrief:
```

## Pass criterion

The trial passes when, for every PLAN checklist item, at least two thirds of the readers score
it 2 (correct, from the UI, without a hint). The items are:

- crossing direction: Q1.1;
- each antipode application: Q1.2 and Q1.3;
- the role of `f`: Q2.1 and Q2.2.

Any item that fails is a UI finding to fix before release (PLAN §11.3). The scores are not a
judgement of the readers.
