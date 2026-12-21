# U1: the diagram editor after the spike

This round extends U0 (`U0-frontend.md`, which still describes the toolchain, the bundle and the
security model). It covers PLAN §9 ("Reading existing Lean proofs", the structural-visibility
toggle, parallel panes, zoom/pan, slices), §8.3 and §11.1 *Read*/*Edit*. The protocol and the
scene schema are both at **version 2** (`Diagram/Widget/Scene.lean` header).

## 1. What is new

| Feature | Where | How to use it |
|---|---|---|
| **Structural visibility** | `Scene.lean` `literalSub`, `structural?` | Tick **structure**. Each side is then drawn *as written*: associators, unitors and `⊗≫` coherences are thin grey layers, `𝟙_` is a dashed wire and braidings are real crossings, with the front strand drawn over a gap. Atoms map to their canonical layer (`canon?`), so clicks still produce canonical `at i j` steps. |
| **Crossings** | `braid?`, `braidOver?` | `(β_ X Y).hom` and `.inv` keep their strand ids, permuted, in both views. `X` goes in front for `.hom`, and also for `.inv`. |
| **Scalar sub-diagrams** (R4) | `Side.scalars`, `ScalarView` | Each scalar `φ ⊵ₗ d` whose `φ` has at least 2 layers is drawn as the monoidal diagram of `φ` in a dashed box. Clicking inside it gives `action_scalar_rw s [r] at k i j` and `action_scalar_exchange s at k i`. |
| **Named patterns** | `Edit.lean` `patternOcc?`, kind `pattern` | For any selection, if a rule's occurrence (C0 `findOccurrences`) is exactly the selection, the panel offers `diagram_rw s [r]` first (or `… occ n` when there are several occurrences), then the positional form. |
| **Non-contiguous selection** | kind `rewriteSet` | Ctrl/Cmd-click toggles layers, which gives `diagram_rw s [r] at {a, b, c}` and the pattern form. |
| **Region selection** | `layersInRect` | Drag a rectangle on the background. Shift or Ctrl while dragging adds to the selection. |
| **Strand picking** | kind `insert` | Click a wire, or the point where it crosses a boundary. This gives `diagram_insert s [r] at k wire n` for rules whose left side has no layers, such as `← Iso.hom_inv_id (β_ A A)`. |
| **Slide** | kind `slide` | A single selected layer also tries `diagram_slide s at i`. |
| **Template palette** (T0) | `ruleTable`, `paletteEntries`, `lawsForAtoms` | The rule table is the marker rules followed by every registered conventional law. A range on a monoidal side gets T0's checked `paletteRuleTexts`. Other selections get the laws whose index keys occur in the selected atoms. The client still sends only indices. |
| **Proof reader** | `Reader.lean`, `rpcProofSteps`, widget `DiagramReader` | Put `show_panel_widgets [Diagram.Widget.DiagramReader]` in a file. With the cursor in a proof, the panel lists the innermost tactic block and the innermost `calc` chain. Each tactic step shows its goals before and after, from `TacticInfo` in its own metavariable contexts. Each `calc` step shows its relation `a = b`, from the goal of its tactic proof or the expected type of its term proof. Steps whose canonical diagrams agree are marked *structural only*. The reader is read-only, and clicking a step's code jumps to it. |
| **Multi-goal panes** | `Pane` | Every goal is a resizable, scrollable pane, laid out side by side. **all / 1 / 2 …** focuses one goal. |
| **Zoom / pan / slice** | `ViewControls`, `sliceSub` | Zoom with **− / + / 1:1** or Ctrl+wheel. Pan by scrolling, or by Alt-drag or middle-drag. **slice i..j** shows only the selected layers, keeping their numbers, and **show all layers** undoes it. |

| **Bicategory goals** (T1) | `bicategorySide`, `goalMode` | Equations between 2-cells of a bicategory get `mode = "bicategory"`. Their scene uses T1's `Bicat.reify`, with 1-cells as wires. The editor offers the same `diagram_*` vocabulary, elaborated by T1's bicategory tactics: exchange, `rw … at i j`, the named pattern `diagram_rw s [r]`, insert and close. `Tests/Widget/EditsBicat.lean` drives T1's `rightZigzag_idempotent_of_left_triangle` this way. Sets (`at {…}`), `slide`, the literal view and T0's palette are still monoidal-only. |

The marker is exempt from Mathlib's unused-tactic linter.

## 2. Protocol changes (v1 → v2)

- `rpcSuggest` takes `selection: { side, layers, scalar?, boundary?, wire? }` instead of `side, i, j`.
- `EditAction` has the new kinds `rewriteSet`, `pattern`, `slide`, `insert`, `scalarRewrite` and
  `scalarExchange`, with the optional fields `layers?`, `scalar?`, `wire?` and `occ?`.
- `rule` indexes the **rule table** (the marker rules, then the registry laws). The server
  recomputes the table from its own environment and document, so an index can never smuggle in
  code.
- `Scene.registryLaws` counts the laws in the table.
- `rpcProofSteps { protocol, position }` returns `ProofView` (`schema: "diagram.proof"`, version 1).
- `DiagramReader` is a separate `Widget.Module` with the same bundle and a one-line suffix, which
  gives it a distinct hash. The bundle chooses editor or reader from its props: only the editor
  has `marker`.

## 3. Verification (all run on this branch)

1. `LEAN_NUM_THREADS=16 lake build Diagram DiagramWidget Tests` succeeds. `Tests/Widget/Edits.lean`
   adds headless checks for the following:
   - R1's literal view: unit wires, a crossing that keeps its strands, a unitor ending a unit
     wire and associators passing strands;
   - the pattern-first candidates;
   - the T0 law in the palette;
   - a `{1, 2, 4}` set;
   - a strand insert;
   - R4's scalar sub-diagrams and both scalar moves, now planned rather than typed.
2. `npm run check-bundle` passes: the committed bundle equals a fresh build.
3. `node test/protocol.mjs` drives a real `lake serve` and passes:
   - R3, as in U0;
   - **R4 completed entirely through the RPCs**, including the scalar edits, so
     `ReplayR4.lean` no longer has typed lines;
   - the literal views of all five R1 markers;
   - **R3 by named patterns**, which gives `ReplayR3p.lean`, a script with no layer numbers;
   - the **reader on verbatim Mathlib source**. `test/reading.mjs` copies
     `Braided/Basic.lean:272–297` and `Hopf_.lean:85–114` from the pinned Mathlib byte for byte
     under a reader header. The originals are never touched.
     - In R1 the reader finds the 7-step `calc` chain with a literal view for every relation.
       Steps 1, 4 and 7 are structural only.
     - In R3 it finds the 6-step first branch: the `simp only` and five `slice_lhs`, with goals
       before and after each.
4. `node test/browser.mjs` runs the real InfoView 0.11.1 in headless Chromium and clicks through
   the following:
   - R3, as in U0;
   - zoom, region drag, slice, strand picking;
   - R3p by Ctrl-click, byte-identical to `ReplayR3p.lean`;
   - **R4 by clicking, including inside the scalar sub-diagram**, byte-identical to
     `ReplayR4.lean`;
   - R1 with **structure** on (dashed unit wires, structural layers, crossings drawn with gaps);
     clicking a literal atom selects its canonical layer;
   - two goal panes, focusing one, and moves for the second goal;
   - the reader on the R1 copy: 7 steps and 14 diagrams.

   No React errors appear in the console. Screenshots are written to `widget/test/out/`.

## 4. Headless replay

The generated tactics are ordinary tactics, but they come from different modules:

- `diagram_rw … [r]` without `at`, and `… at {…}`, need `Diagram.Tactic.Select` and
  `Diagram.Tactic.Braided`;
- the `action_scalar_*` tactics need `Diagram.Tactic.Action`.

`ReplayR3p.lean` therefore imports `Diagram.Tactic.Select`. Importing `Diagram` brings in all of
them.

## 5. What needs a human in VS Code

Check everything in U0 §5, and in addition:

- the **structure** toggle and crossings in dark and high-contrast themes (the halo uses
  `--vscode-editor-background`);
- `show_panel_widgets [Diagram.Widget.DiagramReader]` in a real file, with the reader following
  the cursor and clicking a step's code jumping to it;
- Ctrl-click on macOS (Cmd);
- Alt-drag panning, Ctrl+wheel zoom, and resizing a pane by its corner, all inside the VS Code
  webview;
- how responsive suggestions feel. A selection now tries the marker rules in both directions,
  the palette laws and the pattern forms, about 2–3 times U0's elaborations. R3 steps stay under
  a second here.

## 6. Still open

- **Structural view of action goals.** The action reifier already shows `αₗ`. Unit wires of `C`
  inside an action are still dropped. Scalar sub-diagrams do have a literal view.
- **Selecting from the literal view** maps only atoms. Structural layers explain themselves
  instead of being selectable. A gesture to insert or cancel a coherence (`monoidal` steps) is
  not in the vocabulary.
- **Strand picking** proposes only marker rules (T0 does not yet produce insertion rules from
  generators). There is no cycling picker for occluded strands.
- **The reader** shows the innermost tactic block and `calc` chain, up to 3 nested sections. It
  does not yet offer a replay-checked replacement of a selected block (PLAN §9.2). `simp` steps
  show only their endpoints, with no per-lemma trace.
- **The `calc` relation** of a step whose proof is a plain term relies on the term's
  `expectedType?`.
- **Bicategory goals** have no literal (structural) view and no region labels. The objects
  between the wires are not drawn yet.
- **No snapshot tokens**, as in U0. Requests are stateless.
