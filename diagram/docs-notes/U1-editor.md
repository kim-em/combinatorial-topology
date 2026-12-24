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

| **Bicategory goals** (T1) | `bicategorySide`, `goalMode` | Equations between 2-cells of a bicategory get `mode = "bicategory"`. Their scene uses T1's `Bicat.reify`, with 1-cells as wires. The editor offers the same `diagram_*` vocabulary, elaborated by T1's bicategory tactics: exchange, `rw … at i j`, the named pattern `diagram_rw s [r]`, insert and close. `Tests/Widget/EditsBicat.lean` drives T1's `rightZigzag_idempotent_of_left_triangle` this way. U2 adds sets, the literal view, regions and the palette (§7). (Later, C2: the scene and the tactics now use the shared engine `Diagram.Conventional.reify` and the monoidal elaborators, since there is no separate bicategory backend any more.) |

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

(Updated in U2; see §7.)

- **Inserting or cancelling a coherence** (`monoidal` steps) is not in the vocabulary. Selecting a
  structural layer selects the cut it sits in (§7), and strand picking proposes only marker
  rules: T0 does not yet produce insertion rules from generators.
- **The reader** shows the innermost tactic block and `calc` chain, up to 3 nested sections.
  `simp` steps show only their endpoints, with no per-lemma trace.
- **The `calc` relation** of a step whose proof is a plain term relies on the term's
  `expectedType?`.
- ~~No snapshot tokens.~~ Done in protocol 3 (§9).

## 7. U2: bicategory parity, structure, strand picking, block replacement, cost

| Feature | Where | Notes |
|---|---|---|
| Non-contiguous bicategory selections | `Diagram/Tactic/BicategorySet.lean` (new, additive; later removed by C2, since `Diagram.Tactic.Braided`'s `diagramRwSet` now serves 2-cells), `Edit.lean` | `diagram_rw s [r] at {i, j, …}` for 2-cells. It gathers the layers by `Bicat.exchangeLayers`, then rewrites with `Bicat.rewriteBlock`. Monoidal goals fall through to the monoidal elaborator (`throwUnsupportedSyntax`). `Diagram.lean` imports it. |
| T0 palette on bicategory goals | `lawsForAtoms` | Registered laws are offered by index keys, e.g. `BicatAdjunction.right_triangle`, and checked like any candidate. |
| Slide | — | Does not apply: a bicategory has no braiding. |
| Regions | `numberSub`'s `regions?`, `layoutSide` | The objects between the wires (`regions[k]` has `|boundary k| + 1` entries), drawn as small grey italic labels wherever they change. They also appear in the literal view. |
| Literal view of 2-cells | `literalLayersBicat`, `literalWires₁` | `⊗≫` coherences, whiskers and `𝟙 a` unit wires, as written. A definition such as `rightZigzag` stays one atom, so the view reports that it disagrees with the canonical one. |
| Action literal view | `actionSide`, `actionWiresLit` | Keeps the unit wires `𝟙_ C` of the acting category. `λₗ` is drawn as structure next to `αₗ`. |
| Selecting structural layers | Layer `cut?`/`cutWire?`, `onCut` | Clicking a structural layer of a literal view selects the cut of the canonical diagram it sits in: the strand selection `{boundary: cut, wire: cutWire}`, where `diagram_insert` acts. |
| Strand picker | `strandsNear`, `pickAt` | A click takes every strand within 8 screen pixels, nearest first. Repeated clicks at the same spot cycle through them, and the status line names the strand (`k of n here`). This matters when zoomed out and where strands meet at a node. |
| Replace a block of an existing proof | `Diagram/Widget/Replace.lean`, `rpcReplaceBlock` | See below. |
| Per-selection cost | `parMap`, `SuggestCache` | See below. |

**Block replacement.** The reader's *replace from here* button on a tactic step, or *replace
the chain* on a `calc`, asks for a diagram-tactic script. The script runs from that step to the
end of the block, which must close its goal. The targets are the elaborator's own goals after
each original step. For each target, a breadth-first search tries `diagram_exchange` at every
layer and the named pattern `diagram_rw s [r] (occ n)?` for the step's `rw`/`simp` rules (both
directions; failing that, the rules of the whole block). It stops at 3 moves or 400 runs. A move
is accepted when the side's canonical diagram equals the target's. Structural-only steps are
dropped, and the script ends with `diagram_close`. Only a script that is re-run from scratch on
the starting goal and closes it is returned, together with a versioned `TextDocumentEdit`. The
panel offers *copy* and *apply to this file*. The harnesses apply it only to the downstream
reading copy `test/out/ReadR3.lean`, never to the Mathlib source.

The R3 branch of `HopfObj.hom_antipode` (verbatim Mathlib) takes about 0.3 s and gives
`widget/test/fixtures/ReplaceR3.txt`:
`diagram_exchange lhs at 3 · diagram_rw lhs [← IsComonHom.hom_comul f] · diagram_rw lhs [antipode_left] · diagram_rw lhs [IsComonHom.hom_counit] · diagram_close`.
The two structural steps (`simp only [comp_whiskerRight, …]` and `← tensorHom_def`) are dropped.

The R1 `calc` chain was refused with a reason. Its second step, a bare `simp`, inserts a
`β ≫ β⁻¹` pair, and insertion moves were not searched. (U4, §8: it is now replaced.)

**Cost.** Measured on the R3 goal over the 12 selections of up to 3 layers, on a loaded shared
host:

| | Time |
|---|---|
| U0-style candidates | 520–770 ms |
| U1 | 1030–1560 ms |
| U2, first visit | 700–930 ms |
| U2, repeated | about 30 ms |

Most of U1's extra time went to re-checking `diagram_close` (about 20 ms) for every selection,
the palette, and the pattern lookups. U2 makes three changes:

- **Deduplicated, parallel checks.** Candidates are deduplicated by tactic text before checking.
  The remaining checks and the pattern lookups run in parallel on copies of the state (`parMap`,
  `Core.wrapAsync`).
- **A check cache.** Checks are cached per document version, marker and pretty-printed goal with
  its context (`SuggestCache`): per tactic line, so `diagram_close` is checked once per goal, and
  per selection. Headless tests pass no key and are not cached.
- **No unsound prefilter.** A filter on the rule's atom count was rejected: a rule may match by
  unfolding a definition, as `leftZigzag` does.

### After C2 (#22)

- **`including t` instead of `occ n`.** When a rule has several occurrences, the editor and the
  block replacement now name the selected one with C2's `diagram_rw s [r] including t`. Here `t`
  is a displayed layer that only this occurrence contains. `occ n` is kept only when no such
  layer exists, and for bicategory goals.
  - The server accepts `including t` from a client only when `t` is a layer the side actually
    displays.
  - This is tested in `Tests/Widget/Edits.lean`. The replay fixtures need no change: none of them
    used `occ`.
  - Exchanges stay positional, because C2 has no named exchange. `insert … above/below t` is not
    adopted yet: it acts on all inputs or outputs of a layer, not on a single strand.
- **Checks in RPC requests.** These run with `diagram.auxCoherence` off. C2's auxiliary coherence
  lemmas cannot be added there, because a request's environment only accepts declarations under
  the enclosing declaration's prefix. Without this, every check failed in the server. The headless
  tests did not catch it. The inserted step is elaborated normally in the document.
- **Cost after C2** (same measurement, load average about 130):

| | Time |
|---|---|
| U2, first visit | about 1.0–1.1 s |
| U2, repeated | about 35 ms |
| U0-style serial checks with C2's tactics | about 1.0–1.3 s |

  The R3 branch replacement takes about 0.25 s.

### U2 verification

All of these were run on this branch:

- `lake build Diagram DiagramWidget Tests`;
- the audit;
- `check-imports`;
- `check-bundle`;
- `node test/protocol.mjs`, which adds the `replace` part;
- `node test/browser.mjs`, which adds these checks:
  - selecting a cut;
  - bicategory region labels;
  - the strand picker cycling 1 of 2 → 2 of 2;
  - the bicategory structure view;
  - `{1, 4}` → `diagram_rw lhs [h] at {1, 4}` → `diagram_close`;
  - *replace from here* applied to the R3 reading copy with no errors;
- `scripts/replay.sh`;
- byte-identical `ReplayR3`, `ReplayR3p` and `ReplayR4`.

Headless: `Tests/Widget/EditsBicat.lean` covers regions, the literal view, the set rewrite and
the palette law; `Tests/Widget/Edits.lean` covers the action literal view with `𝟙_ C`.

### Needs a human in VS Code

- Region labels in dark themes.
- The picker's feel at different zoom levels.
- *apply to this file* in a real (copied) Mathlib file: the InfoView applies the edit through
  `applyEdit`.
- Whether the replacement's indentation suits nested `·` blocks.

## 8. U4: insertion moves (first delivery: inverse pairs and units)

| Feature | Where | Notes |
|---|---|---|
| Insertion rules | `Palette.lean` `insertionsAt`, `InsertionRule`, `diagram_insertions s at k` | Every registered law with an empty side, read with that side as source (in its allowed directions), and `← Iso.hom_inv_id e` / `← Iso.inv_hom_id e` for every invertible generator family (`X ≅ Y`, e.g. the braiding). The empty side's ports are unified with a window of the cut's wires; a port may also be the invisible unit `𝟙_ C`, so `β_ X (𝟙_ C)` fits on the single wire `X`. The template's instances are synthesised (or taken from a local instance such as `[ExactPairing X Y]`), and the rule is fully instantiated, so its text does not depend on the placement. |
| Guards | instance synthesis | No inverse without evidence: a merely lax `μ` is not an isomorphism family and `μ_δ`/`δ_μ` need `[F.Monoidal]`. A template guarded by a pivotal class offers nothing in a rigid-only goal. Unit insertions (`η ▷ M ≫ μ` from `MonoidObject.one_mul` read right to left, the lax unit laws) are offered only where their law applies. |
| Editor | `Edit.lean` `insertionTable`, `insertionTexts`, `suggestFor`, `planAction` | At a cut or strand, after the marker's rules: the insertion rules whose window holds the strand, each checked as `diagram_insert s [r] at k wire n`. Their texts extend the rule table for that cut only; an index past the table is resolved by the server from the goal. Protocol and scene stay at version 2. |
| Reader | `Replace.lean` `insertionMovesOn`, `registryRulesFor`, `instantiatedRules` | Per step, the search tiers are: the step's rules; those rules as the original proof instantiated them (read from the proof term, e.g. `braiding_naturality_right X (λ_ (𝟙_ C)).hom`, whose argument is structural and so cannot be matched as a layer); the block's rules; and last the block's rules with the registry's laws on the goal's atoms and at most one insertion. The first two tiers keep R3's replacement unchanged. |

**R1 is replaced.** The reader's *replace the chain* on `braiding_leftUnitor_aux₂` (verbatim
Mathlib) now returns, in about 0.9 s:
`diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0 · diagram_rw lhs [← Templates.BraidedMonoidal.hexagon_forward] · diagram_rw lhs [← braiding_naturality_right X (λ_ (𝟙_ C)).hom] · diagram_rw lhs [Iso.hom_inv_id] · diagram_close`
(`widget/test/fixtures/ReplaceR1.txt`), the same four moves as the hand re-proof
`Tests/Reproofs/R1BraidingLeftUnitor.lean`. The protocol harness applies it to the reading copy and
writes the widget-free `Tests/Widget/InsertReplayR1.lean`, which `scripts/replay.sh` replays.

Tests: `Tests/Widget/Insert.lean` (R1 proposed, previewed and replayed by planned actions; no
inverse for a lax `μ`, `μ_δ`/`δ_μ` for a strong one; a pivotal-style pair only with its class;
units only for a monoid object; an out-of-table index and a misplaced pair refused).

### Second delivery: cup/cap pairs, `rule/unlicensed`, walk-throughs

| Feature | Where | Notes |
|---|---|---|
| Dual partners | `Palette.lean` `dualPartners`, `eachInstanceChoice` | A snake's pairing `ExactPairing X ?Y` (or `?X Y`) is completed by every partner: a local `[ExactPairing X Y]`, the right dual `Xᘁ` and the left dual `ᘁX` (from `[HasRightDual X]`/`[HasLeftDual X]`, so from `[RigidCategory C]`), and `Z` when the strand is `ᘁZ` or `Zᘁ`; the pairing instance is then synthesised. One insertion rule per partner, so a strand `X` of a rigid category gets `snake_right` with `ᘁX` and `snake_left` with `Xᘁ` (each in its two forms). Arguments with a dual are printed in parentheses (`(ᘁX)` is not an application argument otherwise). |
| Cup/cap entry | `Edit.lean` kind `cupcap`, `cupCapRules`, `isCupCapTemplate` | On a strand of a monoidal goal, the insertions that are laws of a template with a `cup` and a `cap` glyph (`RigidPairing`). The candidates for a strand carry kind `cupcap` (rule = index among the strand's pairs); the server plans the matching `diagram_insert`, so the line is the same as the insertion's. Bicategory adjunctions are not offered here. |
| `rule/unlicensed` | `Edit.lean` `cupCapUnlicensed`; panel `data-testid=unlicensed` | A cup/cap pair on a strand without a dual is refused by `planAction` before any edit is planned: ``diagram [rule/unlicensed]: a cup/cap pair on `X` requires a dual of `X`, which `RigidPairing` does not provide here``. The panel shows it under the palette entry and says the source is unchanged. |
| Panel | `diagramPanel.tsx` | *Palette: cup/cap* on a selected strand of a monoidal goal (the first pairing), with the number of pairings found; the pairings are also in the candidate list, tagged *cup/cap*. After insertion the cup and cap use #128's glyphs. |

Browser (`test/browser.mjs`):
- **Snake on `fixtures/Rigid.lean`:** pick the top of `X`, then *cup/cap*. This inserts
  `diagram_insert lhs [← @Templates.RigidPairing.snake_left C _ _ X Y _] at 0 wire 0`, and the four
  layers are drawn cup, cap, cup, cap. Then straighten `1..2` twice with `snake_left` and close.
  With the fixture's `exact h` removed, the file has no errors.
- **R1 by gestures on `fixtures/InsertR1.lean`:** pick the strand below `β`. *cup/cap* is refused
  with `rule/unlicensed`: the version and the text are unchanged. Then insert `β ≫ β⁻¹`, take the
  hexagon pattern, then the naturality marker rule, cancel, and close: five lines, no errors.

Lean: `Tests/Widget/Insert.lean` §Cup/cap (both duals in a rigid category, planned in the candidates'
order; the `Rigid.lean` snake inserted and straightened by planned actions; the unlicensed message
with the goal intact).

Still open:
- The cancellation `Iso.hom_inv_id` of an inserted pair is not offered from the registry, since it
  is not a template law. The R1 fixture lists it in its marker.
- The cup/cap entry inserts the first pairing. The others are separate candidates, not a chooser.
- No rotation or pivotal move is offered: that needs a pivotal template in the `fct` package.

## 9. Snapshot tokens and stale views (protocol 3)

PLAN §9.1 (`open` returns a server-owned snapshot token), §11.2 "Editor integrity" and §11.3
("refuse stale edits, request a new view and preserve the original document").
`Diagram/Widget/Snapshot.lean` has the store, the checks and the coded refusals; the codes and
messages are listed in `docs/Syntax.md` ("Stale views and malformed requests").

| RPC | Request (protocol 3) | Checks |
|---|---|---|
| `rpcScene` | goals, marker, `block?` | payload; marker range holds `diagram?`; the goals sent are the goals of the server's current elaboration at the marker (same metavariables and statements). Returns the scene and its `snapshot` token, which stores the URI, version, marker, `block` and the server's own goal contexts |
| `rpcSuggest` | `snapshot`, `goalIndex`, `selection` | token known, of the editor, of this document and version; goal index in the view |
| `rpcPrepareEdit` | `snapshot`, `docVersion`, `goalIndex`, `action` | as `rpcSuggest`, and the version; the step is checked again; a move on goal `k > 1` is written `on_goal k => tac` |
| `rpcProofSteps` | `position` | payload, position inside the document. Returns the view and its `snapshot` (URI, version, cursor) |
| `rpcReplaceBlock` | `snapshot` (of the reader), `section`, `fromStep` | token known, of the reader, of this document and version |
| `rpcInternalSuggest`, `rpcInternalEdit` | as before | the view token's source stamp: the text up to the end of the block is the text it was elaborated from |
| all | | a payload that does not decode is refused by the handler with `decode/version` (`Payload`), not by the RPC layer |

Tokens are random bytes and a counter, so a restarted server never accepts an old one. The store
keeps 64 tokens per file worker; a token of a newer version drops the goals of the tokens of older
versions of the same document, which are then only refused. A token stays valid across RPC
sessions (a reloaded InfoView) while the document does not change.

The panel sends the token and a goal index only. On `select/stale` or `edit/stale-version` it says
so in its status line and requests a new scene; when the InfoView's goals are themselves stale the
scene is refused and the panel waits for the new goals. The reader does the same for *replace from
here*.

Tests:
- `Tests/Widget/Snapshot.lean` (headless): coded messages, payload decoding (missing fields,
  wrong types, old protocol), the token checks, store invalidation and bound, opaque distinct
  tokens, source stamps, and the `on_goal 2 =>` line replayed on the two-goal fixture.
- `protocol.mjs` part `integrity` (a copy of `fixtures/R3.lean`): two views with two tokens; a
  token used from a new RPC session; a manual deletion of a step mid-script (old token refused for
  moves and edits, the InfoView's old goals refused, the new view follows the edited script); an
  edit after the proof (same goals, new token, old token refused); a stale marker range; 19
  malformed payloads (missing fields, wrong types, negative or out-of-range goal index, old
  protocol, an action outside the vocabulary, layers outside the side, a forged context
  reference, a marker or position outside the document, an editor token at the reader), each
  refused with its code, with the document and its diagnostics unchanged and the server still
  answering.
- `protocol.mjs` part `multi` (a copy of `fixtures/Multi.lean`): one token for two goals, goal 3
  refused, a refused move on goal 2 edits nothing and keeps the token valid, a move on goal 2 is
  inserted as `on_goal 2 => …` and leaves goal 1 unchanged.
- `protocol.mjs` parts `r3`, `replace`, `view`, `iedit`: every refusal is now checked to be
  coded; an old reader token, an unknown token, the internal view after an edit above its block.
- `browser.mjs`: after the stale refusal in R3 the panel shows a new token without editing the
  source; on `Multi.lean`, **Insert** on goal 2 writes the `on_goal 2` line, with no errors.

The remaining items of the §11.2 *Editor integrity* row are covered in §10.

## 10. Cancellation, read-only files, labels, reduced motion and the WebGL fallback

PLAN §11.2 *Editor integrity* ("duplicate names, long Unicode, … cancellation, … read-only,
reduced motion, software fallback") and the performance gate "cancellation feedback within
200 ms". The protocol stays at version 3 and the scene schema at version 2: the new fields are
optional. No new error code: cancellation uses `limit/cancelled` and a read-only file
`edit/out-of-range` (`docs/Syntax.md`, "Cancelled requests and read-only documents").

**Cancellation** (`widget/src/inflight.ts`). A request is superseded when the user acts again
before its answer arrives:

| Event | Cancels | Where |
|---|---|---|
| a click on the diagram (a new selection or strand pick) | the check of moves and the insertion in flight | editor |
| another **Insert**, **Undo** or cup/cap | the insertion or undo in flight | editor |
| a move of the cursor (`changedCursorLocation`, other than to the request's position) | the insertion or undo in flight | editor |
| an edit of the document (`didChange` of its URI) | every request of the panel | editor, reader, internal editor |
| a new search (**replace from here**), a new pick | the search, the insertion in flight | reader, internal editor |
| the panel closes (the cursor left the marker) | every request, without a message | all |

The panel shows the cancellation in the same event handler, on a line of its own under the status
line (`data-testid=cancelled`), as `diagram [limit/cancelled]: <request> was cancelled (<reason>);
its answer is ignored and nothing was edited`. When the answer arrives it is dropped
(`Inflight.settle`), so a late list of moves is never shown and a late edit is never applied. An
edit that has been handed to the editor is committed: its own `didChange` cancels nothing. Lean's
RPC cannot cancel a call from the client, so the server still computes the answer. Besides,
`rpcSuggest`, `rpcPrepareEdit`, `rpcReplaceBlock` and `rpcInternalEdit` refuse with
`limit/cancelled` an answer computed while the document changed (`checkNotEdited`, from the
request's `cancelTk.wasCancelledByEdit`); the panel then requests a new view. A cursor move cancels
an insertion only if the cursor leaves the position the insertion was requested from (the
ticket's `at`, read from the editor's cursor when the request is made, not from the panel's
`pos`, which the InfoView updates later).

**Equal views are kept.** The InfoView hands the panel new but equal goals after every move of the
cursor and while the file is elaborated, and the panel asks for its scene again each time. An
answer equal to the shown scene except for its token (the same document version, goals, marker and
kind) keeps the shown scene, with its selection and checked moves: the moves are not checked again
and the **Insert** buttons stay. The shown token is for the same version, so it is still valid; if
the store has dropped it, the refusal (`select/stale`) asks for a new view, and that one replaces
the shown scene. The panel's `data-doc-version` is the version of the shown scene.

**Measured feedback latency** (`browser.mjs`, section "Cancellation of superseded requests"; real
InfoView 0.11 in headless Chromium against `lake serve`, on the shared 192-core development host,
written to `widget/test/out/cancel-latency.json`). Each run clicks **Insert**, waits until the
panel shows the request in flight (`data-busy`), and then supersedes it. The harness holds the
answer of the insertion until the cancellation has been shown, so the request is still in flight
however fast the server is; the timing is unaffected. `THROTTLE=6 node test/browser.mjs` slows the
page's CPU 6-fold (Chromium's DevTools throttling), like a slow CI runner. The time runs from the triggering event in the page (the
click, or the InfoView's `changedCursorLocation` / `sentClientNotification` call) to the DOM
showing `limit/cancelled` ("DOM"), and to the next animation frame after that ("painted"). The
editor's own IPC to the InfoView is not included.

| Trigger | Runs | DOM p50 / p95 | Painted p50 / p95 / max |
|---|---|---|---|
| click on another layer | 10 | 1.4 / 2.6 ms | 14.8 / 16.6 / 16.6 ms |
| cursor moved inside the marker | 30 | 1.4 / 1.9 ms | 3.1 / 15.9 / 16.0 ms |
| edit of the document | 5 | 1.1 / 1.2 ms | 5.7 / 15.1 / 15.1 ms |

With `THROTTLE=6`, five consecutive full runs passed, the worst painted p95 being 65.8 ms. The harness fails if any p95 (painted) reaches 200 ms. In every run the late answer arrives and
is dropped (`data-discarded`), with no edit and the source unchanged. A run where the cursor
leaves the marker closes the panel; the late answer is dropped too (logged with `console.debug`).

**Read-only documents.** `readOnlyReason?` (`Snapshot.lean`) opens the document's file with
`O_RDWR` (no creation, no truncation) and closes it. A permission error or a read-only file system
makes the document read-only; a document that is not a `file:` URI, or whose file does not exist,
is left to the editor. The scene, the proof view and the internal editor's moves carry
`readOnly`. The panel then shows **Edits are unavailable: …** before any click; moves are still
checked, shown and can be copied; **Insert**, **Undo**, cup/cap, the internal moves and the
reader's **apply to this file** are disabled; and the server refuses `rpcPrepareEdit`,
`rpcPrepareUndo` and `rpcInternalEdit` with `edit/out-of-range`. The reader's replacement comes
without an edit. The check is made for each view, so a file made writable again offers edits in
its next view.

**Duplicate names and long Unicode labels** (`widget/test/fixtures/Labels.lean`,
`Tests/Widget/Labels.lean`, `Tests/Widget/ReplayLabels.lean`). `e (X := A)` and `e (X := B)` are
both displayed `e`. The scene keeps them as two layers with the same label. The moves name the
occurrence (`diagram_rw lhs [he] occ 2`) or the layers (`at 3 3`), never the shared displayed term
(no `including e`); `hA`, which fits only the first, is refused on the second with
`select/no-match`; and each move rewrites the occurrence that was selected. A 42-character name
with 9 characters outside the BMP, a morphism named `«逆向きの射»` and a rule named `«長い名前🙂»` are
carried whole. The panel measures labels in columns (`labelColumns`: graphemes, two columns for a
wide character, none for a mark), not in UTF-16 units. It draws a label longer than 24 columns
shortened at a grapheme boundary with `…` (`fitLabel`; wire labels at 16), and keeps the whole
label in the tooltip, the accessible name and the layer list. The browser harness checks that
every label fits its box, that each box lies inside the diagram, and that the shortened label
splits no surrogate pair. The line with the CJK and emoji rule name is inserted, read back at its
UTF-16 range and undone exactly. Internal signatures cannot declare a name twice
(`decode/duplicate-name`, `Tests/Internal/Rejection.lean`).

**Reduced motion.** Under `prefers-reduced-motion: reduce` (followed live, `useReducedMotion`)
the movie plays at most one frame per second, whatever the speed setting, and says so; stepping
and the slider are unchanged. Nothing else in the panels moves by itself: there are no CSS
animations or transitions, and the harness checks `document.getAnimations()`. Measured: at the
4× setting, 15 frame changes in 4 s normally and 3 under reduced motion.

**Software rendering and the WebGL fallback** (`view3d.tsx`). Headless Chromium draws the 3D view
with SwiftShader, a software WebGL2 (the harness logs the renderer: "ANGLE (Google, Vulkan 1.3.0
(SwiftShader Device (Subzero))…)"), and the picks through the id buffer work there. With no
WebGL2, or with shaders that do not compile, the SVG frames are shown with the reason. A lost
context used to be final: the canvas was unmounted with the fallback, so a restored context was
never seen. Now the canvas stays mounted, hidden, and a restored context is drawn and picked
again. The harness tests all four cases.

Tests:
- `Tests/Widget/Labels.lean` (headless): the scene, the moves and their replay for the duplicate
  names; the long labels and the rule name; the UTF-16 range of an inserted line and its undo.
- `protocol.mjs` parts `labels` (writes `ReplayLabels.lean`, and checks `labelColumns` and
  `fitLabel`), `readonly` (a copy of `R3.lean` and of `InternalEdit.lean` without write
  permission; skipped for a user that can write such a file anyway), and `cancel` (an edit and
  a check of moves overtaken by `didChange`: `limit/cancelled`).
- `browser.mjs`: the cancellation runs and their latencies, the closed panel, the read-only file,
  `Labels.lean` clicked to its replay, reduced motion in the movie, and the WebGL renderer, a
  restored context and shaders that do not compile.

Still needs a human in VS Code: a read-only editor that VS Code marks read-only for reasons the
file system does not show (`files.readonlyInclude`, a read-only virtual file system). The server
cannot see these; VS Code still refuses the edit, and the panel shows that refusal.

