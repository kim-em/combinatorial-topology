# U0: editor spike and frontend toolchain

Pin: Lean v4.38.0-rc2, Mathlib `3b556f815b81`, ProofWidgets `1e8995752` (inherited from Mathlib).

## 1. What the spike does

Write `diagram? [rule₀, rule₁, …]` as a tactic step. While the cursor is on that line, the
InfoView shows the **Diagram editor** panel.

1. The panel renders each goal as an SVG string diagram (left side `=` right side). The scene comes
   from C0's reifiers: `Diagram.Conventional.reify` for monoidal goals and
   `Diagram.Tactic.Action.reifyA` for goals over a `MonoidalLeftAction`.
2. Click a layer to select it. Shift-click extends the selection to a range `i..j`.
3. The server proposes **checked** steps for the selection. It tries the exchange, every palette
   rule in both directions, `collect` (action mode only) and close. It elaborates each one against
   the goal in saved/restored state, then shows the resulting goal for each step that succeeds.
4. **Insert** writes one tactic line before the marker, such as `diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3`.
   The cursor follows the marker, so the panel moves on to the new goal. **Undo last step** removes
   that line, but only if the line is still exactly as inserted. The editor's own Ctrl+Z also works,
   because the change is an ordinary workspace edit.
5. The close candidate (`diagram_close` / `action_close`) *replaces* the marker. What remains is a
   plain Lean proof that replays without the widget.

The R1 intermediate goals (`calc` steps of `braiding_leftUnitor_aux₂`), the R3 branches and the R4
`mul_smul` action strand all render. R3 (left branch) and R4 (`mul_smul`) have been built
end-to-end by clicking (§4).

Files:

| Path | Content |
|---|---|
| `Diagram/Widget/Scene.lean` | Scene schema `diagram.scene` v1, built from C0's `LDiagram`/`ALayer` |
| `Diagram/Widget/Edit.lean` | Closed `EditAction` vocabulary, conversion to a tactic line, checking, `diagram?` marker, UTF-16 text edits, undo |
| `Diagram/Widget/Panel.lean` | RPC methods and the `DiagramPanel` widget module (`include_str` of the bundle) |
| `widget/src/scene.ts` | Client copy of the schema, validation, deterministic layered layout |
| `widget/src/diagramPanel.tsx` | React panel |
| `widget/dist/diagramPanel.js` | **Committed** bundle (generated) |
| `widget/test/{lsp,protocol,browser}.mjs` | LSP client, protocol harness, real-InfoView browser harness |
| `widget/test/fixtures/R{1,3,4}.lean` | Documents that the harnesses open and edit |
| `Tests/Widget/Edits.lean` | Headless Lean tests of the scene builder and edit planner |
| `Tests/Widget/ReplayR{3,4}.lean` | Generated replay files: the result of the clicked sessions, built by `lake build` |

## 2. Frontend toolchain decision

**Bundler.** We use `esbuild` (pinned to exactly `0.28.2`) to produce one ES module. `tsc --noEmit`
typechecks with `strict`. `widget/build.mjs` is the whole build. It uses no Rollup config and no
chunking, because the InfoView loads one module per widget.

**One React.** The bundle marks `react`, `react-dom`, `react/jsx-runtime` and
`@leanprover/infoview` as **external**. Its only imports are these bare specifiers. The InfoView
resolves them through its import map (`@leanprover/infoview/loader`) to its own copies, so the
page holds one React instance. A bundled second copy would break hooks (`useContext(EditorContext)`,
`useRpcSession`). ProofWidgets does the same (its `rollup.config.js` `external`). React and the
InfoView package are `devDependencies` only, for types and for the browser harness. The harness
checks for React hook errors in the page console.

**Shipping without Node.** `widget/dist/diagramPanel.js` is committed. `Diagram.Widget.DiagramPanel`
embeds it with `include_str`, so it lives in the `.olean`. Downstream users and CI that only build
Lean need neither Node nor npm nor network access. Lake does not run npm at any point.

**Lake integration.** `lakefile.toml` declares the bundle as `[[input_file]] diagramPanelJs`. It is
a `needs` of a dedicated `[[lean_lib]] DiagramWidget`, which owns `Diagram.Widget.*`: Lake assigns a
module to the *last* matching library. As a result, a new bundle rebuilds only the widget modules
and never C0's or K0's modules (verified by mutating the bundle). The library keeps
`lakefile.toml` (I0's file). Running npm *from* Lake would need a `lakefile.lean` target. If that is
wanted, ask I0 for a `widgetJs` target that runs `npm ci && npm run build` in `widget/`. It must not
be a `needs` of any library, so consumers never trigger it.

**Why not copy ProofWidgets' Lake/npm setup.** ProofWidgets runs `npm clean-install && npm run build`
from `lakefile.lean`, gated by a `buildUnlessUpToDate` on the committed `widget/js/lake.trace`.
Downstream users skip npm only because that committed trace happens to match. It is fragile across
Lake trace-format changes, and it needs a Lean lakefile. A committed bundle with a drift check gives
the same "no Node downstream" guarantee more simply.

**Drift check.** `npm run check-bundle` rebuilds in memory and fails if the committed bundle
differs. The build is reproducible because `package-lock.json` is committed, esbuild is pinned
exactly and minification is off. CI should run `npm ci && npm run check-bundle` whenever
`widget/src` changes.

**ProofWidgets coupling.** The Lean side uses only core `Lean.Widget` (`savePanelWidgetInfo`,
`Widget.Module`, `@[server_rpc_method]`) and needs no ProofWidgets Lean API. The JS side uses only
`useRpcSession`, `EditorContext` (`api.applyEdit`, `api.copyToClipboard`, `revealLocation`) and the
`PanelWidgetProps` type from `@leanprover/infoview`. The type dependency is pinned to `~0.11.0`, the
same range as ProofWidgets `1e8995752` (the revision Mathlib pins). At runtime the user's VS Code
extension supplies whatever InfoView it ships. The harness passes against both **0.11.1** and the
current **0.15.0** (`INFOVIEW_DIST=…`).

On a Mathlib bump:

1. Read ProofWidgets' `widget/package.json` at the new pin.
2. Align the `@leanprover/infoview` range.
3. Re-run `npm run test`.

Nothing else is coupled to the ProofWidgets revision.

## 3. Protocol

All requests carry `protocol: 1`, and the server refuses any other value. The scene carries
`schema: "diagram.scene"` and `version: 1`, which the client validates before rendering.

**Scene structure.**

- Each scene has a list of goals. A goal has `mode`, `goal` (pretty-printed), `fingerprint` and two
  sides.
- A side has `wires` (`id`, `label`, `sort` C/D), `boundaries` (wire ids between consecutive layers)
  and `layers`.
- A layer has `index`, `label`, `term`, `kind` (atom/scalar/structural), `left`, `inputs` and
  `outputs`.

Layer `index` equals the `k` that is written in the generated tactic. This is C0's canonical-display
invariant. Wire ids are strand identities, so a strand keeps its id across the layers it passes.
The full specification is in the `Scene.lean` header.

| RPC | Checks | Result |
|---|---|---|
| `Diagram.Widget.rpcScene` | protocol | scene, palette (re-read from the server's copy of the marker), `docVersion` |
| `Diagram.Widget.rpcSuggest` | protocol, fingerprint | checked candidates with after-scenes |
| `Diagram.Widget.rpcPrepareEdit` | protocol, **document version**, fingerprint, marker range still holds `diagram?` and only spaces precede it, action in vocabulary, palette index, **step elaborates** | versioned `TextDocumentEdit`, `newSelection`, undo token |
| `Diagram.Widget.rpcPrepareUndo` | protocol, document still holds exactly the inserted text | versioned deleting edit |

Security properties:

- The client never sends code. Rules are palette *indices*, and the server reads the palette from
  its own copy of the document.
- No `Expr` or metavariable leaves the server; the scene contains only strings and numbers.
- React escapes all labels. The panel uses no `innerHTML` and loads no remote assets.

Text edits use UTF-16 columns, keep the document's line ending (CRLF documents stay CRLF) and
refuse positions inside a surrogate pair.

## 4. Verification

Run all of these from `diagram/`.

1. **Lean tests** (`LEAN_NUM_THREADS=16 lake build Tests.Widget.Edits`) cover:
   - the scene of the R3 left branch (labels, boundaries, incidence) and the R4 action scene (the
     D-strand is rightmost, `αₗ` keeps its strands);
   - candidates for a selection, and the after-scene of a candidate;
   - refusals: a dependent exchange, a bad palette index, an unknown kind or side, and a close that
     leaves goals;
   - the whole R3 left branch and the R4 `mul_smul` proof driven only by planned actions;
   - UTF-16 (emoji, Greek), CRLF, indentation, out-of-range and mid-surrogate positions;
   - undo round-trip and undo refusal, and palette parsing.
   A mutation run confirmed that the guards fail when an expectation changes.
2. **Protocol harness** (`cd widget && npm ci && node test/protocol.mjs`, about 20 s) drives a real
   `lake serve` through the same calls the InfoView makes: `Lean.Widget.getWidgets`,
   `getInteractiveGoals` and then our RPCs. It applies each returned edit and sends `didChange`.
   It checks:
   - that the server refuses a stale document version (the user typed after the scene was
     computed), protocol 99, a changed fingerprint, a dependent exchange, palette index 9 and a
     marker range without the marker, and that the source is untouched after each refusal;
   - server undo, which restores the text byte for byte, and its refusal after a manual edit of
     the inserted line;
   - the full R3 and R4 sessions, with two ordinary typed lines inside R4;
   - the scenes of all five R1 `calc`-step markers.
   The edited documents must equal `Tests/Widget/ReplayR3.lean` and `ReplayR4.lean`, and those
   files elaborate without errors. `--update` regenerates the replay files.
3. **Headless replay** (`lake build Tests.Widget.ReplayR3 Tests.Widget.ReplayR4`) builds the
   generated files with no `Diagram.Widget` import, no `diagram?` and no frontend. Each file checks
   `#print axioms` to be `[propext, Classical.choice, Quot.sound]`.
4. **Browser harness** (`node test/browser.mjs`, about 20 s) loads the **real InfoView**
   (`@leanprover/infoview` `loadRenderInfoview`, with the same import-map mechanism as VS Code) in
   headless Chromium, connected to a real `lake serve`. The harness plays the editor: it owns the
   text, refuses version-mismatched `applyEdit`s as VS Code does, and moves the cursor on
   `showDocument`. Every network request other than the harness page is blocked. The test then
   **clicks** the SVG nodes and the Insert, Undo and close buttons:
   - It completes R3. The result is byte-identical to `ReplayR3.lean`.
   - Undo works, and the panel follows the marker to each new goal.
   - Typing after the scene was computed makes the server refuse the click, and the source stays
     unchanged.
   - It renders R4 and inserts its first step, and renders an R1 intermediate goal.
   - The page console shows no React errors.
   It passes with InfoView 0.11.1 and 0.15.0. Screenshots go to `widget/test/out/` (gitignored).
   The browser comes from `CHROME=` or the Playwright cache; the harness installs no system
   packages.
5. **No-Node downstream.** A fresh Lake project in `/var/tmp` required `diagram` by path. With Node
   removed from `PATH`, it ran `lake exe cache get && lake build` and evaluated the embedded bundle
   from the `.olean`.

## 5. What still needs a human in VS Code

- Open `widget/test/fixtures/R3.lean` in VS Code (vscode-lean4) with the cursor on `diagram?`.
  Check that the panel appears under the goal and renders, then click through
  `exchange 3 → rw 1..3 → 2..4 → 1..2 → close`.
- In VS Code itself, check:
  - that `applyEdit` respects the version, and that the cursor jump (`revealLocation`) keeps the
    panel visible;
  - native Ctrl+Z and Ctrl+Shift+Z across inserted steps;
  - dark, light and high-contrast themes (colours are fixed and only label text uses
    `--vscode-editor-foreground`);
  - keyboard selection (Tab, Enter, Shift+Enter);
  - a read-only file (the edit should fail visibly and the source should stay intact);
  - a server restart while the panel is open.
- Test a fresh `lake new` project that requires this repository by git on a machine without
  Node. The `/var/tmp` check above used a path dependency.
- Check that the panel feels responsive. Suggestions run up to 2·|palette|+3 elaborations per
  selection, and each R3 step takes well under a second here.

## 6. Limitations and next steps

- **Selection.** Selection is by layer range, matching C0's tactic vocabulary. No named patterns
  exist yet, and the layout cannot pick a single strand.
- **Inside scalars.** Edits inside a scalar region (`action_scalar_rw/exchange … at k i j`) are not
  in the vocabulary, so the user types them (R4). The scene shows a scalar `(μ ≫ f) ⊵ₗ M` as one
  coupon. The next step is to show it as a nested sub-diagram.
- **Structural morphisms.** Unitors and associators of monoidal goals are invisible: C0's normal
  form forgets them, and unit wires disappear. In the R1 scenes this makes `β_ X (𝟙_ C)` a 1→1 box.
  A structural-visibility toggle needs provenance from C1.
- **Rule palette.** The palette is the marker's rule list; T0 is to supply it from the signature.
  Rules with `←` must be tried by the server (it tries both directions). A palette entry cannot
  itself contain `←`.
- **Single-pane view.** There are no `inspect`, `slice`, zoom or pan and no multi-goal parallel
  panes. Snapshot tokens are absent too, because each request is recomputed from the goals the
  InfoView passes, which is stateless and survives server restarts. The goal fingerprint is a hash
  of the pretty-printed target, not of the local context.
- **Picking prototype.** The "native indexed picking" prototype was not started. The SVG nodes
  carry `data-layer` and `data-side`, and the scene carries stable wire ids, which is the input an
  indexed picker would use.
