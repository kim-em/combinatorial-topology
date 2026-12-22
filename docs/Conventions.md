# Conventions (frozen at M0)

Owner: I0 (integration). This file freezes the conventions of PLAN §2.2 and the shared
interfaces that C0, T0, U0, K0, R0 and B0 build against. Change it only through an interface
request (PLAN §10.1): a short note with an example, the smallest proposed change, and the
affected packets. Until a request is merged here, code follows this text.

Terms in **bold** are reserved names: use them in identifiers, result types, UI strings and
error messages with exactly this meaning.

## 1. Package boundaries, pins and caches

| Package | Requires | Holds |
|---|---|---|
| `diagram/` | Mathlib only | `Diagram.Core`, `Theory` (incl. `Theory.Comparison`), `Conventional`, `Tactic`, `Widget`; `Tests/` |
| `fct/` | `diagram` (path), Tau Ceti (git) | `FCT.*`, `DiagramTauCeti.*` |

- **One-pin gate.** Both packages pin Lean `v4.38.0-rc2` and Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, the revision Tau Ceti `main` requires at the pinned
  Tau Ceti commit (`fct/lakefile.toml`). Every package shared by the two manifests has the same
  revision. A pin move follows Tau Ceti and updates both manifests in one PR.
- `diagram` never depends on, or imports, `TauCeti`, `FCT` or Tau Ceti's `DocRoles`.
- The Tau Ceti adapter library in `fct/` is `DiagramTauCeti` (`fct/DiagramTauCeti/`), not
  `Diagram.TauCeti`: Lake resolves every `Diagram.*` module to the `diagram` package.
- No build depends on the reference clones: Wei's truss-transfer-thesis (`Truss`),
  qinz1yang/differential-geometry (`DifferentialGeometry`), homotopy.io / homotopy-rs /
  homotopy-core, or anything under `../repos/`.
- Both rules are enforced in CI by `scripts/check-imports.py` (lakefiles, manifests, source
  imports) and `scripts/Audit.lean` (compiled transitive import closure).
- **Caches.** `diagram`: `lake exe cache get` (Mathlib). `fct`: `lake exe cache get`, then
  `lake cache get --package=TauCeti --service=TauCetiProject-TauCeti-shared --max-revs=1 --mappings-only`
  and build with `LAKE_ARTIFACT_CACHE=true`, so only the Tau Ceti modules we import are
  downloaded. With the artifact cache on, Lake may leave reused `.olean`s only in the cache;
  set `LAKE_RESTORE_ARTIFACTS=true` on the build before running `scripts/Audit.lean`, which
  imports from `.lake/build`. The service is Tau Ceti's anonymous *shared* channel
  (`cache.taucetiproject.org`); Tau Ceti's default *trusted* channel only holds `main-YYYY-MM-DD`
  and toolchain-tag snapshots, none of which is on our toolchain yet. When a trusted snapshot
  exists on the pinned toolchain and Mathlib, prefer pinning it and drop `--service`.
- Build only the targets you changed. Lake has no `-j`; cap parallelism with `LEAN_NUM_THREADS`.
- **Headless replay (PLAN §11.1 item 5)** is `lake lean <file>`, run from the package
  directory, or `scripts/replay.sh <files>` (which wraps it, rejects `sorry` and uses a private
  `TMPDIR`). `lake lean` builds only the file's imports and runs a fresh `lean` with their
  artifact locations, so it also works with the shared artifact cache. Do **not** use bare
  `lake env lean <file>`: with `LAKE_ARTIFACT_CACHE=true` reused modules have no `.olean` under
  `.lake/build` and the import fails ("object file … does not exist"). If `lake env lean` is
  required (e.g. to time `lean` alone), first run
  `LAKE_RESTORE_ARTIFACTS=true lake build <imported modules>`. CI replays every
  `Tests/Reproofs/*.lean` and `Tests/Fixtures/*.lean` this way.

## 2. Module system

**Decision: `diagram` and `fct` library code uses the Lean module system**, as Mathlib and Tau
Ceti do.

- Every file under `diagram/Diagram/` and `fct/FCT/` and `fct/DiagramTauCeti/` (and the
  library roots `Diagram.lean`, `FCT.lean`, `DiagramTauCeti.lean`) starts with `module`.
  CI rejects a non-module library file (`Audit.lean --modules`), except the files listed in
  `scripts/module-system-pending.txt`. That list holds only files that cannot be modules yet,
  each with its reason (currently two Tau Ceti examples that need unexposed Tau Ceti
  definitions, and the `DiagramTauCeti` root that imports them); it may only shrink, and CI
  fails if a listed file has been converted or removed without updating it. A module cannot
  import a non-module, so convert leaves first and the root last.
- Lake's warning "imports … which is designed for use with the module system; consider adding
  `module`" on a non-module file is this decision's to-do list, not noise.
- Use `public import` for imports the public interface needs, plain `import` otherwise. Put
  mathematical declarations in `public section` unless they are implementation details.
- Mark `@[expose]` on definitions whose bodies downstream code must unfold (finite codes,
  decision procedures checked by `decide`/kernel reduction, defeq-sensitive denotations).
- Metaprograms: helper functions used by `elab`/`macro`/`simproc` are `meta def`; imports used
  only at elaboration time are `meta import` (`public meta import` when a downstream module's
  meta code also needs them). Widget registration stays in its own module (PLAN §5.1).
- `Tests/` files may be non-modules (they are leaves, and R0's benchmark copies follow the
  shape of their Mathlib originals). Non-module files may import modules, not conversely.

Rationale: Mathlib and Tau Ceti are modules, every upstreaming target requires it, Tau Ceti
rejects non-module files, and private-by-default bodies keep downstream rebuilds small.
Converting later would touch every file and every `@[expose]`/`meta` decision at once.

## 3. Proof vocabulary and axioms

- **proved**: a theorem with a kernel-checked term whose axioms are among `propext`,
  `Classical.choice`, `Quot.sound`. Nothing else is called proved. No `sorry`, `native_decide`,
  `axiom`, or `implemented_by` substitutes in proof-relevant code. CI checks every declaration
  of `Diagram.*`, `Tests.*` and `FCT.*` with `scripts/Audit.lean`.
- An algorithm reports exactly one **outcome**:
  - **witness**: a checked proof of the judgment asked for;
  - **refutation**: a checked proof of its negation, only for a decidable predicate;
  - **inconclusive** with a reason: `unsupported`, `ambiguous`, `cutoff`, `cancelled`.
  An inconclusive outcome is never reported or displayed as a negative answer.
- An **error** (§7) is distinct from a refutation: it says the input, selection or request was
  invalid, not that a mathematical statement is false.

## 4. Entrance paths, intervals and zigzags

- **Entrance arrows go from generic to special.** In a cell poset an arrow goes from a cell to
  its face. We encode `x → y` as `x ≤ y`. The closure of a cell is its **upper** set (the cell
  and its faces); the index topology has **downward-closed** opens (the open star of `y` is
  `Set.Iic y`). Face-inclusion or exit-path conventions (special to generic) are reached only
  by an explicit `OrderDual`/`Opposite` (`op`), never by silently reversing `≤`.
- **Zigzags.** A length-`k` open zigzag has `k` singular heights `Fin k` and `k + 1` regular
  heights `Fin (k + 1)`. Regular `i` and `i + 1` map into singular `i` (cospan
  `r i → s i ← r (i+1)`). Length `0` is allowed: one regular interval, no singular height. Its
  closed counterpart (the single point) is a different object and has its own constructor.
  Finite ordinals include the empty one (`Fin 0`).
- Internal heights are **0-based** `Fin` values tagged regular or singular (`Height`), with
  source at regular height `0` and target at regular height `k`.
- DD/HRV endpoint conditions are explicit hypotheses or fields, never implicit. Heidemann's
  conventions (different arrows, allowed bordisms) appear only behind an explicit conversion.
- The required conversion test: the signed interval with one cut, and the triangle. Every
  conversion between conventions is tested on both (§10 fixture).

## 5. Five relations and three kinds of map

Keep these **five relations** separate in names, result types and UI:

| Relation | Reserved name | Meaning |
|---|---|---|
| structural equality | `StructEq` | equality of encodings (after decoding to checked data) |
| labelled isomorphism | `LabelIso` | isomorphism of shapes preserving labels |
| generated equivalence | `Equiv p` | generated by the degeneracies/coarsenings of named profile `p` |
| higher cell | `Cell` | existence of an (n+1)-cell / derivation from source to target |
| target equality | `InterpEq T` | equality after interpretation in target `T` (Lean `Eq`) |

A normal form answers only the relation its theorem names. A path or cell between diagrams
never yields Lean `Eq` without an interpretation theorem.

Keep separate types for **maps of labelled intervals/bordisms**, **coarsenings of a tower**
(maps that remove or merge levels), and **proof steps** (`ProofStep`, `Trace`). Likewise keep
separate names for topological **elementary collapse**, **graph quotient**, **removal of
redundant levels** and **colimit contraction**.

## 6. Geometry of displays: time, axes, composition, boundaries

- **Composition** is diagrammatic, as in Mathlib: `f ≫ g` means `f` then `g`.
- **Time / height.** In an `n`-diagram the outermost zigzag runs along **axis `n-1`**; the
  innermost slice coordinate is **axis 0**. In a 2-diagram for a monoidal category, axis 1 is
  composition (`≫`, time) and axis 0 is tensor (`⊗`, left to right: `X ⊗ Y` puts `X` left).
  Heights increase from source to target.
- **Default display**: source at the top, time running downward, as Mathlib's
  `#string_diagram`. A renderer may flip time (homotopy.io draws source at the bottom) only as a
  named, reversible display transformation that never changes stored data or indices.
- **Boundary selectors**: `source` and `target`, iterated for depth (`source.target` is the
  target of the source). They are distinct from goal-side selectors `lhs`/`rhs`, which choose a
  side of an equation `l = r`.
- **Denotation (conventional mode)**: a side with layers `L₁ … Lₙ` denotes `L₁ ≫ ⋯ ≫ Lₙ`, each
  layer being `Lt ◁ a ▷ Rt` for one non-structural atom `a`, up to coherence isomorphisms
  (`⊗≫`). Equality of denotations is closed by `monoidal` / `bicategory` only.

## 7. Occurrences and selections

- A **generator reference** (`GenRef`) names a declaration. An **occurrence** names a generator
  reference and a coordinate. Repeated occurrences of the same generator are distinct; two equal
  input ports of one generator are distinct (`μ.in 1 ≠ μ.in 2` even when both are `A`).
- **Occurrence invariant (conventional mode, PLAN §8.2 C2).** After every diagram step the
  edited side is redisplayed in canonical form, and **layer `k` is the `k`-th displayed `≫`
  factor** of that side of the redisplayed goal. `diagram_rw … at i j`, `diagram_exchange at i`
  and the `action_*` tactics index layers this way.
- **User-facing indices are 1-based and ranges inclusive**: layers `1…n`, `at i j` is layers
  `i..j`, ports `in 1…in m` and `out 1…out m` left to right along axis 0, wires `1…w` left to
  right. **Internal indices** (`Height`, `Address`, `Fin`) are 0-based. Conversions happen only at
  the syntax/RPC boundary.
- A step returns an **occurrence correspondence** from the old layers/ports to the new ones,
  including splits and merges. Indices in a step always refer to the goal *before* that step.
- **Persisted selectors** are a named pattern plus a structural path and the expected boundary,
  with explicit tie-breaking: least layer index, then least number of wires to the left. Never
  persist pointer ids, RPC references, screen coordinates or unbounded searches. An ambiguous
  replay fails with `select/ambiguous` and lists repairs; it never picks silently.

## 8. Judgments

The **supported judgments** are the five relations of §5 plus three unary checks. Every command,
RPC result and fixture names exactly one.

| Judgment | Holds when | Produced by |
|---|---|---|
| `WellFormed` | data decodes and satisfies all shape invariants (K0) | decoder |
| `WellTyped Σ` | every point is locally typed in signature `Σ` (K2) | type checker |
| `Normal p` | the diagram is in normal form for profile `p` | normalizer |
| `StructEq` / `LabelIso` / `Equiv p` / `Cell` / `InterpEq T` | §5 | §7 services, tactics |

Script commands map to judgments: `close` discharges `InterpEq` (an equality goal) and
`finish` constructs a `Cell`; `normalize p` yields `Equiv p` plus `Normal p`. See
`docs/Syntax.md`.

## 9. Error vocabulary

Every error carries a **code** from the list below, the first violated invariant, and when
applicable the dimension, the path/selection, and expected versus actual ports or terms.
User-visible messages have the form

```
diagram [<code>]: <message>
```

(`action [<code>]: …` for the action fragment). On any error the document and goal are
unchanged; a failed step rolls back atomically.

| Code | Meaning |
|---|---|
| `decode/version` | unknown schema or protocol version |
| `decode/budget` | dimension, count or byte budget exceeded before allocation |
| `decode/out-of-bounds` | index outside its `Fin` range |
| `decode/duplicate-name` | a presentation or signature declares a name twice, or uses a reserved name (K1) |
| `shape/monotone` | a singular map is not monotone, or its regular dual is wrong |
| `shape/endpoint` | DD/HRV endpoint condition violated |
| `shape/commute` | a required triangle or square does not commute |
| `type/dimension` | generator used at the wrong dimension |
| `type/parallel` | source and target boundaries not parallel |
| `type/port` | port mismatch, including swapped equal-labelled ports |
| `type/frame` | frame label missing, dropped on composition or inconsistent |
| `type/orientation` | orientation zero without cancellation evidence |
| `goal/not-equation` | the goal (or rule) is not an equation of the supported kind |
| `goal/mvars` | unassigned metavariables in goal or rule |
| `goal/unsupported` | unsupported head, dependent equality or category structure |
| `select/out-of-range` | layer, port or height index out of range |
| `select/no-match` | the rule's input does not match the selection |
| `select/ambiguous` | the selector has several matches and no tie-break applies |
| `select/stale` | the selection refers to an outdated snapshot |
| `rule/side-condition` | a side condition of the rule is not discharged |
| `rule/unlicensed` | the move needs a symmetry, inverse, rotation or duality not in the signature |
| `coherence/failed` | `monoidal`/`bicategory` could not prove the structural residual |
| `decide/refuted` | `decide` answers the other way: the goal's (in)equivalence or (non-)normality is refuted by the certified decision |
| `contract/order` | no total condensation order (needs explicit bias) |
| `contract/colimit` | the candidate is not a colimit |
| `expand/invalid` | the expansion is not valid at this address |
| `edit/stale-version` | document version changed since the preview |
| `edit/out-of-range` | text edit outside the step or document |
| `limit/cutoff` | search or size budget exhausted (an **inconclusive** outcome) |
| `limit/cancelled` | request cancelled (an **inconclusive** outcome) |
| `unsupported/<feature>` | a feature outside the supported fragment (an **inconclusive** outcome) |

New codes are added here by interface request; existing codes are never repurposed.

## 10. Fixtures

Fixtures live in `Fixtures/`; the schema is in `Fixtures/README.md`. The integration fixture
`Fixtures/examples/cut-interval-braiding.json` (the cut interval, two equal input ports and one
braiding, PLAN §10.1 "First integration review") must be read by every package that consumes
fixtures, and its expected values fix the conventions above.

## 11. Extend, do not fork (PLAN §8.2)

C0 records here the criteria under which the conventional adapter extends Mathlib's
`BicategoryLike`/`CoherenceM` machinery instead of forking it, and rechecks them on every Mathlib
pin move. (Section reserved for C0's interface request.)
