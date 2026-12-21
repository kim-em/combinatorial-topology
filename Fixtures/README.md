# Fixtures

Shared test data read by every package (K0 decoder, C0 adapter, T0 templates, U0 editor,
B0 comparisons). Schema owner: I0. The per-fixture index `Fixtures/manifest` is owned by R0
(PLAN §10.1, §11.2) and lists every fixture with the fields below. Conventions (indices,
directions, judgments, error codes) are those of `docs/Conventions.md`; a fixture never
redefines them.

Validate with `python3 scripts/check-fixtures.py` (run in CI).

## Schema `diagram-fixture/1`

One JSON object per file, `Fixtures/<group>/<id>.json`, where `id` equals the file stem.

| Field | Type | Meaning |
|---|---|---|
| `schema` | `"diagram-fixture/1"` | schema version; a breaking change bumps it |
| `id`, `title` | string | stable id (kebab-case) and human title |
| `conventions` | string | `docs/Conventions.md@<milestone>` the fixture was written against |
| `origin` | object | `kind` (`original` / `mathlib` / `derived` / `reference`), `author`, `source`, `reuse` (permitted reuse). Fixtures derived from W, H or Q are recreated from the mathematical specification and cite it; no copied data without its licence. |
| `signature` | object | `name`, optional `template`, and `generators`: dependency-ordered `{name, dim, source, target}` (boundaries as lists of `dim − 1` generator names in axis-0 order), optional `lean` term, `invertible`, `strands` (port pairing for crossings), `crossing` |
| `signatureHash` | string, optional | `sha256:` of the canonical (sorted-key, no-whitespace) JSON of `signature`, for caching |
| `dimension` | nat | dimension of the main diagram |
| `display` | object, optional | presentation only (`time`: `down` default / `up`; axis captions). Never changes data. |
| `views` | object | named views of the same diagram, each with a `kind` (below). At least one. |
| `denotation` | object | `lean` (term in diagrammatic order), optional `declaration` and `file` where it elaborates |
| `expected` | array | `{judgment, outcome, …}`: `judgment` ∈ Conventions §8, `outcome` ∈ `witness` / `refutation` / `inconclusive` (+ `reason`), optional `script`, `declaration`, `template`, `rhs` |
| `expectedFailures` | array | `{gesture, error, script?, note?}`: `error` is a code from Conventions §9; the source must stay unchanged |
| `proofFile` | path, optional | Lean file that replays the fixture headlessly |
| `screenshots` | array of paths | rendered references; never a substitute for a theorem test |

### View kinds

All indices inside views are **0-based** (`Fin`), as internal codes are; user-facing names
such as `in 1`, `out 2`, layer `index` are **1-based**. Heights: `r<i>` regular, `s<i>` singular.

- `zigzag/1` — a 1-dimensional open zigzag: `length` k, `regular` (k + 1 labels), `singular`
  (k entries `{label, orientation}`), optional `entrance` poset (`le` pairs `[x, y]` meaning
  `x ≤ y`, arrows generic → special), `closure` (upper sets), `openStar` (lower sets),
  `exitViaOrderDual`, and `degenerate` cases (length 0 and the closed point).
- `dense/1` — every slice along the outermost axis: `length` k, `regular` and `singular` slices
  (their singular labels), `legs` `{from: r<i>, to: s<i> or s<i-1>, map, ports}` where `map` is
  the monotone map on singular heights and `ports[p]` is the generator port the p-th point
  lands on, and `wires` as port paths. This is the unambiguous reference view; K0's raw and
  sparse encodings will be added as further kinds by interface request.
- `layered/1` — conventional mode: `source`, `target` and `layers` `{index, left, atom, in, out,
  right}` with layer `index` k = the k-th displayed `≫` factor.

## Examples

- `examples/cut-interval-braiding.json` — the PLAN §10.1 first-integration-review example:
  the cut interval `A` (length-1 zigzag), and `(β_ A A).hom ≫ μ`, one braiding followed by a
  multiplication with two equal input ports. It fixes the entrance direction, the 1-based
  port and layer numbering, port tracking through a crossing (source wire 1 reaches
  `mu.in 2`), and the difference between a witness, an error and a non-answer.
  Lean side: `diagram/Tests/Fixtures/CutIntervalBraiding.lean`.
