# `diagram` block grammar (frozen minimal core, M0)

Owner: I0. Consumers: C0 (conventional elaboration), T0 (templates), U0 (editor emits and
parses these scripts). Change only by interface request (PLAN §10.1). Index, judgment and
error conventions are those of `docs/Conventions.md` §§6–9.

## 1. Grammar

```
diagramTac  ::= "diagram" mode "using" template NL block
mode        ::= "conventional" | "internal"
template    ::= ident term*                     -- a registered template applied to arguments
block       ::= INDENT (step NL)* terminal NL? DEDENT

step        ::= side? command
side        ::= "lhs" | "rhs"                    -- conventional only; default "lhs"
command     ::= "select" selector
              | "apply" "←"? rule ("#" num)? ("at" selector)?  -- "#k": k-th exposable occurrence, 1-based (D1)
              | "exchange" ("at" selector)?
              | "slide" ident+ "at" selector
              | "start" term                     -- internal only, must be the first step
              | "attach" ident "at" boundary ("#" num)?  -- internal only; "#k": k-th occurrence, 1-based
              | "contract" "at" "target" height num ("in" height+)?  -- internal only (K4)
              | "expand" "at" "target" height height ("forward" | "backward") ("in" height+)? ("#" num)?
                                                 -- internal only (K5); "#k": k-th checked candidate, 1-based
terminal    ::= "close"                          -- conventional
              | "finish" term                    -- internal

rule        ::= ident | "(" term ")"
selector    ::= layer | layer ".." layer         -- 1-based, inclusive
              | "(" term ")" ("#" num)?          -- named pattern; "#k": k-th match, 1-based
layer       ::= num
boundary    ::= ("source" | "target") ("." ("source" | "target"))*
height      ::= "s" nat | "r" nat                -- singular / regular `Height`, 0-based (one identifier, e.g. s0, r2)
```

Comments, blank lines and surrounding ordinary tactics are preserved verbatim. Words reserved
for later extensions (not yet accepted): `focus`, `whisker`, `insert_unit`, `normalize`,
`contract`, `expand`, `slice`, `bias`, `via`. `contract` and `expand` are accepted in internal
mode only (§2, "homotopy moves"); they remain reserved in conventional mode.
A `height` (`s0`, `r2`) is an internal height name, 0-based like `Height`, not one of the 1-based
layers users see (`layer`, `docs/Conventions.md` §7).

## 2. Commands, judgments and postconditions

A *selection* is the current layer range on the current side; it is empty at the start of a
block and after each rewriting step. "Before" and "after" refer to the displayed goal side.

| Command | Judgment | Precondition | Postcondition |
|---|---|---|---|
| `select s` | none | `s` resolves to exactly one layer range | selection := that range; goal unchanged |
| `apply r at s` | `InterpEq` step | layers of `s` (or the selection) match the source of `r` (target with `←`) under the widest compatible whiskering | side rewritten by `r`, redisplayed canonically (occurrence invariant) |
| `apply r #k` | `InterpEq` step | no selector and no selection on the side; the source of `r` (target with `←`) has at least `k` occurrences that interchanges of independent layers can expose | side rewritten at the `k`-th occurrence, redisplayed canonically |
| `exchange at s` | `InterpEq` step | `s` is two adjacent layers `i..i+1` with disjoint wires (default: the selection) | the two atoms swap height by `whisker_exchange`; redisplayed |
| `slide f… at s` | `InterpEq` step | the template supplies a naturality rule for the selected atom and the named morphisms | the morphisms pass through the atom; redisplayed |
| `close` | `InterpEq` | the two sides are equal up to coherence | goal closed by `monoidal`/`bicategory` only |
| `start t` | `Cell` | `t` is a well-typed boundary in the template signature | current cell := identity on `t` |
| `attach g at b` | `Cell` | the boundary of generator `g` matches boundary `b` of the current cell | current cell := attachment |
| `attach g at b #k` | `Cell` | as above; the boundary of `g` occurs at least `k` times in boundary `b` | current cell := attachment at the `k`-th occurrence |
| `contract at target sI len [in p]` | `Cell` | cospans `I … I+len-1` (`len ≥ 2`) of the target's slice at path `p` have a checked contraction `w` that is a homotopy | current cell := cell followed by the cospan `⟨w, id⟩`; its target is contracted |
| `expand at target h₀ h₁ d [in p] [#k]` | `Cell` | the target's slice at `p` has exactly one (or, with `#k`, at least `k`) checked expansions at `(h₀, h₁)` in direction `d` | current cell := cell followed by the cospan `⟨id, w⟩`; its target is expanded |
| `finish t` | `Cell` | the current cell's target is `t` structurally (`StructEq`) | the requested `Cell` is constructed |

`close` never constructs a cell and `finish` never proves an equation. A step's indices always
refer to the goal before that step; afterwards layer `k` is the `k`-th displayed `≫` factor.

### Internal mode: occurrences in `attach` (K1, approved by the manager)

`attach g at b` looks for the source (or target) of `g` inside boundary `b` of the current
cell. When it occurs more than once, a bare `attach` is rejected with `select/ambiguous`, and
`attach g at b #k` chooses the `k`-th occurrence. Occurrences are listed in the order of
`Diagram.Internal.embeddings`: lexicographically by offset vector, outermost dimension first. This is the same `#k` as named
pattern selectors (Conventions §7). Persisted scripts store the generator, the boundary and
`k`, never an embedding pointer. With `m : f f ⇒ f` on a target `f f f`, for example,
`attach m at target #2` contracts the second and third `f`.

Rationale: in the internal language a cell is built by attaching generators, so attach
needs a way to choose an occurrence just as `apply` does. Reusing the existing `#k`
convention adds no new concept.

### Internal mode: homotopy moves `contract` / `expand` (K4/K5, approved by the manager)

Interface change (additive): two internal-only commands. Every existing command, script and
replay is unchanged, and conventional mode does not accept them.

`contract at target sI len [in p]` contracts cospans `I … I+len-1` of the target of the current
cell, or of its slice at the path `p` (heights outermost first, regular or singular), to one
height. `expand at target h₀ h₁ forward|backward [in p] [#k]` is the inverse move: with two
singular heights it splits the component at singular height `h₁` of the singular slice
`S_{h₀}` into its own cospan, after (`forward`) or before (`backward`) the rest; with two
regular heights it removes a matching pair of equal cones. A path for `expand` lists singular
heights only, and the move is propagated outwards by factorisation.

Heights are `Height` names, 0-based, as in `docs/Conventions.md` §4 (source at `r0`). They
are not layers, so they do not follow the 1-based layer convention. Both moves act at the
target only. `at source` is rejected with `unsupported/boundary`.

Each move passes, in order: its checker (`checkContract`, `checkContract0`, `Rew.check` below
the top level; `checkExpand`), `Diag.check` of the move cell, the typing gate `checkLocal` of
the move cell (the move is a homotopy of the presentation), and `Diag.check` of the extended
cell. The candidates of `expand` are those that pass all of these, in the order of the
deterministic bounded search (`Diagram.Internal.Expand.expandCandidates`, at most 16). A bare
`expand` with several candidates is rejected with `select/ambiguous`, and `#k` chooses the
`k`-th. Persisted scripts store the heights, the direction, the path and `k`. The elaborated
term is a literal code that the kernel rechecks without searching.

### Conventional mode: occurrence tie-break `apply r #k` (D1, approved by the manager)

Interface change (additive): an optional `#k` after the rule of `apply`. Every existing script and
replay is unchanged. A pattern-directed `apply r` (no selector, no selection) rewrites the
unique occurrence of the rule's source, first exposing it by proved interchanges. When there are
several, a bare `apply r` is rejected with `select/ambiguous`,
and `apply r #k` picks the `k`-th. Occurrences are ordered lexicographically by their selected layers,
as in `diagram_rw side [r] occ k` (`Diagram.Conventional.findOccurrences`). The error message
prints each one as `i..j` when its layers are consecutive and as `{i, j, …}` otherwise. `#k` cannot
be combined with `at s` or a selection, because those already fix the layers (`unsupported/occurrence`).

Rationale: an occurrence that interchanges can expose need not be consecutive. A pattern selector
`at (t) #k` only chooses among consecutive matches, so it cannot name it. R6's `mul_antipode₂` needs
`mul_assoc` at layers `{4, 8}`, while `8..9` also matches: `lhs apply (MonObj.mul_assoc A) #1`.

## 3. Elaboration targets (conventional mode)

| Script command | Layer tactic (C0, `Diagram/Tactic/Conventional.lean`) |
|---|---|
| `side apply [←] r at i..j` | `diagram_rw side [← r] at i j` |
| `side apply [←] r #k` | `diagram_rw side [← r] occ k` |
| `side exchange at i..(i+1)` | `diagram_exchange side at i` |
| `close` | `diagram_close` |

The action fragment uses the `action_*` counterparts with the same index conventions. A named
pattern selector is resolved to a layer range first, with explicit tie-breaking
(Conventions §7); persisted scripts store the pattern and its `#k`, never a pointer id.

## 4. Errors

Every rejected command leaves the goal and the source file unchanged and reports

```
diagram [<code>]: <message>
```

located at the offending command. Required messages (placeholders in `{}`):

| Code | When | Message |
|---|---|---|
| `goal/not-equation` | conventional block on a non-equation | `the goal is not an equation of morphisms: {goal}` |
| `goal/mvars` | unassigned metavariables | `the goal contains unassigned metavariables: {mvars}` |
| `select/out-of-range` | index beyond the side | `layer range {i}..{j} out of bounds ({n} layers on {side})` |
| `select/no-match` | rule source does not match | `layers {i}..{j}{newline}{expr}{newline}do not match the {source/target} of {rule}{newline}{pattern}` |
| `select/ambiguous` | pattern has several matches, no `#k` | `pattern {p} matches {m} times (layers {ranges}); add #k to choose` |
| `select/ambiguous` | conventional: `apply r` has several exposable occurrences, no `#k` | `pattern {source} matches {m} times (layers {occurrences}); add #k to choose` |
| `select/out-of-range` | conventional: `apply r #k` with fewer than `k` occurrences | `{rule} has no occurrence #{k} ({m} occurrences on {side})` |
| `unsupported/occurrence` | conventional: `apply r #k` with `at s` or a selection | `` `apply r #k` with a selection is not supported in conventional mode yet; the selection already fixes the occurrence `` |
| `select/ambiguous` | internal: `attach` boundary occurs several times, no `#k` | `` `{g}` attaches at {m} positions {offsets}; add #k to choose `` |
| `type/port` | match only after permuting equal-labelled ports | `{rule} expects port {k} of {atom} at wire {w}, found wire {w'}` |
| `goal/not-equation` | the supplied rule is not an equation | `{rule} is not an equation` |
| `rule/side-condition` | undischarged hypothesis | `side condition of {rule} not discharged: {goal}` |
| `rule/unlicensed` | move needs undeclared symmetry/inverse/rotation | `{move} requires {structure}, which {template} does not provide` |
| `coherence/failed` | `close`/redisplay residual not structural | `the two sides are not equal up to coherence; first difference at layer {k}:{newline}{l}{newline}{r}` |
| `type/dimension` | internal: generator of wrong dimension | `{g} has dimension {d}, expected {d'}` |
| `type/parallel` | internal: boundary mismatch on attach/finish | `boundary {b} is {actual}, expected {expected}` |
| `select/ambiguous` | internal: `expand` has several checked candidates, no `#k` | `the expansion has {m} checked candidates; add #k to choose` |
| `move/no-colimit` | internal: `contract` has no (found, or proved absent) colimit | `the singular heights have no colimit …` (the reason) |
| `move/no-expansion` | internal: `expand` has no candidate | the reason (`no component …`, `single component …`, …) |
| `type/untyped` | internal: the move cell fails the typing gate | `the {move} is not locally typed: it is not a homotopy of the presentation` |
| `unsupported/<feature>` | command or mode not implemented | `{command} is not supported in {mode} mode yet` |

The C0 layer tactics should adopt these codes in their messages (currently `diagram: …` /
`action: …` without a code); this is a pending interface request against C0.
