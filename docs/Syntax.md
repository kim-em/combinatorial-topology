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
              | "apply" "←"? rule ("at" selector)?
              | "exchange" ("at" selector)?
              | "slide" ident+ "at" selector
              | "start" term                     -- internal only, must be the first step
              | "attach" ident "at" boundary ("#" num)?  -- internal only; "#k": k-th occurrence, 1-based
terminal    ::= "close"                          -- conventional
              | "finish" term                    -- internal

rule        ::= ident | "(" term ")"
selector    ::= layer | layer ".." layer         -- 1-based, inclusive
              | "(" term ")" ("#" num)?          -- named pattern; "#k": k-th match, 1-based
layer       ::= num
boundary    ::= ("source" | "target") ("." ("source" | "target"))*
```

Comments, blank lines and surrounding ordinary tactics are preserved verbatim. Words reserved
for later extensions (not yet accepted): `focus`, `whisker`, `insert_unit`, `normalize`,
`contract`, `expand`, `slice`, `bias`, `via`.

## 2. Commands, judgments and postconditions

A *selection* is the current layer range on the current side; it is empty at the start of a
block and after each rewriting step. "Before" and "after" refer to the displayed goal side.

| Command | Judgment | Precondition | Postcondition |
|---|---|---|---|
| `select s` | none | `s` resolves to exactly one layer range | selection := that range; goal unchanged |
| `apply r at s` | `InterpEq` step | layers of `s` (or the selection) match the source of `r` (target with `←`) under the widest compatible whiskering | side rewritten by `r`, redisplayed canonically (occurrence invariant) |
| `exchange at s` | `InterpEq` step | `s` is two adjacent layers `i..i+1` with disjoint wires (default: the selection) | the two atoms swap height by `whisker_exchange`; redisplayed |
| `slide f… at s` | `InterpEq` step | the template supplies a naturality rule for the selected atom and the named morphisms | the morphisms pass through the atom; redisplayed |
| `close` | `InterpEq` | the two sides are equal up to coherence | goal closed by `monoidal`/`bicategory` only |
| `start t` | `Cell` | `t` is a well-typed boundary in the template signature | current cell := identity on `t` |
| `attach g at b` | `Cell` | the boundary of generator `g` matches boundary `b` of the current cell | current cell := attachment |
| `attach g at b #k` | `Cell` | as above; the boundary of `g` occurs at least `k` times in boundary `b` | current cell := attachment at the `k`-th occurrence |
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

## 3. Elaboration targets (conventional mode)

| Script command | Layer tactic (C0, `Diagram/Tactic/Conventional.lean`) |
|---|---|
| `side apply [←] r at i..j` | `diagram_rw side [← r] at i j` |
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
| `select/ambiguous` | internal: `attach` boundary occurs several times, no `#k` | `` `{g}` attaches at {m} positions {offsets}; add #k to choose `` |
| `type/port` | match only after permuting equal-labelled ports | `{rule} expects port {k} of {atom} at wire {w}, found wire {w'}` |
| `goal/not-equation` | the supplied rule is not an equation | `{rule} is not an equation` |
| `rule/side-condition` | undischarged hypothesis | `side condition of {rule} not discharged: {goal}` |
| `rule/unlicensed` | move needs undeclared symmetry/inverse/rotation | `{move} requires {structure}, which {template} does not provide` |
| `coherence/failed` | `close`/redisplay residual not structural | `the two sides are not equal up to coherence; first difference at layer {k}:{newline}{l}{newline}{r}` |
| `type/dimension` | internal: generator of wrong dimension | `{g} has dimension {d}, expected {d'}` |
| `type/parallel` | internal: boundary mismatch on attach/finish | `boundary {b} is {actual}, expected {expected}` |
| `unsupported/<feature>` | command or mode not implemented | `{command} is not supported in {mode} mode yet` |

The C0 layer tactics should adopt these codes in their messages (currently `diagram: …` /
`action: …` without a code); this is a pending interface request against C0.
