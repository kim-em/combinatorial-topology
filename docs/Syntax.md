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
              | "exchange" ident+ "past" selector  -- action mode only (D1)
              | "exchange" "under" "action" ("at" selector)?  -- action mode only (D1)
              | "apply" "←"? rule "under" "action" ("at" selector)?  -- action mode only (D1)
              | "collect" "scalars" ident* ("at" selector)?  -- action mode only (D1; names: §2, block commands)
              | "slide" ident+ "at" selector
              | "start" term                     -- internal only, must be the first step
              | "attach" ident "at" boundary ("#" num)?  -- internal only; "#k": k-th occurrence, 1-based
              | "contract" "at" end height num ("bias" bias)? "smooth"? ("in" height+)?  -- internal only (K4)
              | "expand" "at" end height height ("forward" | "backward") "smooth"? ("in" height+)? ("#" num)?
                                                 -- internal only (K5); "#k": k-th checked candidate, 1-based
              | "normalize" profile              -- conventional: with a side; internal: on the current cell (NORM)
              | "diagram?" ("[" term,* "]")?     -- conventional only, no side: the editor marker (§2)
              | "via" "(" term ")"               -- conventional only: the side := term, checked by `decide braided` (§2)
              | "insert" "←"? rule ("above" | "below") "(" term ")"   -- monoidal only (§2, block commands)
              | "insert_unit" ("above" | "below") "(" term ")" ("#" num)?  -- monoidal only; "#k": k-th candidate
              | "fold" "←"? rule ("#" num)? ("at" selector)?  -- conventional: `apply` read right to left
              | "reassociate" "action"?          -- conventional: the side's canonical display
              | "focus" selector "=>" NL block'  -- monoidal only; block' has no terminal and no side
              | "slice" selector "=>" NL block'  -- monoidal only; as `focus`, without the outer strands
              | "whisker"                        -- monoidal only, no side: drop the outer strands of the goal
terminal    ::= "close"                          -- conventional
              | "normalize" profile              -- conventional, without a side (NORM)
              | "finish" term                    -- internal
              | "decide"                         -- internal, as the only step (NORM)
              | "decide" profile?                -- conventional: planar (default) or braided (N5)
              | "convolution" "inverses" "around" term case case   -- conventional, no side (§2)
case        ::= "case" ("left" | "right") "=>" NL block   -- each case once, in either order

rule        ::= ident | "(" term ")"
selector    ::= layer | layer ".." layer         -- 1-based, inclusive
              | "(" term ")" ("#" num)?          -- named pattern; "#k": k-th match, 1-based
layer       ::= num
boundary    ::= ("source" | "target") ("." ("source" | "target"))*
end         ::= "source" | "target"
bias        ::= "higher" | "lower" | "same"
height      ::= "s" nat | "r" nat                -- singular / regular `Height`, 0-based (one identifier, e.g. s0, r2)
profile     ::= "internal"                       -- internal mode
              | "monoidal" | "bicategory" | "planar" | "braided" | "action"   -- conventional mode
```

Comments, blank lines and surrounding ordinary tactics are preserved verbatim. Words reserved
for later extensions (not yet accepted): `contract`, `expand` and `bias` in conventional mode.
`focus`, `whisker`, `insert_unit`, `slice`, `insert`, `fold`, `reassociate` and `convolution
inverses` are accepted in conventional mode (§2, "Conventional mode: block commands of §8.4"). `via` is accepted in conventional mode (§2, "`side via (t)`"). `normalize` is accepted in both modes and `decide` in internal mode (§2,
"`normalize <profile>` and `decide`"). `contract`, `expand` and `bias` (in `contract`) are
accepted in internal mode only (§2, "homotopy moves"); they remain reserved in conventional mode.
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
| `contract at source sI len [in p]` | `Cell` | as above, for the source | current cell := the cospan `⟨id, w⟩` followed by the cell; its source is contracted |
| `contract at b sI len smooth [in p]` | `Cell` | as above; the contraction and its smoothing `s : b'' → b'` pass their checkers | current cell := cell followed by `⟨w, s⟩` (target) or `⟨s, w⟩` followed by the cell (source); the boundary is contracted and smoothed |
| `contract at b sI 2 bias β [in p]` | `Cell` | as above, with the biased colimit: `β` orders the unordered components of `s_I` above (`higher`), below (`lower`) or level with (`same`) those of `s_{I+1}` | as above |
| `expand at target h₀ h₁ d [in p] [#k]` | `Cell` | the target's slice at `p` has exactly one (or, with `#k`, at least `k`) checked expansions at `(h₀, h₁)` in direction `d` | current cell := cell followed by the cospan `⟨id, w⟩`; its target is expanded |
| `expand at source h₀ h₁ d [in p] [#k]` | `Cell` | as above, for the source | current cell := the cospan `⟨w, id⟩` followed by the cell; its source is expanded |
| `expand at b h₀ h₁ d smooth in p [#k]` | `Cell` | as above, with a path; the propagation removes each new source cospan that is redundant | as above |
| `finish t` | `Cell` | the current cell's target is `t` structurally (`StructEq`) | the requested `Cell` is constructed |
| `side normalize p` | `InterpEq` step | `p` is `monoidal`, `bicategory`, `planar`, `braided` or (action mode) `action` and fits the goal | the side is replaced by its normal form in `p`, proved equal to it |
| `normalize p` (conventional, last) | `InterpEq` | the two sides have the same normal form in `p` | goal closed by the theorem behind `p` |
| `normalize internal` | `Equiv internal`, `Normal internal` | the label table is lawful (`labelLawful?`) | current cell := its normal form; a kernel-checked certificate `CodeEquiv P k c c' ∧ CodeNormal P k c'` is added |
| `decide` | `Equiv internal` / `Normal internal` | the goal is `[¬] CodeEquiv P k d e` or `[¬] CodeNormal P k d`, the codes decode to valid diagrams | goal closed by kernel evaluation of the normal forms |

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

### Internal mode: evaluation of 3-generators (K1)

A model evaluates a 3-generator through its declared boundary, read into heights
(`Diagram.Internal.Eval.bd3Ev?`; `Bd3Read`, decided by `bd3ReadB`, says every boundary reads).
Boundaries written in `diagram_signature` are built from generators, composites and
juxtaposition, so they always have one event per height. A presentation built by hand can
declare a 3-generator whose boundary has a height of several events, for example the two beads
`α : a ⇒ a` side by side on `a a` as one height, as `contract` produces. Such a generator has a
value in a model (a 3-cell from the height's events applied right to left), and the resolution
theorem in dimension 3 covers cells that use it: a merge cone holds it as a piece with local
heights of several events.
Three- and four-dimensional declarations are evaluated on every resolution of their sides into
heights or steps (`Model2.eq3`, `Model3.eq4`). `sidesResolveB` and `sidesResolve4B` check that
those sides resolve, so that no declaration's obligation is vacuous.

### Internal mode: homotopy moves `contract` / `expand` (K4/K5, approved by the manager)

Interface change (additive): two internal-only commands. Every existing command, script and
replay is unchanged, and conventional mode does not accept them.

`contract at target sI len [in p]` contracts cospans `I … I+len-1` of the target of the current
cell, or of its slice at the path `p` (heights outermost first, regular or singular), to one
height. `expand at target h₀ h₁ forward|backward [in p] [#k]` is the inverse move: with two
singular heights it splits the component at singular height `h₁` of the singular slice
`S_{h₀}` into its own cospan, after (`forward`) or before (`backward`) the rest; with two
regular heights it removes a matching pair of equal cones. A path for `expand` lists singular
heights only, and the move is propagated outwards (as in homotopy-rs) by factorising both legs,
by anticontraction when one leg factors, or by inserting a bubble when neither does and both are
homotopies.

Heights are `Height` names, 0-based, as in `docs/Conventions.md` §4 (source at `r0`). They
are not layers, so they do not follow the 1-based layer convention. Both moves act at either
end of the cell. `at target` appends a cospan and changes the target; `at source` prepends the
mirror image of the same move cell and changes the source, so a cell can be built from both
ends. An iterated boundary (`at source.target`) is rejected with `unsupported/boundary`.

Interface change (additive): an optional `bias` on `contract`. Existing scripts are unchanged.
A contraction of two cospans can carry a bias, `contract at target sI 2 bias higher|lower|same`
(homotopy-rs `Bias`, as for a forward drag of height `I`). When the singular heights of the two
cospans leave components unordered (two scalars `φ ; ψ`, for example, have no colimit), the bias
places the components of `s_I` above (`higher`) or below (`lower`) those of `s_{I+1}`, or merges
them at one height (`same`). Components are ranked by priority, the longest chain of components
below them, and then by bias. A tie between components of equal priority that the bias does not
break (a component of mixed origin) is still `move/no-colimit`. Where the order is already
determined, the bias changes nothing. The checker certifies the colimit of the singular ordinal
diagram together with the bias's precedence edges (`Diagram.Theory.Contract.DDiag.biasPrec`). This
is a different problem from the unbiased one, so a biased contraction does not pass the unbiased
checker. A bias with `len ≠ 2` is `unsupported/bias`.

Interface change (additive): an optional `smooth` on `contract`. Existing scripts are unchanged,
and `contract` without `smooth` keeps its meaning. `contract … smooth` also smooths the
contracted boundary, as homotopy-rs does after every contraction (`contract_base`): the move cell
is `⟨w, s⟩` instead of `⟨w, id⟩`, where `s : t'' → t'` removes redundant structure (a rewrite is
redundant when every point it reaches is zero-oriented; identities are redundant). Coarse
smoothing removes the contracted cospan when its legs are equal and redundant. Cone-wise
smoothing removes a forward and a backward cone over the same height that are equal and
redundant (`Diagram.Internal.Contract.smoothing`). `s` must pass the expansion checker
(`checkExpand`) on the contracted boundary, and the whole move cell passes the gates below. When
nothing is redundant, `s = id` and the step is the plain contraction.

Interface change (additive): `contract … smooth in p` smooths through a path, as homotopy-rs
`contract_in_path` does (`Diagram.Internal.Moves.smoothIn`). The contracted cospan at the end of
the path is smoothed coarsely only (homotopy-rs passes `cone_wise_smooth = false` below the top),
and the smoothing is then lifted out one height of `p` at a time by expansion propagation
(`expand_propagate` without anticontraction). The propagation normalises at a singular height (a
redundant new cospan is removed) and does not at a regular one. Through a regular height the
smoothing is therefore a bubble `x → w ← x'' → w ← x`. `s` must pass `checkExpand` on the
contracted boundary, and the move cell is gated as above. When the smoothing does not propagate,
the step is `move/no-expansion`. homotopy-core gives the same smoothed boundary on the tested
examples (`Tests/Internal/Moves.lean`, Smoothing).

Interface change (additive): an optional `smooth` on `expand` with a path. `expand … smooth in p`
propagates as homotopy-rs does (`expand_propagate` with `normalize`): when both legs of a cospan
factor and the new source cospan `⟨h, h'⟩` is redundant (`h = h'`, redundant), it is removed (a
unit cone). Without `smooth` it is kept, and the step is unchanged. `smooth` without a path is
`unsupported/smooth`, because a top-level expansion does not propagate.

Each move passes, in order: its checker (`checkContract`, `checkContract0`, `Rew.check` below
the top level; `checkExpand`), `Diag.check` of the move cell, the typing gate `checkLocal` of
the move cell (the move is a homotopy of the presentation), and `Diag.check` of the extended
cell. The candidates of `expand` are those that pass all of these, in the order of the
deterministic bounded search (`Diagram.Internal.Expand.expandCandidates`, at most 16). A bare
`expand` with several candidates is rejected with `select/ambiguous`, and `#k` chooses the
`k`-th. Persisted scripts store the heights, the direction, the path and `k`. The elaborated
term is a literal code that the kernel rechecks without searching.

### Internal mode: invertible generators in `diagram_signature` (decision 13)

Interface change (additive): two new items of `diagram_signature`. Existing signatures are
unchanged, and a cell is directed unless it is marked.

```
sigItem ::= …
          | "invertible" "cell" ident+ ":" dterm ("=>" | "⇒") dterm   -- invertible cells
          | "invertible" ident+                                       -- mark cells declared above
```

```
diagram_signature Walk where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g     -- prefix form

diagram_signature Walk' where
  object A B
  arrow f g : A -> B
  cell alpha : f => g
  invertible alpha                   -- separate line, after the declaration
```

The two forms mean the same: the generator's `GenDecl.invertible` flag, which `compileDecl`
copies into its signature entry (`GenEntry.invertible`). Ports, label rows and the atomic cone
do not depend on it. An invertible generator may also occur with negative orientation (its
inverse `α⁻¹ : g ⇒ f`) and zero orientation (the cancellation bubbles); a directed one may not.
Only cells of dimension at least 2 can be invertible for now; invertible arrows are reserved for
later, with the same prefix.

In the kernel (`Diag.check`, level zero) a point of a directed generator must be positive
(`ErrorKind.orientation`, Conventions `type/orientation`), and the only incidence between equal
generators is the *cancellation step* `α^o → α^o'` of an invertible `α`, between any two
orientations `o ≠ o'` (unlabelled; homotopy-rs's `Rewrite0::new(d, apex, None)`; its label rows are
computed with the other rows, `cancelRows`). Two cancellation steps back to the start compose to
the identity, as in homotopy-rs. Typed checking with the signature's own invertible
generators is `LocalTypedP` (`checkLocalP`); for a directed signature it is `LocalTyped`.

In a `diagram internal` block, `attach α⁻¹ at b [#k]` attaches the inverse of an invertible `α`
and `attach bubble α at b [#k]` its cancellation bubble `id (∂⁻α) ⇛ α ; α⁻¹`, one dimension up.
For a directed `α`, both are refused with `` rule/unlicensed: `α⁻¹` needs `α` to be declared
invertible ``. The editor offers both forms for invertible generators. The homotopy moves gate on
`checkLocalPF` (the fast evaluation of `checkLocalP`, equal by `checkLocalIF_eq`) when the signature
has invertible generators. `contract` counts orientations
as homotopy-rs does, so the apex of `α ; α⁻¹` is the zero point `α⁰`. A contraction that cancels
like this (its contracted cospan reaches a zero-oriented point) is always smoothed, with or
without `smooth`, as homotopy-rs smooths every contraction: `α ; α⁻¹` contracts to `id f`, not
to the zero cone `f → α⁰ ← f`, which the homotopy-rs typechecker rejects. The move cell
`α ; α⁻¹ ⇛ id f` is the inverse bubble. Through an `in` path a cancelling contraction is smoothed
the same way as `contract … smooth in p`.

Known limit: zero points are typed against a finite reference list (`zeroRefs`), which covers
their neighbourhoods in low dimension only, not higher-dimensional ones. So the gate can refuse a
move that homotopy-rs accepts. For example, a cancelling contraction through a regular height
(`contract at target s0 2 in r0` on `id (α ; α⁻¹)`) is smoothed to the bubble
`α;α⁻¹ → Z ← id f → Z ← α;α⁻¹` exactly as homotopy-core does, and homotopy-core typechecks the
4-cell move cell, but here the move is `type/untyped`. A refusal errs on the safe side.

Orientation counting with mixed orientations follows homotopy-rs (`colimit_base`). When the
points of maximal dimension count to `+` or `-`, the apex is `α⁺` or `α⁻`, and the other points
reach it by cancellation steps. For example, `α ; α⁻¹ ; α` counts to `+`, and `contract at
target s0 3` gives the move `α ; α⁻¹ ; α ⇛ α`, which is not smoothed. Its `α⁺` point is typed
against the mixed references, which are this contraction and its inverse (`mixRefs`), for `α`
and for `α⁻¹`. A directed generator with mixed orientations is still
`unsupported/orientation`, but `Diag.check` already refuses such a diagram.

Known limit: the mixed references cover words of three cospans only. homotopy-core also
typechecks the contraction of a longer alternating word, such as `α ; α⁻¹ ; α ; α⁻¹ ; α ⇛ α`,
but here that move is `type/untyped`. As with `zeroRefs`, the refusal errs on the safe side.

| Code | When | Message |
|---|---|---|
| `select/no-match` | `invertible α` with no `α` declared above | `` `invertible α`: no generator `α` is declared above `` |
| `decode/duplicate-name` | `α` is marked invertible twice (either form) | `` `α` is already declared invertible `` |
| `type/dimension` | `invertible A` for an object or a relation | `` `A` is an object; only cells can be invertible `` (`… is a relation; …`) |
| `unsupported/invertible` | an invertible generator of dimension below 2 | `` `f` has dimension 1; invertible generators of dimension below 2 are not supported yet `` |

### `normalize <profile>` and `decide` (NORM, interface request)

Interface change (additive): two commands in both modes. Every existing script and replay is
unchanged; `close` keeps its meaning.

A *profile* names the relation a normal form answers (`docs/Conventions.md` §5) and the theorem
behind it (`Diagram.Tactic.Profile`). `normalize p` yields `Equiv p` plus `Normal p`
(Conventions §8); in conventional mode the equivalence is `InterpEq`, by the theorem named below.

| Profile | Mode | Relation | Backed by |
|---|---|---|---|
| `internal` | internal | `Equiv internal`: generated by tower coarsenings of the label level `labLevel P.sig` (N3/N4) | `Diagram.Internal.CodeEquiv`, `CodeNormal`; `Sig.canon_eq_iff`, `nfZ_eq_nfF`, kernel evaluation |
| `monoidal` | conventional | `InterpEq`: equal up to structural isomorphisms | Mathlib's monoidal coherence (the compiled prover, `monoidal` as fallback) |
| `bicategory` | conventional, 2-cells | `InterpEq`: equal up to structural 2-isomorphisms | Mathlib's bicategory coherence |
| `planar` | conventional | as `monoidal`, plus interchange of independent layers | coherence and `whisker_exchange` steps (exchange normal form) |
| `braided` | conventional | as `planar`, or both sides braids of single strands, possibly with beads (atoms with one input and one output wire), equal in the free braided monoidal category | as `planar`, Yang–Baxter moves (Matsumoto; `diagram_braid`), cancellation of inverse crossings, and naturality of crossings with beads |
| `action` | conventional, action mode | `InterpEq`: equal up to action coherence | `action_close` |

**Internal mode.** `normalize internal` replaces the current cell `c` (a `k`-diagram) by its
normal form `c'`: the dense decoding of `c`, normalised by N3's rigid normaliser (which is N4's
`nfZ`, `nfZ_eq_nfF`), encoded back as a code (`nfCode?`). The step adds an auxiliary theorem
`CodeEquiv P k c c' ∧ CodeNormal P k c'` (only `CodeNormal` when `c` is already normal), proved
by one kernel evaluation of the decoder and the normaliser on `c` (`of_nfCode?`). The new cell is
a checked code in every dimension (`check_nfCode?`), so it is not checked again. Boundaries are
normalised too (the source of a normal form is the normal form of the source), so `finish t`
afterwards needs the goal's boundaries normal. A presentation whose label table is not lawful is
refused (`unsupported/normalize`). Example, a weak point removed as smoothing removes it
(`Tests/Internal/Normalize.lean`):

```
example : Cell Sm 3 aβ aβ := by
  diagram internal using Sm
    start pointBead
    normalize internal
    finish aβ
```

`decide` is the whole block for a goal `CodeEquiv P k d e`, `CodeNormal P k d` or a negation of
one. It closes the goal by kernel evaluation (`CodeEquiv.of_check`, `not_of_check`,
`CodeNormal.of_check`, `not_of_check`), in every dimension; the tests are in dimensions 2 and 3.
A negative answer is a checked inequivalence. When the decision goes the other way the block
fails with `decide/refuted`. `CodeEquiv` relates codes up to coarsenings only: `a ; b` and
`b ; a` are not `CodeEquiv` (the half braid is a 3-cell between them, relation `Cell`).

```
example : ¬ CodeEquiv EH 2 ab ba := by
  diagram internal using EH
    decide
```

**Conventional mode.** `normalize p` without a side is a terminal, like `close`: it closes the
goal when the two sides have the same normal form in `p`, and refuses a residual outside `p`
(`coherence/failed`; for `monoidal` and `bicategory` the message says when `planar` would close
it). `close` is `normalize planar` (monoidal) or `normalize action` (action mode); the profile
makes explicit which relations the structural residual needs. With a side, `lhs normalize p`
rewrites that side: to its canonical layered display (`monoidal`, `bicategory`), or to the
least diagram of its class (`planar`, `braided`; see below), or, in action mode, to its layered
display (`action`, the layers of `action_show`). `internal` in a conventional block,
or a conventional profile in an internal block, is `unsupported/profile`.

**Decided fragments (N5).** N2–N4 do not apply to opaque Mathlib atoms (PLAN §7.2), but two
profiles decide equality in a stated free fragment over the atoms of the goal, read as layered
diagrams (atoms identified up to reducible defeq):

* `planar`: equality in the free monoidal category on the atoms, that is, up to structural
  isomorphisms and interchange of independent layers, including components with no wires
  between them, which pass each other on either side (`Diagram.Decide.Planar`: `decEquiv_spec`,
  `nf_eq_iff`, `not_equiv_of_refutes`). This is complete up to the cap below: when
  `normalize planar` fails with a refutation, the sides differ in the free monoidal category.
  The Lean equation may still hold by relations between the atoms. `decide` and
  `normalize planar` first run two polynomial checks (`Diagram.Decide.PlanarFast`): equal
  exchange normal forms prove the goal, and different readings in the free symmetric monoidal
  category refute it (`not_equiv_of_refutesSym`). Only when neither applies is the class
  searched, and a class of more than 2000 diagrams is inconclusive (`unsupported/decide`), not
  refuted.
* `braided`: when both sides are braids, composites of crossings of single strands of either
  sign after crossings of compound strands are expanded by the hexagons, equality in the braid
  group `B_n`, which is equality in the free braided monoidal category
  (`Diagram.Decide.BraidGroup`). A refutation is checked by Artin's action on the free group
  (`not_equiv_of_refutes`). A proof is built by Garside's method: `Δᴷ ≫ Δ⁻ᴷ` (`Δ` the half
  twist) is inserted below each side, the inverse crossings cancel against the `Δ`s, and the
  positive parts are put in left normal form by far commutation and Yang–Baxter moves; equal
  normal forms give the proof. The moves are not replayed one by one: each side is equal by
  coherence to its word as a morphism on its strands, which may carry different objects, and
  the kernel checks the recorded moves in one evaluation (`Diagram.Decide.BraidCat`:
  `wordHom_heq_of_check`). Completeness rests on Artin's and Garside's theorems (faithfulness
  of the action, uniqueness of the left normal form), which are not formalised: if they failed,
  the answer would be inconclusive, never wrong.

  Braids may carry *beads*, atoms with one input and one output wire (atoms are identified up to
  reducible defeq). Two such sides are equal in the free braided monoidal category on the beads
  exactly when their braids (the sides without beads) are equal in `B_n` and every strand
  carries the same beads in the same order (`Diagram.Decide.Bead.equiv_iff`). A refutation
  checks both (`Bead.not_equiv_of_refutes`). A proof pushes every bead to the top by
  naturality of the crossings and sorts the beads by strand, then decides the braids as above;
  the decision is as complete as the one for braids.

  Atoms of any arity (multiplications, comultiplications, states, effects, scalars) are read
  as words of `Diagram.Decide.Coupon`, whose relations are the braid relations, interchange
  and naturality of the crossings of bundles (`Base`). A refutation reads both sides in the free
  symmetric monoidal category, as terms on the strands and the atoms without outputs, and
  checks that the readings differ (`Coupon.not_equiv_of_refutes`): the sides are different
  string diagrams. When the string diagrams agree, a second refutation reads both sides in
  graded modules with the braiding of a bicharacter, which sees over and under
  (`Diagram.Decide.Coupon.Link`): every strand carries a charge, conserved by the atoms, and a
  crossing of charges `a`, `b` contributes the phase `a ⊗ b` (`-(b ⊗ a)` if inverse). Different
  phases are different braidings (`Link.not_equiv_of_refutes`); this separates, for example, a
  crossing from its inverse below a multiplication, a pairing or above a copairing, and a full
  twist from the identity. The charges are the most general ones under which no atom without
  outputs receives a nonzero charge. The phases see each pair of strands' linking, not the
  non-abelian part of a braid: a commutator of pure braids below an atom is not separated. A
  proof pushes every atom with one output wire up through the crossings of
  its output, and every other atom with one input wire down through the crossings of its input
  (a unit or a counit absorbs the crossing), by naturality and interchange; the pushed sides are
  then joined by coherence, interchange or the Yang–Baxter search below. Before the search, both
  sides are sorted by interchange (atoms below the crossings they do not touch, the left one of
  two atoms first); when the sorted sides have the same atoms at the same places, the braids
  between consecutive atoms are decided one by one in the braid group, as above. When the sides
  are the same string diagram with the same phases but the braidings are not matched, the answer
  is inconclusive. The other atoms move by whole bundles: a pairing absorbs a strand crossing
  its inputs, a copairing one crossing its outputs, and an atom with at least two inputs and two
  outputs trades a crossing of its outputs above it for one of its inputs below it. The pushed
  form is not canonical: only bundle crossings that are consecutive crossings of one sign next to
  the atom are moved, and a crossing that commutes with an atom only after a braid relation
  stays on its side.
  Otherwise, `braided` is `planar` plus far commutation and Yang–Baxter on the crossings of the
  sign of the first one (`Diagram.Decide.Braid`), and a failure there is inconclusive.

Except for braids, the procedure searches the class of the left side (at most 2000 diagrams,
otherwise inconclusive), replays a path as `exchangeLayers` and Yang–Baxter steps (an ordinary proof), and
checks a refutation with the proved certificate checker. `side normalize braided` puts a braid
of single strands in Garside's normal form `Δᵖ ≫ A₁ ≫ ⋯ ≫ Aᵣ` (`p ∈ ℤ`, the `Aᵢ` the left normal
form of a positive braid without a factor `Δ`, each in a canonical reduced word), so equal braids
get the same form; with beads, the beads of the final strands follow, strand by strand. A braided
word on other atoms is pushed as above, then put in the least diagram of its class.
Otherwise, `side normalize planar` and
`side normalize braided` put the side in the least diagram of its class, with atoms numbered in
the structural order of their terms, so equivalent sides get the same form (above the cap, the
bubble form `exchangeNormalize`, in which no lower layer lies strictly left of the layer above
it). `decide p?` is a terminal for `planar` (the default) and `braided`: it closes the goal or
fails with `decide/refuted`; other profiles and action mode are `unsupported/decide`.

| Code | When | Message |
|---|---|---|
| `unsupported/profile` | an unknown profile | `` `{p}` is not a normalization profile; {mode} mode has: {profiles} `` |
| `unsupported/profile` | a profile of the other mode, or one that does not fit the goal | `` `{p}` is a conventional profile; … `` / `` `normalize {p}` does not apply: … `` |
| `unsupported/normalize` | `normalize internal` or `decide` over a label table that is not lawful | `the label table of {P} is not lawful (labelLawful? fails), …` |
| `unsupported/decide` | conventional `decide p` for `p` other than `planar`/`braided`, in action mode, or with no conclusion; `decide` in a cell block | `` `decide {p}` is not a decision: … `` / `` no decision in `{p}`: … `` |
| `unsupported/step` | a `CodeEquiv`/`CodeNormal` goal with other steps | `` a `{judgment}` goal is closed by `decide` alone `` |
| `decide/refuted` | the decision procedure answers the other way; conventional: the sides differ in the free fragment | `the two diagrams are (not) equivalent: …` / `the diagram is (not) normal …` / `the two sides are not equal in the free monoidal category …` |
| `coherence/failed` | conventional `normalize p`: the sides have different normal forms in `p` | `the two sides do not have the same normal form in the profile {p} ({relation})` |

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

### Conventional mode over an action (D1, approved by the manager)

Interface change (additive): a block whose goal contains a `MonoidalLeftAction` operation
(PLAN §8.2 C1(b), `Diagram.Tactic.Action`) is in *action mode*. Its layers are the action
layers of `reifyA`: scalars `φ ⊵ₗ d`, atoms of `D`, and their `c ⊴ₗ -` stacks. Every existing
monoidal script and replay is unchanged. In action mode:

| Command | Judgment | Precondition | Postcondition |
|---|---|---|---|
| `apply r (at s)?` | `InterpEq` step | layers of `s` (or the selection) display as the source of `r`; without either, the source has exactly one occurrence that exchanges of independent layers (`exchange at`) can expose | without a selector, the exchanges that expose the occurrence first; then side rewritten (`rwA`), redisplayed |
| `exchange at s` | `InterpEq` step | `s` is `i..i+1`: a scalar directly under the common `c ⊴ₗ -` stack, next to a layer strictly inside it | the two swap (`action_exchange`); redisplayed |
| `exchange f… past s` | `InterpEq` step | `s` is one layer; exactly one neighbour is a scalar `φ ⊵ₗ d` whose `φ` mentions every `f` and that can be exchanged with it | as `exchange at` on that pair |
| `collect scalars (at s)?` | `InterpEq` step | the layers of `s`, or else the unique maximal range of 2 or more layers that are scalars, `c ⊴ₗ` scalars or `αₗ`, from `c ⊙ₗ d` to `c' ⊙ₗ d` | one scalar `Φ ⊵ₗ d` with `Φ` a morphism of `C` (`collectA`, proved by action coherence) |
| `apply r under action (at s)?` | `InterpEq` step | exactly one scalar layer (or the scalar layer `s`) whose `φ` contains an occurrence of the source of `r` that interchanges can expose; if no scalar does (and there is no selector), exactly one least range of layers whose `collect scalars` gives such a `φ`; with `at i..j` (`i < j`), that range | the range collected first, if any (`collectA`); then `φ` rewritten by the pattern-directed monoidal rewrite (`scalarEditA`); redisplayed |
| `exchange under action (at s)?` | `InterpEq` step | exactly one pair of adjacent independent layers inside the scalars (or inside the scalar layer `s`) | the pair swaps by `whisker_exchange` inside `φ` |
| `close` | `InterpEq` | the two sides have the same layers, or the same string diagram in the collage bicategory | closed by `action_close` |

`slide` is rejected in action mode (`unsupported/slide`). The four action-only forms are
rejected in a monoidal block (`unsupported/action`). The occurrence tie-break `apply r #k` is
monoidal only; in action mode it is rejected with `unsupported/occurrence`. Selectors are resolved on the action layers:
a pattern `(t) #k` is matched factor by factor against consecutive layers by `isDefEq`, so `_` is
a wildcard; `(A ⊴ₗ γ[B,M])` names the inner action of R4. In `exchange f… past s` the word
`past` is the last identifier of the list.

Interface change (additive, approved by Kim): `apply r` without a selector exposes its
occurrence by exchanges, as monoidal `apply r` does, and `apply r under action` collects the
scalars the source of `r` spans. A script that already names the exchange or the collection is
unchanged. An exposed occurrence is the set of layers of the side that match the source of `r`
after some exchanges (`action_exchange`), found by a breadth-first search over at most 512
arrangements of the side; the step performs the fewest exchanges that bring it together. Two
occurrences make `apply r` ambiguous (`select/ambiguous`, the layers listed as `i..j` or
`{i, j, …}` as numbered before the step); since `#k` is monoidal only, choose one with an
explicit `exchange` first. The collected range of `apply r under action` is the least one, by
inclusion, among those whose collected scalar contains the source; two such ranges are
`select/ambiguous`, and `at i..j` names one. No error code is new.

Rationale: R4's `mul_smul` is edited on the right side under the action (PLAN §8.4). In the
script `Tests/Demos/R4.lean` the block replaces the numeric `action_* … at i j` steps of the
layer-tactic form (`Tests/Widget/ReplayR4.lean`):
`rhs exchange f past (A ⊴ₗ γ[B,M])`, `rhs apply (ModObj.assoc_flip M)`, `lhs collect scalars`,
`lhs apply (IsMonHom.mul_hom f) under action`, `lhs exchange under action`, `close`. The re-proof
`Tests/Reproofs/R4ScalarRestriction.lean` edits the right side only, and leaves the exchange
and the collection implicit: `rhs apply (ModObj.assoc_flip M)` first exchanges `f` past
`A ⊴ₗ γ[B,M]`, and `rhs apply ← (IsMonHom.mul_hom f) under action` first collects
`A ◁ f ≫ f ▷ B ≫ μ`, giving `(μ ≫ f) ⊵ₗ M ≫ γ`, which `close` identifies with the left side.
Its `one_smul` is `lhs apply (IsMonHom.one_hom f) under action`, `lhs apply (ModObj.one_smul M)`,
`close`.
The `reassociate` and `collect scalars f f` of the §8.4 sketch are optional, because the action
redisplay reassociates; both are now accepted (§2, "block commands of §8.4"), and
`Tests/Demos/R4.lean` follows the sketch.

### Conventional mode: `side via (t)` (approved by Kim)

Interface change (additive): a conventional step that replaces the current side by a term the
user writes. Every existing script and replay is unchanged.

| Command | Judgment | Precondition | Postcondition |
|---|---|---|---|
| `side via (t)` | `InterpEq` step | `t` elaborates, without unassigned metavariables, to a morphism with the side's source and target, and `decide braided` proves `side = t` | side := `t`, exactly as written (no redisplay) |

The side condition `side = t` is closed by the decision of `decide braided` (§2, "Decided
fragments"), with the atoms of both sides read as in that profile: a run of structural steps
(naturality of crossings, hexagons, crossings with units and counits, interchange, coherence)
becomes one line that states the picture it arrives at. `via` cites no law, so it cannot use a
relation between the atoms (`mul_assoc`, `antipode_right`, …): those stay `apply` steps. When
the decision refutes `side = t`, the step fails with `decide/refuted`; when it is inconclusive,
with `unsupported/decide`. In action mode `decide` is not available, so `via` is
`unsupported/decide` there. A side may be omitted (default `lhs`), as for every step. The
selection is cleared.

| Code | When | Message |
|---|---|---|
| `decide/refuted` | `decide braided` refutes `side = t` | `` `{side} via`: the {side} is not equal to the term: {reason} `` |
| `unsupported/decide` | `decide braided` is inconclusive on `side = t`, or the block is in action mode | `` `{side} via`: no decision in `braided` that the {side} equals the term: {reason} `` / `` `{side} via` closes its side condition by `decide braided`, which is not available in action mode `` |
| `goal/mvars` | `t` has unassigned metavariables after elaboration | `` the term of `{side} via` contains unassigned metavariables; write the whole picture `` |

Example (`Tests/Reproofs/R6MulAntipode.lean`, `mul_antipode₂`): the forward hexagon read
backwards and the naturality of the fused crossing become one step,

```
    lhs via (Δ[A] ▷ A ⊗≫ A ◁ (β_ A A).hom ≫ A ◁ Δ[A] ▷ A ⊗≫  -- x₂ crosses y before Δ y
      A ◁ A ◁ 𝒮[A] ▷ A ≫ A ◁ A ◁ A ◁ 𝒮[A] ⊗≫ A ◁ μ[A] ▷ A ⊗≫ μ[A] ▷ A ≫ μ[A])
```

Rationale: a run of structural braided moves is easier to read as the picture it reaches, and
`decide braided` already checks such equations; the step reuses its codes.

### Conventional mode: block commands of §8.4 (interface request, PLAN §8.2 C3)

Interface change (additive): the commands that PLAN §8.2 C3 lists for the readable scripts and
that the §8.4 sketches use. Every existing script and replay is unchanged. Each is lowered to the
C2 step functions of the layer tactics (§3), so the proof term is the C2 one.

| Command | Judgment | Precondition | Postcondition |
|---|---|---|---|
| `side insert ←? r above (t)` / `below (t)` | `InterpEq` step | exactly one layer of the side has atom or displayed factor `t` (`select/ambiguous` otherwise; a factor with its whiskering names one); the source of `r` (target with `←`) has no layers; its ports fit on the inputs (`above`) or outputs (`below`) of that layer | the other side of `r` is inserted there (`insertNear`); redisplayed |
| `side insert_unit above (t) [#k]` / `below (t) [#k]` | `InterpEq` step | as `insert`, with `r` ranging over the laws of the block's template (own or inherited) with an empty side, read from that side (`insertionsAt`: `MonoidObject.one_mul` read right to left inserts `η ▷ M ≫ μ`), that fit on the wires of the layer; exactly one, or at least `k`, in the registry's order | the unit is inserted (`insertAt` at the cut and wire of the candidate); an ambiguous `insert_unit` lists the candidates as `insert` steps |
| `side fold ←? r [#k] [at s]` | `InterpEq` step | as `apply ← r` (`apply r` with `←`): the target of `r` occurs | the target is folded into the source of `r`; redisplayed |
| `side reassociate` | `InterpEq` step | the side reifies (`action` only in action mode, where it is accepted without the word as well) | side := its canonical layered display (`normalize monoidal`, `bicategory` or, in action mode, `action` with a side); unchanged when it is already displayed so |
| `whisker` | `InterpEq` reduction | some strands `L` (on the left) or `R` (on the right) pass beside every layer of both sides | goal := `l₀ = r₀`, where `l = L ◁ l₀ ▷ R` and `r = L ◁ r₀ ▷ R` up to coherence; `l = r` follows by congruence. The new goal implies the old one and may be stronger (whiskering need not be faithful) |
| `side focus s => steps` | `InterpEq` step | `s` resolves to layers `i..j` of the side; the nested steps have no side (or `lhs`), no terminal and no `whisker` | the nested steps edit the composite `w` of layers `i..j` (with their whiskering) on the auxiliary goal `w = ?w'`, giving `h : w = w'`; side := the side with `i..j` rewritten by `h` (`rewriteBlock`, the widest compatible whiskering); redisplayed |
| `side slice s => steps` | `InterpEq` step | as `focus` | as `focus`, with `w` the layers `i..j` without the strands that pass beside all of them (selection under whiskering, PLAN §8.4); `h` is whiskered back by `rewriteBlock` |
| `convolution inverses around t` `case left => …` `case right => …` (last) | `InterpEq` | the goal is `l = r` of morphisms `M ⟶ N` with `[ComonObj M]`, `[MonObj N]`, and `t : M ⟶ N`; both cases are given, each a block ending with a terminal | goals `left : Δ ≫ l ▷ M ≫ N ◁ t ≫ μ = ε ≫ η` and `right : Δ ≫ t ▷ M ≫ N ◁ r ≫ μ = ε ≫ η` (`l ⋆ t = 1`, `t ⋆ r = 1` in `Conv M N`), each closed by its case; `l = r` by `left_inv_eq_right_inv` (`conv_eq_of_inverses`) |

`insert`, `insert_unit`, `focus`, `slice` and `whisker` are monoidal only: in action mode they are
`unsupported/insert`, `unsupported/insert_unit`, `unsupported/focus`, `unsupported/slice` and
`unsupported/whisker`. `fold`, `reassociate` and `convolution inverses` work in both modes (a case
is in action mode when its goal is). The selection is cleared after each of them. Inside `focus`
and `slice` the nested steps start from an empty selection, and their layer numbers are those of
the focused morphism.

Two additions in action mode, used by the R4 sketch:

* `side collect scalars f₁ … fₙ [at s]`: without names, as before, the unique maximal collectable
  range; with names, the unique maximal collectable range among those whose scalars contain each
  `fᵢ` as often as it is named (`collect scalars f f` collects the scalars carrying the two copies
  of `f`). None: `select/no-match` (`` no collectable range of scalars of {side} carries {f…} ``).
* `close` also accepts two sides with the same layers whose scalars agree up to interchange of
  independent layers inside them: each left scalar `φ` is replaced by the right one `ψ`
  (`scalarEditA`, with `φ = ψ` proved by `proveCoherentModExchange`), then `action_close` closes.

**Self-action rules in a monoidal block.** A monoidal goal over the self-action of `C` (a module
action `γ[A,X] : A ⊙ₗ X ⟶ X` with `X : C`) is read with `⊗`. A rule stated with the action
operations (`ModObj.one_smul X : η ⊵ₗ X ≫ γ = (λₗ X).hom`) is restated with `⊗`, `▷`, `◁`, `α_`,
`λ_` when its action is `selfLeftAction` (a checked type ascription; the operations unfold to
them), and an acting category the rule leaves open is the category of `X`. A rule over another
action is `unsupported/action` (`` {r} is stated with the operations of a monoidal action … that
are not the self-action of the goal's category … ``).

The compiled coherence prover checks that the formal objects of every composite it builds meet
(`DiagramCoherence.Prover`, `fSame`). The self-action object `c ⊙ₗ d` lifts to the atom
`of (c ⊙ₗ d)`, not to `of c ⊗ of d`, while `MonoidalCoherence (c ⊗ d) (c ⊙ₗ d)` is found by
unfolding the instance; such a step falls back to Mathlib's `monoidal` instead of producing a
proof that the kernel rejects.

| Code | When | Message |
|---|---|---|
| `select/no-match` | `insert`/`insert_unit`: no layer is `t` | `` pattern {t} does not occur on {side} `` |
| `select/ambiguous` | `insert`/`insert_unit`: several layers are `t` | `` pattern {t} matches {m} times (layers {ks}); name the layer with its whiskering `` |
| `select/no-match` | `insert`: the source of `r` has layers | `` the {source} of {r} has {n} layers; `insert` inserts a rule whose {source} is structural (use `apply` to rewrite layers) `` |
| `select/no-match` | `insert`: the rule does not fit on the layer's wires | `` the {target} of {r} does not fit {above/below} layer {k} `` |
| `select/no-match` | `insert_unit`: no unit law of the template fits | `` `{T}` has no unit law that fits {above/below} layer {k} `` |
| `select/ambiguous` | `insert_unit`: several fit, no `#k` | `` {m} unit laws fit {above/below} layer {k}; add #k to choose: `` and one line `#i: {side} insert ←? ({r}) {above/below} ({t})  -- inserts {material}` per candidate |
| `select/out-of-range` | `insert_unit … #k` with fewer than `k` candidates | `` no unit law #{k} ({m} fit {above/below} layer {k'}) `` |
| `select/no-match` | `whisker`: no outer strand | `` no strand passes on the left or on the right of every layer of both sides `` |
| `unsupported/open-block` | `focus`/`slice`: a terminal or `whisker` among the nested steps | `` the steps of `{focus}` edit the selected layers and end with the last one; … `` |
| `unsupported/focus`, `unsupported/slice` | a nested step with `rhs` | `` the steps of `{focus}` edit the selected layers; write them without a side (or with `lhs`) `` |
| `unsupported/convolution` | the goal or `t` does not fit `conv_eq_of_inverses` | `` `convolution inverses around {t}` needs an equation `l = r` of morphisms `M ⟶ N` with `[ComonObj M]` and `[MonObj N]`, and `{t} : M ⟶ N` `` |
| `select/no-match` | a case other than `left`, `right` | `` `convolution inverses` has the cases `left` and `right`, not `{n}` `` |
| `decode/duplicate-name` | a case given twice | `` case `{n}` is given twice `` |
| `unsupported/open-block` | a case missing, or `convolution inverses` not last | `` case `{n}` of `convolution inverses` is missing `` |
| `unsupported/action` | a rule over an action other than the self-action, in a monoidal block | as above |

Example (`Tests/Demos/R3.lean`, the §8.4 interface example for R3):

```
    diagram conventional using HopfMonoid
      convolution inverses around f
      case left =>
        lhs fold (IsComonHom.hom_comul f)
        lhs apply (HopfObj.antipode_left B)
        lhs apply (IsComonHom.hom_counit f)
        close
      case right =>
        lhs fold (IsMonHom.mul_hom f)
        lhs apply (HopfObj.antipode_right A)
        lhs apply (IsMonHom.one_hom f)
        close
```

and the R4 `mul_smul` field (`Tests/Demos/R4.lean`; the sketch's `(action B M)` is the pattern
`(A ⊴ₗ γ[B,M])`):

```
    diagram conventional using ModuleObject
      rhs exchange f past (A ⊴ₗ γ[B,M])
      rhs reassociate action
      rhs apply (ModObj.assoc_flip M)
      rhs collect scalars f f
      lhs apply (IsMonHom.mul_hom f) under action
      close
```

The sketch's header `using HopfMonoid A, HopfMonoid B` (two templates) is not supported: a block
names one template, and the laws of others are ordinary rule terms.

### Conventional mode: the editor marker `diagram?` as a step

The editor marker `diagram? [r₀, r₁, …]` (`Diagram.Widget.diagramBlockMarker`, declared in
`Diagram/Widget/Edit.lean`) is also a step of a conventional block. It needs `import
Diagram.Widget`; without it the block does not parse. It takes no side and no selector, and the
rule list is optional. The block runs a step of a syntax kind it does not elaborate itself as
the tactic that kind elaborates to (an *extension step*); the marker is the one such step. An
extension step must leave the goal unchanged, otherwise the block fails with
`unsupported/syntax`, and it keeps the current selection.

| Command | Judgment | Precondition | Postcondition |
|---|---|---|---|
| `diagram? [rules]` | none | not the last step (a block ends with a terminal; otherwise `unsupported/open-block`) | goal and selection unchanged; the editor panel is attached to the marker |

The marker proves nothing, so a block with the marker checks exactly when it checks without it.
While the cursor is on the marker, the InfoView shows the diagram editor (`DiagramPanel`) on
the block's goal at that step, with `block` set in its props. The palette is the marker's
rules, as written, followed by the laws of the template registry (`ruleTable`). The panel
offers only the checked candidates that have a block step: on monoidal and bicategory goals
`side exchange at i..i+1`, `side apply ←? r at i..j` and the pattern-directed `side apply ←? r`
(no chosen occurrence) (`EditAction.toBlockStep`), and the block commands below. A rule that is
not an identifier is written in parentheses, `(r)`. The other checked candidates are counted
under the list; they need a tactic line outside the block. `close` is not offered, since the
block already ends with a terminal; delete the marker line to finish.

`exchange` and `apply` are checked as their tactic line (§3), which is what the block lowers the
step to. The block commands of §8.4 are run as steps of the block itself, with the block's
template (the header is read from the server's copy of the document), like the action-mode steps
below (`blockCandidates`, `blockStepFor?`). A rendering is kept when it leaves the goal of the
move's tactic line; `whisker` and `reassociate`, which have none, when they check and change the
goal. The panel requests these with `block: true` (`SuggestParams.block?`).

| Move (selection) | Renderings, in order |
|---|---|
| insertion on a strand at the cut below layer `b` (an inverse pair, a unit law, a marker rule with a structural side; also the cup/cap entry) | `side insert ←? r below (t)` for layer `b`, then `side insert ←? r above (t)` for layer `b+1` |
| the same insertion, when its rule is a law of the registry | `side insert_unit below (t)` / `above (t)`, with `#k` when several unit laws fit |
| a rewrite by `← r` (range or pattern), beside `side apply ← r` | `side fold r`, `side fold r at i..j` |
| any selection | `whisker` |
| any selection on `side` | `side reassociate` (`side reassociate action` over an action) |

A layer `t` is named by its atom, then by its displayed factor with its whiskering
(`select/ambiguous` when the name is not unique, and the next rendering is tried). `focus`,
`slice` and `convolution inverses` open nested steps and are not offered. Example (harness
fixture `widget/test/fixtures/BlockR1.lean`, replay `Tests/Widget/ReplayBlockR1.lean`): R1 from
the panel alone, `lhs insert ← (Iso.hom_inv_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)`,
`lhs fold BraidedMonoidal.hexagon_forward`, the naturality rule of the marker, and
`lhs apply Iso.hom_inv_id`.

A rule candidate that does not check is not dropped silently. When it is a near miss (a marker
rule that does not elaborate in the goal's context, or a rule whose source has as many layers as
the selection; for a registered law, only when its atoms match the selected ones), the panel
lists it under the checked candidates, greyed out and with no Insert button, together with the
code of §4 for the first failure and a short message. The panel reads the code from the
diagnosis of the rule against the selection, layer by layer:

| First failure | Code | Example (`widget/test/fixtures/Rejected.lean`) |
|---|---|---|
| a class instance of the rule that the context lacks | `rule/unlicensed` | R1: `` `SymmetricCategory.symmetry X (𝟙_ C)` requires `SymmetricCategory C`, which `BraidedCategory C` does not provide `` |
| a selected layer whose atom does not unify with the rule's | `select/no-match` | `` layers 1..2 do not match the source of … : layer 2 is `…`, where the source has `…` `` |
| over an action, a layer `c ⊴ₗ t` whose `t` unifies but whose strand `c` does not | `select/no-match` | R4: `` … layer 3, `A ⊴ₗ γ`, acts with `A` on the strand, where the source needs `B` `` |
| all atoms unify, one at another relative wire | `type/port` | R6: `` `HopfObj.antipode_left A` expects port 1 of `𝒮` at wire 1, found wire 2 `` |
| a Prop hypothesis of the rule left open | `rule/side-condition` | `side condition of {rule} not discharged: {goal}` |
| on a strand, a marker rule with a structural side whose other side the wires do not determine | `select/ambiguous` | `` `← Iso.hom_inv_id` does not determine what to insert here: the wires do not fix its metavariables; supply its arguments explicitly `` (`widget/test/fixtures/BlockR1.lean`) |

An insertion on a strand is a near miss when the marker rule has a structural side (no layers);
inside a block, an insertion that does not fit is explained by its `insert` step's own error
(`` the target of {r} does not fit below layer {k} ``).
Otherwise the code is the one the check's error names, or the one its text describes. The
diagnosis never edits the source, and `rpcPrepareEdit` checks every step again and refuses one
that does not check.

**Stale views and malformed requests.** Every view the server hands the panel carries an opaque,
server-owned snapshot token (`Diagram.Widget.Snapshot`): the editor's scene is bound to the
document URI, its version, the marker and the goals at the marker (each in the server's own
elaboration context); the proof reader's view to the URI, the version and the cursor. A move is
previewed (`rpcSuggest`) and inserted (`rpcPrepareEdit`, `rpcReplaceBlock`) only by presenting
the token, so the client names a goal by its index in the view and never sends a goal, a
context or a position of its own. A request that does not fit the document is refused with a
code and edits nothing; the panel then requests a new view by itself and shows the refusal in its
status line:

| Refusal | Code | Message |
|---|---|---|
| the document was edited since the view was made (any change, including a manual edit of the script) | `edit/stale-version` | `` the view was made for version {v} of the document, which is now at version {w}: request a new view; nothing was edited `` |
| the token is unknown (expired, or the server restarted) or is the reader's | `select/stale` | `` this view is unknown to the server or has expired (for example after a restart): request a new view; nothing was edited `` |
| the goals the InfoView sent are not the goals of the current elaboration at the marker | `select/stale` | `` the goals shown are not those of the current elaboration of the document (version {v}) at the marker: wait for the new goals `` |
| the marker range no longer holds `diagram?` (the cursor moved with the text) | `edit/out-of-range` | `` the marker range does not hold `diagram?` `` |
| a goal index beyond the view's goals | `select/out-of-range` | `` no goal number {k}: the view has {n} goal(s) `` |
| a payload that does not decode, an action kind outside the vocabulary, or another protocol version | `decode/version` | `` malformed `{method}` request for protocol 3: {decoder error} `` |

The internal editor's view (`diagram? internal`) is bound to the source text up to the end of its
block and is refused with `select/stale` once that text changes. A move on goal `k > 1` of the
goals at the marker is inserted as `on_goal k => tac`, so it runs on that goal and leaves the
others as they are.

**Cancelled requests and read-only documents.** A request is *superseded* when the user acts
again before its answer arrives: a click on the diagram (a new selection or pick), another
**Insert** or **Undo**, a move of the cursor, or an edit of the document. The panel says so at
once, on a line under its status line, and drops the answer when it arrives, so a late answer is never shown
and a late edit is never applied:

```
diagram [limit/cancelled]: the insertion of `diagram_exchange lhs at 3` was cancelled (the cursor moved); its answer is ignored and nothing was edited
```

When the cursor leaves the marker the panel closes, and the answers of its requests are dropped
without a message. The server itself drops an answer that it computed while the document changed,
and the panel then requests a new view. A document that cannot be edited is shown with **Edits are
unavailable: …** before any click; its moves are still checked and shown and can be copied, and
**Insert**, **Undo** and the reader's **apply to this file** are disabled:

| Refusal | Code | Message |
|---|---|---|
| the document was edited while the request ran (`rpcSuggest`, `rpcPrepareEdit`, `rpcReplaceBlock`, `rpcInternalEdit`) | `limit/cancelled` | `` the document was edited while {the check of the step, …} ran: its answer was dropped; request a new view; nothing was edited `` |
| the file cannot be opened for writing (read-only permissions or file system), for `rpcPrepareEdit`, `rpcPrepareUndo`, `rpcInternalEdit` | `edit/out-of-range` | `` the file `{name}` is read-only: edits are unavailable; nothing was edited `` |

`limit/cancelled` is an inconclusive outcome: it says nothing about the move. A read-only file uses
`edit/out-of-range` (the edit is outside what can be edited); a dedicated code would need an
interface request to `docs/Conventions.md` §9.

In an action block the block steps are `exchange … past`, `collect scalars`, `apply … under
action`, `exchange under action`, `apply` and `exchange at` (`actionBlockSteps`). A move has
several renderings, from the most readable to the most explicit:

| Move (selection) | Renderings, in order |
|---|---|
| exchange of layers `i`, `i+1`, one a scalar `φ ⊵ₗ d` (layer `i`) | `side exchange f… past (t)`, `side exchange f… past k`, `side exchange at i..i+1` |
| rewrite (layers `i..j`) | `side apply r`, `side apply r at i..j` |
| collect (layers `i..j`) | `side collect scalars`, `side collect scalars at i..j` |
| rewrite inside scalar `k` (its layers) | `side apply r under action`, `side apply r under action at k` |
| exchange inside scalar `k` | `side exchange under action`, `side exchange under action at k` |

In `exchange f… past s`, `f…` are the local morphisms that `φ` mentions and `s` is the other
layer, named by its displayed term or its number. Each rendering is run as a step of the block
itself, with the block's template (the header is read from the server's copy of the document),
through the action reifier. The first rendering that leaves the same goal as the move's tactic
line is the candidate's block step; a move with none is counted under the list. The rules
offered on a range of action layers are the marker's, then the registered laws that `lawsAt`
checks by the action rewrite `rwA`; inside a scalar, the registered laws that rewrite the
selected layers of `φ`. Example (`Tests/Demos/EditBlockR4.lean`, harness fixture
`widget/test/fixtures/BlockR4.lean`): selecting rhs layer 3 of `mul_smul` offers
`rhs exchange f past (A ⊴ₗ γ)` and `rhs reassociate action`.
Insert writes the step as a new line above the marker, at the marker's indentation, so the
marker then shows the goal after the inserted step. Example (`Tests/Demos/EditBlockR3.lean`):

```
    diagram conventional using HopfMonoid
      lhs apply ← (IsComonHom.hom_comul f)
      diagram? [HopfObj.antipode_left B, HopfObj.antipode_right B, IsComonHom.hom_counit f]
      lhs apply (HopfObj.antipode_left B)
      lhs apply (IsComonHom.hom_counit f)
      close
```

The marker is not accepted in internal blocks. As a tactic outside a block (`diagram? [rules]`
on its own line), the same marker inserts tactic lines instead (`docs/ClickThrough.md`).

## 3. Elaboration targets (conventional mode)

| Script command | Layer tactic (C0, `Diagram/Tactic/Conventional.lean`) |
|---|---|
| `side apply [←] r at i..j` | `diagram_rw side [← r] at i j` |
| `side apply [←] r #k` | `diagram_rw side [← r] occ k` |
| `side exchange at i..(i+1)` | `diagram_exchange side at i` |
| action mode: `side apply [←] r at i..j` | `action_rw side [← r] at i j` |
| action mode: `side apply [←] r` (no selector) | `action_exchange side at i` for each exposing exchange, then `action_rw side [← r] at i j` |
| action mode: `side exchange at i..(i+1)`, `side exchange f… past s` | `action_exchange side at i` |
| action mode: `side collect scalars at i..j` | `action_collect side at i j` |
| action mode: `side apply [←] r under action at k` | `action_scalar_rw` at scalar `k`, pattern-directed inside it |
| action mode: `side apply [←] r under action` spanning scalars `i..j` (or `at i..j`) | `action_collect side at i j`, then `action_scalar_rw` at scalar `i` |
| action mode: `side exchange under action at k` | `action_scalar_exchange side at k i` |
| action mode: `close` | `action_close` |
| `close` | `diagram_close` |
| `normalize monoidal` / `bicategory` | `proveCoherent` (the compiled prover, `monoidal`/`bicategory`) |
| `normalize planar` | `proveCoherentModExchange` (as `diagram_close`), else `decideLayered` |
| `normalize braided` | `proveCoherentModExchange`, else `provePermBraid` (as `diagram_braid`), else `decideBraided`: `decideBraidWords` for braids of single strands, `decideBeaded` for braids with beads, `decideCoupons` for atoms of any arity, otherwise `decideLayered` with braid moves |
| `side normalize planar` / `braided` | `planarNormalize` on the side; for a braid of single strands, `braidNormalize?` (Garside's normal form); with beads, `beadNormalize?`; with other atoms, `couponNormalize?` |
| action mode: `side normalize action` | the side's `reifyA` display (`Term.denote_toPath`) |
| `decide p?` | `planar`: `decideLayered`; `braided`: `decideBraided`, as for `normalize braided` |
| `diagram? [rules]` | the marker tactic (`Diagram.Widget.diagramBlockMarker`): goal unchanged |
| `side via (t)` | `replaceSide` by `t`, with `side = t` proved by `decideBraided` (as `decide braided`) |
| `side insert ←? r above (t)` / `below (t)` | `insertNear` (as `diagram_insert side [←? r] above t` / `below t`) |
| `side insert_unit above (t) #k` | `insertAt` at the candidate's cut and wire (as `diagram_insert side [←? r] at k wire n`) |
| `side fold ←? r …` | as `side apply ←?' r …` with the direction reversed |
| `side reassociate` | as `side normalize monoidal` / `bicategory` (action mode: `side normalize action`) |
| `whisker` | `proveCoherent` for `l = L ◁ l₀ ▷ R` and `r = L ◁ r₀ ▷ R`, then `congrArg` |
| `side focus s => …` / `side slice s => …` | the nested steps on `w = ?w'`, then `rewriteBlock` (as `diagram_rw side [h] at i j`) |
| `convolution inverses around t` | `refine conv_eq_of_inverses t ?left ?right` (as `diagram_convolution around t`), then each case as a block |
| action mode: `close` with scalars equal up to interchange | `action_scalar_rw` by `proveCoherentModExchange` on each differing scalar, then `action_close` |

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
| `unsupported/occurrence` | conventional: `apply r #k` with `at s` or a selection, or in action mode (message `` `#k` is not supported in action mode; use a pattern selector `at (t) #k` ``) | `` `apply r #k` with a selection is not supported in conventional mode yet; the selection already fixes the occurrence `` |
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
| `unsupported/colimit` | internal: `contract` meets two distinct labels of maximal dimension (a least upper bound, if any, depends on the signature) | `two distinct labels share the maximal dimension: …` |
| `unsupported/orientation` | internal: `contract` meets one generator of maximal dimension with several orientations (counted as homotopy-rs does; the core has no arrow between orientations of one generator) | `the points of maximal dimension are generator {g} with several orientations; …` |
| `unsupported/smooth` | internal: `expand … smooth` without an `in` path | `smoothing applies to an expansion propagated through a path (`in h …`)` |
| `unsupported/bias` | internal: `contract … bias` with other than two cospans | `a bias is supported for a contraction of two cospans only` |
| `move/no-expansion` | internal: `expand` has no candidate, or the smoothing of `contract … smooth in p` does not propagate | the reason (`no component …`, `single component …`, …) |
| `type/untyped` | internal: the move cell fails the typing gate | `the {move} is not locally typed: it is not a homotopy of the presentation` |
| `select/no-match` | action: `exchange f… past s` with no neighbouring scalar mentioning `f…` | `no scalar layer next to layer {k} mentions {f…}` |
| `select/no-match` | action: `apply r` with no matching range | `no layers of {side} match the {source/target} of {rule}` |
| `select/no-match` | action: `apply r under action` with no scalar containing the source | `no scalar of {side} contains the {source/target} of {rule}` |
| `select/no-match` | action: `exchange under action` with no independent pair | `no two adjacent layers inside a scalar of {side} are independent` |
| `select/ambiguous` | action: several candidate windows, neighbours, ranges or scalars | `… matches {m} times (layers {ranges}); add `at s` to choose` (and the analogous messages) |
| `unsupported/action` | an action-only command in a monoidal block | `` `{command}` is not supported in monoidal mode yet `` |
| `unsupported/slide` | `slide` in an action block | `` `slide` is not supported in action mode yet `` |
| `unsupported/syntax` | `exchange f… s` without `past` | ``expected `exchange f… past s` `` |
| `unsupported/syntax` | an extension step (such as `diagram?`) that changes the goal | `an extension step must leave the goal unchanged` |
| `unsupported/convolution` | `convolution inverses around t` on a goal that is not `l = r : M ⟶ N` over a comonoid and a monoid | `` `convolution inverses around {t}` needs an equation … `` |
| `unsupported/action` | monoidal block: a rule over an action that is not the self-action of the goal's category | `` {r} is stated with the operations of a monoidal action … `` |
| `unsupported/<feature>` | command or mode not implemented | `{command} is not supported in {mode} mode yet` |

The C0 layer tactics should adopt these codes in their messages (currently `diagram: …` /
`action: …` without a code); this is a pending interface request against C0.
