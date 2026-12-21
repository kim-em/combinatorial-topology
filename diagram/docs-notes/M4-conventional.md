# M4: the conventional `diagram` block

PLAN §8.2 C3, `docs/Syntax.md` (frozen grammar, unchanged), §10.2 M4.

`Diagram/Tactic/Block.lean` elaborates the conventional half of the block grammar, which until
now had only its layer-tactic targets (`diagram_rw … at i j`, `diagram_exchange`,
`diagram_close`). The internal half is `diagram internal using` (K1). The C3 smoke test runs
verbatim:

```lean
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F X' Y')
    close
```

## Lowering

Each step calls the C2 step functions that the layer tactics call. A step factors the side by
coherence, applies `congrArg` on an explicit whiskering context, uses the rule, and redisplays
with `monoidal` (or `bicategory`). There is no new proof machinery, and the occurrence
invariant holds as before: after each step, layer `k` is the `k`-th displayed `≫` factor.

| Step | Function (as tactic) |
|---|---|
| `side? select s` | records the range; goal unchanged |
| `side? apply ←? r at s` | `rewriteBlock` (`diagram_rw side [←? r] at i j`) |
| `side? apply ←? r` | the selection on that side, otherwise `rewriteAuto` (`diagram_rw side [←? r]`) |
| `side? exchange at s` | `exchangeLayers` (`diagram_exchange side at i`); `s` is `i..i+1`, or `i` |
| `side? slide f… at s` | `rewriteAuto` by a naturality law of `T` for the selected atom, at an occurrence including it |
| `close` | `proveCoherentModExchange` (`diagram_close`) |

## Template and arguments

`using T a₁ … aₙ` resolves `T` as `diagram_template` does. The `aᵢ` are values for `T`'s
explicit telescope parameters, in order, and they must be on the line of `using`. They may be
omitted, in which case unification determines the parameters. Template arguments are used in
two ways:

- A rule identifier naming a law of `T` denotes the law's declaration, with the telescope
  instantiated by the arguments. Here `slide` is `LaxTensor.slide` at `F`. Any other rule is
  elaborated as an ordinary term, as in `diagram_rw`.
- In a pattern selector `(t) #k`, an identifier naming a generator of `T` stands for the
  generator's head constant, provided it is not a local variable. So in `(mu F X' Y')`, `mu` is
  `Functor.LaxMonoidal.μ`. The pattern's layers are matched against consecutive layers of the
  side, and the matches are ordered by first layer.

`slide f… at s` needs `s` to select one atom with a head constant `h`. The candidate laws are
the equational laws of `T` with `h` among both their left and right index keys. Each candidate
is tried in each allowed direction until one rewrites an occurrence that contains the atom and
whose instance mentions every named morphism. This happens before any change is committed.

## Errors

The codes and messages follow `docs/Syntax.md` §4:

- `goal/not-equation` and `goal/mvars` for the goal;
- `select/out-of-range`, `select/ambiguous` (with the matched layers) and `select/no-match` for
  selectors and for rules that do not fit;
- `rule/unlicensed` for `slide` through an atom for which `T` has no naturality law;
- `coherence/failed` for `close`;
- `unsupported/open-block` when a block does not end with `close`;
- `unsupported/internal` and `unsupported/arguments` for the template.

When an underlying C0 tactic fails, its message is appended under the coded line.

## Editor: an alternative output

The default output is still one tactic line per action (`EditAction.toTactic`), and the RPC,
protocol and bundle are unchanged. There is now a second renderer:

- `EditAction.toBlockStep` renders `exchange`, `rewrite`, `pattern` (first occurrence) and
  `close` as block steps. Kinds outside the grammar (sets, braiding slides, inserts, chosen
  occurrences, the action fragment) are refused.
- `blockScript` assembles a block.

`Tests/Widget/BlockOutput.lean` renders the planned C3 and R3 actions both ways, checks the
block with the editor's own `checkTactic`, and then runs it.

## Tests

`Tests/Template/Block.lean` covers:

- C3 verbatim, with `#print axioms`;
- the registry's `LaxMonoidalFunctor`;
- a law by name at a range and through `select`;
- `←` on the right-hand side;
- pattern selectors with `_` and `#k` across two functors;
- R3's two convolution branches as blocks;
- rejections.
