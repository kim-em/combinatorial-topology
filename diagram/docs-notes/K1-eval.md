# K1-eval: evaluation of internal diagrams in stated models

PLAN §7.1 K1 (second semantics), §2.2 (five relations). Builds on K1 (`CheckedPres`, `Cell`,
atomic cones). Covers dimensions `n ≤ 2`, with one event per singular height in dimension 2.

**Release label.** The internal mode is still the *free-presentation release*: evaluation is
established for stated models of dimension `n ≤ 2` and for 2-cells with one event per singular
height. Evaluation of general (multi-event, `n = 3`) diagrams is not established.

## 1. Files

| File | Contents |
|---|---|
| `Diagram/Internal/Eval/Model.lean` | Declared boundaries (`bd1`, `bd2`, `bd3`, `atom2`). Letters and words (`letter?`, `wEnd`). `Gens1` and the unbiased composite `evalW`, `evalW_append`. `Model0` (sets), `Model1` (categories). Events (`evOK`, `evApply`, `seqOK`, `seqApply`, `evCode`, `seqCode`). `Gens2`, `evalEv`, `evalEv_eq`, `evalSeq`. `Model2` (strict 2-categories). |
| `Diagram/Internal/Eval/Eval.lean` | `evalCell1`, `evalCell1_comp`. `readEv`, `Tagged`/`taggedB`, `seqCode_inj`. `decodeEv`, `resolve`, `resolve_sound`, `resolve_complete`. `Resolution`, `Cell.resolve?`, `Resolution.ext_tagged`, `evalCell`, `evalCell_unique`. `Gens2.evalSeq_append`. |
| `Diagram/Internal/Eval.lean` | Aggregate. |
| `Tests/Internal/Eval.lean` | The monoid in a monad (`monModel`), Eckmann–Hilton (`eh`), resolution by `decide`, the negative test. |
| `Tests/Internal/EvalAxioms.lean` | Axiom audit. |

## 2. Stated models

A model of `P` in dimension `n` interprets generators of dimension `≤ n` and proves every
declaration of dimension `n + 1` (cell or relation) and every relation of dimension `≤ n` as an
equation between the values of its sides. Nothing is generated. A model that omits a proof does
not typecheck (`Tests/Internal/Eval.lean`, `Fields missing: eq3`).

- `Model0 P α`: points in a set; 1-dimensional declarations are equalities of points.
- `Model1 P C`: a Mathlib category. A 1-diagram is a word of letters, one per cospan. A letter is
  a weak unit or `x → g ← y` through the source and target ports of a positive 1-generator
  `g : x → y` (as declared). `evalW` is the unbiased composite: one value for each composable
  word. `evalW_append` is the unbiased associativity law.
- `Model2 P B`: a strict 2-category (`Bicategory` + `Bicategory.Strict`). A monoidal category is
  the one-object case (`MonoidalSingleObj`). The test proves that `C ⥤ C` is strict as a
  one-object 2-category.

Generators are assigned on their **declared** boundaries (`bd1`, `bd2`), so the interpretation
of a 2-generator is a 2-cell between the values of its declared boundary words.

## 3. Events, resolution and evaluation

An event `(k, i)` applies the 2-generator `i` at letter offset `k` of a word. It is typed
(`evOK`) when the block at `k` is the declared source of `i`, the prefix ends at its start
point, and both declared boundaries are typed words between the same points. Its code is the
atomic cospan of `i` shifted by `k` (`evCode`). This is what `attach … at target` and
whiskering produce. An event list is a bottom-up formation sequence: vertical composites of
whiskered generators.

`evalEv` is `eqToHom ≫ (U ◁ ⟦i⟧) ▷ V ≫ eqToHom`, where `U` and `V` are the values of the prefix
and the suffix. `evalSeq` is the vertical composite. `evalEv_eq` states the value from its data,
and the proofs use it.

`resolve` reads each cospan of a 2-diagram as an event (`readEv`: the index of its single
forward cone and the generator at its singular point). It keeps the event only if the event is
typed on the current word and its code is exactly the cospan. So:

- `resolve_sound`: a resolution is a typed event list whose code is the input.
- `resolve_complete`: on a tagged presentation (each atomic 2-cone reads as its own generator at
  offset 0, `Tagged`, decided by `taggedB`), every typed event list is found from its code.
- `seqCode_inj`: on a tagged presentation the code determines the events. Hence
  `Resolution.ext_tagged`: a checked cell has at most one resolution, and `evalCell` depends
  only on the code (`evalCell_unique`).
- Composition laws: `evalCell1_comp` (dimension 1, `Cell.comp`), `evalSeq_append` (dimension
  2, concatenation of event lists).

Typing is decided on codes. A checked code that fails it has no value (`resolve? = none`); no
value is invented.

## 4. Tests

- **Monoid in a monad.** `Mon` is evaluated in `MonoidalSingleObj (C ⥤ C)` at `T` with
  `MonObj T`: `f ↦ T`, `m ↦ μ`, `e ↦ η`. The 3-cells `assoc`, `lunit` and `runit` are proved
  from `MonObj.mul_assoc`, `one_mul` and `mul_one` (`assoc_val`, `lunit_val`, `runit_val`). The
  proof method: rewrite each event with `evalEv_eq`, then close by a lemma in clean form
  (`assoc_key`) whose identities match the `eqToHom`s definitionally.
- **Eckmann–Hilton.** `a ; b` and `b ; a` are different codes (`Tests/Internal/EckmannHilton`),
  and their values agree in every strict 2-category (`eh`, from `scalar_comm`: endomorphisms of
  `𝟙` commute in any bicategory).
- Resolution of `m ; m`, `(f m) ; m` and a rejected code, by kernel `decide`.

## 5. Not done (next deliveries)

- **Resolution theorem.** That every checked, locally typed (K2 `LocalTyped`) 2-diagram with one
  event per singular height passes `resolve`. `resolve` is a decided check; the theorem
  needs two facts: that K2's local typing at a 1-generator point gives the declared boundary,
  and that a shifted atomic cospan applied to a word gives the spliced word (K2's whiskering
  lemmas, `wt/k2-whisker`, not yet on main).
- **Formation trees with whiskering nodes** (`GComp`). Their flattening to event lists and the
  whiskering coherence law (`evalSeq` of shifted events equals `U ◁ evalSeq ▷ V`) are not done.
  Neither is a proof that the tree's code checks; composition is proved by `Cell.comp`.
- **Several events per height** and the binary interchanger as an elementary homotopy
  (`whisker_exchange`).
- **Soundness for normalisation (step 4):** N4 `Equivalent` implies equal evaluation.
- **`n = 3`:** the Gray interchanger (step 5).
- A 3-dimensional declaration whose sides do not resolve imposes no obligation in `Model2`
  (`eq3` quantifies over resolutions). This is correct for one-event sides. For other sides the
  obligation is vacuous until multi-event evaluation exists.
- `Diagram/Internal.lean` (not owned here) does not import `Diagram.Internal.Eval` yet.
