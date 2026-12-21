# M4: an original plugin stressing 3-cells

PLAN §8.1 (table row "Pivotal 3-category extension", extension acceptance test), §10.2 M4.

`Tests/Plugins/Adjunction3.lean` is a third-party-style plugin in one downstream file. It needs
no change to the core syntax, the tactics or the frontend. It declares a small typed fragment of
a 3-category with an adjunction `f ⊣ g`:

- the unit and counit (a cup and a cap);
- an endomorphism `alpha` and a cell `alphaM` standing for its mate;
- the cusp 3-cells `cuspL`, `cuspR` and their inverses;
- two rotation 3-cells, `rotCup` and `rotCap`;
- the cusp-inverse coherences, as relations between parallel 3-diagrams.

It is not a definition of a pivotal 3-category.

What it exercises, all through the generic machinery:

- **Registration.** There is one T0 registry entry. The cells keep their dimension (0–3, with
  the relations at 4).
- **Tactic-built 3-cells.** `diagram internal using`:
  - straightens both snakes;
  - inserts a snake above or below `alpha` with `#k`, which gives two different 3-cells with
    equal boundaries;
  - composes cells (`Cell.comp`);
  - runs a two-event **rotation movie**, in which `alpha` slides around the cup and then the
    cap. Each attachment is found whiskered inside the current target.
- **Viewer.** `#diagram_view`, `sliceAt` and `nsceneAt` work on the movie. The frames are the
  checked boundaries and the mate frame, and the events are labelled `rotCup` and `rotCap`.
- **Rejections.**
  - The cap rotation before the cup rotation.
  - A relation used as a cell.
  - A 2-cell attached to a 3-cell.
  - A non-parallel cusp declaration.
  - A **missing coherence**: without `cuspL'` the snake cannot be expanded from `id f`, and
    attaching the contraction at the source builds the opposite direction, because no inverse
    is inferred.

## Additive core changes

- `Diagram/Tactic/Internal.lean`, `cellPortsOf`. The ports of a cell of dimension ≥ 3 are the
  cells of dimension k−1 in its boundary terms, left to right. For example, `cuspL` has ports
  `[eta, eps] → []`. Before this change they were empty. Cells of dimension ≤ 2 are unchanged.
- `Diagram/Theory/Template/Basic.lean`, `Generator.defaultShape`. A cell of dimension ≥ 3 with
  no glyph has the generic shape `movie`, which is rendering by dimension (PLAN §8.1 item 5).
- `#diagram_template` prints `(dimension k)` for k ≥ 3. Existing outputs are byte-identical.

## Not expressible yet

The **swallowtail** compares `eta ; (cuspL g)` with `eta ; (f cuspR)`. Their sources differ
by an interchanger, and the boundary terms have no interchanger. `diagram internal using` has
no `contract`/`expand` step either: those words are reserved in `docs/Syntax.md`. So the
swallowtail cannot be stated, and the rotations are generators rather than consequences of the
cusps. The next step is an interchanger boundary term plus `contract`/`expand` steps, which
would produce the hand-written codes of `Tests/Internal/EckmannHilton.lean`.
