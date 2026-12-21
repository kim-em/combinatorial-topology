# K2: reference typing

PLAN §7 K2. Builds on K0 (codes, `Theory.Shape`), N3 (`Theory.Normalize.Relative`) and K1
(`CheckedPres`, atomic cones).

## 1. Files

| File | Contents |
|---|---|
| `Diagram/Typing/Point.lean` | Points of a code (`points`), the label at a point (`labelAt`), iterated boundaries, and `portGen`: the generator each frame label of an atomic cone carries. |
| `Diagram/Typing/Label.lean` | `labLevel sig`: the label level. Objects are `Cell0`; morphisms are `(a, label, b)`, and a step has to pass K0's `checkLabel`, which types each port by the generator recorded in `GenEntry.ports` (`sigPortGen`). `lawful_labLevel` proves it is an N3 `Lawful` (rigid) level whenever `LabelLawful` holds. `labelLawful?` decides that, and `labelLawful?_sound` proves the decision correct. |
| `Diagram/Typing/Decode.lean` | `decD`/`decR`: sparse codes to dense `Zⁿ(labLevel)` (`sparseToDense` at each level). |
| `Diagram/Typing/Nbhd.lean` | Embedding trees `Emb`, `restrict`, `pullback`, and the minimal neighbourhood `nbhd` of a point, defined at every level. |
| `Diagram/Typing/Sound.lean` | Decode soundness: `ObjSound`/`MorSound`, `decZ_sound` (one level), level zero, `decD_sound_one`. |
| `Diagram/Typing/Typed.lean` | Boolean equality `eqOps` and `eqOps_sound`; `nf` (N3 normal form, empty sink); `idTo`; `sides`, `PointTyped`, `LocalTyped`, `pointOK`, `checkLocal`; `pointOK_iff`, `checkLocal_iff`. |
| `Tests/Typing/Local.lean` | Kernel `decide` checks on K1's monoid. Typed: `x`, `f`, `m`, `e`, `(m f);m`, `f m`, `assoc`, plus `labelLawful?`. Rejected: `m`'s cone with the wrong generator, the wrong orientation, or a mislabelled port. |

## 2. The predicate

`PointTyped P m d p` holds when `p` is labelled by a positively oriented `c` with generator
`g` of dimension `k ≤ m`, and `NF(d//p) = NF(Id^{m-k} ⟦g⟧)`. Both sides are taken over
`labLevel P.sig`, so the comparison checks orientation, the source and target generators
of every incidence, frame labels (ports), and both boundaries, not only `g`. The restriction
uses `p` itself (note 06's `//ip_g` typo corrected). `LocalTyped` is `∀ p ∈ points`. It
quantifies over a finite set, so it does not depend on traversal order.

The predicate is applied **before normalisation**: the neighbourhood is cut from the code as
given, and only then normalised.

Ports are typed by one source of truth: K0's `GenEntry.ports` records the generator at each
port, and `checkLabel` checks it (#33). K2 reads the same table (`sigPortGen`). Before #33,
K2 carried its own typing `pg` read off the atomic cones. Without it the monoid's table was
not lawful (an `f → m` step with an `x` port). Now it is lawful under K0's own typing, and
the test proves this by `decide +kernel`. `portsAgree_eq` shows that any typing agreeing
with `checkLabel` gives the same ports.

## 3. Proved

- `lawful_labLevel`, `labelLawful?_sound`;
- `eqOps_sound`: Boolean equality decides equality of dense diagrams in every dimension;
- `pointOK_iff`, `checkLocal_iff`: `checkLocal = true ↔ LocalTyped`, with `LocalTyped` stated
  using propositional equality of normal forms.

All use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no
`native_decide`.

## 4. Not yet done (K2 obligations still open)

1. **Decode soundness** (in progress, `Diagram/Typing/Sound.lean`): if the K0 check succeeds,
   the decoded diagram is `ObjOK`.
   - Done:
     - `decZ_sound`: one level, for diagrams, given `ObjSound` and `MorSound` below.
     - `objSound0` and `morSound0`: level zero, with no hypothesis on ports.
     - `decD_sound_one`: 1-diagrams.
     - `Signature.rulesTyped` / `comp_checkR` (K0, `Core/Rules.lean`): the level-0 gap.
       A hand-written table must type each composite by its source generator. Under that,
       level-0 composition is closed.
     - `morSound_succOps` (`Diagram/Typing/SoundMor.lean`): `MorSound` one level up. The
       dense map `decZM` of a checked sparse rewrite is `ZMap.OK` between the decoded
       endpoints. The hypotheses at the level below are `ObjSound`, `MorSound`, `DecId`
       (the identity decodes to the identity), `DecComp` (composites decode to composites)
       and a `Lawful` label level. Each `keep` segment gives an identity body, discharged
       by `Lawful`. Each cone's equations, decoded through `DecComp`, give `left`, `right`,
       `inner` and `empty`.
     - `segsOK_slices`: the slices of a spliced diagram. At segment boundaries the regular
       slices are the domain's. At a `keep` the singular slice is the domain's; at a cone it
       is the cone's target slice.
     - `decId_succOps`: `DecId` one level up. `decId0`, `decComp0`: level zero.
     - `morSound_one`, `decD_sound_two`: rewrites of 1-diagrams and 2-diagrams, for a lawful
       label table (`LabelLawful`, decided by `labelLawful?`).
   - Remaining: `DecComp` one level up, i.e. `decZM` of `compS f g` is `ZMap.comp` of the
     decodings. K1's `compOK_succOps` and its segment lemmas (`Internal/CompCheck.lean`)
     are the starting point. After that, induction on the dimension.
2. **Neighbourhood correctness**: `nbhd` yields the minimal neighbourhood (Dorn's `A//p`).
3. **Invariance under permitted degeneracies** (identity levels, weak units).
4. **Formation rules preserve `LocalTyped`** (composition, identity, whiskering, attach), and
   the derivations are interpreted soundly.
5. **Atomic cones are typed** for every K1 presentation (Dorn's crux). This is checked only
   on examples so far.
6. **Orientation**: `neg`/`zero` points need the reflected cone and the cancellation evidence.
   This fragment rejects them.
7. **Completeness**: generating every locally typed diagram is a separate theorem (PLAN),
   and it is out of scope.
