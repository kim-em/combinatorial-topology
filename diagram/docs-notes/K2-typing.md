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
| `Diagram/Typing/SoundMor.lean` | `MorSound` one level up (`morSound_succOps`), `DecId` one level up, the slices of a spliced diagram (`segsOK_slices`), position lemmas for segments and merged witnesses. |
| `Diagram/Typing/DecComp.lean` | `mergeSegs_flat` (the singular witnesses of a merged composite, by position), `segsOK_wit`, `decComp_succOps`. |
| `Diagram/Typing/DecInj.lean` | `DecInjO`, `DecInjM`, `IdOK`; `segs_unique`; `decInjO_succOps`, `decInjM_succOps`; level zero. |
| `Diagram/Typing/SoundAll.lean` | The bundle `Sound`, `compAssoc_of_dec`, `Sound.succ`, `sound0`, `compOK0`; `sound_ops`, `decD_sound`, `decR_sound`: every dimension. |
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
  using propositional equality of normal forms;
- decode soundness (below).

**Decode soundness** holds in every dimension, for a lawful label table (`LabelLawful`,
decided by `labelLawful?`). `decD_sound`: a checked `n`-diagram decodes to a valid object
of `Zⁿ(labLevel sig)`. `decR_sound`: a checked `n`-rewrite decodes to a valid morphism
between the decoded endpoints. The proof is a joint induction (`sound_ops`) on the bundle
`Sound`:
- `ObjSound`, `MorSound`: decode soundness for diagrams and rewrites
  (`objSound_succOps` via `decZ_sound`; `morSound_succOps`).
- `DecId`, `DecComp`: identities and composites decode to identities and composites
  (`decId_succOps`; `decComp_succOps`).
- `DecInjO`, `DecInjM`: decoding is injective on checked codes (`decInjO_succOps`,
  `decInjM_succOps`).
- `IdOK`, `CompOK`, `CompAssoc`: the codes have checked identities, checked composites
  (K1's `compOK_succOps`) and associative composition (`compAssoc_of_dec`).
- `Lawful`: the label level is lawful (`Lawful.zz` one level up).

How the pieces fit:
- `decComp_succOps`. `compOK_succOps` makes the composite checked, so `morSound_succOps`
  decodes it. The singular maps compose (`compS_dense`), and so do the regular maps
  (`regDual_comp`). The regular components are identities, which compose by `Lawful`.
  The singular components come from `mergeSegs_flat`. Under a `keep` of `g`, the merged
  witness is `f`'s. Under a cone of `g`, it is `g`'s witness over a `keep` of `f`, and the
  lower composite of the two over a cone of `f`. That lower composite decodes through
  `DecComp` one level down. Identity-body stripping does not change the witnesses.
- `decInjM_succOps`. The two codomains decode to the same zigzag, so they are equal
  (`decInjO_succOps`). The singular maps and witnesses agree, the witnesses by `DecInjM`
  one level down. `segs_unique` then recovers the segments. A `keep` against a width-one
  cone with an identity witness is ruled out because `checkCone` rejects identity cones.
  Cone sources come from the domain and targets from the codomain. Regular witnesses are
  recomputed from the cone equations (`chain_reg_unique`).
- `compAssoc_of_dec`. Both bracketings decode to the same composite in the lawful level
  (`Lawful.assoc`), so they are equal by `DecInjM`. Level zero has checked composites
  under `LabelLawful.closed` (`compOK0`).

All use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no
`native_decide`.

## 4. Not yet done (K2 obligations still open)

1. **Neighbourhood correctness**: `nbhd` yields the minimal neighbourhood (Dorn's `A//p`).
2. **Invariance under permitted degeneracies** (identity levels, weak units).
3. **Formation rules preserve `LocalTyped`** (composition, identity, whiskering, attach), and
   the derivations are interpreted soundly.
4. **Atomic cones are typed** for every K1 presentation (Dorn's crux). This is checked only
   on examples so far.
5. **Orientation**: `neg`/`zero` points need the reflected cone and the cancellation evidence.
   This fragment rejects them.
6. **Completeness**: generating every locally typed diagram is a separate theorem (PLAN),
   and it is out of scope.
