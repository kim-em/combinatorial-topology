# M3: Eckmann–Hilton and the 5D syllepsis (verified calculus)

PLAN §10.2 M3, "Full Eckmann–Hilton example, then a 5D syllepsis benchmark".  Every
homotopy is a checked K1 code over the computed signature of a two-generator presentation.
No generator is added for any homotopy.  N3's absolute normaliser over the label level
(`Diagram.Typing.nf`, which sees frames and orientations) certifies the endpoints.

## Files

* `Tests/Internal/EckmannHilton.lean` (existing, K1): scalars `a b : id x ⇒ id x`, and the
  half braid `a ; b ⇛ b ; a` as a checked 3-cell (`halfBraidCell`).
* `Tests/Internal/EckmannHiltonNF.lean`: normal forms and typing of the 3D argument.
  * `labelLawful? EH.sig`.
  * `a ; b`, `b ; a`, the side-by-side diagram and the 3-cell are their own normal forms.
  * The endpoints have different normal forms.
  * `a ; b` padded with an identity cospan is checked, is not normal, and normalises to
    `a ; b`.
  * `LocalTyped` holds for the endpoints and the 3-cell.
* `Tests/Internal/Syllepsis.lean`: scalars two levels down, `a b : id (id x) ⇛ id (id x)`.
  * Dimension 3: `ab3`, `ba3`, `side2` (`a` below `b` in direction 2) and `side1 l` (`a`
    left of `b` in direction 1 iff `l`).
  * Dimension 4: the braids `braid2` (through `side2`) and `braid1 l` (through `side1 l`),
    each a contraction followed by an expansion.
  * Dimension 5: `K2 l` contracts `braid2` onto the one-cospan 4-diagram `M l`, with singular
    witnesses `s21 l` that rotate `side2` into `side1 l`.  `K1 l` contracts `braid1 l` onto
    `M l`.
  * The syllepsis is `syl : braid1 true ⇛ braid1 false`, made of `K1 true`, `K2 true`
    reversed, `K2 false` and `K1 false` reversed.  It is checked as a 5-cell (`sylCell`),
    and a wrong-side rotation is rejected.
  * Both braids are normal and have different normal forms; `braid1 true` is locally typed.

The 5-cell needs no new combinatorics.  The commutativity squares of `K2 l` say that
contracting onto `side2` and then rotating equals contracting onto `side1 l` directly.  The
sparse checker confirms this with exact labels.

## Sizes

| object | dimension | top cospans | slices |
|---|---:|---:|---|
| `halfBraid` | 3 | 2 | `a ; b`, side, `b ; a` |
| `braid1 l`, `braid2` | 4 | 2 | `ab3`, `side*`, `ba3` |
| `syl` | 5 | 4 | `braid1 true`, `M true`, `braid2`, `M false`, `braid1 false` |

`repr (braid1 true)` is 610,163 characters, because the printed code expands shared
subterms.

## Timings

Kernel `decide +kernel`, measured with `trace.profiler` via `lake lean`, single runs on the
shared host (192 cores, heavily loaded).  The figures are indicative only.

| check | kernel s |
|---|---:|
| `isNF 2` (each 2D endpoint) | 0.05 |
| `isNF 3 halfBraid` | 1.8 |
| `LocalTyped EH 3 halfBraid` | 4.1 |
| `braid2.check`, `(braid1 true).check` | 0.22, 0.25 |
| one 5D step (`K2 true` on `braid2`) | 0.93 |
| `syl.check` (whole syllepsis) | 8.5 |
| `isNF 3 ab3` | 0.57 |
| `isNF 4 (braid1 true)` | 10.9 |
| `sameNF 4 (braid1 true) (braid1 false)` | 5.7 |
| `LocalTyped EH3 4 (braid1 true)` | 23.1 |
| `isNF 5 syl` | out of reach: deterministic timeout after 215 s, about 23 GB RSS |
| `LocalTyped EH3 5 syl` | out of reach: deterministic timeout, about 23 GB RSS |

`lake build Tests.Internal.EckmannHiltonNF` takes about 11 s and
`Tests.Internal.Syllepsis` about 60 s.  The Lean interpreter (`#eval`) is much slower than
the kernel here: `isNF 4` took minutes of elaboration.

## Not done

* Normalisation of the 5-cell itself, and local typing in dimension 5, both exceed the
  kernel's default heartbeats.  Memoising N3 by target and sink (PLAN N3 step 4) is the
  obvious lever.
* The braids are written as codes, not with the `diagram internal` proof script.
