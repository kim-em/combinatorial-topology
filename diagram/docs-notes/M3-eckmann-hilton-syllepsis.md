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

Kernel `decide +kernel`, measured with `trace.profiler` via `lake lean` (`Elab.async=false`),
single runs on the shared host (192 cores, load about 50).  The figures are indicative only.
"Before" is PR #90; "after" is N5 (kernel-friendly evaluation, below).

| check | before s | after s |
|---|---:|---:|
| `isNF 2` (each 2D endpoint) | 0.05 | < 0.03 |
| `isNF 3 halfBraid` | 1.8 | 0.19 |
| `LocalTyped EH 3 halfBraid` | 4.1 | 1.1 |
| `braid2.check`, `(braid1 true).check` | 0.22, 0.25 | unchanged |
| one 5D step (`K2 true` on `braid2`) | 0.93 | 0.74 |
| `syl.check` (whole syllepsis) | 8.5 | 8.1 |
| `isNF 3 ab3` | 0.57 | 0.05 |
| `isNF 4 (braid1 true)` | 10.9 | 0.44 |
| `sameNF 4 (braid1 true) (braid1 false)` | 5.7 | 0.43 |
| `LocalTyped EH3 4 (braid1 true)` | 23.1 | 3.1 |
| `isNF 5 syl` (`syl_isNF`) | timeout (215 s, 23 GB) | 5.8 |
| `LocalTyped EH3 5 syl` (`syl_localTyped`) | timeout (23 GB) | 44; 32 with the memo below; 9.5 from the deepest points |

The code checks (`*.check`) do not decode and are unchanged.

### What the kernel was doing (N5)

The kernel reduces lazily and memoises only syntactically equal terms.  The dense model
stores functions (`Fin n → _`), so the same slice was reached through many different terms
(`X.reg i`, `(X.fwd j).dom`, `T.reg h.castSucc`, ...) and recomputed each time, in every
dimension.  Profiling by parts (`decD` alone, equality alone, `nf`, `sides`) found:

* decoding: `decZM` decoded the domain and codomain of every rewrite again, and the singular
  components decoded their codomains again: 28 s just to decode the 5-cell, 0.9 s for a
  4D braid;
* equality: `eqZM` compares domains and codomains, again through unevaluated terms: 7 s
  for `X = X` on a decoded 4D braid, timeout on the 5-cell;
* normalisation: `dR`, `dS` and the legs of `P` sit in closures and were recomputed at every
  use (the problem `relNormFast` solves in compiled code, but `Vector.ofFn` does not reduce
  well in the kernel);
* local typing: `pullbackZ` restricts the domain and codomain of every leg, through
  unevaluated terms and computed embeddings: 12 s of the 23 s for a 4D braid.

### What changed

Each fast version is proved equal to its specification, which is unchanged:

* `Diagram.Typing.decDF` (`Typing/DecodeFast.lean`, `decDF_eq : decDF = decD`, for every code,
  checked or not): legs are decoded against the slices already decoded; the codomain of a
  backward leg is the singular slice because splicing forward undoes splicing backward
  (`spliceFwd_spliceBwd`); a singular component is decoded against the candidate slice of
  the codomain when its witness lands there (a cheap code comparison), otherwise as before.
  Values are tabulated through lists (`optFnL`).
* `NormOps.iterL` (`Relative/Memo.lean`, `iterL_eq`): `normZM` with lists (`tab`) in place of
  `Vector.ofFn`.
* `eqOpsF` (`eqOpsF_eq`) and `NbOps.iterC` (`iterC_eq`): take their arguments apart before the
  work, so the work is keyed by stored values.
* `nfF`, `sidesF`, `checkLocalF` (`Typing/Typed.lean`, `checkLocalF_eq : checkLocalF =
  checkLocal`); the `Decidable (LocalTyped P m d)` instance now evaluates `checkLocalF`.
* Later (N5 memo): `NbOps.zzC` restricts the domain and codomain inside a pullback through
  `restrictZC` (`pullbackZR`, `pullbackZR_restrictZ`), so these restrictions are shared with
  the restrictions of the slices; and `checkLocalF` normalises each neighbourhood once by
  content (`checkLocalGo`, `checkLocalGo_eq`).  The 375 points of `syl` have 47 distinct
  neighbourhoods and 3 distinct normal forms.  `syl_localTyped`: 50 s to 32 s on one core
  (44 s above was measured before on a less loaded host).

  Breakdown of the 50 s before (one theorem per part): decoding 1.3 s, cutting out the 375
  neighbourhoods (`sidesF`) 24 s, of which computing the embeddings 20 s, normalising them
  22 s, the reference cones 2 s.  After: cutting out 18 s, comparing with the memo 9 s
  (this also forces the lazily built neighbourhoods), normalising the 47 new pairs 5 s.
  Points at singular top heights cost about three times as much as points at regular ones
  (4 × 35 of the 375 points, 2/3 of the time).

* Later still (N5 one pass):
  * `NbOps.zzC` keys each restriction and pullback by canonical terms: the call on the
    rebuilt zigzag or map is the argument of a `match` (`obar`), so the kernel caches it under
    that key, and embeddings are made canonical once, where `nbhd` and `pullback` return them
    (`forceS`), not again at every level below (the old `forceE` was a third of the time of
    cutting out).  `checkLocalF` on `syl`: 35 s to 27 s.
  * `Typing/Cover.lean`, `localTyped_of_checkCover`: Dorn's cover argument. A typed point has a
    typed neighbourhood (its normal form is that of the typed reference side,
    `localTypedD_nf`), and every point of the down-set is typed as in it
    (`localTypedD_cover`). So it suffices to check the deepest points (a singular height at
    every level where there is one) and that their neighbourhoods cover all points. For `syl`:
    8 points, which cover the 375. `syl_localTyped` takes 9.4–10.5 s on one core (median
    9.4; decoding 1.3 s, cutting out the 8 neighbourhoods about 4 s, normalising them about
    3.5 s), plus `syl_check` (8 s), which the cell needs anyway.

The tests keep their Booleans (`isNF`, `sameNF` over `decD`, `nf`, `eqOps`) and prove them
through `isNF_eq`/`sameNF_eq` and `decide +kernel` on the fast versions.

## Not done

* Cutting out and normalising the 8 deepest neighbourhoods is most of what remains: they are
  the largest (about 2,000 level-0 cells each), and every cover contains them, because they
  are the maximal points. The remaining cost is per operation (about 500 kernel unfoldings
  for each restriction or pullback: `mapM` over ranges, `List.get` through `Fin.cast`,
  decidable conditions), not repeated work.
* The braids are written as codes, not with the `diagram internal` proof script.
