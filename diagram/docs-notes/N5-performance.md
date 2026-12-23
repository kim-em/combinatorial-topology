# N5: planar decisions in polynomial time, and the 30-coupon gates

PLAN §7.2 N5 and the provisional performance gates of §11.2. Pin: Lean `v4.38.0-rc2`, Mathlib
`3b556f815b81`. Everything is in `diagram/` (Mathlib-only).

## What changed

1. **`Diagram/Theory/Decide/PlanarFast.lean`** (new). Two polynomial checks for planar
   interchange equivalence (`Diagram.Decide.Planar.Equiv`), each with a proved answer:
   - `bubble`: the exchange normal form, by oriented interchanges (`lift?`: a lower layer strictly
     left of the layer above it, and not also right of it, moves up). Each oriented interchange
     is a move (`mem_nbrs_of_bstep`), so `equiv_bubble : bubble ar fuel D = some N → Equiv ar D N`,
     and equal bubble forms prove equivalence.
   - `refutesSym`: a layer is a coupon letter of `Diagram.Decide.Coupon`, and every planar
     interchange is one of its interchange relations (`base_of_swapAt`, `coupon_of_equiv`). The
     reading in the free symmetric monoidal category is an invariant of coupon words, which
     gives `not_equiv_of_refutesSym`.
   - `fastDec_spec`: a conclusive `fastDec` decides `Equiv`. `decFast` falls back to the class
     search `decEquiv`, and `decFast_spec` is again the decision theorem.
2. **`decideLayered`** (`Conventional/PlanarDecide.lean`, the closer of `decide` and of
   `normalize planar` in the profile `planar`) runs these checks before the class search. A
   positive answer is a kernel-checked chain of exchanges on both sides, and a negative one
   names `not_equiv_of_refutesSym`. The braided profile is unchanged.
3. **`exchangeNormalize`** (`Conventional/Layered.lean`, used by `diagram_close`,
   `proveCoherentModExchange` and so by every selection preview). The interchanges are planned
   on the layer table (`bubbleRuns`: the same interchanges, in the same order, as before and as
   `Planar.bubblePath`). A layer that moves up past several layers is moved past the whole block
   with one `whisker_exchange` (`exchangeBlock?`), which needs two windowed coherence proofs per
   block instead of two per layer. The final checked loop (`exchangeNormalizeBasic`, the old
   code) still runs, so a wrong plan costs time but never correctness. `rewriteSplit` keeps the
   old loop, because `exchangeBlock?` is built on it.
4. **Gate fixtures and harness.**
   - `Tests/Bench/Coupons.lean` holds the 30-coupon goals:
     - `ladder30`: 15 endomorphisms on each of two wires, interleaved, equal to the sorted
       order;
     - `mixed30`: ten blocks of `μ : X ⊗ X ⟶ X`, `δ : X ⟶ X ⊗ X` and an endomorphism of the
       third wire;
     - a refuted variant of the ladder.

     The file is built with `Tests`.
   - `bench/Gates.lean` is the in-process timing harness. It is not part of any library.
   - `scripts/bench-gates.sh` runs the harness and the fresh-process measurements.

## Proved, and checked

- **Proved:** `equiv_bubble`, `not_equiv_of_refutesSym`, `fastDec_spec`, `decFast_spec`, by
  kernel-checked proofs using only the standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`; guarded in the test file).
- **Not proved:** neither check is proved complete. The decision stays sound when they are
  incomplete: an inconclusive `fastDec` falls back to the class search, and that is
  inconclusive above its cap of 2000 diagrams.
- **Checked by evaluation:** the oracle comparison below, in `Tests/Decide/PlanarFast.lean`
  (`#guard`).

## Comparison with the exhaustive oracle

The corpus is every well-typed layered diagram with at most `L` layers on `w` input wires. The
atoms have arities `1→1` (two of them), `2→1`, `1→2`, `1→0`, `0→1` and `0→0`. Every ordered
pair with the same atoms and the same output width is compared with the class search
(`Planar.nf`, the least diagram of the closed class, with `nf_eq_iff`).

| atoms | `w` | `L` | diagrams | pairs | equivalent | `fastDec` true | `fastDec` false | open | equivalent but open |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1→1`, `2→1`, `1→2` | 2 | 3 | 536 | 20022 | 1088 | 1088 | 18934 | 0 | 0 |
| `1→1`, `2→1`, `1→2` | 3 | 4 | 22889 | 24746929 | 132919 | 132919 | 24614010 | 0 | 0 |
| … and `1→0` | 2 | 3 | 813 | 29021 | 1759 | 1759 | 27262 | 0 | 0 |
| … and `0→1` (no `1→0`) | 2 | 3 | 1901 | 157307 | 6219 | 6219 | 151088 | 0 | 0 |
| all seven | 2 | 3 | 4655 | 413289 | 20891 | 17073 | 363964 | 32252 | 3818 |
| all seven | 0 | 4 | 1234 | 37430 | 18894 | 8176 | 17514 | 11740 | 10718 |

There are no wrong answers: a wrong answer would contradict `fastDec_spec`, and the file also
checks this by counting. Every open pair has both an atom with no inputs and an atom with no
outputs (`mixedOnly`). These are the cases where two components with no wires between them
meet. On diagrams without them, `fastDec` decided every pair of the corpus. The counts were
also computed with an independent implementation of the class search.

## Measurements

The machine is a shared development host: an AMD EPYC 9R14 with 192 threads and 740 GiB of
memory. It ran with `LEAN_NUM_THREADS=16`, under a 32 GiB memory cap, at a load average of 23–35
during the runs. The runs used `scripts/bench-gates.sh 5`.

"Before" is `main` at `bc76515` with the same harness and fixtures. There the fixtures' proofs
are `normalize planar`, because `decide` returns no decision on them: each class has more than
2000 diagrams. "After" is this branch. In-process times are the first call, and p50/p95 over 30
warm runs (nearest rank), in ms.

| measurement | before first | before p50 | before p95 | after first | after p50 | after p95 |
|---|---:|---:|---:|---:|---:|---:|
| scene, `ladder30` | 57.8 | 52.4 | 54.1 | 56.9 | 52.2 | 69.6 |
| scene, `mixed30` | 63.2 | 62.5 | 78.8 | 62.7 | 62.0 | 73.0 |
| scene, `ladder100` (100 boxes) | 173.6 | 173.3 | 195.6 | 175.2 | 174.3 | 187.0 |
| select, `ladder30`, no cache | 189.1 | 225.6 | 235.2 | 110.8 | 141.6 | 148.4 |
| select, `mixed30`, no cache | 391.5 | 459.8 | 483.1 | 179.4 | 237.0 | 262.2 |
| select, `ladder30`, editor cache | 211.7 | 87.5 | 97.7 | 129.6 | 84.9 | 98.5 |
| select, `mixed30`, editor cache | 415.4 | 146.4 | 159.5 | 197.4 | 140.6 | 158.6 |
| close (`diagram_close`), `ladder30` | 198.2 | 203.7 | 207.0 | 142.6 | 144.9 | 162.8 |
| close (`diagram_close`), `mixed30` | 449.9 | 466.1 | 474.9 | 227.2 | 233.6 | 243.0 |
| `decide`, `ladder30` | no decision | | | 131.1 | 127.3 | 137.4 |
| `decide`, `mixed30` | no decision | | | 210.7 | 209.6 | 217.7 |

- *scene* is `sceneOfGoal`, the server side of the panel. The browser's layout and paint are
  not measured.
- *select* is `suggestAll` on one selected layer: every candidate is checked and its preview
  built. The warm runs cycle through the 30 layers.
  - "Editor cache" is the per-document cache that `rpcSuggest` passes. With it, the
    selection-independent `diagram_close` check is made once per goal.
  - "No cache" is the headless path.

Fresh `lean` processes, 5 runs each:

| | before | after |
|---|---|---|
| imports only (process cold start) | median 2.29 s, peak RSS 1822 MiB | median 2.32 s, 1829 MiB |
| replay of `Tests/Bench/Coupons.lean` | median 3.00 s, 1905 MiB | median 2.77 s, 1893 MiB |
| peak RSS of the harness process | 2065 MiB | 2030 MiB |

The replay includes the imports. After the change the file also contains the refuted goal,
which the "before" file does not.

Proof size is the number of distinct subterms of the stored proof, plus those of the auxiliary
coherence lemmas it uses:

| | before (`normalize planar`) | after (`decide`) |
|---|---|---|
| `ladder30` | 12010 (no auxiliary lemmas) | 3498 in the term, 26 lemmas, 25195 in all |
| `mixed30` | 16546 in the term, 8 lemmas, 27735 in all | 5073 in the term, 37 lemmas, 46097 in all |

The block moves produce more auxiliary lemmas, so the total is larger. They replay faster in
this file.

The frontend bundle (`widget/dist/diagramPanel.js`) is 97310 bytes, or 23701 bytes with
`gzip -9`.

### Against the provisional budgets

These were measured on a loaded shared server, not on the recorded development laptop that
§11.2 names. The comparison is indicative only.

| budget | result |
|---|---|
| <250 ms p95 warm selection/preview, 30-coupon goal | 98.5 and 158.6 ms with the editor's cache. 148.4 and 262.2 ms on the uncached headless path, so `mixed30` is still above. |
| ≤5 s headless replay of the 30-coupon proof | 2.77 s in a fresh process, including 2.3 s of imports |
| <1 s first warm render of 100 boxes | 175 ms server side; the browser part is not measured |
| ≥30 fps 3D movie, 200 ms cancellation, ≤10 MiB geometry assets | not measured here |

## Where the time goes

After the change, the selection on `mixed30` with no cache spends about 230 ms in the
`diagram_close` check:

| step | time |
|---|---:|
| failed `proveCoherent` attempt | about 22 ms |
| exchange normal form of the left side (19 block moves and one exchange) | about 212 ms |
| right side and final coherence | under 10 ms |

Each block move costs 11–16 ms, mostly in `rewriteSplit` and `replaceWindow`. The planning is
negligible.

## What remains of N5

- A proof that the bubble form and the symmetric reading are complete. The corpus
  suggests this holds on diagrams without both an atom of no inputs and one of no outputs.
- A canonical form for the mixed case, without the class search. Components with no wires
  between them need a positional invariant.
- The shared acyclic arena, content indexing with collision checks, incremental invalidation,
  bitset closure and proof sharing by named lemmas for the N2/N3 normalisers. Profiling of
  exponential explosion separately from proof replay for those normalisers.
- The remaining gates: the browser side of render and selection, cancellation, the 3D movie, and
  the recorded laptop.
