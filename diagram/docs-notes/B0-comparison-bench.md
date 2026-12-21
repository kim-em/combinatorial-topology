# B0: comparison bench (DD trusses vs HRV zigzags, one level, plus the N3 sink)

Packet B0 of `docs/PLAN.md` §10.1. Pin: Lean `v4.38.0-rc2`, Mathlib `3b556f815b81`.
Everything here is Mathlib-only, so it lives in `diagram/`, not `fct/`:

- `Diagram/Theory/Comparison/{Enumerate,IndexMaps,Bordism,Divergence,RelativeSink}.lean`, with the
  root `Diagram/Theory/Comparison.lean` (imported from `Diagram.lean`). Namespace
  `Diagram.Theory.Comparison`.
- `Tests/Comparison/Bench.lean` has spot values, a non-bordism, a duality failure without endpoint
  preservation, and `#guard_msgs` axiom audits.

**Location choice.** PLAN §10.1 names `FCT/Comparison/`, and `docs/Conventions.md` (i0 branch)
reserves a `Diagram.Comparison` module in `fct/`. Nothing in B0 needs Tau Ceti, so I put it in
`diagram/Diagram/Theory/Comparison/`, as the brief allows. I used the namespace
`Diagram.Theory.Comparison`, not `Diagram.Comparison`, so the later `fct/` module does not clash
with it. These are bench-local types (`Zigzag`, `PZig`, `Cell`), not the K0 core types. K0 and W0
had no branches when this was written. Once `Diagram/Core` and `Theory/Shape` land, the tables
should be restated against them.

All files use the module system (`module`, `@[expose] public section`), following the i0
Conventions §2.

## Method

Every exhaustive check is a structurally recursive `Bool` computation: `allFin`, `anyFin`,
`countFin`, `firstFin`, and `allFuns n m`, which lists all functions `Fin n → Fin m` via
`Fin.cons`. Each check is closed by `decide +kernel`, which is kernel evaluation with no
`native_decide`. Reflection lemmas (`allFin_iff`, `mem_allFuns`, `monoB_iff`, ...) transfer the
results to `Prop` statements. Axioms are only `propext`, `Classical.choice` and `Quot.sound`, and
some results need only `propext`. They come from the reflection lemmas, not from the evaluations.

## 1. Singular/regular index maps (DD Lemma 2.51, HRV Wraith duality), `IndexMaps.lean`

- `regDual f i = min ({j | f j ≥ i} ∪ {n})` is HRV `arxiv.tex:499–502`. `singDual g j` is
  `#{i ∈ 1..m | g i ≤ j}`.
- `duality_table` checks every monotone `f : Fin n → Fin m` with `n, m ≤ 3`: `regDual f` is
  monotone and endpoint-preserving, and `singDual (regDual f) = f`. It also checks the converse:
  every monotone endpoint-preserving `g : Fin (m+1) → Fin (n+1)` is some `regDual f`.
  - Corollaries: `regDual_spec`, `regDual_injective`, `regDual_surjective`.
- `comp_table` / `regDual_comp` check `regDual (g ∘ f) = regDual f ∘ regDual g` on all composable
  monotone pairs with sizes `≤ 3`. `regDual_id` checks identities. Together these give the
  contravariant equivalence `Δ₊ ≃ Δ₌ᵒᵖ` on these sizes.
- `card_table` lists, for each `(n, m)`: the number of monotone singular maps, the number of
  endpoint-preserving regular maps (these two always agree), and the number of *all* monotone
  regular maps `Fin (m+1) → Fin (n+1)`, which is `C(n+m+1, m+1)`. The last count is strictly
  larger whenever `n > 0`, for example 10 vs 35 at `(3,3)`. That excess is exactly the extra
  non-endpoint-preserving regular maps of Heidemann's convention.

## 2. One-level inclusion: HRV zigzag maps ↔ DD open bordisms, `Bordism.lean`

An open 1-truss with `k` singular heights has cells `Fin (2k+1)`: even cells are regular, odd
cells singular, and the face order is `2i ⊴ 2i±1` (the cospan direction). `IsBordism` is DD
`defn:1-truss-bord` (`pq.tex:2772`) written out: profunctorial on both sides, non-empty, functional
on singulars, cofunctional on regulars, and bimonotone for the frame order.

- **`eq_bordOfSing`, proved for all sizes.** A bordism of open 1-trusses whose singular function is
  `f` equals DD's explicit relation `bordOfSing f`. In that relation, singular `2j+1` relates only
  to `2 f j + 1`, and regular `2i` relates to `[s f(i−1), s f(i)]`, with each bound dropped at an
  end. This is the uniqueness half of Lemma 2.51, in the open case.
- `bord_table` / `bordOfSing_spec` (`k, l ≤ 3`, all monotone `f`): `bordOfSing f` is a bordism, its
  singular function is `f`, and its regular function is HRV's `regDual f`.
- `bordism_iff` (`k, l ≤ 3`): `IsBordism R ↔ ∃ f monotone, R = bordOfSing f`. So for these sizes,
  open bordisms `T̊_k ⇸ T̊_l` correspond to monotone maps `Fin k → Fin l`, and those correspond to
  endpoint-preserving maps `Fin (l+1) → Fin (k+1)`.
- The HRV dictionary, from `generating_table` inside `bord_table`. Call a cross pair of the collage
  of `bordOfSing f` *generating* if it does not factor through a nontrivial face arrow on either
  side. The generating pairs are exactly the HRV slice positions:
  - `(r (regDual f i), r i)`, one for each target regular height (the regular slices);
  - `(s j, s (f j))`, one for each source singular height (the singular slices).

  Every regular→singular cross pair is a composite. So an HRV zigzag map (`fˢ`, `rslice`, `sslice`)
  is exactly the generator data of a labelled open bordism, and HRV's squares are the commutation
  conditions of the collage. Wei's `zigzagEquivalence` proves the labelled statement. This bench
  checks only its shape-level content, and does not re-prove the functor equivalence.
- `comp_bord_table` (`k, l, p ≤ 3`): relational composition of `bordOfSing f` and `bordOfSing g` is
  `bordOfSing (g ∘ f)`. This is DD Obs 2.44 for these bordisms.

## 3. Divergences: HRV normal ≠ identity-collapse normal, `Divergence.lean`

These use one-level zigzags in an arbitrary Mathlib category. An *iso level* (both legs
isomorphisms) is what HRV deletes. An *identity level* (both legs `eqToHom`) is what identity
collapse deletes.

- `IsHRVNormal.isIdNormal` holds unconditionally. Its converse, `IsIdNormal.isHRVNormal`, holds
  under `IsoIsEqToHom C`. This agrees with W `HRVNormal.lean:285–306`, re-proved fresh.
- **Walking isomorphism** (`Codiscrete Bool`: non-skeletal, no nontrivial automorphism), with
  `0 → 1 ← 0`. It is identity-normal, but not HRV-normal. Its HRV normal form is the length-0
  zigzag `0`, and the deleting map exists (`walkingIso_separation`).
- **Nontrivial automorphism** (`SingleObj ℤˣ`: skeletal), with `∗ -1→ ∗ ←-1 ∗` and
  `∗ -1→ ∗ ←1 ∗`. Both are identity-normal and not HRV-normal (`units_separation`).
- Both ways that `IsoIsEqToHom` can fail are covered (`wiso_not_isoIsEqToHom`,
  `units_not_isoIsEqToHom`). In every case the two normal forms have lengths 0 and 1, so they are
  not isomorphic: an isomorphism of zigzags lies over an isomorphism in `Δ₊`.
- **Finding.** For `∗ -1→ ∗ ←1 ∗`, the degeneracy that deletes the level needs a nonidentity
  regular slice (`-1`). With identity regular slices, the empty-fibre triangle would force `-1 = 1`
  (`units_needs_regular_slice`). So under RV's maps (identity regular slices, `1902.03831` Def
  `zigzagmap`) this level cannot be removed at all. This is a concrete case of HRV's remark
  (`arxiv.tex:565`) that the generalised regular slices are "critical" for normalisation.

## 4. The N3 example: HRV essential identity, two-stage sink, `RelativeSink.lean`

The labels are HRV's own poset `ℕ`: an n-diagram is an object of `Zⁿ(ℕ)`. In a poset, isos are
identities and all squares commute, so a zigzag map is a monotone `fs` whose slices exist
(`PHom.validB`). `relNorm1` is HRV Construction 13 at depth 1: delete a level iff it is an
identity level and no sink map's `fs` hits it. `norm2` is the construction at depth 2 for a
one-cospan 2-zigzag with the empty outer sink: normalise the regular slices, form the sink
`{d₀ ≫ l, d₁ ≫ r}` at the singular slice, normalise that slice relative to it, then test the
outer legs for isomorphism.

The fixture is HRV Fig `normalisation-sink` with `X = F = G = 1` and `Y = 0`:
`T = 1 → 1 ← 0 → 1 ← 1`, `M = 1 → 1 ← 1`, `B = 1`, `q : T → M` with `fs = [0,0]`, and
`p : B → M` with `fs = []`. All of the following are kernel-checked:

- **Stage 1** (`n3_regular_normal`, `n3_stage1`): `T` and `B` are already normal, and the sink at
  `M` is `{q, p}`.
- **Stage 2** (`n3_stage2`): level 0 of `M` is an identity level, but it is retained because it
  lies in the image of `q`. So `relNorm1 M {q,p} = M`.
- **Normal form** (`n3_norm2`, `n3_maps_valid`): `norm2 D` keeps the cospan, and the result equals
  `D` (same label lists and singular maps). Every degeneracy and factorisation produced is a valid
  zigzag map. HRV calls this structure "already normalised".
- **Naive levelwise normalisation** (`n3_naive`, `n3_naive_no_map`): this sends `M` to the length-0
  zigzag `1`, and then no zigzag map `T → 1` exists, because it would need `Fin 2 → Fin 0`. This
  matches HRV's text ("`ord 2 → ord 0`").
- **PLAN N3 inner negative test** (`n3_inner`): with sink `{id_M}`, the level is retained and
  `id_M` factors. With the empty sink, the level disappears and `id_M` does not factor, since that
  would need `Fin 1 → Fin 0`.

## Discrepancies and remarks

1. **The DD composite regular function is printed in the wrong order.** DD Obs 2.44
   (`pq.tex:2799`) gives the regular function of `R' ∘ R` as `reg^{R'} ∘ reg^R`. Regular functions
   point backwards, so it must be `reg^R ∘ reg^{R'}`. `regDual_comp` checks the contravariant order.
   (Note 01 already writes the corrected order without flagging the change.)
2. **DD Rmk 2.41 typos.** The text reads "`sing_R(a) ∈ sing T`", which should be `sing S`, and
   "`d ∈ reg T`", which should be `reg S`. Note 01 records the first; the second is new.
3. **The open case needs less than DD uses.** In `eq_bordOfSing`, non-emptiness is unnecessary
   (cofunctionality on the always-present regular cells already gives it), and so is the
   *uniqueness* of the regular function. The dimension-monotonicity step (DD Lemma 2.49) also gets
   simpler: the detour through `reg^R(b)` only ensures `a − 1` exists, and that holds automatically
   for an open truss.
4. **RV's `max` typo.** The Wraith formula `f'(j) = ⋁((fᵀ)_{≥j})` with `⋁ = max` (RV preamble) is
   constantly `n`, because the set always contains the added top element. It therefore fails
   endpoint preservation whenever `n > 0`. The `min` reading, which is HRV's formula, passes every
   table. This confirms note 07 §2.1.
5. **HRV's figure is not realisable in a poset as drawn.** It has legs `X → F` and slices `F → X`,
   and in a poset these force `F = X`, so the `ℕ` fixture has `F = G = X`. The essential-identity
   phenomenon does not depend on this choice.
6. **The plan's location** (`FCT/Comparison/`) and its `Diagram.Comparison` name: see "Location
   choice" above.
7. **Scope limits.** The labelled one-level equivalence (functors on the collage ↔ HRV maps with
   squares) is checked only at the level of the generating set. The `Z(C)` category, the general
   `Deg_S` leastness proof and globularity are not built here; they belong to B1, B3 and N3.
   `norm2` is Construction 13 specialised to one outer cospan with `ℕ` labels and the empty outer
   sink. Its outer isomorphism test is `PHom.isIsoB` (identity `fs` and equal slices, the iso
   criterion in a poset). `PHom.len_eq_of_inverse` proves the part that matters for the N3
   decision: the length-changing legs `q` and `p` cannot be isomorphisms.

## Build evidence

`LEAN_NUM_THREADS=16 lake build Diagram Tests.Comparison.Bench`: success. The exhaustive tables
take about 1 to 10 seconds per module. `Bordism.lean` takes about 10 seconds, including the
general proof and the `O(cells⁴)` bimonotonicity checks. Each `#print axioms` takes about
3 seconds, so the test file audits only the headline results.
