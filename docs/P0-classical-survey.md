# P0 classical PR survey

Snapshot: TauCeti `origin/main` 234714a1a489 (2026-12-20), TauCetiRoadmap `origin/main` 1871f3adf
(2026-12-21; 36 commits past the plan's a1ca148f1), Mathlib 3b556f8 (diagram worktree). Overlap
search: grep of TauCeti and Mathlib; all 1375 open TauCeti PRs (bodies and titles, saved at
`/var/tmp/p0/openprs.json`); all 2746 claim refs `refs/tauceti-claims/*` (`/var/tmp/p0/claims.txt`);
open TauCetiRoadmap intention issues. No PR, claim or issue was opened.

Abbreviations: G = GeometricTopology, A = AlgebraicTopology, A2 = AlgebraicTopologyPartII,
DC = DiagrammaticCoherence (all TauCetiRoadmap READMEs).

## Coordination state

- **Claims.** 113 claims touch G, A, A2, DC, PresentationsOfMonoidal, PivotalSpherical or
  TemperleyLieb targets. All are expired. No live claim blocks any candidate below.
- **Open PRs.** None overlaps a candidate. Nearby: #63875 (DC refactor of `TensorSignature`,
  braided `Basic` and `Substitution`; it touches the files of candidate DC-C), #55888 (G
  noncompact collar complement), #54712 (DC geometry), #58461 (compactly generated smash), #57391
  (Eulerian zeta polynomial), #62157, #55037, #54055, #60288. None of them states a target listed
  here.
- **Intentions.** #285 (G, collar and boundary-gluing project, administrative-hold label,
  reserved through 2026-11-20 and still open). It covers smooth collars and "any gluing API that
  proves or subsumes smooth full-boundary gluing". Keep away from G §1.6 gluing until Kim
  clears it. #6885 (DC tangles) is not on the board.
- **Process.** Each PR needs a CAS claim `refs/tauceti-claims/<author>/<Roadmap>/<target-id>`
  before work starts, the marker `<!--tauceti-target:v1 {...}-->`, a standalone `Roadmap:` line,
  an exact target quote and the Q1–Q5 quality pass (COORDINATION.md, pull request template).
  Only Kim may file roadmap intentions or amendments.

## Candidate table

Status key: **done** (in `main`; consume it), **in progress** (live claim or open PR), **available**
(missing; an approved target covers it), **needs roadmap** (no approved target).

### Cells, subdivision and PL pairs

| # | Candidate | Status | Existing declarations | Missing statement (proposed) | Roadmap target | Consumer |
|---|---|---|---|---|---|---|
| C1 | Compact PL comparison | done | `TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional` (`Topology/PL/Compact.lean:70`) | none | G §1.6 (i) | FCT PL charts |
| C2 | Boundaries of PL manifolds are PL | done | `hasGroupoid_PLGroupoid_boundary` (`PLGroupoid/Boundary.lean`) | none | G §1.6 (ii) | |
| C3 | PL inverse | done | `IsPLMap.symm` (needs `IsConvexPolyhedron (range I)`) | none | G §1.6 (iii) | |
| C4 | PL gluing with PL collars | partial; hold | local collar charts (`PLGroupoid/Collar.lean`); topological `glue` (`Boundary/Collar/Pushout.lean:163`) | PL collar existence and PL gluing | G §1.6 (iv), limited by intention #285; full form needs A2 (§1.6a) | MD gluing |
| C5 | Simplicial isomorphisms are PL | **available** | `SimplicialMap.realizationHomeomorph` (`Realization/Map.lean:256`) is topological only | `SimplicialMap.isPLMap_realizationMap` for finite `K`, `L` and PA inverse, giving `PLHomeomorphic` from `g.comp f = id`, `f.comp g = id` | G §1.6 "Simplicial isomorphisms are PL" | FCT, any PL transport |
| C6 | Composition of locally flat maps | done | `TauCeti.IsLocallyFlat.comp` (`LocallyFlat/Basic.lean:876`) | none | G §2.1 | |
| C7 | Brown, locally bicollared ⇒ bicollared | done; corollary available | `IsLocallyBicollared.exists_isBicollar` (`Separation.lean:303,315`) | `IsLocallyFlat` (complement model `ℝ`) ⇒ bicollared, two-line wrapper | G §2.1 "Separating hypersurfaces and the topological collar" | Schoenflies users |
| C8 | Topological collar theorem | done | `isCollared_subtypeVal_boundary` (`Boundary/Collar/Topological.lean:264–283`) | none | G §2.1 | |
| C9 | PL criterion, codimension 0 | **available** | `isLocallyFlat_iff_isOpenEmbedding` (`LocallyFlat/Basic.lean:975`), `Continuous.isOpenEmbedding_of_injective` (`Singular/InvarianceOfDomain.lean:250`) | `IsLocallyFlat.of_isPLMap_of_finrank_eq`: an injective PL map between boundaryless PL manifolds of equal dimension is locally flat | G §2.1 "The PL criterion by codimension" | MD codim-0 charts |
| C10 | PL criterion, dimension 1 source | done | `IsLocallyFlat.of_isPLMap`, `.of_isPLOn_chartAt` (`LocallyFlat/PL.lean`) | none | G §2.1 | |
| C11 | **P0 chain:** standard link pairs ⇒ subcomplex locally flat | **available** | absolute stars only: `closedStarMap`, `closedStarHomeomorph` (`Realization/Star/Homeomorph.lean`), `exists_isPLOn_closedStarHomeomorph` (`Star/PL/Homeomorph.lean`), `closedStarJoinHomeomorph`, `closedStarBoundaryJoinHomeomorph` (`Star/Join.lean`), `isClosedEmbedding_realizationMap` (`Realization/Subcomplex.lean`) | see PR 1–3 below | G §2.1 "The PL criterion by codimension" ("locally flat when the link pair of every point of `f(N)` in `M` is the standard sphere pair") | FCT MarkedPair/LocalLink (W 3.28), MD link pairs |
| C12 | PL criterion, codim ≥ 3 (Zeeman) | available, large | none | Zeeman unknotting | G §2.1 | not on P0 path |
| C13 | Locally unknotted ⇒ locally flat; trefoil cone | available | none | PL-embeddings bullet | G §2.1 | example for C11 |
| C14 | Boundary variants (three, agreement) | available | none | | G §2.1 | MD neat pairs |
| C15 | Generalized Schoenflies | done | `exists_homeomorph_closure_connectedComponentIn_compl_range` (`Schoenflies/Disc.lean:204`), `IsBicollar.exists_homeomorph_eq_equatorInclusion` | none | G §2.2 | |
| C16 | PL Schoenflies / Alexander, standalone | needs roadmap | only inside the G §2.1 codimension-one paragraph | | amendment A6 | PL filling fallback of P0 |
| C17 | Stellar homeomorphism, infinite complexes | done | `exists_homeomorph_stellarSubdivision` (`Subdivision/Stellar/Homeomorph.lean:135`) | none | G §11.1 | |
| C18 | Barycentre conical neighbourhood boundary ≅ `|∂σ ∗ Lk σ|` | **available** | closed-star join laws (`Star/Join.lean`) | homeomorphism of the boundary of the conical neighbourhood of the barycentre of `σ` with `|∂σ ∗ Lk σ|` | G §11.1 "the boundary of a conical neighbourhood of the barycentre of `σ` to the realization of `∂σ ∗ Lk(σ)`" | C11 at non-vertex points (alternative route) |
| C19 | Realization compactly generated; colimit of finite subcomplexes | done | `Realization/Basic.lean:628`, `Realization/Colimit.lean:114,129` | none | G §11.1 | |
| C20 | Ordered form for `o : ι → α` injective on faces | **available** | none | | G §11.1 | FCT ordered realizations |
| C21 | Combinatorial manifold boundary; half-space atlas | done | | | G §11.3 | |
| C22 | `ModelWithCorners.boundary |K|` = realization of `manifoldBoundary` | available | none | | G §11.3 | MD |
| C23 | Collapse ⇒ deformation retraction; dunce hat; Bing's house | done | | | G §11.5 | |
| C24 | χ invariant under collapse; Zeeman ⇒ Poincaré | available | none | | G §11.5 | |
| C25 | Finite polytopes, projections, general position | needs roadmap | `CommonSubdivision/*`, `Arrangement.lean` (partial suppliers) | | amendment A1 (PLAN G §11.1a) | FCT projections |
| C26 | PL collars with marked control | needs roadmap; hold #285 | | | amendment A2 (G §1.6a) | MD |
| C27 | PL link-pair invariance, PL flatness ⇔ standard link | needs roadmap | | | amendment A3 (G §2.1a) | MD PL charts |
| C28 | Euler χ of finite CW, subcomplex pairs | done | `finsum_finrank_singularHomology_subcomplexPair`, `eulerChar_eq_add_sum_finsum_finrank_singularHomology` | none | A §7.1, §7.3 | |
| C29 | Bundle Euler formula | available | none | | A §7.2 | |
| C30 | Signed Euler valuation; χ = 1 surface ⇒ disk | needs roadmap | none | | amendment A4 (A §7.3, G §1.7.1) | FCT counting |
| C31 | Low-dimensional smoothings | needs roadmap | none | | amendment A5 (G §11.3a) | MD smooth comparison |

### Stratification, regular cells and trusses (4A, 4B, 4C)

| # | Candidate | Status | Notes |
|---|---|---|---|
| S1 | Regular CW predicate, face poset, order-complex reconstruction, Björner recognition, shellings | needs roadmap (draft `RegularCellComplexes`) | No regular-CW predicate in TauCeti or Mathlib. `AlgebraicTopology/Cellular/Regular.lean` takes injectivity as a hypothesis (`isUnit_cellularIncidence_of_injective`); `injOn_characteristicMap_closedBall` exists for realizations only. Cite A2 §§16.1a–e, ImplicitAtlases §6.1 (cell-like maps), EulerianPosetsAndCdIndex, MobiusFunctionsOfLattices (excludes shellability, line 559). |
| S2 | Finite poset-stratified spaces, incidence order, classifying stratification, exit/entrance paths | needs roadmap (draft `FiniteStratifications`) | Existing `IsStratification` uses face order and upper sets; the draft gives the dual comparison explicitly. A2 §16.1a (open simplices of a realization) is consumed. No exit-path category anywhere. |
| S3 | Trusses, bordisms, labelled trusses, zigzag/coarsening | needs roadmap (draft `Trusses`) | Nothing in TauCeti, Mathlib or the roadmaps. Name collisions to avoid: `ZigzagPreprojective`, TDA zigzag persistence, OrderAndChainPolytopes "fence". |

### Smooth

| # | Candidate | Status | Notes |
|---|---|---|---|
| M1 | Smooth embeddings locally flat (boundaryless, neat) | done | `IsLocallyFlat.of_isSmoothEmbedding`, `..._of_preimage_boundary` |
| M2 | Smooth collars and full-boundary gluing | hold | intention #285; open PR #55888 nearby |
| M3 | Smooth → PL → Top compatibility | partial | G §1.6 (v); trivial direction only; not on the P0 path |

### Category-theory suppliers (DC)

DC `STATUS.md` (2026-12-13) is stale. Layer 0 is done for monoidal, braided and rigid signatures
(`Presented`, `lift`, `equivModels`, `mapSubst`). Interpretations live at
`Free/TensorSignature/Interpretation.lean:58` and `Free/DualitySignature/Interpretation.lean:67`.
No `Interpretation.map` or `Interpretation.comap` exists.

| # | Candidate | Status | Proposed statement | Target |
|---|---|---|---|---|
| DC-A | Push interpretations along monoidal functors | **available** | `Interpretation.map (F : D ⥤ E) [F.Monoidal]`, `Interpretation.mapFunctor`, `FreeMonoidal.liftCompIso : lift I ⋙ F ≅ lift (I.map F)`, `projectObjMapIso` | DC §0.3 "Define composition of interpretations, change of signature and the monoidal natural isomorphisms between extensions"; §8.1 functoriality in the target |
| DC-B | Change of signature | **available** | `Interpretation.comap (σ : Substitution S T)`, `Substitution.toFunctorCompLiftIso` | DC §0.3 (same sentence) |
| DC-C | Compatibility with forgetful functors | available; conflicts with #63875 | `FreeMonoidal.toFreeBraided`, `toDualitySignature`, `toFreeRigid` commute with `lift` | DC §8.1. Wait for #63875 to merge. |
| DC-D | Iterated quotient = joint quotient | available | | DC §0.2 |
| DC-E | `RigidObject.normalizeIso_subst` | available | | DC §4.1 |
| DC-F | Comparison with dual functors | available | | DC §4.1 |

Consumer for DC-A and DC-B: the C0 conventional spike and Diagram.TauCeti integration (moving
interpretations through functors). PresentationsOfMonoidal (fusion data) is not consumed directly.
TemperleyLieb §2.5 (strict presented category) and MatesDoubleCategories M1–M4 are done.

## Recommended PR sequence

Each PR is one topic, unstacked (open PR k+1 only after PR k merges, or base it on `main` if it is
independent), with a claim taken first.

**P0 chain (G §2.1 "The PL criterion by codimension").** Claim id: the §2.1 PL-criterion target.

1. **Subcomplex stars and links.** For `L ≤ K` and a vertex `v` of `L` such that `L` is full at `v`
   (every face of `K` containing `v` whose vertices lie in `L` is a face of `L`), prove that the
   realized open star and closed star of `v` in `L` are the preimages of those of `K` under the
   inclusion, and that `Lk_L v = Lk_K v ⊓ L`. Without fullness this fails: `L = {a, b}` (two
   vertices), `K` the edge `ab`. Also prove that `closedStarMap` of a link-pair map restricts to
   the subcomplex. Files: `Realization/Star/*`, `Realization/Subcomplex.lean`.
2. **Coned pair homeomorphisms.** A homeomorphism of link pairs `(|Lk_K v|, |Lk_L v|) ≃ (A, B)`
   extends by coning to a homeomorphism of closed-star pairs onto `(cone A, cone B)` that carries
   the marked subcomplex onto the subcone. Use `closedStarHomeomorph` and the join laws.
3. **Standard link pair ⇒ locally flat.** If at every vertex of `L` the link pair is homeomorphic to
   the standard pair (`(∂[-1,1]^m, ∂[-1,1]^n × 0)`, or equivalently `∂Δ^n ∗ ∂Δ^{m−n}`), and `L` is
   full, then `realizationMap` of the inclusion is
   `IsLocallyFlat (Fin n → ℝ) (Fin (m − n) → ℝ)`. Every point of `|L|` lies in the open star of a
   vertex of `L` after subdivision, or use C18 at the barycentre directly. Add the example of a
   straight edge through a triangulated disk.

**Independent, ready now** (each its own claim and PR):

4. C9 `IsLocallyFlat.of_isPLMap_of_finrank_eq` (G §2.1, codimension zero).
5. C7 wrapper: `IsLocallyFlat` with complement model `ℝ` ⇒ bicollared (G §2.1).
6. C5 simplicial isomorphisms are PL (G §1.6).
7. C18 barycentre conical-neighbourhood boundary (G §11.1).
8. C20 ordered realization form (G §11.1).
9. DC-A `Interpretation.map` and `liftCompIso` (DC §0.3 / §8.1); then DC-B `comap` (DC §0.3).

**Blocked on roadmap (Kim to file):** RegularCellComplexes, FiniteStratifications, Trusses
(drafts in `docs/roadmap-drafts/`), amendments A1–A6
(`docs/roadmap-drafts/GeometricTopology-amendments/README.md`), the editorial refresh A0, and
clearing intention #285 before any PL gluing.

## Points that contradict or adjust PLAN

1. **No PL-chart step is needed.** `IsLocallyFlat F F' f` is `IsSliceEmbedding` with arbitrary
   `OpenPartialHomeomorph M (F × F')` charts. It needs no `ChartedSpace` on `|L|` or `|K|`, so a
   topological homeomorphism of link pairs suffices. The plan's middle step, "the coned
   identification is PL", belongs to the proposed §2.1a (A3), not to approved §2.1. The P0 chain
   is three PRs, not four.
2. **A fullness hypothesis is required** for star identification in a subcomplex (counterexample
   in PR 1). The plan's wording "subcomplex containing the vertex" is not enough.
3. **The roadmap prose lags the code.** Several G §1.6 and §2.1 items stated as targets are already
   in `main` (C1–C3, C6–C8). PR bodies must cite the remaining clauses exactly. A0 is a proposed
   editorial refresh.
4. **The PL Alexander/Schoenflies theorem is not a standalone target.** It appears only inside the
   G §2.1 codimension-one discussion. The plan's "bounded PL filling" fallback therefore needs
   amendment A6 (or A3) first.
5. **Intention #285** holds collars and gluing. The plan's G §1.6a must be coordinated with it.
6. **DC `STATUS.md` is stale.** Layer 0 is further along than the plan assumed, so DC-A and DC-B
   are the first missing DC targets.
7. **The roadmap pin moved** 36 commits past the plan's a1ca148f1. Line numbers above refer to
   1871f3adf.
