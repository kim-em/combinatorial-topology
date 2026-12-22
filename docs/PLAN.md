# Framed combinatorial topology and a diagram editor for Lean

Implementation plan

## 1. What to ship

Open `HopfObj.mul_antipode₂` in Lean. The InfoView shows the two comultiplications, the two positive crossings and the antipodes in the left side of the equation. Select a crossing under a whisker, move it past a multiplication using naturality and the hexagon, then contract the antipode pattern. The editor shows the exact law, the affected ports, the new goal and the source change. Accepting writes a readable Lean step. A reader can follow the entire calculation in either direction, reveal hidden associators and inspect each intermediate expression. The saved proof replays after closing the editor and restarting Lean.

The companion demonstration is restriction of scalars for module objects. Use the same editor to move a monoid map through an action and then to prove the braided tensor-product instance of the calculation. Both demonstrations must work on ordinary Mathlib statements. §8.4 specifies the proofs and §11.1 describes how to judge them.

Build three products with independently testable releases.

1. A **classical mathematics library** in Tau Ceti, filling actual gaps in finite cellular, PL and stratified topology. Start work already covered by approved targets immediately. Draft two new classical roadmaps and small amendments to existing ones.
2. A **framed combinatorial topology library** (FCT), initially standalone, rebuilding the mathematics described by Yuhang Wei in a fresh Lean development and extending it through the geometric classification. Propose a first bounded Tau Ceti roadmap for the reusable truss and zigzag mathematics. Keep the remaining research independently usable even if no further roadmap is accepted.
3. A **proof authoring and reading tool** with a headless Lean calculus, conventional category-theory adapters, checked automation and an InfoView editor. Give ordinary Mathlib projects a Mathlib-only installation. A separate integration package uses Tau Ceti and FCT. Make the arbitrary-dimensional mode a first-class target from the first data model.

### 1.1 Governing principles

1. **Judge usefulness on the Hopf and module proofs.** M1 is a working prototype. The first author-facing release at M2 must pass the full benchmark in §8.4, including the long auxiliary calculations. Aim for substantially shorter, clearer proofs. The monoidal-functor slide and small free cell are smoke tests only.
2. **Route mathematics by scope.** Start approved Tau Ceti work immediately. Propose finite regular cells and shellings, finite stratifications and entrance paths, and trusses through strict tower normalization (§4). Meshes, tangles and research comparisons remain downstream pending separate review.
3. **Deliver finite-dimensional free syntax first.** Support checked presentations and explicit cell derivations in every finite dimension, with certified equivalence for specified label classes. Evaluation in arbitrary Dorn-style associative n-categories is a later milestone.
4. **Keep the ordinary tool Mathlib-only.** Ship Tau Ceti interpretations and FCT comparisons in separately pinned integration packages. The first author-facing release needs neither geometry nor the higher semantics.
5. **Use Wei, homotopy.io and qinz1yang as references.** Write fresh Lean mathematics and editor implementations. Use the existing libraries of Mathlib and Tau Ceti directly. Cite borrowed ideas and preserve provenance for any borrowed code. No external approaches.
6. **Keep Lean source authoritative.** Use homotopy.io as a design and algorithm reference. The project has no `.hom` import, export or compatibility milestone.

**Reading order for implementers.** Start from the packet brief (§10.1) and §§2–3, then read the packet's subject section. The prose here indexes specifications and sources; it is not self-contained without the cited notes, which is why every packet is dispatched with a brief. §4 gives proposed roadmap text. §§5–6 cover the theory, §7 the executable mathematics, §§8–9 the language, bridge and editor. §11 defines release evidence and fallbacks. Names introduced below are proposed interfaces unless an existing file is cited.

## 2. Evidence and conventions

### 2.1 Reproducible source map

Paths are relative to the workspace unless prefixed. Each row gives the revision used for line citations in this plan. Resolve everything else live (current pins, open PRs, file existence) before relying on it, and re-resolve citations when a pin moves. Read other revisions with `git -C <repo> show <revision>:<path>`, never by switching a shared checkout. These are source observations, not builds or axiom audits.

| Key | Snapshot and use |
|---|---|
| I | Implementation repository `impl/` = [kim-em/combinatorial-topology](https://github.com/kim-em/combinatorial-topology), Lake packages `diagram/` and `fct/` (§5.1). Lean `v4.38.0-rc2`, Mathlib at the M revision. |
| R | `~/TauCetiRoadmap`, citations at `origin/main` `1871f3adf`. **R/Area** means `TauCetiRoadmap/Area/README.md`. Read `origin/main`, not a local branch. Check `Completed/` too. |
| T | `~/TauCeti/TauCeti/`, citations at `origin/main` `234714a1a48` (Lean `v4.38.0-rc2`, Mathlib `3b556f815b81`), the revision `fct/` requires. Read the live contribution contract before PRs. |
| M | Mathlib `3b556f815b81`, the pin T requires and both I packages use, checked out at `impl/diagram/.lake/packages/mathlib/`. ProofWidgets is the revision that Mathlib's manifest pins (`1e899575261f`), under `.lake/packages/proofwidgets/`. R has its own pin. Never combine caches across pins. |
| W | `repos/wei-yuhang_truss-transfer-thesis/` at `106bcab`, Lean 4.35.0-rc3. Use `COVERAGE.md`, `THESIS-COVERAGE.md`, `SOURCE.json` and the actual statements. TT means `Truss/TransferThesis/`, TN means `Truss/Transfer/Normalisation/`. |
| Q | [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry), W dependency at `788efe97894474c032de6dfb1289d515f613d15a`. For the pin use W's two importing modules and [note 10 §5.3](../notes/10-lean-transfer-thesis.md). The [project overview](https://github.com/qinz1yang/differential-geometry#readme) also lists broader PL, smoothing, Morse and collar work, some vendored. Check pinned statements before attributing further results to Q. |
| H | `repos/homotopy-io_homotopy-rs/` at `c51f0cd7`, especially `homotopy-core/src/` (HC), `homotopy-graphics/src/`, `homotopy-model/src/`, `homotopy-web/`, `examples/`. Historical reference in `repos/zrho_homotopy-core/` and `git show a7e359b3^:homotopy-core/src/normalization.rs` in H. |

[REPORT](../REPORT.md) is the cross-index. Read the following notes with the cited local TeX sources. Book numbering here is that of the current version of Dorn–Douglas; match Wei's three-part references by content.

- [01](../notes/01-fct-book-part1.md) §§3–6 and [02](../notes/02-fct-book-part2.md) §§2–3,6 cover Dorn–Douglas (DD), *Framed combinatorial topology*, especially Chs. 1–5 and App. C. [03](../notes/03-manifold-diagrams.md) covers `2208.13758` (MD), especially 1161–1471, 1732–2010 and 2183–2688.
- [04](../notes/04-heidemann-labels-and-thesis-fct.md) and [05](../notes/05-heidemann-thesis-diagrams.md) cover Heidemann `2305.06288` and `2411.04870`, including the commented arguments. [06](../notes/06-dorn-thesis-anc.md) §§2.6–2.11 covers Dorn `1812.10586/anc.tex`, especially 6922–7824 and 9366–9782.
- [07](../notes/07-zigzag-papers.md) §§2–3,6 covers Reutter–Vicary (RV, `1902.03831`), Heidemann–Reutter–Vicary (HRV, `2205.08952`) and the system paper `2402.13179`. [08](../notes/08-homotopy-io-code.md) §§2–4,6 indexes live code and its history. [09](../notes/09-lean-core.md) §§3–6,10 and [10](../notes/10-lean-transfer-thesis.md) §§2–6 index W, including weaker statements.

**Coverage limits.** A missing target here means no matching endpoint was located in the inspected sources, not an exhaustive claim about pending work. Before allocating each gap, refresh both upstream branches, search open R and T PRs by theorem and supplier, inspect their files and record overlap. Q's pinned tree has not been independently inspected. The native development in §5 does not depend on it. W's source and audit scripts are evidence of coverage, not a fresh verification.

### 2.2 Shared conventions and boundaries

- The DD entrance arrow goes from generic to special. In a cell poset it goes from cell to face. The closure above a cell uses the upper set. Use downward opens for the index topology. Convert face inclusion or exit conventions explicitly via `OrderDual` or `op`. A signed interval with one cut and a triangle must test every conversion.
- A length-`k` open zigzag has `k` singular heights and `k+1` regular ones. Include length zero, the single regular interval, and its distinct closed point counterpart. Use finite ordinals including the empty one. Keep the DD/HRV endpoint conditions explicit. Heidemann uses different arrows and allowed bordisms.
- Keep five relations separate in names, result types and UI. They are structural equality of encodings, labelled isomorphism, equivalence generated by specified degeneracies/coarsenings, existence of a higher cell, and equality after interpretation in a target. A normal form answers only the relation its theorem names. A path between cells does not automatically yield Lean `Eq`.
- A critical distinction for implementation is between **maps of labelled intervals/bordisms**, **maps coarsening a tower**, and **proof steps**. Use separate types. Similarly distinguish topological elementary collapse, graph quotient, removal of redundant levels and colimit contraction.
- Reserve “proved” for a theorem with a checked term under the allowed axioms. An algorithm may yield a checked witness, a checked refutation for a decidable predicate, or an inconclusive result (unsupported feature, ambiguity, cutoff, cancellation). Do not turn the last into a negative answer.

## 3. Classical audit and routing

Use T paths relative to its library root. In this section **G** means [GeometricTopology](https://github.com/TauCetiProject/TauCetiRoadmap/blob/1871f3adfe7873afd255935440ebcf62846c11e1/TauCetiRoadmap/GeometricTopology/README.md), **A** means [AlgebraicTopology](https://github.com/TauCetiProject/TauCetiRoadmap/blob/1871f3adfe7873afd255935440ebcf62846c11e1/TauCetiRoadmap/AlgebraicTopology/README.md), **S** means T `AlgebraicTopology/SimplicialComplex/`, **P** means T `Topology/PL/`, **L** means T `Geometry/Manifold/`. A roadmap can own a result that is already implemented. Recheck the particular hypotheses before opening a PR.

### 3.1 Cells, subdivision and PL pairs

| Consumer and actual need | Available foundation | Deliverable and owner |
|---|---|---|
| DD 1.3.18, 3.3.23, App. C. Finite regular cells, face poset reconstruction and PL variant | M `Topology/CWComplex/{Classical/Basic,Classical/Finite,Classical/Subcomplex,Abstract/Basic}.lean`. The classical characteristic map has partial inverse on the open ball. T `Topology/CWComplex/Comparison.lean`, S `Realization/CWComplex/` and `OrderComplex.lean` give comparison, realized simplices and order complexes. TT `RegularCellComparison.lean`, `CellularCW.lean`, `CellBall.lean` give concrete charts and closed-ball injectivity. | G §11.1 owns the simplicial CW input, A §§4.1–4.5 the cellular theory. New **RegularCellComplexes** §§1–2 for closed-ball embeddings, incidence, reconstruction, cellular posets and PL comparison. Test a circle with two vertices against the nonregular one-vertex CW circle. |
| DD 3.3.19–3.3.26 and 3.3.31. Pure thin shellings imply PL spheres | S `Pure.lean`, `LinkStar.lean`, `OrderComplex.lean`, `CombinatorialManifold/Basic.lean` supply carriers and stellar models. R/MobiusFunctionsOfLattices line 559 excludes shellability. R/TopologicalCombinatorics §§1–2 concern specific subdivisions for Sperner and Tucker. | New **RegularCellComplexes** §3. Prove the precise augmented interval criterion and a usable gluing theorem. The section/spacer order and its verification belong to FCT. |
| DD 4.2.45, 4.2.52, 5.3.49–5.3.53. Finite triangulations, projections, intersections and subdivision-relative PL maps | M `AlgebraicTopology/SimplicialComplex/Basic.lean` and convex simplex theory. S `Subdivision/{Homeomorph,Stellar/Homeomorph}.lean`, `Realization/`. T `Analysis/Convex/SimplicialComplex/{Arrangement,Relative,Union,CommonSubdivision/Basic,CommonSubdivision/Finite}.lean` already handles cuts by finitely many polyhedra, extension of subdivisions, compatible unions and common subdivisions. The separate `Geometry/Convex/PolyhedralComplex/CommonRefinement.lean` uses integral lattice data. P `Simplicial.lean` has `IsPLOn.exists_isSubdivision_eqOn`. TT `CommonSubdivision`, `HyperplaneSubdivision`, `AffineSubdivision`. | G §§1.6,11.1,11.3 for needed comparison lemmas. Propose G §11.1a for the residual simultaneous projection theorem. Use `exists_space_eq_union` and `exists_isSubdivision_convexHull_subset_of_inter_nonempty`. The pullback in T `Analysis/Convex/SimplicialComplex/Subdivision/Map.lean` assumes injectivity, so prove a separate lemma for dimension drops. Verify two crossing segments and a triangle projected onto a line. Constructible mesh lifting stays in FCT. |
| W 3.10, 3.28, 3.33. Compare concrete PL, chart PL, pairs, balls and cones | M charted spaces, `StructureGroupoid`, model with corners, Euclidean and convex APIs. P `Map`, `Compact`, `Inverse`, `Cone`, `Structure`, `Product`. L `PLGroupoid/{Basic,Map,Product,Boundary,Inverse}.lean`. T has `IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional` and `IsPLMap.symm` under their hypotheses. Trust the source over roadmap prose that predates them. S `CombinatorialManifold/{Basic,Chart,PL}.lean` uses stellar equivalence up to relabelling. TT `SimplexBall`, `VertexPairChart`, `FlatChartTransport`, `SurfacePLFormatBridge`. | G §§1.6,11.1,11.3. Fill only missing implications under the right compactness and finite-dimensional assumptions. Prove bi-PL simplex ↔ cube by triangulated boundaries and coning. Relate ambient total maps restricted to sets to subtype maps. Include marked subspaces and prescribed boundaries throughout. |
| MD 1830–2010, W 3.28. Standard link **pairs** and local flatness | S `Join/`, `Realization/Star/Join.lean` (including `closedStarJoinHomeomorph` and `closedStarBoundaryJoinHomeomorph`), `CombinatorialManifold/Link.lean`. L `LocallyFlat/{Basic,PL,Neat,Cone,Smooth}.lean` gives topological local flatness including graph and curve criteria. TT `LocalFlatnessCriterion`, `OrderLinkSpherePair`, `FlatVertexLink`, `GeometricOrderLink`. | G §2.1 lines 1049–1067 owns standard PL pair ⇒ local flatness and low-codimension cases. It explicitly excludes the converse. Propose distinct §2.1a below for **PL** chart equivalence and pair-link invariance. Never infer unknottedness from two individual spheres. Check the cone on a knotted link. |
| W 3.34, 4.12, 6.21. Proper boundaries, collars and gluing relative to a marked subset | L `PLGroupoid/Collar.lean` supplies local coordinate changes. L `LocallyFlat/{Bicollar,Brown}.lean` includes `brownBicollaring` for the topological theory. TT `CollarModel`, `CollaredBoundaryExtension`, `RefinedGluingCollar`, `MarkedManifoldAtlas`. | G §§1.1,1.3 for smooth collars/gluing, §1.6 for PL gluing **given** collars, §2.1 for topological results. Propose §1.6a for PL collar existence and relative control. First glue two half-balls with a marked straight subdisk and prove agreement on the seam. |
| W 6.21, MD low-dimensional cuts. Alexander's PL Schoenflies | T `Topology/Schoenflies/{Standard,NormedSpace,LocallyFlat}.lean` has bicollared **homeomorphisms**, e.g. `exists_homeomorph_eq_equatorInclusion`, and filled hulls. G §2.2 is topological. Q supplies a bounded PL filling in ℝ³ to TT `SurfaceAlexanderLibrary.ballFilling`. TT `SurfaceBoundedSchoenfliesBridge`, `SurfaceSchoenflies`, `SurfaceSphereSchoenflies` separate versions. | G §2.1 explicitly uses Alexander for a PL 2-sphere in a 3-sphere. Prove the planar PL disk case, the bounded ball with exact frontier in ℝ³, then both complementary PL balls in the PL 3-sphere with parametrization. Supply the chart avoiding a point on either side and PL boundary extension. Verify a tetrahedral sphere and proper disk cutting a 3-ball. No PL Schoenflies in dimension four. |
| W 6.21. Euler counts, collapse and surface disk recognition | S `EulerPoincare.lean`, `ElementaryCollapse.lean`, `Collapse/{Certificate,Deformation,Sequence}.lean`. T `AlgebraicTopology/Cellular/EulerCharacteristic/FiniteCWType.lean`, `PLStructure.eulerChar_eq`. TT `PolyhedralEuler*`, `SurfaceDualCollapse`, `SurfaceCollapseDisk`. | A §§7.1–7.4 for finite CW comparison and additivity, G §§11.5,1.7.1 for collapse and surface inputs. Extend A §7.3 if necessary for relatively open finite polyhedral partitions. Extend G §1.7.1 for compact connected triangulated surfaces with nonempty boundary and χ=1 being PL disks. Prove by a dual tree and a regular neighborhood argument. Contractibility alone in arbitrary complexes is insufficient. Check χ of circle, disk, torus and the signed open edge. |

### 3.2 Stratification, smooth topology and boundaries of scope

| Consumer | Source check and next step |
|---|---|
| DD C.1.5–C.2.12. Finite connected partitions, characteristic maps, connected quotients and stratified realizations (the FiniteStratifications draft calls them classifying stratifications) | M `Topology/{Specialization,AlexandrovDiscrete}.lean`, order topology, connected components and quotient maps. T `Topology/Stratification/Finite.lean` defines `FiniteStratification` by locally closed parts and common **refinement**. `CellLike.lean` defines `IsStratification` by closed lower sets, `Dimension.lean` adds dimension theory. TT `ComponentStratification`, `StratifiedCoarsening` give finite combinatorial examples. New **FiniteStratifications** §1 for formal incidence and quotients. Prove the comparison by reversing order. A disconnected part and a failure of the frontier condition must be handled explicitly. |
| DD C.2.20–C.3.31, 4.1.28–4.1.65, 4.2.40. Mapping spaces, stratumwise bundles, conical charts, entrance/exit paths | M continuous maps with compact-open topology, fiber bundles, paths, simplicial sets, nerve and `AlgebraicTopology/Quasicategory/Basic.lean`. T `Topology/Cone.lean`, `AlgebraicTopology/{SimplicialSet/Realization/OrderComplex,Quasicategory/CategoricalEquivalence}.lean` and mapping spaces. R/AlgebraicTopologyPartII §16.1a assumes smooth locally finite strata and frontier, allows disconnected strata. A §1.1 is ordinary van Kampen. New **FiniteStratifications** §§2–3 for the general finite theory. Restrict to locally compact Hausdorff carriers for exponentials. DD singular-section extension, compactification and the variable-width cylinder argument stay with meshes until a general supplier is identified. |
| DD 5.1.25–5.1.27, MD 1257–1294, 1980–2010. PL structures and smoothing | G §§11.2,11.2.1,11.3 own Moise, surface comparison, and smooth triangulations including relative submanifold work. R/Poincare3D §§14.1–14.2 separate absolute and prescribed PL smoothing in dimension three. T L `SmoothTriangulation/{Basic,Approximation,Perturbation,Rectification}.lean` and S `CombinatorialManifold/` are inputs. Check exact existence and uniqueness hypotheses separately. R/FourManifolds §3.5 controlled comparison is a different claim. Propose G §11.3a for low-dimensional smoothing if the MD corollary is pursued. The framed Hauptvermutung and framed smoothing assertions belong in FCT. Do not assert a general TOP ⇒ PL theorem or simultaneous smooth compatibility across strata. |
| MD 2004–2010, 2441–2688, W Chs. 5–6. General position, perturbation, Morse cuts, isotopy | M `Geometry/Manifold/` for smooth maps and immersions. T L `{Sard,Morse,Morse/Cerf,TubularNeighborhood,SmoothIsotopy}/`. Use G §§1.3.1,1.5,3.3,4.2.4 under their actual boundary and dimension hypotheses, R/DifferentialGeometry Layers 3 and 10.2, R/MorseTheory §§1.3,2.1–2.3,3.1–3.2. R/DiagrammaticCoherence §§1.2–1.5 owns diagram-specific generic movies. Compare R/KnottedSurfaceMovies §§1.1–2.4 and 4.1–4.4 for relative tangle cobordisms, Morse movies and insertion. Propose G §11.1a for finite PL embeddings and general position. Passing to framed transversality, density of smooth tame embeddings, and stability of higher singularities are separate research problems. None is a prerequisite for DD 4.2.1 or for editing diagrams. |
| DD App. A, Chs. 1 and 3. Flags, affine projections and the order of sections | Use M linear and affine maps, quotient spaces, finite-dimensional bases, ordered finite sets, convexity and simplices. Reuse G §11.1 for actual polyhedral refinements. No evidence for a separate classical frames roadmap. Proframe integration, collapsibility and brace combinatorics stay in FCT. |

### 3.3 Category-theory suppliers that change the build

Read [R/DiagrammaticCoherence](https://github.com/TauCetiProject/TauCetiRoadmap/blob/1871f3adfe7873afd255935440ebcf62846c11e1/TauCetiRoadmap/DiagrammaticCoherence/README.md) before designing any free monoidal category. §§0.1–0.3 cover arbitrary sets of colors and coupons with ordered, possibly empty ports, congruences and interpretation. §§1.1–1.5 cover geometry, local moves and Morse words. §§2.1–7.1 give distinct planar, braided, rigid, pivotal, braided-pivotal and ribbon comparisons. §§8.1–8.2 give evaluation and closure. It explicitly does not require a decision procedure for arbitrary diagrams (lines 1305–1306). Draw the T convention bottom to top via a view transform from Mathlib's top-to-bottom display.

- T `CategoryTheory/Monoidal/Free/TensorSignature/{Basic,Interpretation,Substitution}.lean`, its `Braided/` subtree, `Free/DualitySignature/` and `Presentation/{Basic,Braided,Rigid}.lean` already give substantial typed syntax, quotients and lifts. Inspect `TauCeti.TensorSignature`, `FreeMonoidal.Hom`, `HomEquiv`, `Presented.sound` and `lift`. R/TemperleyLieb §2.5 owns monoidal presentations. R/PresentationsOfMonoidalCategories §§0.1–2.4 specializes to fusion data.
- T `CategoryTheory/Monoidal/Diagram/RigidObject/` already has winding words, pairing, substitution and evaluation. T `CategoryTheory/Monoidal/Pivotal/` and R/PivotalSpherical supply conventional pivotal and ribbon structures. R/MatesDoubleCategories §§M1.3–M1.4 is an adjunction comparison lead. Check M `CategoryTheory/Bicategory/Adjunction/{Basic,Mate,Cat}.lean` first.
- **Immediate T candidates.** Supply a missing interpretation/substitution naturality or local move lemma with its exact C0 or G0 consumer, a marked subdivision lemma required by G, or the PL filling chain of G §2.1. Check the live source first. Put the adapters, search, serializations and proof UX outside T. The categorical roadmaps confer no blanket approval for arbitrary n-trusses, normalization or metaprogramming.

### 3.4 Proposed amendments for human review

These are edits to the R files named above. Each is an entry in the escalation queue (§10.3). Keep existing exclusions until the new text is approved. Before widening a section, test whether a smaller lemma really is necessary to an existing endpoint. In that case use the existing scope immediately.

| File and proposed insertion | Exact scope and check | Needs |
|---|---|---|
| G §11.1a | Given a finite family of bounded polytopes in a real finite-dimensional space, triangulate the union respecting each member. Include finite linear projection data by refining the image family and pulling its cells back, then triangulating compatibly. Prove a finite complex of dimension d admits a PL embedding in ℝ^(2d+1) by general position of vertices. Prove arbitrarily small generic perturbations preserving a given finite linear embedding, with finite admissible independent minor conditions. Handle fixed faces only under compatible relative hypotheses. | T finite polyhedral complexes, S realization, M affine independence, density for finitely many nonzero polynomial conditions. |
| G §1.6a | For compact triangulated PL manifolds with boundary construct a PL collar by subdivision. Extend to a marked neat submanifold under simultaneous product link charts, proving the marked inverse image is the boundary mark times the collar interval. Glue using the supplied collars and prove the inclusion/overlap equations. | G §1.6 chart theory and §11.1, pair subdivision and star charts. Split the collar-consuming gluing from existence if needed to avoid a cycle. |
| G §2.1a | For finite PL polyhedral pairs in a PL manifold, prove invariance of the PL link pair under pointed bi-PL germs by common subdivision and comparison of small links. Deduce PL pair-chart flatness iff the point link pair is standard, treating boundary half-models separately. No converse using only topological flatness. | G §§1.6,11.1, proposed §11.1a, coning and join laws. |
| A §7.3 and G §1.7.1 | Identify finite disjoint unions of relatively open polyhedral cells with their additive signed Euler valuation, independent of refinement, agreeing with ordinary Euler on compact polyhedra. Prove the surface disk test in §3.1 with explicit finiteness, connectedness and boundary. | A §§7.1–7.3 for compact values, S subdivisions and collapse certificates, surface triangulation. |
| G §11.3a | Scope proposal for **compact PL manifolds through dimension four**. Construct compatible smoothings and compare any two by diffeomorphism, specifying compatibility via smooth triangulations. Include the actual obstruction and uniqueness theory needed in dimension four as named intermediate targets before filing. No uniqueness of a smooth atlas on the nose. | G §§11.2,11.2.1,11.3 and R/Poincare3D §14.2 for dimension three where applicable. Require a separate supplier audit for the higher-dimensional smoothing argument. Keep MD's stronger framed statement out of this amendment. |

## 4. Draft roadmaps

These are outlines for human-directed preparation. When expanding each into R, use a directory with `README.md`, `metadata.toml`, and `Suggested.lean` with the standard nonbinding preamble. The README is definitive. Use the following numbered headings in the individual files, supply precise references and theorem signatures against the actual R pin, add examples and an exact supplier list, index the roadmap and run R's topic, dependency, fingerprint and targeted Lean checks. No generated status edits. `core = true` follows the mathematical area (topology, geometry or algebra). It steers automatic worker selection, grants no scope by itself and says nothing about Mathlib eligibility. See R root README lines 1424–1565 and CONTRIBUTING. Each section below is separately schedulable. Record strengthened or editorial changes to existing fingerprints in `goals/fingerprint-changes/` as appropriate.

### 4A. Roadmap: finite regular cell complexes and shellability

Directory `RegularCellComplexes`, metadata `topic = "math.GT"`, `core = true`.

**Summary.** Recover a finite regular cell complex from its ordered cells, characterize the posets that arise, and certify PL spheres from shellings. Use Hausdorff carriers and finite CW structures. Order cells by ordinary face inclusion and give the dual statements explicitly. Use the empty realization for the boundary of a point.

#### Layer 1. Regular cells and incidence

**1.1 Regularity.** Define regularity of a specified finite CW structure via injectivity on each closed characteristic ball. Prove the closed-ball homeomorphism, boundary and open-cell formulas, and invariance under transport. Prove the closed-cell subcomplex theorem, splitting off a predicate for this condition if needed in intermediate proofs. Provide restriction to subcomplexes, disjoint unions and examples.

*Needs:* Mathlib classical CW, compact-to-Hausdorff embeddings, invariance of domain and elementary dimension theory.

**1.2 Face posets.** Prove antisymmetry, strict dimension change, cover ranks, and the bijection between subcomplexes and lower ideals. Identify the face poset of a realized finite simplicial complex with its nonempty faces. Compare the abstract and classical CW APIs via T's comparison.

*Needs:* §1.1, GeometricTopology §11.1.

#### Layer 2. Reconstruction and PL structures

**2.1 Subdivision.** Build a homeomorphism from the realization of the order complex to the carrier, respecting every closed cell and sending maximum-support strata to open cells. Induct over dimension by coning the already constructed boundary map, with compatible restrictions. Show induced subdivision homeomorphisms for incidence isomorphisms. Make choices of charts explicit.

*Needs:* §1.2, T order complexes, cones, finite closed gluing.

**2.2 Recognition.** For a finite ranked poset, prove realizability as the cell poset iff each strict lower interval at rank d realizes to a sphere of dimension d−1, with empty interval at rank zero. Build the characteristic maps from interval cones. Prove the PL version with PL sphere witnesses and bi-PL compatible charts. Compare with stellar sphere witnesses in the directions proved by the supplier library.

*Needs:* §2.1, GeometricTopology §§1.6,11.1.

#### Layer 3. Shellings

**3.1 Finite certificates.** Define facet orders, pure intersections of codimension one, joins and restriction to links. Use Björner's convention throughout: a finite graded poset P is thin when every length-2 interval of the augmented poset P̂ = P ⊔ {0̂, 1̂} has exactly four elements. Prove this is equivalent to internal diamonds together with both end-rank conditions (each element of rank one covers exactly two minimal elements, each element of corank one is covered by exactly two maximal elements), and translate it to exactly two facets per ridge of the order complex. Give a finite checker and its specification.

*Needs:* T purity, joins, links, order complexes and finite enumeration.

**3.2 PL sphere theorem.** Prove the Danaraj–Klee theorem: a nonempty pure shellable simplicial complex of positive dimension with exactly two facets at every ridge is a PL sphere. Prove the relative ball step by attaching a simplex on a nonempty proper union of boundary facets, tracking the boundary. Show why a full-boundary attachment closes the complex at the last step. Treat two points separately in dimension zero. Deduce Björner's Prop. 4.5 (P̂ thin and Δ(P) shellable ⇒ Δ(P) is a PL sphere), and apply it interval by interval to §2.2.

*Needs:* §§2.2,3.1, finite PL ball gluing and boundary extension proved in this section using GeometricTopology §1.6.

**Checks and scope.** Simplex, its boundary, cubical face lattice, nonregular loop, two-element chain. The chain has no internal length-2 interval, so the unaugmented thinness in DD Term 3.3.22 holds vacuously, yet its order complex is an edge; in P̂ it fails at both ends. State DD's Prop 3.3.19 only in the augmented form above, as a corollary with internal diamonds plus both end-rank conditions as hypotheses, and require any DD consumer to discharge the end-rank conditions. Exclude a decision procedure for arbitrary spheres. References: A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984) 7–16, Prop. 4.5; G. Danaraj and V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974) 443–451; Rourke–Sanderson Chs. 1–3.

### 4B. Roadmap: finite stratifications and entrance paths

Directory `FiniteStratifications`, metadata `topic = "math.AT"`, `core = true`.

**Summary.** Develop finite connected stratifications, their classifying spaces and the entrance-path comparison for regular cells. Use entrance order throughout. A formal incidence proofs section must work without conical neighborhoods, manifold strata or frontier.

#### Layer 1. Finite partitions and characteristic maps

**1.1 Incidence.** For a finite partition into nonempty connected pieces generate a preorder by closure meeting. Define stratification by antisymmetry of this preorder. Prove continuity to the lower-open topology and local closedness of parts. Construct the forgetful maps to T `FiniteStratification` and `IsStratification` on the dual index. Characterize frontier by openness of the characteristic map.

*Needs:* Mathlib closure, connectedness and Alexandrov spaces, T `Topology/Stratification/{Finite,CellLike}.lean`.

**1.2 Quotients.** Characterize finite quotient maps to posets by surjectivity, continuity and realization of covers. Identify stratifications with connected-fiber quotients up to reindexing. Construct connected component splitting with its universal property when all fibers have finitely many components. Describe coarsenings by connected quotients of the index poset and prove functoriality.

*Needs:* §1.1.

#### Layer 2. Realization and local geometry

**2.1 Classifying stratification.** On a finite order complex send a point to the minimum of its nonzero support. Prove the quotient property, recover the input poset, realize monotone maps, and prove conicality using explicit stars and links. Define constructible subsets as unions of full strata. Compare regular cell complexes and their open constructible subsets.

*Needs:* §§1.1–1.2, RegularCellComplexes §2.1 and T nerve realization.

**2.2 Families.** Give stratified maps their subspace topology in continuous maps. For locally compact Hausdorff spaces prove continuity of composition, evaluation and the fixed-index exponential law. Define stratumwise locally trivial bundles, prove pullback, and construct conical charts on finite regular cells, products and open restrictions.

*Needs:* §2.1, Mathlib compact-open topology, fiber bundles and cones.

#### Layer 3. Path comparison

**3.1 Paths.** Define actual paths staying in their source stratum until the endpoint, and the simplicial set of stratified maps from classifying simplices with their order operators. Construct its map to the nerve of the entrance poset. Compare exit paths by reversing simplex order. Prove the identities on classifying simplices.

*Needs:* §§2.1–2.2, Mathlib simplicial sets and nerve.

**3.2 Regular cells.** For finite regular cell stratifications and their open constructible restrictions, prove that the homotopy category of the §3.1 simplicial set (Mathlib `SSet.hoFunctor`) is equivalent to the entrance poset: paths between incident cells exist and are unique up to homotopy, and there are none otherwise, by reduction to stars. This is the deliverable. **Stretch target, research-scale:** the simplicial comparison is a categorical equivalence of quasicategories. This is exodromy-grade, harder than all of 4A, and is scheduled separately. It needs the inner horn and mapping-space lemmas (contract the mapping spaces for incident cells, prove emptiness otherwise) and an explicit comparison of the chosen mapping-space model with T's.

*Needs:* §3.1, Mathlib `SimplicialSet/HomotopyCat.lean`; for the stretch target T `AlgebraicTopology/Quasicategory/{MappingSpace/,CategoricalEquivalence}` and Mathlib homotopy theory.

**Checks and scope.** Recover a three-object span from a cut interval, compute the triangle, distinguish the two faces of a bigon, and test a connected noncontractible single stratum where the general nerve comparison fails. Include a comparison with the finite connected frontier case of AlgebraicTopologyPartII §16.1a with order reversed. Exclude general exit-path straightening, mesh bundles, smooth control data and arbitrary ∞-category labels. References DD C.1.1–C.3.31 and the entrance/exit comparison literature cited there. The combinatorial program uses Layers 1–2 independently of Layer 3, and nothing in §§5–10 waits for the quasicategory target.

### 4C. Roadmap: finite labelled intervals, trusses and normalization

Directory `Trusses`, metadata `topic = "math.CT"`, `core = true`. Proposal for the reusable categorical results, contingent on human scope approval.

**Summary.** Classify finite framed intervals and their bundles, compare open labelled intervals with zigzags and construct terminal coarsenings over finite bases. Allow ordinary category labels with independent object and morphism universes where possible. Fix strict label preservation for coarsening.

#### Layer 1. Intervals and bordisms

**1.1 Intervals.** Classify finite nonempty alternating fences with linear frame order by length and initial parity. Prove equivalence of the intrinsic axioms with the coordinate model, including the strict face dimension condition, rigidity, boundary types, maps and duality.

*Needs:* Mathlib finite orders, relations and categories.

**1.2 Bordisms.** Define compatible relations, prove composition, units and associativity, and classify open bordisms by monotone maps on singular indices with the regular dual. Build labelled bordisms and their change-of-label functors.

*Needs:* §1.1.

#### Layer 2. Bundles and zigzags

**2.1 Classification.** Construct total posets and recover fiber data over finite posets. State precisely which morphisms give the functor-category equivalence. Iterate the classifier, prove the point-base specialization and restriction to open fibers. Record the separate laws for structural maps.

*Needs:* §1.2, Mathlib functor categories.

**2.2 Zigzags.** Construct the equivalence for ordinary labelled zigzags allowing nonidentity regular maps. Identify the restricted globular maps, simple degeneracies, and the one-level iso versus identity normality criterion.

*Needs:* §1.2.

#### Layer 3. Strict normalization

**3.1 One stage.** Classify coarsenings by retained singulars, prove closure and minimality for labelled bundles, prove the exact base-change lemmas and construct the universal arrow.

*Needs:* §2.1.

**3.2 Towers.** Use top-stage reflection and induction to construct a labelled coarsening `q : T ⟶ N` such that for every labelled coarsening `r : T ⟶ D` there is a unique labelled coarsening `h : D ⟶ N` with `r ≫ h = q`. Give uniqueness, normality and idempotence up to compatible isomorphism.

*Needs:* §3.1.

**Checks and scope.** Point, open interval, a nonconstant family over a two-element chain, walking isomorphism, and a two-stage forced retained level. Supply axioms and worked examples for every structure. References DD Ch. 2, HRV §§2–5, W `Truss/{OneTruss,Bordism,Bundle,NTruss,Zigzag,Transfer}`. Exclude the geometric classification, higher comparison conjectures and software. Evaluate a separate successor after the proofs in §§5–6 exist.

## 5. Integration, ownership and algebraic FCT

### 5.1 Package graph and migration rules

The implementation repository ([kim-em/combinatorial-topology](https://github.com/kim-em/combinatorial-topology)) has two Lake packages. `diagram/` requires only Mathlib and holds `Diagram.Core` through `Diagram.Widget` plus `Tests/`. `fct/` requires `diagram` (by path) and T, and holds the `FCT.*` modules and the `DiagramTauCeti` library (a separate top-level name, since Lake resolves every `Diagram.*` module to the `diagram` package). Both pin Lean `v4.38.0-rc2` and the Mathlib revision T's `main` requires (§2.1 rows I, T, M), so one Mathlib build serves both. An arrow below means “imports”. Build only the requested target, capping parallelism with `LEAN_NUM_THREADS` (Lake has no `-j`).

```
Diagram.Core       → Lean/Std                 finite codes, codecs, total checks
Diagram.Theory     → Core + Mathlib           specification, proofs, free syntax
Diagram.Conventional → Theory + Mathlib      pure interpretation lemmas
Diagram.Tactic     → Conventional + Lean.Meta
Diagram.Widget     → Tactic + ProofWidgets + local frontend assets
FCT.Truss          → Mathlib + scoped T APIs  fresh truss theory
FCT.Geometry       → FCT.Truss + TauCeti     cells, meshes, stratifications, PL pairs
FCT.Surfaces       → Geometry + native PL filling theorem
Diagram.Theory.Comparison → Theory      comparisons of native formalizations (Mathlib-only, in `diagram/`)
DiagramTauCeti     → Conventional + TauCeti  tensor signatures, presentations, pivotal structures
```

Add a Lake package only where optional dependencies would otherwise be fetched transitively. **One-pin gate:** `diagram`, `fct`, T and the §8.4 citations resolve to one Mathlib revision. I0 and R0 verify this at M0 and after every pin move, which follows T. Keep the ordinary build free of T and FCT. Headless replay needs no Node, GPU, Rust or network. No build depends on W, H or Q. Frontend build and distribution follow §9.3. Keep widget registration in a separate import. If a T theorem is needed to give a feature its advertised semantics, expose that feature only through the integration import until its proof is portable.

**Ownership and upstreaming.** Pure additions use the natural mathematical namespace (`Topology.CWComplex`, `PreAbstractSimplicialComplex`, `CategoryTheory` as appropriate), minimal imports, universe-polymorphic variables, conventional arguments and notation, extensionality, carefully oriented simp lemmas, naturality, examples and documentation. Use `FCT` and `Diagram` for project constructions. Follow the destination repository's naming and module conventions. Separate foundational lemmas about finite orders, simplicial maps, classical CW, compact-open families and conventional coherence from applications. These are the first Mathlib candidates. Keep an import-minimal patch and tests as part of the module history. Route eligible mathematics to T now. When Mathlib acquires a result migrate all T users in one change, remove the superseded API and update external adapters. No parallel instances for the same category, groupoid or order.

T's [agent contract](https://github.com/TauCetiProject/TauCeti/blob/main/AGENTS.md) and [PR template](https://github.com/TauCetiProject/TauCeti/blob/main/.github/pull_request_template.md) control implementation there. Identify an approved file, section, missing theorem and concrete use. Give the PR its standalone `Roadmap: GeometricTopology` line (substitute the canonical id), precise target citation, checks, attribution and completed `Quality pass:` block. One topic per PR. Target upstream default branch. Wait for prerequisites to merge before opening dependent T PRs. Independent tracks can submit in parallel. No placeholders, extra axioms, `native_decide`, heartbeat workarounds, metaprogram registrations or meta imports in T. Keep compatibility and pin repairs in the downstream package. The human roadmap process handles new scope. No blanket vendor PR, automated roadmap submission, external messaging or Lean/Lake patches.

### 5.2 Rebuild the mathematics against Mathlib and Tau Ceti

**W0. Extract mathematical requirements.** The W identifiers in this plan locate reference statements. Record in `docs/ReferenceResults.md` one row per result, with citation, exact hypotheses, intended native formulation, comparison of conventions, prerequisites, owner and evidence. Use Wei's proof strategies where useful and cite them. Preserve the distinction between an independent proof of an analogous statement and a checked equivalence of two definitions. Do not vendor a reference tree, port its module graph, require its toolchain, or maintain compatibility names. Keep a provenance log for algorithms and any small borrowed snippets, with file, revision, author, license, notices and modifications (W Apache-2.0, H BSD-3-Clause). Check third-party provenance separately. No outreach or requests to maintain upstream patches.

**W1. Fix native interfaces.** Start with the minimal finite ordered interval, labelled bordism and tower examples from §4C, expressed using Mathlib orders, categories, functors and finite ordinals. For geometric statements start with T's simplicial, PL and manifold types in §3. Prototype the commuting diagrams that consumers need, including a tower over a two-element base and a marked link. Document the choice of universes, variance, label strictness and explicit boundary data. Check API usability in downstream examples, then inspect the transitive axioms of our proofs. Do not transfer confidence from a reference audit.

**W2. Independent proof sequence.**

1. `FCT/Truss/Interval`, `Bordism`, `Bundle`. Prove the equivalence of intrinsic and coordinate axioms, the repaired adjacency and strict face dimension, singular determination, composition of relations, duality and classification. Consult W's `CandidateDef`, `IntrinsicInterval` and `IntrinsicBordism` for the precise obligations. Produce a single public interval API.
2. `FCT/Truss/Zigzag`, `Tower`, `Normalisation`. Develop the categorical equivalence and structural coarsenings on distinct tracks. Prove the retained-family classification and terminal theorem of §4C. This supplies the native objects and arrows for B1–B4. Use a small tower and nonidentity regular map as tests. This lane supplies the pure mathematical specification against which N2 is checked. Treat agreement with HRV in higher dimensions as research.
3. `FCT/Geometry/Realisation`, `MarkedPair`, `LocalLink`, `Gluing`. Use the order-complex, common-subdivision, star and collar APIs in §3. Construct cubical completions, prove restriction recovers the marked images and prove the completion independence and coarsening invariance corresponding to Wei 3.10. Compare explicit relative PL charts and link pairs with the precise assumptions of 3.28 and 3.33. Build the manifold-with-boundary result 3.34 before gluing.
4. `FCT/Tangle/Generation`, `Torus`, `FCT/Surfaces/Replacement`. Develop globular boundaries, double cones, witnessed programs and the torus example independently of the surface theorem. Use native Euler valuation and collapse lemmas for the surface argument. State the reduction to a PL filling separately. Retain the embedded surface, collar, side and boundary hypotheses of the original statement. Test the conditional version before W3 and require the unconditional theorem for the full milestone.

**W3. Native Alexander theorem.** For reference, the only direct imports of Q in TT are in `SurfaceAlexanderLibrary.lean` and `SurfacePLFormatBridge.lean`. Note 10 §5.3 traces them to the PL theorem `IsPLSphere.exists_isPLBall_frontier_eq`, convex polytopes, frontier and cell-map triangulation. Use these to check the statement needed in G §2.1. Organize a fresh T proof through convex polytope frontiers, triangulated cone neighborhoods, planar disk gluing and the two free disk cells argument. For each step first identify exactly which disk or sphere pair and boundary parametrization the next step consumes. Test these on a tetrahedron and on two balls glued along a marked disk.

Use the T comparison of local and finite PL descriptions on compact polyhedra. Prove that coordinate transport and the bi-PL simplex/cube comparison preserve the marked boundary. The target corresponding to TT `SurfaceAlexanderInput.BallFilling` is concrete. Given a bi-PL chart of S onto the sup-norm unit sphere in `Fin 3 → ℝ`, construct B and a bi-PL chart from B onto the closed unit cube with `frontier B = S`, carrying exactly S to the cube boundary. Supply this theorem to W2.4. Until then, label the reduction as conditional and keep unrelated milestones independent.

**W4. Ownership.** Prove accepted T targets directly in T and use them through the integration pin. While a new roadmap awaits review, develop its mathematics downstream with import-minimal modules. Once the scope is approved, contribute the fresh results in reviewable units and remove downstream duplicates when the T pin advances. Keep an assumption-by-assumption comparison with Wei's results. A stronger, weaker or differently scoped statement must have its own entry.

**Regression boundary.** TT `GlobularGeneration.tangle` explicitly consumes `P.Tangle` and `Globular P.tower`. Distinguish automatic low-height results from the general conditional version. `tangleProgram` and the listing in the countability argument are noncomputable. Recover the five constructors (empty, shift, refine, glue, cone), boundary identities (4.16), terminal double cone (4.23), torus (4.33) and the fixed-surface reframing (6.21, k−1 saddles under its hypotheses). A program witness does not establish that all editor moves are valid or generate every possible presentation. Keep framing 5.36 beyond dimension zero, Morse replacement 6.4 beyond curves, and the lower bound assumed in 6.26 in the open-problem register.

### 5.3 Algebraic comparison work packages

**B1. Resolve the categories.** W `Truss/Zigzag/Equivalence.lean:1423` gives `zigzagEquivalence : Zigzag C ≌ OpenLabeled C`. W `NTruss/{Equivalence,Classification}.lean` gives `classifyEquiv` and `nTowerEquivalence` between labelled towers over B and functors into iterated bordisms. W transports composition in the source category. Prove the native versions from W2.1–2.2, documenting how composition is defined. Build a comparison with the intrinsic relation/composite on a base chain of two arrows, and prove functoriality for base change. Compare concordances with the intended diposet maps on the actual subcategory, or exhibit their mismatch. Do not apply these equivalences to structural coarsenings without a separate lemma.

**B2. Iterate.** Define `ZIter 0 C = C`, `ZIter (n+1) C = Zigzag (ZIter n C)` with bundles of category instances. Prove change of labels along a functor and preservation of equivalences by explicit unit/counit on slices. Define the open subcategory recursively at **every** fiber. Prove that classifying into the open part is equivalent to an open tower by reconstruction, proving transport lemmas for the native classifier and checking the statements against TN `IteratedClassifier.lean`. Test point base, then finite bases B. The target is

```
OpenLabelledTowers(B,n,C) ≌ (B ⥤ ZIter n C)
```

for the specified bordism morphisms. Specialize at a point. Prove the dimension order on explosion, faces, regular and singular restriction, endpoints, globularity and label naturality commute. Check n=0,1,2 by substitution and a nonidentity regular slice. Handle the small-category assumptions of W via explicit universe choices or lifts. Do not specialize the whole library to TT's universe-zero Boolean towers.

**B3. The direction of normalization.** TN `RecursiveNorm.lean:308` gives, for each strict labelled coarsening `R : T ⟶ D`, a unique coarsening `H : D ⟶ N` with `R ≫ H = q`, for `q : T ⟶ N`. Prove this equation for W2.2. It expresses terminality among outgoing coarsenings. HRV normalizes via a least incoming degeneracy `d : N ⟶ T` through which the specified sink factors. Compare the two **orders**, including their transports, before comparing outputs. In dimension one use complementary retained/deleted subsets and compute the direction of factorization. In dimension two work out the whole comparison for a two-cospan sink forcing an identity. Prove a map of admissible families in both directions and inverses, up to the prescribed quotient. A diagram equivalence on objects cannot do this work.

**B4. Agreement theorem or precise separation.** W `Zigzag/HRVNormal.lean:285–306` compares one-level predicates with the older identity notion. HRV-normal implies identity-normal generally. The converse is available under `IsoIsEqToHom C`, equivalent there to skeletal plus no nontrivial automorphisms. It is not yet an algorithm comparison with TN. Begin with finite poset labels. Construct explicit skeletal representatives at every level and prove inheritance of the required properties, consulting TN `NoAutIteration` and `StrictReps`. Try to match HRV relative sinks to the native forward-stability and reflection theorems over a base encoding incoming constraints. Prove the parallel and simple steps separately. Transport factorizations and show the maps agree after the comparison isomorphism. Then generalize the exact sufficient conditions.

Test the walking iso and a one-object group with a nonidentity automorphism. Require a smallest stored counterexample if a claim fails, with both outputs and a Lean separation theorem. Keep the independently valid normalizers. Treat Dorn's collapse/pushout relation (`anc.tex` Chs. 4–6) and legacy `procedureI` as two more comparisons requiring proofs of the same universal property, not aliases for TN.

**B5. DD 5.3.60 and 5.3.63.** Restrict to connected-quotient labels and prove descent preserves their connected fibers and quotient order. Identify precisely the allowed surjections and factorization. Deduce the open case from W2.2 if the factorization stays in this subcategory. Use the strict drop in total strata for proper coarsenings and rigidity for uniqueness of the arrow. Prove mixed and closed cases separately by pushout or geometric join. A terminal object alone does not supply all binary pushouts. Record which part of 5.71 is proved. Test two different deletion orders and a quotient that violates connectedness.

## 6. Geometric FCT and higher semantics

These packages depend on the mathematics in §§3–5. Release independent theorems at each checkpoint. A partial result must advertise its class of objects, maps and equivalence.

| ID | Inputs | Construction and acceptance test |
|---|---|---|
| F1. Cells | W2.1, RegularCellComplexes | Formalize frame and proframe flags on simplices, gradient and integration, collapsibility (the combinatorial condition of DD Def 1.2.31), sections, spacers and scaffold order. Construct the shelling of each block boundary by lower sections, ordered side spacers and upper sections. Prove coverage, purity, facet intersections and both end-rank incidences explicitly. Check a point, interval and square. Deliver DD 3.3.23 and then the framed cells ↔ blocks, collapsible complexes ↔ closed singular trusses, complexes ↔ regular block complexes equivalences (3.1.1–3.1.3) with morphism laws. |
| F2. Mesh foundations | FiniteStratifications Layers 1–2, W2.1 | Define a bounded embedded point/interval with a finite cut partition, including half-open ends. Define constructible 1-mesh bundles over strata, continuous bounds and the homeomorphic extension of singular sections over entrance closures. Prove pullback, compactification and fiberwise trivialization. Build DD 4.1.65's disk between continuous graphs over a disk with strict separation in the interior. Prove 4.1.64 in the uniform open/closed cases. Test a pinching boundary and a tearing section rejected by constructibility. |
| F3. Realization | F2, B1, T order complexes, W2.3 for the PL comparison | Build towers over a point and entrance functor `ETrs`. Prove the fiber relation is the desired bordism and respects inductive pullbacks. Build `CMsh` with simplexwise linear heights for closed towers. For general towers add missing ends fiberwise over the retraction, then restrict to the original strata. Identify the native PL realization from W2.3 on the overlapping domain. Use TT `CubicalTower`, `IntervalMesh`, `OpenMeshImage` and `TowerPLRealisation` as statement references. Prove the natural `ETrs (CMsh T) ≅ T`. A lone open regular element must realize to an open interval. |
| F4. Enrichment | F3, mapping spaces in §4B | Define hom spaces as the relevant subspaces of products of continuous-map spaces. Prove continuity, essential surjectivity, conservativity (4.2.22, 4.2.26), section transport and continuous family lifting (4.2.35), and weak contractibility of nonempty hom fibers by sphere fillers (4.2.40, 4.2.44). Prove nonemptiness for each allowed combinatorial map, and justify passage from fibers to weak equivalence by the topology of the target homs. Deliver DD 4.2.1 separately for closed/singular and open/regular. Check π₀ and all based homotopy groups, then derive duality and the cell/subdivision corollaries with F1. |
| F5. Mixed meshes | F2–F3 | Isolate the exact regular-cell or local approach lemma used in DD's join-stability argument (Key Lemma 5.2.13, Lemma 5.2.14); the book now proves that mixed meshes are cellular (Obs 4.1.75, from Lemma 4.1.64). Try compactification into a finite regular complex and prove that the original mixed total space is the required constructible restriction. Check half-open, varying endpoint and successive collapse cases. If DD 4.1.75 resists formalization, prove the local lemma directly or release only the uniform cases. Audit conservativity and faithfulness for general degeneracies/coarsenings separately (4.84,4.101). |
| F6. Coarsest refinement | F3, F5 for mixed case | On equal support generate equivalence classes by overlapping strata at each level. Show projected classes coincide (5.21), bounds are continuous by finite propagation (5.23–24), and sections extend (5.25). Obtain the finest common coarsening 5.20. Minimize total stratum count among refinements, use join to prove least redundancy and uniqueness (5.27), and show transport under framed homeomorphism (5.29). Test crossing partitions and reject unequal supports. |
| F7. Classification | F4–F6, B5, G §11.1a proposal | Build `CrsMsh` on coarsenings (4.123–125). Ordinary `CMsh` on maps need not give a homeomorphism. Prove normalized stratified truss classification 5.4, PL realization 5.5 and the framed PL comparison 5.6, separating existence, homotopy and the exact contractibility claim. Build refining meshes of PL inputs by intersection and projection, including ambient extension when required (5.7). For 5.9–10 implement first a given finite refining mesh and then rational triangulations with certified refinements. Test two different subdivisions of the same object. No algorithm for arbitrary real predicates. |
| F8. Diagrams and tangles | B5, F7, W2.3 local theory | Define MD's open stratified-truss neighborhoods, normalize, split the maximal cube factor, and check the cone and marking data. Prove equivalence to framed conicality, and dualize to pasting cells. Compare with the W2.3 formulation of TT `IsCMDmn` for a single marked subset via component splitting. Treat MD transversality and W `IsTangle` separately. Derive implications only after proving the extra standard PL pair hypothesis. Check cap, cup, torus, and a nonstandard link pair. |

**Research after F8.** Define interval-parametrized perturbation bundles with fixed outside data, prove composition and invariance under re-presentation. Start with curves and the surface list (extrema, saddle, cusp up to symmetries), and compare W's theorem with this notion of stability by constructing the actual family or identifying the missing hypothesis. Seek finite bounds before enumerating higher singularities. MD's weak manifold links, standard PL links and unknotted pairs are three different tests. Do not rely on the assertion about smooth Poincaré in dimension four as a lemma. The generic smooth statements, 2-in-4 and 3-in-4 lists and all-dimension classification require separate evidence.

**Higher semantics, parallel research.** First compare one-level DD bordisms with the endpoint-preserving restriction of Heidemann after opposite and indexing changes. Include the omitted singleton in the indexing convention, compute the formerly excluded outer-face maps and prove closure under composition. Then compare ordinary labels via nerves, investigate exponentiable universal bundles and the labelled mesh/truss equivalence of `2305.06288` Prop. 5.8 and thesis 3.3.1–3.3.2. Use §4B Layer 3 here, including its stretch target where the comparison needs it. Isolate diagrammatic spaces ↔ n-uple Segal spaces (thesis D:784), orthogonality and isotopy, then the intrinsic local combinatorial criterion. Supply proofs for D:3410–3475 (globularity and completeness) and D:4719–4725 (signature to computad, including presheaf descent and generator boundaries). Only then compare the accepted free syntax with a free (∞,n)-category. An n-uple Segal result does not itself prove the globular theorem. Neither this comparison nor the DD classification is part of the proof kernel for conventional goals.

## 7. Executable calculus and verified algorithms

### 7.1 Types and their invariants

**K0. Define the specification independently of the code that decides it.** Use a mathematical model with dimension-indexed families and typed source/target maps. Use a compact, first-order code for communication and algorithms. Provide partial decoding with proof of invariants, total erasure and round trips up to explicit canonical indexing. Begin with lists and structural recursion. Accelerate only against this baseline.

| Proposed type | Information and invariant |
|---|---|
| `Signature`, `GenRef`, `Occurrence` | Dependency-ordered table of generators with stable names, dimensions, checked parallel lower boundaries, directedness, explicit inverses or duality data, and template arguments. A reference names the declaration. An occurrence also names a coordinate. Repeated occurrences of the same generator remain distinguishable. |
| `RawDiagram` | Dimension zero stores generator and orientation. A successor stores the initial slice and an ordered array of cospans of lower rewrites. Recover all regular and singular slices by applying forward and matching backward legs. Empty array is identity. A single identity cospan is a weak unit. Bound dimensions, counts and index arithmetic on decode. |
| `Height`, `Address` | Tagged regular `Fin (k+1)` and singular `Fin k`, separate source/target, boundary depth and interior path, plus generator port. Raw arrays decode into checked addresses. Require a lens law for selecting and replacing a subdiagram with fixed interface. Return an occurrence correspondence after edits, including splits and merges. |
| `Rewrite`, `Cone` | At zero use a typed incidence arrow. At successors store the monotone singular map, induced dual regular indices and all component maps in the dense specification. A sparse cone at source index i replaces a contiguous block of length m by one target cospan and has m singular and m+1 regular witnesses. Length zero inserts a level. Unmentioned runs are identities only in the restricted representation. Prove coverage, order, endpoint, commutative triangle and square laws. Preserve general HRV regular maps in the dense form. |
| `FrameLabel` | Boundary path plus finite classes of source coordinates in a generator boundary, with orientation and typed incidence information. Specify composition by substitution and reindexing of port maps, with units and associativity. An ambiguity yields a constraint or error. Never erase a label on composition. Distinguish two equal inputs to a multiplication. Orientation zero needs cancellation evidence. |
| `Diagram Σ n`, `Cell Σ n s t` | Validated shape and labels, then globularity, boundary typing and local type witnesses. Keep validity, normality and the derivation separate. Internal n-cell terms have prescribed parallel boundaries for positive n. Dimension zero has its own constructor. |
| `ProofStep`, `Trace` | Versioned constructors with exact source, target, selected occurrences, rule with arguments, side conditions and local evidence. A trace is composable. Use separate judgments for structural equivalence, cell construction and target equality. |

Implement dense explosion into slices and incidences with every coordinate and label. Open explosion is used for checking. Add boundary identities for compactified rendering. Prove that dense → sparse → dense is lossless on the representable subtype, that sparse application computes both boundaries, and that composition agrees with dense composition. Provide a general representation fallback for relative normalization intermediates. Use a typed error carrying the first violated invariant, dimension, path and expected/actual ports. Validate external data by index and dimension before allocating the full explosion.

**K1. The internal language.** A finite presentation is stratified by dimension. Check the names, then all boundaries using the lower signature, construct the atomic double cone, and verify its distinguished point and neighborhood. Allow references to a locally finite fragment of a larger signature by recording the finite dependency closure. Define inductive formation, identity, attachment along an embedding, whiskering, composition, refinement, generator use, and explicit higher witnesses. Enforce parallelism by boundary equalities or witnessed transports. At dimension n+1 distinguish equations in a truncated presentation from nontrivial higher cells. A free signature declaration adds data to the presentation only. A model in Lean must supply interpretations and proofs for its relations.

To reach arbitrary associative n-categories in Dorn's sense, implement a second semantics over the checked presentation. Define normalized, globular, locally well-typed labelled cubes, restrictions to regular content, homotopies without top generators and the two notions of generic composite. Prove closure of the constructors, then compare the inductively generated composites with the top-down event condition (`anc.tex:9550`, proof sketch). Represent coherent invertibility by explicit presentations and witnesses, initially the decidable connectivity fragment, keeping stronger connectivity obligations visible. Define an algebra assigning composites, its resolution by compositional witnesses and the composition/coherence laws (`anc.tex:9591–9782`). Prove substitution and evaluation for this algebra. Do not assume a monad of generic composites. Test n=0 sets, n=1 unbiased categories, n=2 strict 2-categories and n=3 the Gray interchanger. Keep the initial free presentation release labelled as such until evaluation in arbitrary models is established.

### 7.2 Normalization as a proof-producing service

Offer profiles with named relations and explicit assumptions. In the executable profiles labels have canonical decidable equality, decidable required incidence predicates, and computable iso tests with inverse evidence where needed. Arbitrary Mathlib objects represented by opaque atoms do not acquire these instances. An individual certificate can be checked with supplied proofs even when exhaustive decision is unavailable.

**N1. Reference algorithms.** Enumerate all order-preserving surjective quotient data of a finite open tower up to canonical coordinates, starting at dimension one. Bound each target level by the corresponding source cardinality. Check incidence, frames, coarsening, descended labels and composite constraints. Prove completeness of the enumeration by reindexing every possible target and using surjectivity to recover labels. Compare candidates by factorization. For strict finite poset labels, certify the terminal candidate by a finite table of factors and uniqueness or via B3. Never enumerate arbitrary category objects. Use this deliberately slow method as a small-model oracle.

**N2. Fast strict normalizer.** For a single interval retain exactly the nontrivially labelled singulars. Over a base close the retained family under the required forward actions until fixed, using the number of unmarked pairs as fuel. Produce the quotient, retraction where available and descent proof. Show every feasible family contains the closure and the closure is feasible. For towers normalize the top bundle over its base, reclassify it as labels on the lower tower, recurse there, then reconstruct via the reflection and successor theorems in W2.2 (cf. TN `TopReflection` and `SuccNormalising`). Prove termination by height and local finite measures. Output the projection with a map for every level. Prove B3's universal equation and identify the result up to unique compatible isomorphism with our independently defined terminal target in `Diagram.Comparison`. Preserve the necessary strict equality data under any relabelling.

**N3. HRV relative normalizer.** Implement HRV's Construction `constr:normalisation` (`2205.08952/arxiv.tex:1296–1351`; note 07) on a finite sink of maps `Aᵢ → T`. The empty sink gives absolute normalization.

1. At depth zero return the identity and the original factors. At positive depth recursively normalize each regular target slice relative to all corresponding regular components.
2. For singular height j collect every singular component mapping into j **plus** the two composites from the already normalized adjacent regular slices through the cospan legs. Recurse on that sink. Retain induced maps and factorization triangles.
3. Reassemble the parallel degeneracy. Delete a cospan only if both legs are isomorphisms **and** no incoming singular height uses it. Compose the simple and parallel degeneracies, reconstruct factors and inverse transports.
4. Prove leastness first for parallel and simple cases, then for the composite via pullback of degeneracies (HRV proof in note 07 §3). Prove globularity preservation and the relative boundary identities. Memoize by target **and the entire sink**. Compare on the B4 domain.

For a required negative test take the one-cospan all-identity zigzag and supply its identity as an incoming map. Deleting the level would require a function from a singleton singular set to an empty one. With the empty sink the same level disappears. Include this as the inner component of a two-dimensional example. Design new fixtures informed by the historical PureScript and pre-deletion Rust algorithms. Current H deleted global normalization in `a7e359b3`.

**N4. Canonical codes and decisions.** Define `Equivalent p` independently as the equivalence closure of the chosen elementary generating maps on a stated fixed-boundary fragment, including allowed coordinate isomorphisms. Prove that any boundary transport used by a step composes. First give the analogous theorem for unrestricted boundaries. Prove soundness of the normalizing arrow, invariance under every generator, uniqueness up to labelled isomorphism and idempotence. For coordinates use frame order to number fibers and canonical label serialization. For residual finite symmetry use the least serialization over all compatible bijections and prove that it classifies isomorphism. This may be worst-case exponential (factorial in the residual symmetry). That is accepted and excluded from the §11.2 performance gates. N5 may speed it up only by a proved refinement, never by weakening the classification theorem. Do not sort by transient node ids. Verify all of

```
Equivalent p D (nf p D)
nf p (nf p D) = nf p D                 -- canonical representatives
canon (nf p D) = canon (nf p E) ↔ Equivalent p D E
decideEquiv p D E = true ↔ Equivalent p D E
```

If the invariant theorem uses more than terminality (for example, factoring a coarsening through a terminal arrow from a different source), supply the lemma or restrict the profile. For HRV use comparison of the normal forms of a degeneracy and its codomain. Extend only after proving congruence for each composition allowed in the interface. Expose both positive witnesses and checked negative comparisons. No decision claim about equality modulo arbitrary presentation relations, equality of Lean morphisms, knot isotopy or general tangle recognition.

**N5. Performance.** Compare against the exhaustive oracle on all bounded fixtures. Then add a shared acyclic arena with immutable nodes, content indexing plus structural collision checks, incremental invalidation of affected neighborhoods and sink dependencies, bitset closure, canonical order traversal and proof sharing by named lemmas. Prove refinement to the baseline or recheck a compact certificate. Profile exponential explosion separately from proof replay. Add optional specialized normalization for planar structural equality and pure braids with proved embeddings, relations and completeness in the stated free fragment. A permutation is insufficient for a braid. Keep winding, twist and inverse evidence.

### 7.3 Local typing, graph collapse and moves

**K2. Reference typing.** State a predicate independent of traversal order, based on Dorn Ch. 8. For every point p of an m-diagram labelled by a k-generator, check dimensions and occurrence constraints. Normalize its minimal neighborhood and compare it with the appropriate iterated identity of the generator's declared k-dimensional type. Check source, target, globularity, marked ports, orientation, frame arrows and transports, not only the central name. Use the point p in the neighborhood restriction, correcting the typo flagged in note 06. Specify whether the predicate is before or after normalization. Prove its invariance under permitted degeneracies. Prove `checkLocal = true ↔ LocalTyped` for the finite decidable fragment. Separately prove each formation rule preserves this predicate and the sound interpretation of derivations. Generation from local typing is a distinct completeness theorem.

**K3. Collapse verification.** Give the graph operation described by H an independent specification and implement it in Lean. HC `collapse.rs:223–329` identifies compatible equal-generator edges using predecessor/successor triangle label sets, merges parallel equal labels and works in prefix subproblems. HC `typecheck.rs:67–153,441–524` restricts to target points and compares sets of labelled collapsed chains. Implement a quotient certificate listing each merge, representatives, preserved incidences and all induced edge labels. Verify it against a pure step relation, re-expand stars and independently check the maximal center and induced map of chains. Prove termination and, where claimed, order independence. Test whether set deduplication forgets multiplicity, orientation, port order or non-target witnesses.

There are three gates. (i) Certified implementation of the chosen quotient. (ii) Every accepted local comparison entails the reference condition, including coverage of *all* required points. (iii) The reverse implication and complexity improvement. Search bounded diagrams for counterexamples before investing in (iii). If (ii) fails use our quotient implementation as a proposal filter and require reference witnesses for every acceptance. Visual similarity and matching algorithm outputs prove none of these. For the problem illustrated by `manifold.rs`, require supplied stellar moves or checked PL pair charts and link conditions, or return unknown. Keep ordinary combinatorial manifold diagrams distinct from tangles.

**K4. Contraction.** Select an interval of adjacent cospans at an address. Build the connected zigzag-shaped diagram. Compute the singular ordinal constraints by strongly connected components and reachability. Require a total condensation order for the unbiased ordinal colimit. An explicit bias adds precedence data to a different problem. Derive dual regular maps by the correct cut convention, test empty fibers, recursively solve the height subdiagrams and assemble the cocone. Start with finite poset labels and proved least upper bounds. Check apex, legs, commutativity and universal factorization against the RV construction, isolating existence from detection (note 07 §3, `section3-contraction.tex:211–214`). Only invoke the iff result with the terminal-object hypothesis. Verify orientation and cancellation by additional rules for enriched labels. Expose no-colimit evidence only when actually proved.

**K5. Expansion.** Split independent singular components, or remove an authorized matching pair. Propagate through the chosen embedding by solving `h ≫ g = f` for each side. Enumerate monotone candidates under slice constraints, recursively solve fibers and check the equations. For anticontraction supply a common source, commuting square and the relevant pushout proof if using the antipushout rule. Track the branch, deterministic ordering and user choice. Memoize failed constraints and bound the search. Replay consumes the witness without rerunning search.

For K4 and K5 verify the *whole new cospan* including intervening higher cell and unchanged outside boundary before attachment. Use the RV two-endomorphism fusion where endpoints typecheck but the homotopy fails. An internal contraction produces a candidate cell. A conventional one needs a named rule with proof of the resulting equality. Preserve the previous document on error. Completeness of finding contractions or factorizations is a research deliverable independent of soundness.

### 7.4 Trust boundary

The Lean kernel checks all exported theorems. Pure checkers have theorems of the form `verify input witness = true → Judgment input`. Use kernel reduction on small data, or emit a composition of checked lemmas on large data. Prefer compact DAG-shaped proofs over reducing a large search. Elaborators, heuristics, native execution, parsers, RPC, JS and GPU code may propose actions. No foreign return value becomes a proof by cast, unchecked reflection or an extra axiom. Audit representative generated theorems transitively for `propext`, `Classical.choice`, `Quot.sound` only, and list any user-supplied hypotheses separately. A bad visualization can still mislead a person. Always offer the exact statement, textual step and target term for inspection.

## 8. One language with two elaboration modes

### 8.1 Templates and extension contracts

**T0. Compile structure descriptions once.** Put the mathematical records in `Diagram.Theory.Template`, registration and syntax in `Diagram.Tactic.Template` and glyph hints in a versioned optional view record. A template supplies the following.

1. A qualified name, schema version, ordered parameters (universe, type, category, object, morphism, instance, cell or proof), prerequisites and imports. Each parameter is typed in the preceding telescope. Scoped names prevent capture. Libraries can extend templates without modifying their originals.
2. Dependent generator **families**, source/target expressions using parameters and earlier cells, dimensions, ordered ports, permitted orientation and explicitly demanded coherences. Expand a finite instance or the finite set demanded by a goal. Keep the generic schema symbolic. There is no traversal of all objects of a large category.
3. Directed moves, invertible cells and equations as distinct declarations. Each has a typed pattern and replacement, variables, side goals, allowed direction, indexing key, proof constructor and an automation policy. Require parallelism of boundaries and a decreasing orientation for rules admitted to a terminating simp set. Bidirectional moves belong in interactive search.
4. An interpretation for each supported target. It maps parameters and generators to typed terms and rules to proof terms, higher cells or relation witnesses as appropriate. Prove preservation of identity, composition, substitution and each supported structural operation. Unsupported features are declared. Use the same identities for palette, parser, reifier and trace.
5. Optional notation, names, colors, geometry, handles, short descriptions, examples and migrations. Include a generic rendering by arity and dimension, so a correct third-party template is immediately editable without frontend code.

**Elaboration.** Resolve imports by a dependency DAG and reject cycles. Freshen binders. Check parameters and boundaries in order, verify rule endpoints independently, and typecheck the realization theorem against the generated expected type. Make registration scoped and deterministic by qualified name, version and head symbol. For overlaps require priority plus explicit selection on tied matches. Serialize qualified references and explicit instance disambiguation when necessary. Cache by template version, normalized arguments and environment snapshot. An unresolved metavariable is a visible side goal or refusal. No inferred universal inverse.

**T1. First templates.** Compile the following dependency graph before developing the editor gestures. Reuse one declaration of each structure in the template registry. In conventional mode synthesize instances in the local context and populate a finite palette from the objects and morphisms in scope. In internal mode instantiate a finite presentation with the relevant operations and typed relations or higher witnesses. Give users explicit instantiation when more than one structure is available. All these bindings must work without Tau Ceti.

| Template and prerequisites | Lean interpretation and editable moves | Guard and test |
|---|---|---|
| `BraidedMonoidal(C)` extends `Monoidal(C)` | `[MonoidalCategory C] [BraidedCategory C]`. Keep the order of the two colors for `(β_ X Y).hom` and `.inv`. Expose naturality on either strand, both hexagons, and unit laws. Register `MonoidalCategory.tensorμ` as an expandable middle crossing with explicit associators, `tensorδ` as its inverse. | Distinguish `(β_ X Y).inv` from `(β_ Y X).hom`. Only `[SymmetricCategory C]` or a supplied local theorem permits the extra swap. |
| `MonoidObject(A)`, `ComonoidObject(A)` over a monoidal C | Bind `MonObj` and `ComonObj`. A merge μ and nullary η have associativity and two unit moves. A split Δ and nullary-output ε have coassociativity and two counit moves. Give `IsMonHom` and `IsComonHom` their four preservation rules. | Resolve object, instance and ordered ports even when all wires have one color. Expose the two differently oriented associators. No unrestricted copy, discard or fusion. |
| `Bimonoid(A)` extends both in a braided C | Bind `BimonObj` and `IsBimonHom`. Expand `μ ≫ Δ` to `(Δ ⊗ₘ Δ) ≫ tensorμ A A A A ≫ (μ ⊗ₘ μ)`. Supply the reverse fold and `one_comul`, `mul_counit`, `one_counit`. Expand tensor-object units and counits with the relevant unitor. | Check the two inherited structures agree with the instances used in the goal. Negative test with a reversed middle crossing. |
| `HopfMonoid(A)` extends `Bimonoid(A)` | `[HopfObj A]` supplies a unary antipode 𝒮 and exactly the two antipode axioms. Select the split, one antipode and merge to rewrite to `ε ≫ η`. Choose left or right by the actual port. Recognize bundled `Hopf C` via its carrier. | A left step cannot match an antipode on the right branch. Never assume the antipode is involutive, invertible or an ordinary multiplicative map. |
| `Convolution(X,Y)` uses a comonoid X and monoid Y | Read `Conv X Y` via `Conv.hom`. Lower multiplication of f and g to `Δ[X] ≫ f ▷ X ≫ Y ◁ g ≫ μ[Y]` and the unit to `ε[X] ≫ η[Y]`. A proof command applying `left_inv_eq_right_inv` with specified middle map produces two editable goals. Prove the lifting via extensionality and projection. | Keep left and right branches separately addressable. This is convolution inverse uniqueness, with no claim of a categorical inverse of a morphism. |
| `ModuleObject(A,X)` uses `MonoidObject(A)` and a left action of C on D | For `[MonoidalLeftAction C D] [ModObj A X]` bind `γ[A,X] : A ⊙ₗ X ⟶ X`, `one_smul`, `mul_smul`, `ModObj.assoc_flip`, `IsModHom.smul_hom` and action exchange. Show the module strand as the D boundary of a C-action region. Supply action associator and unitor, both kinds of whiskering and a bridge to tensor for the self-action. | D need not be monoidal. Reject tensoring two arbitrary D objects and moving a C strand across a D boundary. Respect different local `letI` actions on one carrier. |
| `RestrictScalars(f,X)` and `TensorMonoid(A,B)` | From `[IsMonHom f]` expose restriction as `f ⊵ₗ X ≫ γ`. For the braided tensor product show its multiplication as `tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])`. Allow independent unfolding of either layer. | In a field proof during construction do not assume the pending instance or its law. Show the underlying composite before the instance exists. |

Register the left-action operations from M `CategoryTheory/Monoidal/Action/Basic.lean` even when the existing `BicategoryLike` recognizer fails. Use a typed family of action expressions with separate C and D sorts. Whiskering and action associativity have transport and congruence lemmas of their own. Maintain the exact action functor and its witnesses in reification. Reduce the self-action by a checked equality to the ordinary tensor expression. Invoke `monoidal` only on eligible residuals. Restrict local rules to their hypotheses, including a term such as `comm : (β_ A A).hom ≫ μ[A] = μ[A]`. Represent the scalar region `Φ ⊵ₗ d` as a nested sub-diagram whose C-diagram Φ is edited with the monoidal tools. Take action instances from the matched expression, so that competing `letI` actions resolve correctly.

The monoidal-functor template remains an early test of parameterized families. The following is a design sketch.

```text
diagram_template LaxTensor(F : Functor C D) extends Monoidal(C), Monoidal(D) where
  family unit  : I[D] -> F(I[C])
  family mu(X,Y) : F(X) *[D] F(Y) -> F(X *[C] Y)
  rule slide(f : X -> X', g : Y -> Y') :
    (F(f) *[D] F(g)) >> mu(X',Y') = mu(X,Y) >> F(f *[C] g)
  laws left_unit, right_unit, associativity
  glyph mu := merge_with_functor_boundary

diagram_template StrongTensor(F) extends LaxTensor(F), OplaxTensor(F) where
  inverse_pair (unit, counit)
  inverse_pair (mu, delta)
```

In the formal presentation, expand the four named families and all quantified law schemas with their actual two parallel terms. A rule declared as a generating higher cell stays a cell in internal mode. An equation in a conventional interpretation requires a theorem. For free quotients record the relation and prove descent. For arbitrary models require the corresponding field. No generated axiom.

| Template | Internal data and conventional binding | Required positive and negative examples |
|---|---|---|
| Category and monoidal | Objects, arrows, composition, identity, tensor on both sides, whiskerings, associator, unitors, naturality, pentagon, triangle and exchange. A monoidal morphism diagram uses one background object with objects on strands and morphisms on boxes. Keep parenthesization in its denotation. | Nullary scalar, interchange and unit transport. Two different coupons with equal boundaries must remain different. |
| Lax, oplax and strong monoidal functor | Instantiate directly from `F : C ⥤ D` with `[F.LaxMonoidal]`, `[F.OplaxMonoidal]` or `[F.Monoidal]`. Map `ε, μ`, `η, δ`, naturality and unit/associator equations from M `CategoryTheory/Monoidal/Functor.lean`. Strong uses `μIso`, `εIso` and the four cancellation fields. | Slide two morphisms, slide inside a whiskered composite, and cancel a strong comparison. No inverse handle for a merely lax functor. Distinguish two functors in one goal. |
| Braided, symmetric | Positive and inverse crossings with ordered over/under ports, naturality and both hexagons from M `Monoidal/Braided/Basic.lean`. Symmetry is an extra law. | Inverse crossing cancels. Two successive positive crossings on exchanged colors require symmetry or an explicit theorem. Test a hexagon with visible associators. |
| Adjunction | Two objects, f and g, unit and counit 2-cells, the two triangles. For functors use `CategoryTheory.Adjunction` and components. For bicategories use `Bicategory.Adjunction` with `leftZigzag`, `rightZigzag` and the actual unitor composites. | Straighten both snakes. Reverse a unit only with inverse evidence. Reject a triangle at the wrong object. |
| Rigid, pivotal, ribbon | Cups, caps and snake equations, integers for winding of iterated duals, chosen pivotal comparison and its monoidality for rotation, separate twist and ribbon law. Use M `Monoidal/Rigid/` and T pivotal modules. | Demonstrate why a double dual cannot be straightened in the rigid-only profile. Test a trace and a twist with orientation reversed. |
| Pivotal 3-category extension | A test plugin parameterized by a specific future conventional interface. Declare 0–3-cell sorts, all compositions, adjoints, evaluation/coevaluation, cusp 3-cells, rotations, coherence laws such as the specified swallowtail, and interpretation witnesses at their actual dimensions. | First exercise registration against a small typed fragment with explicit hypotheses. When a full definition exists, check every field, one nontrivial mate/rotation movie and rejection with a missing coherence. Do not market a fragment as a definition of pivotal 3-category. |

**Extension acceptance test.** Someone working only in a new downstream module registers a conventional structure. They provide a parameter telescope, recognizers for constants, generator denotations, composition/congruence lemmas, proof-backed rules and display hints. They get printing, palette, editing, search and replay from the same generic machinery. If the structure introduces a new composition shape, add a typed operation with an interpretation law and fallback visual ports in the plugin interface. Test two such plugins together. Success means no change to core syntax, frontend or existing adapters for a structure using the current shapes.

### 8.2 Mathlib proof adapter

**C0. Read existing terms.** Start at M `Tactic/Widget/StringDiagram.lean`, `MathlibTest/StringDiagram.lean` and `Tactic/CategoryTheory/{Coherence,Monoidal,Bicategory}/`. The existing `#string_diagram`, expression presenter and panel are the baseline. Follow `mkKind`, `BicategoryLike.mkContext?`, `MkMor₂.ofExpr`, `BicategoryLike.eval` and the `NormalExpr.nodes/strands` traversal. `Coherence/Normalize.lean` returns an `Eval.Result` with expression **and proof**. Isolate the pin-specific meta calls in one file. Compare output against the existing Penrose widget. Never parse SVG or printed terms to reconstruct a proof.

**Extend, do not fork.** C1–C2 extend Mathlib's `BicategoryLike`/`CoherenceM` machinery. Record the criteria in `docs/Conventions.md` and recheck them if that machinery changes materially. (a) Provenance needs no fork. Atoms keep their `Expr`, `eval` preserves atom order, and a wrapper records `SubExpr.Pos` per atom. Correctness never depends on this mapping, because every step re-proves `old = factored` by `monoidal`. (b) Actions fit the open `ρ`-indexed classes. A left action of C on D is a two-object collage bicategory (`Hom(∗,∗)=C`, `Hom(•,∗)=D`), with `⊙ₗ` as 1-composition, `⊴ₗ`/`⊵ₗ` as whiskerings and `αₗ`/`λₗ` as structural atoms. An `Action.Context` with its `eval*` and coherence lemmas lives in our package. Its recognizer rejects sort errors, such as tensoring two D objects, because `comp₁M` is untyped. (c) The extension is a new directory that touches nothing existing, while a forked normalizer would drift on every pin move. (d) `monoidal_nf`, `monoidal` and `#string_diagram` stay unchanged. An upstream track owned by C0/C1 removes workarounds, and none of it blocks M1: (1) an optional `SubExpr.Pos` on `Atom`; (2) extension state in `CoherenceM`; (3) an `eval` option emitting one atom per layer; (4) a diagnostic `main` reporting the first non-structural mismatch, for §11.1 item 4; (5) `mkContextOfObj?`; (6) later, `Action.Context` itself.

**C1. Reify with provenance.** In the selected goal's local context instantiate resolved metavariables, inspect homogeneous equality or a single morphism for reading, and preserve the actual `Expr`, levels and instance arguments in a server-side table. Use reducible unfolding judiciously, with rollback of unification state on probe failure. Recognize composition, tensor, identities, whiskerings, functor maps, structure isos and registered heads. Represent unfamiliar but well-typed arrows as opaque boxes with typed endpoints. A nondefinitional type alignment requires explicit transport. The data model is the layered diagram in generic position: one atom per layer, with ordered left, source, target and right wires and boundary objects, and a proof `e = denote D`. Do not mirror Mathlib's horizontal `NormalExpr`. Treat `⊗ₘ`, `⊗≫`, `tensorμ` and `Conv.mk` as presentation wrappers with proved fold/unfold. Braidings and `tensorμ` are opaque 2→2 atoms whose wire identities, naturality and hexagons come from template rules (T1). Distinguish the monoid multiplication, the functor tensorator and tensor strength by declaration and type, even if their notation uses μ. Conversely, identify instances that are only reducibly defeq. For example `μ[M ⊗ N]` arises from both `MonObj.tensorObj.instTensorObj` and `Mon.instMonObjTensorObj`, and both must reify to the same node. Use tagged regions for bicategory objects and functor source/target. Reject unsupported dependent equalities with a useful reason.

**C2. Interpret edits.** For monoidal and bicategory targets there is no per-operation deep embedding. A step factors the side by coherence, applies `congrArg` on an explicit λ-context, and redisplays by coherence, with `monoidal`/`bicategory` as the only closer. Keep typed object-level syntax, with a reification theorem and one-hole congruence lemmas, only where Mathlib is blind: the action fragment (whose typed path DSL is also the fallback and test oracle for the `Action.Context` extension) and internal mode. Translate the common cell representation into this fragment via an explicit lower-dimensional interpretation with checked boundaries. For T integration map the same syntax to tensor signatures and their interpretations, proving compatibility on generators, substitution and evaluation. An opaque goal atom is interpreted by the original Lean term. The adapter proves equality in the actual target. It does not require faithfulness of a drawing.

For a step on layers `i..j` of the left side of `l = r`, compute the widest whiskering `Lt ◁ - ▷ Rt` compatible with the rule's input wires. Prove `l = P ⊗≫ (Lt ◁ a ▷ Rt) ⊗≫ S` by splitting `⊗ₘ` and `monoidal`, rewrite by `congrArg (fun x => P ⊗≫ (Lt ◁ x ▷ Rt) ⊗≫ S) h`, and canonicalize to the new displayed `l'` by `monoidal`. An exchange is the same step with `whisker_exchange` as its rule. **Occurrence invariant:** after every step the edited side is canonical, so layer k is the k-th displayed `≫` factor. Named-pattern selectors resolve to layer ranges with explicit tie-breaking. Split `⊗ₘ` with the left factor first, and let the matcher try both orientations. Reduce to `l' = r` using transitivity. Reverse direction for editing the right. Chain exact terms for associativity, functor laws, naturality and inverses. Use `monoidal_nf`, `monoidal`, `bicategory` and their coherence lemmas for structural residuals, with `coherence` as a compatibility fallback where supported. The older M `Tactic/CategoryTheory/Coherence.lean` recommends the specialized tactics. They do not authorize general crossing changes, functor moves or extra interchange axioms. Guard against unassigned metavariables and unintended modification of other goals. Roll back failed steps atomically.

**C3. Two smoke tests.** I0 owns the `diagram`-block grammar (§10.1). These scripts are its first tests, and they stabilize it before the judging demonstrations in §8.4.

```lean
-- Proposed syntax inside a normal theorem, assuming the usual category variables
example (F : C ⥤ D) [F.LaxMonoidal] (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F X' Y')
    close

-- Expected ordinary proof for this instance
-- exact Functor.LaxMonoidal.μ_natural F f g
```

```text
diagram_signature Walk where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

example : Cell Walk 2 f g := by
  diagram internal using Walk
    start f
    attach alpha at target
    finish g
```

The layer-level tactics `diagram_rw [←] rule at i j`, `diagram_exchange at i` and `diagram_close` (`Diagram/Tactic/Conventional.lean`), with `action_*` counterparts, are the elaboration target of the readable commands. On R3 each branch takes four moves and a close, against 10 slices in the 25-line baseline. Also support a standalone term/goal viewer, `select`, `focus`, `apply` in a chosen direction, `whisker`, `insert_unit`, `normalize <profile>`, `contract ... bias ...`, `expand ... via ...`, `slice`, explicit side goals and a handoff back to ordinary tactics. Describe each command by accepted judgment and postcondition. Keep `close` for equality discharge, `finish` for constructing the requested cell. Store occurrence selectors as named patterns plus a structural path and expected boundary, with explicit tie-breaking. Never persist pointer ids, RPC references, screen coordinates or unbounded search. Ambiguous replays fail with repair suggestions. Produce an optional ordinary Lean proof expansion for review.

### 8.3 Visual and textual round trip

Parse scripts to the same typed actions the widget uses. Preserve syntax source ranges, comments, local names and surrounding tactics. Record per-step before and after goals, source spans, matched occurrences, proofs and errors as ephemeral snapshots. The checked-in Lean file is authoritative. A visual edit produces a minimal replacement of one step or insertion at a known boundary. Reparse it, validate it in the same context, then re-elaborate the changed document. Undo/redo uses the editor's native history. After a text edit reattach to the last unambiguous snapshot. Offer continuation from the first broken step. Persist only presentation preferences independently. Large generated witnesses may be factored into named Lean definitions with checked references and deterministic pretty printing.

### 8.4 Judging demonstrations on Mathlib proofs

**Pin and authorship.** Baseline names and line ranges are at Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, the M pin of §2.1. All files below are in `Mathlib/CategoryTheory/Monoidal/`, and declaration names omit the initial `CategoryTheory.`. When the pin moves, re-resolve names and ranges, check that statements are unchanged with `#assert_same_statement`, and recompute §11.1's baseline. At this pin the filenames are `Mon.lean` and `Mod.lean` (earlier `Mon_.lean` and `Mod_.lean`), with underscores retained on `Hopf_.lean`, `Bimon_.lean`, `Comon_.lean` and `CommMon_.lean`.

The headers, file histories and line blame identify the Hopf development in [#13317](https://github.com/leanprover-community/mathlib4/pull/13317) (`a7e0ad18e89`) and bimonoids in [#12970](https://github.com/leanprover-community/mathlib4/pull/12970) (`20b1e82e997`). Much of `mul_antipode₂` still traces to the former. The current `Mod.lean` credits Kim Morrison, Paul Lezeau and Robin Carlier. Follow the original `Mod_.comap` calculation at `3b8ea3556c2:Mathlib/CategoryTheory/Monoidal/Mod_.lean:123–149`, which used the self-action of C, through its generalization to `MonoidalLeftAction C D` in [#25762](https://github.com/leanprover-community/mathlib4/pull/25762) (`12bf70911d6`) and subsequent renames. The comment asking for a widget survives at `Mod.lean:356`. `Braided/Basic.lean`'s header and the tensor calculation traces back to `b265a524c4b`, with subsequent proof rewrites. Preserve coauthor and refactor credits. The current statements are the tests.

**Proof corpus.** M1 rows must pass by the prototype review and remain green. M2 rows complete the first release. Every row requires the read, edit, save and replay checks of §11.1. Include separate Lean files under `Tests/MathlibProofs/` for each family. Names in backticks in this table are actual declarations or fields unless marked “derived”.

| ID | Pin and deliverable | Required visible mathematical steps |
|---|---|---|
| R1 · M1 | [Braided/Basic.lean 278–297](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean#L278-L297), `braiding_leftUnitor_aux₂` and `braiding_leftUnitor` | Follow the `calc` chain. Insert an inverse pair, expose the hexagon, slide a unitor by naturality and cancel the correct crossing. Allow `braiding_leftUnitor_aux₁` as the structural input. |
| R2 · M1 | [Bimon_.lean 280–298](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Bimon_.lean#L280-L298), `Bimon.one_comul`, `Bimon.mul_counit`, `Bimon.compatibility` | Derive from the class laws. Expand the four-strand shuffle, select its middle crossing and refold the compatibility rule while retaining the ordered leaves. |
| R3 · M1 | [Hopf_.lean 85–114](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Hopf_.lean#L85-L114), `HopfObj.hom_antipode` | Establish `f ≫ 𝒮[B] = 𝒮[A] ≫ f` for a bimonoid hom. Use convolution with f. In the first branch slide f through Δ, eliminate by the left antipode law, then preserve ε. In the other slide through μ, use the right law, then preserve η. |
| R4 · M1 | [Mod.lean 350–382](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Mod.lean#L350-L382), `Mod.scalarRestriction` fields `one_smul` and `mul_smul`, then `Mod.scalarRestriction_hom` | Rebuild the definition with the general C-action on D of the pinned statement. Edit the right side under the action, exchange f with the inner action, reassociate via `ModObj.assoc_flip`, and combine two copies of f using `IsMonHom.mul_hom`. Show both restricted structures in the hom proof. |
| R5 · M2 | [Braided/Basic.lean 698–709](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean#L698-L709) `MonoidalCategory.tensor_associativity`, [Mon.lean 384–396](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Mon.lean#L384-L396) `MonObj.Mon_tensor_mul_assoc`, and the `IsMonHom (f ⊗ₘ g)` multiplication field [453–461](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Mon.lean#L453-L461) | Unfold shuffles, track six strands, expand crossings over tensors, exchange disjoint crossings and use structural coherence. For the morphism field, move `f ⊗ₘ g` through the middle braid using `tensorμ_natural`, then apply each multiplicativity law. Use this proof in the derived braided module test below. |
| R6 · M2 | [Hopf_.lean 272–431](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Hopf_.lean#L272-L431), `HopfObj.mul_antipode₁`, `mul_antipode₂` and `mul_antipode` | Rebuild both auxiliary equalities. In the second, regroup multiplications, use the forward hexagon in reverse under a whisker, move crossings by naturality, expose both right-antipode reductions and clear the units. In `Conv (A ⊗ A) A` use μ as middle map. Recover `μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ A A).hom ≫ μ[A]`. |
| R7 · M2 | [Hopf_.lean 140–270](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Hopf_.lean#L140-L270), `HopfObj.antipode_comul₁`, `antipode_comul₂` and `antipode_comul` | Repeat for `Conv A (A ⊗ A)` with Δ. Use R2, coassociativity and antipode laws (the pinned proof uses only `antipode_right`, whatever its docstring says). Expose the order in `𝒮[A] ≫ Δ[A] = Δ[A] ≫ (β_ A A).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A])`. A dual-looking diagram must still check the direction. |
| R8 · M2 | [Hopf_.lean 436–end](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Hopf_.lean#L436), `HopfObj.antipode_antipode` | Use the local commutativity hypothesis and the reconstructed R6 theorem to show `𝒮 ≫ 𝒮 = 𝟙 A`. Remove the hypothesis and verify that the commutativity move disappears and the script fails at that step. |

**Braided module test derived from R4 and R5.** Keep the generic R4 benchmark unchanged. Additionally take a braided C acting on itself, four monoid objects A, B, A′, B′, monoid morphisms `f : A ⟶ A′`, `g : B ⟶ B′` and `[ModObj (A′ ⊗ B′) X]`. Set `h = f ⊗ₘ g` and `ρ = (h ▷ X) ≫ γ[A′ ⊗ B′,X]`. Construct the module on X over `A ⊗ B`. Prove the equation

```text
(μ[A ⊗ B] ▷ X) ≫ ρ = (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ ((A ⊗ B) ◁ ρ) ≫ ρ
```

Show the action in one pane and the R5 proof of multiplicativity of h in another. Expand the crossing of B with A in the multiplication of `A ⊗ B`. Select and replay the naturality step, then close the action equation. Explicitly supply the reconstructed morphism-law proof to the restriction calculation. A shortcut through the existing tensor instance or an unused `[BraidedCategory C]` fails this test. Do not assume symmetry or commutativity. Also use [Comon_.lean 364–377](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Comon_.lean#L364-L377) `Comon.tensorObj_comul` as an expandable input to R6, and [CommMon_.lean 156–158](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/CommMon_.lean#L156-L158) `Functor.isCommMonObj_obj` as a test of the distinction between local commutativity and functor braiding.

**Antipode uniqueness.** The pinned Hopf file uses `left_inv_eq_right_inv` repeatedly. It has no standalone `HopfObj.antipode_unique` declaration. Include a derived test on a single `[BimonObj A]` with `S T : A ⟶ A`, a left antipode equation for S and a right equation for T. Package those hypotheses as `Conv.mk S * Conv.mk (𝟙 A) = 1` and `Conv.mk (𝟙 A) * Conv.mk T = 1` using [Conv.lean 31–65](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/CategoryTheory/Monoidal/Conv.lean#L31-L65). Project the equality of inverses back to `S = T`. This tests hypothesis-driven editing without assuming a chosen antipode.

**Interface example for R3.** The proposed commands below stand for generic operations shared with R6–R8. A rewrite selects a typed occurrence, uses exchange and tensor coherence to expose its context, then reassembles the expression. Save an explicit occurrence choice if a pattern has more than one match. Implement the rule with the exact direction of the Lean theorem.

```text
diagram conventional using HopfMonoid A, HopfMonoid B
  convolution inverses around f
  case left =>
    lhs fold (IsComonHom.hom_comul f)
    lhs apply (HopfObj.antipode_left B)
    lhs apply (IsComonHom.hom_counit f)
    close
  case right =>
    lhs fold (IsMonHom.mul_hom f)
    lhs apply (HopfObj.antipode_right A)
    lhs apply (IsMonHom.one_hom f)
    close
```

**Interface example for R4.** In the `mul_smul` field the editor must allow a proof from the right side. A proposed readable replacement for the index-based slices is

```text
diagram conventional using ModuleObject B M
  rhs exchange f past (action B M)
  rhs reassociate action
  rhs apply (ModObj.assoc_flip M)
  rhs collect scalars f f
  lhs apply (IsMonHom.mul_hom f) under action
  close
```

The action adapter elaborates `collect scalars` by the checked action whiskering and composition lemmas. It shows the intermediate map `(f ⊗ₘ f) ≫ μ[B]` in the scalar region. Each shortcut can be expanded to its ordinary Lean rewrites. This script and the R3 sketch are design targets, with the exact elaborator syntax and proof terms to be tested against the pin.

**Selection under whiskering.** R7's source (`Hopf_.lean:200` at the pin) explicitly asks for a slice operation that zooms through whiskerings. Associate every node with its source expression, ordered input/output interval, surrounding whiskers and proof of factorization. For a connected selection, determine whether external edges can be separated into a typed one-hole context. Reorder only by proved exchanges of independent events. Factor the original morphism as prefix, whiskered subterm and suffix with structural isomorphisms. Prove this factorization, apply the local law and use congruence to reinsert the result. Highlight the untouched strands and list any obstruction. Refuse a selection that cuts a dependency or needs an unlicensed crossing. Regression-test identical antipodes on different branches, a unit with an empty port list, right-hand selection in R4 and the nested crossing in R6.

## 9. InfoView product and rendering

### 9.1 RPC and state

Build a ProofWidgets panel and expression presenter following `StringDiagram.rpc` and `@[widget_module]`. Use `ProofWidgets.Component.Panel.Basic`, a local React/TypeScript component, the panel's `PanelWidgetProps`, `RequestM.asTask`, and the selected goal's `ctx.val.runMetaM`/`mvarId.withContext`. Allow multiple goals. A command analogous to `#string_diagram` renders a theorem, a saved internal diagram or a proof step without changing it. Keep `with_panel_widgets` opt-in. A missing frontend must leave text proofs usable.

| RPC | Request | Result and failure behavior |
|---|---|---|
| `open` | Document URI, version, position, selected goal/term, settings | Server-owned snapshot token, capabilities, typed boundary, scene, script ranges and diagnostics. No live metavariable escapes. |
| `inspect` / `slice` | Token plus occurrence or axis, height and view depth | Pretty term, goal span, ports, rules with unsatisfied hypotheses, or a bounded subscene. Lazily fetch children and cancel superseded requests. |
| `suggest` | Token, selection, gesture, mode and search budget | Ranked named steps, required witnesses, alternatives and reasons for rejected moves. Pointer motion stays client-side. |
| `preview` | Token, typed action, choice id and expected precondition | Run the same elaborator in saved/restored state. Return checked after-scene, residual goals, exact textual diff and fresh preview id, or a located error. |
| `prepareEdit` | Accepted preview id and exact document version | Recheck the context and produce a versioned LSP `TextDocumentEdit` via the pattern in `ProofWidgets/Component/MakeEditLink.lean`. Reject stale tokens and out-of-range edits. After applying, wait for fresh elaboration before marking success. |

Validate protocol versions, reference scope, dimensions, graph acyclicity, counts and byte budgets. Store snapshots with bounded lifetimes and invalidate on version or environment changes. Test UTF-16 position conversion with emoji, Greek letters and CRLF. Accept an action vocabulary, never arbitrary code returned by the client. Escape labels, sanitize exports, prohibit remote assets, and keep goals on the user's machine. Provide a copyable textual replacement if the client cannot apply edits. Support offline editor use, restarted server, read-only file and no WebGL.

### 9.2 Rendering choice and parity

**Decision.** Lean owns meaning and proof serialization. Implement the frontend from scratch in TypeScript, SVG and WebGL2, built and shipped as in §9.3. Consult H for visual design, layouts, slicing and gesture vocabulary. Its graphics crate depends on its own combinatorial core, and embedding that stack would require a second diagram model. No application embedding, extracted Rust/WASM component, H runtime, file converter or H file fixture is required. All example data comes from Lean terms or original internal presentations.

**Backend gate.** Implement one adapter from the checked scene to indexed graphics buffers, common to the SVG projections and WebGL2 renderer. Test round trips for port identities, ordered occurrences, picking and frame orientation on R4, R6, an original adjunction, a double braid and a 4D example. Check actual VS Code webview loading restrictions, memory, determinism, offline operation and recovery after context loss. Keep a synchronous small-scene path and a cancellable worker for large geometry. Fall back to SVG slices if the worker or GPU is unavailable. Check attribution and licenses of all assets and frontend packages.

**Reading existing Lean proofs.** With source open, resolve the active declaration, goal, branch and tactic range through elaboration information. Capture pre- and post-goals around `calc` steps, `slice_lhs`, `slice_rhs`, `rw`, `simp only` and `monoidal`. Group structural changes, show substantive laws individually when the trace supports it, and preserve the actual term behind every hidden whisker. For opaque steps display checked endpoints and the original code. Offer a replay-checked replacement of a selected block, then recheck the rest of the declaration. An imported theorem without source information gives the statement view only. Never invent a proof trace from the statement. Test the original files in read-only mode and perform edits only in downstream copies.

**Scene contract.** Versioned scene graph with dimension, named axes, source and target, slices, component ids, ordered ports, incidence, frame orientation, front/back order, styles, and per-occurrence references to proof ranges. Geometry buffers carry ids for picking. Use a stable palette per generator, distinct styling for hypotheses, errors and temporary proposals, and deterministic layout tie-breaks. Include the exact original term on hover, a boundary inspector, a textual list view and a structural-morphism visibility toggle. No theorem meaning in a color, pixel or depth buffer.

1. **2D.** HC `layout.rs`, `projection.rs` and `homotopy-graphics/src/svg/` are visual references. Use constraints for left-to-right port order, separation, aligned identity runs, compactness and low displacement across edits. Start with a deterministic layered layout and compare with H's linear program. Use smooth curves, consistent crossing gaps, labeled coupons, readable unit/scalar glyphs, resizable parallel goal panels, zoom/pan and synchronized selection. Hit targets include thin and occluded strands via a cycling picker. Preserve camera and user anchors under small edits.
2. **3D.** Use the closed explosion and HC `mesh.rs`, `complex.rs`, `homotopy-graphics/src/{geom,subdivision}.rs`, `homotopy-gl`, `homotopy-web/src/app/diagram_gl` as references. Build oriented cells with shared vertices, tessellate sheets, respect edge directions for normals and preserve strata across smoothing. Render strands, surfaces and singular points, with depth cues, transparency controls, orbit, clipping, orthographic and perspective views, selection id buffer and a linked 2D slice. Verify seams, normals and projected over/under order. A 3D pick must be editable through its precise occurrence.
3. **Time and higher dimensions.** Slice 4D simplices by a time hyperplane, interpolate along intersected edges with consistent shared-edge keys and deterministic critical-time rules. Compare event-adjacent slices to their checked combinatorial boundaries. Give play, pause, scrub, speed, loop, frame step, source/target and next-event controls. Use a nested axis and height navigator for n>4, with breadcrumbs and locked coordinates. A movie of an internal higher cell displays actual slices. Decorative transitions between proof steps must be labelled as such.
4. **Editing.** Palette from the active signature, filtered by the selected boundary. Drag to attach, contract or expand, click to choose bias or factorization, inspect the typed preview, then commit. Include creation of generators from checked boundaries in internal mode and local theorem application in conventional mode. Invalid moves show the first failing port or law and leave the original intact. Provide keyboard equivalents, reduced motion, high contrast, screen-reader descriptions and SVG/still export. Reader mode can step through finished proofs without editing.

Test the visual design using locally created regression scenes with semantic assertions and reviewed snapshots at two sizes and both themes. A visual review must cover long labels, repeated inputs, empty ports, a braid, a cusp, 3D occlusion and a four-dimensional event. Animation choices do not certify topological isotopy.

### 9.3 Frontend toolchain and distribution

Packet U1 owns this chain. Follow ProofWidgets' lakefile, which runs `npm clean-install` and the bundler from a Lake target and splices the minified output into Lean with `include_str`.

1. **Build.** TypeScript sources, `package.json` and the lockfile live in `diagram/widget/`. A Lake target builds the bundle (esbuild or Rollup) from the lockfile only. Developers need Node. Users never do.
2. **Ship.** Commit the minified bundle, as ProofWidgets does with `widget/js/`, so `lake build` reuses it whenever the sources are unchanged and never invokes npm downstream. CI rebuilds from the lockfile and fails if the result differs from the committed bundle.
3. **One React.** Mark `react`, `react-dom`, `react/jsx-runtime` and `@leanprover/infoview` as externals, as ProofWidgets' Rollup config does, so the bundle uses the InfoView's copy. A second copy breaks hooks. Import ProofWidgets JS components through the same mechanism. Test hooks in a real InfoView, not only in a browser harness.
4. **ProofWidgets coupling.** `Diagram.Widget` uses exactly the ProofWidgets revision that the M pin's manifest names, never an independent pin. The InfoView API and React versions follow that revision. Every M pin move reruns the widget suite.
5. **Acceptance test.** In a fresh `lake new` project that requires `diagram`, on a machine with no Node or npm on `PATH`, `lake build` succeeds, the panel loads in VS Code, and one previewed edit applies. This is the check for §1's Mathlib-only installation and gates M2.

## 10. Dispatch plan

### 10.1 First assignments

Each row below is a work packet for one implementation agent. **Dispatch contract.** Before dispatch the manager writes a one-page brief per packet in `docs/briefs/<packet>.md`. It names the exact notes sections, source files with revisions, the conventions from §2.2 and `docs/Conventions.md` it relies on, its inputs and the acceptance check for its first delivery. No packet is dispatched on the plan text alone. The integrator owns shared interfaces, the `diagram`-block grammar, the example names and the pin matrix. Other agents own disjoint modules and tests. Write an interface request with an example and the smallest proposed change before editing another owner's public type. Proposed paths are relative to the implementation package (`diagram/` or `fct/`), never inside the reference clones. Division of work is by prerequisite, not by an assumed team size.

| Packet | Start condition and files | First reviewable delivery |
|---|---|---|
| I0 integration | Start now. `lakefile.toml`, toolchain pins, `docs/Conventions.md`, `Fixtures/`, CI | Test a Mathlib-only import and a separate T integration import. Check the one-pin gate (§5.1) and that the manifest and import graph exclude W, Q and H in every build. Freeze the fixture schema, occurrence convention, supported judgments and error vocabulary. Fix the occurrence invariant of §8.2 C2 and decide whether `diagram/` adopts the `module` system that Mathlib uses. Freeze a minimal `diagram`-block grammar in `docs/Syntax.md` (the C3 commands, `select`, `apply`, `close`, `finish`) with its error messages. C0, T0 and U0 change it only through interface requests. |
| P0 classical PR survey | Start now. Live R/T and §3 | For each immediate candidate give an exact existing theorem, missing signature, proof consumer and overlap search. Take the first still-missing bounded PL comparison or pair-link implication to a small G PR when authorized. Draft 4A/4B and amendments for human review separately. |
| W0 reference survey | Start now. `docs/ReferenceResults.md`, `FCT/Truss/` | Match one interval and one terminality statement to native specifications. Annotate all hypotheses, dependencies and provenance. Supply W1 examples and an import audit. |
| C0 conventional spike | Start now against M. `Diagram/Conventional/`, `Diagram/Tactic/MathlibCompat.lean` | Reify the R3 convolution branches and R4 action goal. Prove one selected rewrite under a whisker and one exchange under an action. Record the extend-not-fork criteria (§8.2) in `docs/Conventions.md`. Keep the tensorator slide as a smoke test. |
| U0 editor spike | Start with fixture data. `Diagram/Widget/`, `widget/src/` | Show the R1 intermediate goals and the R4 action strand. Send a versioned one-step edit in a real InfoView. Test stale document, undo and headless replay. Prototype native indexed picking in parallel. |
| K0 code and reference model | I0 conventions. `Diagram/Core/`, `Diagram/Theory/Shape/` | Zero, identity, weak unit, multiplication and two-cospan examples. Dense/sparse decode theorem on one level. Address round trip and invalid-label tests. |
| T0 template compiler | I0 conventions and C0 examples. `Diagram/Theory/Template/`, `Diagram/Tactic/Template/` | Check the typed telescope, elaboration of inherited `BimonObj` laws and module bindings, an internal generator and an ill-typed rejection. Give U0 a palette without a second registry. |
| U1 frontend toolchain | With U0. `diagram/widget/`, the Lake widget target, CI | §9.3 items 1–4 working on the U0 spike. A scripted version of the item 5 no-Node test. |
| R0 benchmark owner | Start now at M pin. `Tests/MathlibProofs/`, `Fixtures/manifest` | Extract exact target statements and proof regions, record authorship, baselines and per-proof forbidden dependencies. Own the audit tools `#assert_same_statement` (`Tests/MathlibProofs/Check.lean`) and `#audit_forbidden` (`Audit.lean`) and downstream replay, separately from proof construction. |
| B0 comparison bench | Start with I0 conventions. `FCT/Comparison/` | Write out and check the singular/regular indices on all monotones of sizes 0–3. Verify the one-level inclusion and divergences, and compute the two-stage sink of N3. |

**Smallest PR sequence for P0.** Recheck T `Realization/Star/Join.lean` and `Realization/Star/PL/`. Under G §2.1 take an existing star identification for an ambient finite complex with a specified subcomplex containing the vertex. Prove the restriction diagram commutes on both the star and link. Next show the coned identification respects the marked subset and is PL in the finite coordinate charts. Finally apply the standard pair hypothesis to give the local flat chart and forget it to `IsLocallyFlat`. Each PR should include the example of a straight edge through a triangulated disk and the precise hypotheses under which its predecessor applies. If this chain is complete, take the missing bounded PL filling prerequisite instead.

**First integration review.** Read the same cut interval, two equal input ports and one braiding in every package. Align the direction of time, order of axes, composition, boundary selectors, denotation and display transformations. Demonstrate a failed gesture with an unchanged source file. Resolve discrepancies here before optimizing or adding templates.

### 10.2 Milestones and release gates

The three columns progress independently. A row gives intended review points, not a barrier across the entire project. Work on a later cell can start as soon as its own listed inputs exist.

| Release | Authoring and reading | Verified calculus | Library and geometry |
|---|---|---|---|
| M0 contracts | C0, U0 and R0 agree on R1–R8 source locations, selections, baseline and proof audit. One-pin gate, frozen grammar and occurrence invariant. | I0, K0 finite codes and rejection suite. | P0, W0 and B0 evidence. The escalation queue (§10.3) goes to the project owner. |
| M1 working prototype | T0/T1 + C1–C3 + U0/U1. R1–R4 and the derived uniqueness test pass §11.1. Confirm convolution branching, general actions, proof reading and patching. | K1 free two-dimensional subset, typed attachment and N1 one-level decision theorem. | W1 and W2.1–2.2 native statements and first proofs. Start B1 and approved classical PRs. |
| M2 first author-facing release | R1–R8, the derived braided module and uniqueness tests pass §11.1 without T. Publish the proof comparison. The §9.3 no-Node install test passes. Test monoidal functors, symmetric, adjunction and bicategory examples and a downstream plugin. | K0–K2 free derivations at arbitrary finite dimension, N2 strict towers and N3 relative recursion, each with its own proof status. No headline decision claim until N4. | B2–B3 bridge, W2.3 through local theory, regular cells, stratification quotients and PL comparisons. 4B Layer 3.1 and the homotopy-category comparison of 4B §3.2. |
| M3 arbitrary-dimensional release | 3D picking, 4D movie, slice explorer and replay on independent Lean fixtures. | K1 checked free derivations and N4 equivalence for a named label fragment in every finite dimension, K3 verified collapse or checked fallback, K4–K5 sound witnesses. Full Eckmann–Hilton example, then a 5D syllepsis benchmark. | B4 agreement theorem or separation report with a restricted theorem. B5 open uniqueness. F1–F3, W2.4 and W3 native supplier work. |
| M4 proof and geometry comparisons | T tensor signatures, rigid and pivotal adapters, original plugin stressing 3-cells, ordinary theorem export and a reader trial, run as written walkthroughs of the judging demos for a reader who did not write the proofs. | N5 performance refinement, checked typing on the release fragment, resolution and algebra evaluation for stated models. | F4 enriched equivalences and F5 mixed lemma audit. Native proofs of the torus example and Wei 6.21 on the integration pin with exact hypotheses. |
| M5 classification and research | Editor inspection of certified local links, normal forms and refinement maps. Supported higher conventional formulations loaded as plugins. | Extend decisions to each newly proved domain. Publish support boundaries and counterexamples. | F6–F8, framed PL classification, rational input procedure. Higher semantics, stability, W conjectures, Dorn comparison and the 4B §3.2 quasicategory equivalence remain separately tracked research. |

**Dependency edges that matter.**

- R0 can run alongside I0, C0, T0 and U0. Split the first conventional work into a braided/coherence owner (R1, R2, R5), a convolution/Hopf owner (R3, R6–R8 and uniqueness), and an action owner (R4 and the braided module application). R3's branch interface feeds R6 and R7. R2 feeds R6 (the final `simp` of `mul_antipode₁` uses `Bimon.compatibility_assoc`) and R7. R6 feeds R8. R4 and R5 meet at the braided module example. Integrate the reader and source editor on R1 and R4 before the long calculations.
- First working UI requires I0 → C0/T0/U0/U1 → conventional replay. The internal demo additionally uses K0 → K1. The UI consumes fixture snapshots while proofs are being built. Remove mock acceptance before M1.
- K0 → N1 → N2 and K0 → dense morphisms → N3 can run concurrently. B2/B3 plus N2 and N3 meet at B4. N4 can be proved per profile before cross-profile agreement. K2 consumes one certified profile. K3 can start by model testing, and K4/K5 can develop shape algorithms independently. Their public move commands wait for K2 or explicit derivations.
- RegularCellComplexes §1 and FiniteStratifications §1 are independent. The former's §2.1 supplies the latter's §2.1. The shelling theorem feeds F1. The bundle and mapping-space theory feeds F2. The 4B quasicategory stretch target does not hold up either. F1 and F2–F3 meet at the cell corollaries. W2.4 and W3 are independent of F4–F8.
- In T, separate PRs per self-contained definition with usable API, gluing theorem, computation or transport. Submit only independent changes concurrently. In the standalone integration project, pin passing dependencies and review theory, algorithms, meta code and frontend separately.

### 10.3 Escalation queue

The manager keeps one queue, `docs/Escalations.md`, of items that need the project owner's sign-off. Each entry has a recommended default, the streams it blocks and the evidence. The queue goes to the owner at M0 and again whenever an entry is added. Until an answer arrives, reversible work proceeds on the default. Irreversible or external actions (PRs, filings, messages) wait.

| Item | Default |
|---|---|
| §3.4 amendments (G §11.1a, §1.6a, §2.1a, A §7.3/G §1.7.1, G §11.3a) | File each only when no smaller lemma within existing scope serves the consumer (§3.4). Until then, work within existing scope. |
| 4A and 4B submission | Submit 4A once its `Suggested.lean` signatures typecheck at the R pin. Submit 4B with §3.2's quasicategory target marked research-scale. |
| 4C scope | Propose Layers 1–3 only, after W2.1–2.2 proofs exist. |
| Individual T PRs (P0 sequence) | One authorization covers the P0 chain of §10.1. Each later chain needs its own. |
| Mathlib PRs (the C0 upstream track) | File PRs 1–5 of §8.2 as small independent PRs once each has a downstream user. None blocks M1. |
| `diagram`-block surface syntax | I0's frozen minimal grammar, revisited at M1 review. |
| Repository hosting and licence | kim-em/combinatorial-topology under Apache-2.0, compatible with Mathlib, T and W. |
| External communication (Zulip, outreach to reference authors) | None. |

## 11. Acceptance evidence, risks and decisions

### 11.1 Acceptance contract for the proof editor

Use §8.4 as the release checklist. Require the following evidence per benchmark, including each hard helper as a separate proof. Record the Mathlib commit, Lean version and the supported visualization and replay modes.

1. **Read.** On an unedited source copy, open the existing proof in the InfoView, follow its intermediate goals, select a nontrivial move and inspect its theorem and occurrence. Compare the exact terms before and after. A viewer of the final equality alone fails. For derived cases use the reconstructed proof as the reading fixture.
2. **Reconstruct.** Start a fresh statement with the same universes, hypotheses, result and local instance choices. Build the proof using editor gestures, with ordinary Lean around diagram steps for operations such as extensionality and the convolution reduction. Save all commands needed to replay it. Include the hard calculations in R6 and R7. Preserve the original generality in R4 and provide the genuinely braided specialization separately.
3. **Prevent shortcuts.** For each target maintain a denylist of the original result, its automatic variants, helper conclusions being re-proved and any packaged instance that gives away the field under construction. Use `#audit_forbidden` (R0's test-only tool) to inspect the dependency closure of each new proof, including generated lemmas, `simp` results and inferred instances. Imported `@[simp]` originals are the common leak: a copied `simp` proof can close a goal with the target itself (for example `Comon.tensorObj_comul`), so audit every proof that uses `simp`, not just those that name the target. In R6 and R7 use only the newly proved auxiliaries. In R4 check the raw action law before packaging the new instance. For R5 check the underlying multiplication equality with explicit maps before invoking typeclass search. Where the original instance appears in a statement, abstract its data and test the proof of its law separately. Use explicit local rule sets. Verify that deliberately invoking the original theorem fails the audit.
4. **Edit.** Reopen the saved proof, change a selected interior step, show a checked equivalent route and commit it through a minimal text patch. Exercise undo and redo. Try one invalid edit, such as swapping the two antipode ports or erasing a double braid. Confirm that the editor explains the failed side condition and leaves the source intact. Record a short interaction trace with the saved diff.
5. **Replay.** Save plain Lean files with headless imports. In a fresh process run a targeted `lake env lean Tests/MathlibProofs/<case>.lean` after building only its dependencies. Check zero unsolved goals, no new axioms and no references to editor state, T, FCT or the reference repositories. Compare theorem types with `#assert_same_statement`. Re-run after the edit, with the frontend absent.
6. **Measure clarity.** Compare like proof regions, omitting statements, blank lines and comments. Report nonblank code lines, tokens, positional slices, named mathematical moves and replay time side by side. Include all target-specific helpers in the total and report shared template cost separately. Aim for at least 50% fewer proof lines across the two long helper bodies and no hand-maintained numeric slice ranges. This is a design goal, not a reason to omit a proof or hide it in an opaque tactic. Provide a reader checklist identifying the crossing direction, each antipode application and the role of f in the module proof. Record any size or clarity regression.

**Baseline measured at the §8.4 pin.** Counts cover the body ranges in the first column after dropping blank and full-line comment lines. Count both `slice_lhs` and `slice_rhs`, excluding comments. Recompute on a pin change.

| Proof body | Code lines | Positional slices |
|---|---:|---:|
| `Hopf_.lean:87–114` hom_antipode | 25 | 10 |
| `Hopf_.lean:200–252` antipode_comul₂ | 52 | 14 |
| `Hopf_.lean:331–410` mul_antipode₂ | 80 | 22 |
| `Mod.lean:356–364` scalarRestriction, mul_smul | 8 | 4 |

The two longest bodies together give a 132-line, 36-slice baseline. Review a script around 66 lines for the pair against the saved before/after views. A short action proof can succeed by becoming clearer even if its line count stays constant.

### 11.2 Test corpus and release evidence

Maintain `Fixtures/manifest` with origin, permitted reuse, schema, signature hash for caching, dimension, normalized data, expected judgment, expected failures, proof file and screenshot references. Recreate examples from their mathematical specification where asset rights or format are unclear. Every bug fixes a regression fixture.

| Suite | Cases and assertions |
|---|---|
| Shape and comparisons | Both singleton conventions, empty singular ordinal, all monotone maps through size three, interval with one cut, two-stage tower over a chain, compactification/restriction, triangle entrance and opposite exit. Test identities, composition, pullback, slicing and explosion laws. |
| Normalization | Exhaust finite length ≤3 zigzags over the two-element poset and all depth-two examples with ≤6 total singular occurrences and outer length ≤2 on that signature. Record exact enumeration counts. Compare the exhaustive and optimized outputs against the native W2.2 universal specification on applicable inputs. Include essential identities with incoming maps, walking iso, nontrivial automorphism, stale sink cache and reversed deletion order. |
| Type and proof failures | Wrong-dimensional generator, nonparallel endpoints, swapped equal-labelled ports, dropped frame, forged zero orientation, incomplete quotient, invalid expansion, non-linear condensation, noncolimit and invalid fusion movie. Corrupt each certificate field in turn. A rejection, checked limited result or inconclusive outcome must match the stated contract. |
| Conventional proofs | Run §11.1 on the §8.4 targets. Supplement with M `MathlibTest/StringDiagram.lean` and original examples. Whisker exchange, tensorator slide under a context, functor unit, braided hexagon, two snake identities, scalar, two monoidal instances, opaque arrows, unsolved metavariable, explicit transports and plugin registration. Reject an unlicensed symmetry, inverse or rotation. |
| Higher editor | Design original Lean cases for contraction, expansion, monotones, mesh and script round trips, using HC tests as a coverage reference. Compare boundaries and allowed operations with the specification and document intentional H divergences. Run a nontrivial interchanger, adjunction, Eckmann–Hilton, torus movie and 5D navigation. Verify links between frames, selected occurrence and text. |
| Geometry | Simplex boundary, cubical corners, weak vs PL pair charts, planar disk, nonstandard link, cusp, sphere, torus, pinching interval bundle, mixed endpoint restriction, inequivalent labels and two PL subdivisions with same classified output. |
| Editor integrity | Original proof without annotations, manual edit mid-script, multi-goal rollback, duplicate names, long Unicode, stale cursor, malformed script or RPC payload, cancellation, editor restart, read-only, reduced motion, software fallback and clean replay on a machine without the frontend. |

**Provisional performance gates.** Record hardware, Lean pin, fixture sizes, cold start separately, p50/p95 over 30 warm runs, frontend bundle bytes, peak memory, proof size and replay time. On a recorded development laptop aim for <250 ms p95 warm selection/preview on a 30-coupon goal, <1 s first warm render of 100 boxes, ≥30 fps for an agreed 3D reference movie, cancellation feedback within 200 ms, ≤5 s headless replay for the 30-coupon proof and ≤10 MiB compressed optional geometry assets. Measure before adopting these as hard budgets. N4 canonicalization under residual symmetry is exempt (§7.2). For large examples report largest passing dimensions **and** total incidences. Render a selected slice and defer search when a budget is exceeded. No relaxation of proof obligations under load.

**Per-release evidence.** Publish a supported-feature matrix distinguishing implemented, checked sound, checked complete, conjectural and unsupported. Include reproducible module-level test commands, clean downstream import examples, captured editor interaction and generated Lean source, source provenance, axiom reports, known divergences and benchmarks. Use cache-backed targeted jobs, separately pinned Mathlib-only and T/FCT integration jobs, browser unit tests and real InfoView smoke tests. Before tagging, replay every public proof example in a fresh headless checkout. A rendered snapshot cannot substitute for a theorem test.

### 11.3 Risk register and stop conditions

| Risk and early signal | Owner and response |
|---|---|
| T or Mathlib drift, duplicate theorem discovered | I0/P0 compare pins at the start of each packet. Redirect to adaptation or the next missing lemma. Maintain one compatibility file downstream. |
| Reference result needs fresh infrastructure or differs in assumptions | W0/W1 isolate the precise gap, assign a native prerequisite and keep conditional results explicit. No fallback to an external build. |
| Shorter proof silently uses the imported target, or only endpoints display | R0 audit the proof graph and test the audit on a known shortcut. Require the intermediate edits and replay of §11.1. |
| Action diagrams confused with tensors, or a braid silently becomes symmetric | C1/T1 preserve region types and ordered ports. Run the general-action and braided module tests separately and include a negative double crossing. |
| Shellability, DD 4.1.75 or continuity gaps resist proof | F1/F5 give the smallest failing input or missing lemma, strengthen the stated hypotheses, publish verified uniform cases and keep the full statement open. |
| Category equivalence does not preserve the relevant morphisms, or labels introduce automorphisms | B3/B4 distinguish morphism categories, restrict to the proved label fragment and retain both engines. Never silently change the intended equivalence. |
| H accepts an ill-typed star or loses data during composition | K2/K3 minimize the counterexample and require the full reference witness. Downgrade the optimized check to suggestions only. |
| Higher semantics requires an unproved theorem, or a PL link cannot be recognized | K1/F8 require explicit model laws or pair certificates and mark unsupported steps. Keep internal derivations and conventional equality sound independently. |
| Search or explosion overwhelms Lean | N5 bound candidates and memory, share subproofs, offer explicit witness replay and lazy slices. A timeout is inconclusive. |
| Widget fails after a pin move, a second React copy breaks hooks, or install needs Node | U1 rerun the §9.3 suite on every M move, keep React external, block the release on the no-Node test. |
| Worker or WebGL unavailable, source changes underneath a gesture | U0 use local SVG, slice views and textual commands. Refuse stale edits, request a new view and preserve the original document. |
| Users cannot tell a cell from a theorem or a preview from acceptance | C2/U0 expose mode, boundary, applied theorem, pending conditions, exact edit and replay status. Before release, a reader who did not write the proof explains the result from the UI, following a written walkthrough. |

The principles in §1.1 govern the plan. Other engineering choices, including the staging of the individual proof tests and the size target, are working defaults subject to measurement. No release depends on settling unqualified equality of diagrams, smooth tameness, or the homotopy hypothesis.

