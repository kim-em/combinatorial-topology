# Proposed amendments to existing roadmaps (for human review)

This file is not a roadmap. It collects insertion texts for existing TauCetiRoadmap files, written
in the target file's format so that each block can be pasted under the named heading. Agents must
not open issues or pull requests in TauCetiRoadmap; Kim files these by hand. Each block is
independent. Pasting a block into an existing section changes that section's fingerprint; record
the change under `goals/fingerprint-changes/` as a strengthening (new sections with lettered ids
get new fingerprints and need no record). Checked against TauCetiRoadmap `origin/main` 1871f3adf
and TauCeti `origin/main` 234714a1a489.

Before filing a block, check PLAN §3.4: file it only if no smaller lemma inside existing scope
serves the consumer. Block A0 below is editorial only and serves the P0 chain directly; blocks
A1–A6 widen scope.

---

## A0. GeometricTopology §1.6 and §2.1: editorial refresh (no scope change)

The prose of §1.6 lists as open several items that are now in Tau Ceti `main`. Replace the
corresponding clauses with consume-clauses:

- compact comparison: consume `TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional`;
- boundaries of PL manifolds: consume `hasGroupoid_PLGroupoid_boundary`;
- inverses of PL homeomorphisms: consume `IsPLMap.symm` (under `IsConvexPolyhedron (Set.range I)`);
- local PL collar charts: consume the collar charts of `Topology/PL/PLGroupoid/Collar.lean`.

In §2.1, replace "Prove the composition law" and "Brown's theorem" with consume-clauses for
`TauCeti.IsLocallyFlat.comp` and `TauCeti.IsLocallyBicollared.exists_isBicollar`, keeping the
two-line corollary for `IsLocallyFlat` with one-dimensional complementary model as a target.
The remaining targets of both sections are unchanged. This is an editorial fingerprint change.

---

## A1. GeometricTopology: new section `### 11.1a Finite polyhedra, projections and general position`

Insert after §11.1.

A *finite polyhedral family* in a finite-dimensional real vector space `E` is a finite family of
bounded convex polytopes `P i ⊆ E`. Prove that the union `⋃ i, P i` is the carrier of a finite
geometric simplicial complex `K` such that every `P i` is the carrier of a subcomplex of `K`
(Rourke–Sanderson, Chapter 2, Theorem 2.11 and Addendum 2.12). For a linear map `π : E → F` to a
finite-dimensional space, prove the projection form: there are finite complexes `K` on
`⋃ i, P i` and `L` on `π (⋃ i, P i)`, each `P i` and each `π (P i)` a subcomplex carrier, with
`π` simplexwise linear from `K` to `L` (every simplex of `K` maps linearly onto a simplex of `L`).
Construct `L` first by refining the image family, then pull back its cells, intersect with the
`P i`, and triangulate the resulting finite polyhedral family by the first paragraph, then pass to
derived subdivisions of `K` and `L` with barycentres chosen compatibly under `π` (Rourke–Sanderson,
Chapter 2, Theorem 2.14).

General position. A finite abstract simplicial complex of dimension `d` has a realization in
`ℝ^{2d+1}` whose geometric realization is a PL embedding, by placing the vertices on the moment
curve `t ↦ (t, t², …, t^{2d+1})` at distinct parameters (any `2d+2` such points are affinely
independent; Matoušek, *Using the Borsuk–Ulam theorem*, Section 1.6). For a finite geometric
complex `K` in `ℝ^m` and a finite set of nonzero polynomial conditions in the vertex
coordinates, prove that the vertex positions satisfying none of them are dense, so arbitrarily
small vertex perturbations preserve the given linear embedding of each simplex and avoid the
conditions. Prove the relative version that fixes the vertices of a subcomplex `K₀` when the
conditions do not vanish identically on the fibre over the fixed positions.

*Needs:* Tau Ceti `SimplicialComplex/CommonSubdivision`, `SimplicialComplex/Arrangement`,
`SimplicialComplex/Subdivision` and §11.1 (realization and its CW structure); Mathlib
`AffineIndependent`, `Polynomial` and density of complements of proper algebraic subsets of `ℝ^n`
(the complement of the zero set of a nonzero polynomial is dense).

**Checks.** Two triangles in `ℝ²` meeting in a segment of an edge of each: the triangulation has
the segment's endpoints as vertices. Projection of a tetrahedron to a plane: `L` triangulates the
image quadrilateral or triangle with the images of all four vertices as vertices. The complete
graph `K₅` (dimension `1`) embeds in `ℝ³` by the moment curve and does not embed in `ℝ²`
(consumed from the planarity theory where available; not a target here).

---

## A2. GeometricTopology: new section `### 1.6a PL collars and marked control`

Insert after §1.6. Coordinate with roadmap intention #285 (collars and boundary gluing) before
filing: the gluing paragraph below is the PL analogue and must not subsume the smooth full-boundary
gluing reserved there.

Let `K` be a finite simplicial complex whose realization is a compact PL `n`-manifold with
boundary `∂|K|` the realization of the boundary subcomplex. Prove that the boundary has a PL collar:
a PL embedding `c : ∂|K| × [0, 1] → |K|` with `c (x, 0) = x` and open image a neighbourhood of
`∂|K|`, constructed from the second derived subdivision as the simplicial neighbourhood of the
boundary (Rourke–Sanderson, Chapter 2, Corollary 2.26 and Chapter 3, Corollary 3.17). For a
subcomplex `L` whose realization is a neat PL submanifold, meaning `|L| ∩ ∂|K| = ∂|L|` and the link
pair of every point of `∂|L|` in `(|K|, |L|)` is the standard half pair, prove there is a collar
`c` with `c⁻¹ (|L|) = ∂|L| × [0, 1]`.

Gluing with supplied collars. Given compact PL manifolds `M₁, M₂`, a PL homeomorphism
`φ : B₁ → B₂` between unions of boundary components and PL collars `c₁, c₂` of `B₁, B₂`, prove
that the pushout `M₁ ∪_φ M₂` is a PL manifold whose atlas restricts to the given atlases on
`M₁` and `M₂`, and that the two inclusions are PL embeddings meeting in the image of `B₁`.
Existence of collars and gluing are separate targets; gluing consumes collars as data.

*Needs:* §1.6 (PL charts and boundaries), §11.1 and §11.1a (subdivisions), Tau Ceti
`Topology/PL/PLGroupoid/Collar.lean` (local collar charts) and
`Geometry/Manifold/Boundary/Collar/Pushout.lean` (topological gluing along collars).

**Checks.** `[0,1]²` triangulated by two triangles: the collar of the boundary square is the
annulus between the square and a smaller concentric square. The marked pair (disk, diameter):
the collar restricts on the diameter to collars of its two endpoints.

---

## A3. GeometricTopology: new section `### 2.1a PL link pairs and PL local flatness`

Insert after §2.1.

For a finite triangulated pair `(K, L)`, `L ≤ K`, and a point `x ∈ |L|`, the *link pair* at `x`
is `(Lk_K σ, Lk_L σ)` for the carrier face `σ` of `x` in a subdivision in which `x` is a vertex.
Prove its invariance: two triangulations of the same polyhedral pair give PL homeomorphic link
pairs at `x`, and a PL homeomorphism of pairs defined near `x` carries the link pair at `x` to
the link pair at its image (Rourke–Sanderson, Chapter 2, Lemma 2.19 and Corollary 2.21, by
common subdivision and comparison of small simplicial neighbourhoods). Define PL local flatness
of `|L| ⊆ |K|` at `x` as a PL homeomorphism from a neighbourhood pair to `(ℝ^m, ℝ^n × 0)`, and
prove: PL locally flat at `x` iff the link pair at `x` is PL homeomorphic to the standard pair
`(∂Δ^m, ∂Δ^n)` with `∂Δ^n` a face boundary; and the half-space version at points of the boundary,
with standard half pair `(Δ^{m−1}, Δ^{n−1})`. PL local flatness implies the topological
`IsLocallyFlat` of §2.1. The topological converse is not a target.

*Needs:* §1.6, §11.1, §11.1a, §2.1 (`IsLocallyFlat` and the PL criterion by codimension), the
join laws of §11.1.

**Checks.** A straight edge through the interior of a triangulated `2`-disk: link pair at an
interior point is (circle, two points), standard. The cone on a polygonal trefoil in `∂Δ⁴`: link
pair at the cone point is (`S³`, trefoil), not standard.

---

## A4. AlgebraicTopology §7.3 and GeometricTopology §1.7.1: signed Euler valuation and the surface disk test

Append to AlgebraicTopology §7.3.

A *finite cell decomposition* of a subset `X` of a finite-dimensional real vector space is a
finite partition of `X` into relatively open bounded convex polytopes. Define
`χ_c(X) = Σ_c (−1)^{dim c}` over the cells and prove it is independent of the decomposition,
by a common refinement of two decompositions and the identity `χ_c(open polytope) = (−1)^{dim}`.
Prove additivity `χ_c(X ∪ Y) = χ_c X + χ_c Y − χ_c(X ∩ Y)` for decomposable `X, Y`, and that
`χ_c X` equals the Euler characteristic of §7.1 when `X` is compact (Hadwiger; van den Dries,
*Tame topology and o-minimal structures*, Chapter 4, Section 2).

Append to GeometricTopology §1.7.1.

Prove the surface disk test: a finite simplicial complex whose realization is a connected compact
PL `2`-manifold with nonempty connected boundary and Euler characteristic `1` is PL homeomorphic to
`Δ²`, from the classification of compact surfaces of §1.7 and the PL triangulation theory of
§11.3.

*Needs:* AlgebraicTopology §§7.1–7.3; GeometricTopology §§1.7, 11.1a, 11.3.

**Checks.** The half-open interval `[0, 1)`: the decompositions `{0} ⊔ (0, 1)` and
`{0} ⊔ (0, 1/2) ⊔ {1/2} ⊔ (1/2, 1)` both give `χ_c = 0`. An open triangle together with one closed
edge: `1 − 1 + 2 = 2`. The Möbius band has connected boundary and `χ = 0`, so it is excluded by the
disk test; the annulus has `χ = 0` and two boundary circles.

---

## A5. GeometricTopology: new section `### 11.3a Smoothings of compact PL manifolds in dimensions at most four`

Insert after §11.3. Scope proposal only: before filing, name the dimension-four obstruction and
uniqueness targets explicitly (a separate supplier audit is required).

For a compact PL manifold `M` of dimension `n ≤ 4`, construct a smooth structure compatible with
the PL structure in the sense of Whitehead (a smooth triangulation that is a PL homeomorphism to
`M`), and prove any two compatible smooth structures are diffeomorphic. Dimensions `n ≤ 3`
follow Moise and Munkres (Munkres, *Elementary differential topology*, Chapter II, Theorem 10.6
and Section 8); dimension three consumes Poincare3D §14.2. Equality of smooth atlases is not a
target.

*Needs:* §§11.2, 11.2.1, 11.3; Poincare3D §14.2.

---

## A6. GeometricTopology §2.2: standalone PL Schoenflies in low dimensions

Append to GeometricTopology §2.2. The PL Alexander theorem appears in §2.1 only inside the
codimension-one paragraph of the PL criterion; downstream PL filling consumers need it as a
standalone target.

Prove the PL Schoenflies theorem in dimensions `2` and `3`: a PL embedded `(k−1)`-sphere in a PL
`k`-sphere, `k ≤ 3`, separates it into two components whose closures are PL `k`-balls (for
`k = 2` by the PL Jordan–Schoenflies theorem through triangulations; for `k = 3` Alexander's theorem,
consuming Layer 8.1's `alexander_sphere_bounds_ball` and its PL form). The four-dimensional PL
Schoenflies problem is open and is not a target.

*Needs:* §1.6, §2.1, §2.2, §11.1a, Layer 8.1.
