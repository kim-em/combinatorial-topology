module

public import FCT.Alexander.Ambient
public import FCT.Alexander.ConeExtension
public import FCT.Alexander.Ear
public import FCT.Alexander.Filling
public import FCT.Alexander.MarkedArc
public import FCT.Alexander.Meisters
public import FCT.Alexander.Pasting
public import FCT.Alexander.PLCircle
public import FCT.Alexander.Prism
public import FCT.Alexander.PseudoRadial
public import FCT.Alexander.Segment
public import FCT.Alexander.SimplePolygon
public import FCT.Alexander.StarMove
public import FCT.Alexander.Tests

/-!
# Alexander's theorem: PL ball fillings (PLAN §5.2 W3)

The target is the ball-filling form of Alexander's theorem, `FCT.Geometry.BallFilling 3`: every
subset `S` of `ℝ³` that is bi-PL homeomorphic to the boundary of the sup-norm cube is the frontier
of a set `B` with a bi-PL homeomorphism onto the closed cube carrying exactly `S` onto the cube
boundary (Wei, TT `SurfaceAlexanderInput.BallFilling`, statement only). Until it is proved,
consumers of the surface replacement theorem (W2.4) take it as a hypothesis.

So far:

* `FCT.Alexander.Ambient`: the ambient invariant of the induction. Ambient bi-PL automorphisms
  (`PLAuto`) with support (`PLAuto.IsSupportedIn`), solid polytopes (`IsSolidPolytope`, filled
  unconditionally), PL-standard sets (`IsPLStandard`: carried onto a solid polytope frontier by
  an automorphism supported in any convex open neighbourhood), which have PL ball fillings, also
  inside every convex open neighbourhood (`IsPLStandard.exists_isPLBallFilling_subset`); PL
  spheres are compact polyhedral sets (`PLHomeo.isPolyhedralSet_of_diskBoundary`).
* `FCT.Alexander.ConeExtension`: PL convex bodies (compact convex neighbourhoods of the origin
  with PL gauge, for instance bounded polyhedra and the cube) and the radial extension of bi-PL
  maps of their frontiers to bi-PL homeomorphisms of the bodies carrying frontier onto frontier.
* `FCT.Alexander.Filling`: the native statement (`IsPLBallFilling`, `BallFilling`), the convex
  case (`IsPLConvexBody.isPLBallFilling`) and coordinate transport by affine automorphisms
  (`IsPLBallFilling.image`).
* `FCT.Alexander.Pasting`: polyhedral sets (finite unions of convex polyhedra), pasting of PL
  maps on two polyhedral sets (`IsPLOn.union`, `isPLOn_piecewise`), bi-PL homeomorphisms from
  ambient formulas (`PLHomeo.ofIsPLOn`) and gluing of two bi-PL homeomorphisms agreeing on the
  overlap (`PLHomeo.glue`); PL images of compact polyhedral sets are polyhedral
  (`IsPolyhedralSet.image_of_isPLOn`).
* `FCT.Alexander.PseudoRadial`: pseudo-radial projection between the frontiers of two bounded
  polyhedra (`exists_plHomeo_frontier_setOf_forall_le_one`), keeping the cones over the faces of
  the second; hence the simplex/cube comparison (`exists_plHomeo_frontier_diskBoundary`) and the
  unconditional filling of bounded polyhedra (`isPLBallFilling_setOf_forall_le_one`), with charts
  marking the faces of the cube (`exists_plHomeo_closedDisk_cubeFace`).
* `FCT.Alexander.Prism`: prisms `I × X`, the prism extension of a bi-PL homeomorphism of `X`
  (`PLHomeo.prism`, frontier-preserving), and the adjustment of one of two charts carrying a set
  onto a level so that they agree there (`PLHomeo.levelDiscrepancy`, `PLHomeo.adjust`), keeping
  the frontier when both charts carry the same set onto the boundary of the level
  (`PLHomeo.adjust_mem_frontier_iff`).
* `FCT.Alexander.StarMove`: the star move of a polytope from its centre to an interior point
  (`starMove`, `starMoveAt`), an ambient bi-PL automorphism supported in the open polytope that
  straightens the radii to a frontier point (`image_segment_starMove`): the ear move of the planar
  step.
* `FCT.Alexander.Segment`: splitting a segment at a point, `[x, y] ∪ [y, z] = [x, z]`
  (`segment_union_segment_of_mem`, Mathlib-only).
* `FCT.Alexander.Ear`: the ear step of the planar step in ambient form. Polygons
  (`pathSet`, `polygonSet`, finite unions of segments), the small quadrilateral around an ear
  inside any convex neighbourhood missing the other edges, the ear step
  (`IsPLStandard.of_ear`: `K ∪ [a, c]` PL-standard ⇒ `K ∪ [a, b] ∪ [b, c]` PL-standard when the
  triangle `abc` meets `K` only in `a`, `c`), PL-standard triangles (`isPLStandard_triangle`)
  and the ear induction (`HasCleanEars.isPLStandard`), with the existence of ears as the
  hypothesis.
* `FCT.Alexander.SimplePolygon`: simple polygons (`IsSimplePolygon`: distinct vertices, edges
  meeting only in common endpoints) with their edges (`pathEdges`, `cycleEdges`), invariance
  under rotation, new simple polygons from old ones by one new edge
  (`IsSimplePolygon.of_cycleEdges_subset`) and preconnected open arcs
  (`IsSimplePolygon.isPreconnected_pathSet_diff`) (Mathlib-only).
* `FCT.Alexander.Meisters`: Meisters' two-ears theorem in inner form
  (`IsSimplePolygon.hasInnerEars`), proved together with PL-standardness by induction on the
  number of vertices, with sides (Tau Ceti's `IsSidePair`) taken from PL-standardness of the
  smaller pieces instead of the Jordan curve theorem; hence every simple polygon is PL-standard
  (`IsSimplePolygon.isPLStandard`), has a bounded preconnected side
  (`IsSimplePolygon.exists_isSidePair`) and bounds a PL ball filling
  (`IsSimplePolygon.exists_isPLBallFilling`), and simple polygons have clean ears
  (`hasCleanEars_isSimplePolygon`).
* `FCT.Alexander.PLCircle`: a subset of `ℝ²` bi-PL homeomorphic to the square boundary is a
  simple polygon (`PLHomeo.exists_isSimplePolygon`: breakpoints of a piecewise affine map of an
  interval, `IsPiecewiseAffineOn.exists_breakpoints`; piecewise affine loops trace simple polygons,
  `exists_isSimplePolygon_of_loop`; the square loop `squareLoop`), hence PL circles are
  PL-standard (`PLHomeo.isPLStandard`) and **the planar PL Schoenflies theorem** `BallFilling 2`
  holds (`ballFilling_two`).
* `FCT.Alexander.MarkedArc`: every boundary chart of a filling extends to a filling chart, in
  every dimension (`IsPLBallFilling.exists_extend`); bi-PL self-maps of the square boundary moving
  one arc from the base point onto another (`squareArcMove`); PL disks with a marked boundary arc
  carried onto a side of the square (`PLHomeo.exists_isPLBallFilling_arc`).
* `FCT.Alexander.Tests`: a tetrahedron (filled unconditionally), a triangle with a marked edge,
  and two cubes glued along a
  square, with the frontier of the glued box computed (`frontier_box`) and a twisted chart of one
  cube adjusted and pasted with the identity chart of the other (`exists_glued_chart`), keeping
  the frontier (`exists_adjusted_chart_frontier`); the tetrahedral and box spheres are PL-standard; an ear move in the square
  (`ear_move`); a dart with a reflex vertex, PL-standard by one ear step and a triangle
  (`dart_isPLStandard`); the square boundary as a simple polygon, images of the square boundary
  under ambient automorphisms filled, and a marked arc of the square carried onto a side
  (`square_marked_arc`).

Every file imports only Mathlib, `TauCeti` and `FCT.Geometry.CollarModel` (for `PLHomeo`), and
is written to move to Tau Ceti.
-/
