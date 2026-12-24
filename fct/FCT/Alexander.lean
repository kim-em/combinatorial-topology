module

public import FCT.Alexander.ConeExtension
public import FCT.Alexander.Filling
public import FCT.Alexander.Pasting
public import FCT.Alexander.Prism
public import FCT.Alexander.PseudoRadial
public import FCT.Alexander.Tests

/-!
# Alexander's theorem: PL ball fillings (PLAN §5.2 W3)

The target is the ball-filling form of Alexander's theorem, `FCT.Geometry.BallFilling 3`: every
subset `S` of `ℝ³` that is bi-PL homeomorphic to the boundary of the sup-norm cube is the frontier
of a set `B` with a bi-PL homeomorphism onto the closed cube carrying exactly `S` onto the cube
boundary (Wei, TT `SurfaceAlexanderInput.BallFilling`, statement only). Until it is proved,
consumers of the surface replacement theorem (W2.4) take it as a hypothesis.

So far:

* `FCT.Alexander.ConeExtension`: PL convex bodies (compact convex neighbourhoods of the origin
  with PL gauge, for instance bounded polyhedra and the cube) and the radial extension of bi-PL
  maps of their frontiers to bi-PL homeomorphisms of the bodies carrying frontier onto frontier.
* `FCT.Alexander.Filling`: the native statement (`IsPLBallFilling`, `BallFilling`), the convex
  case (`IsPLConvexBody.isPLBallFilling`) and coordinate transport by affine automorphisms
  (`IsPLBallFilling.image`).
* `FCT.Alexander.Pasting`: polyhedral sets (finite unions of convex polyhedra), pasting of PL
  maps on two polyhedral sets (`IsPLOn.union`, `isPLOn_piecewise`), bi-PL homeomorphisms from
  ambient formulas (`PLHomeo.ofIsPLOn`) and gluing of two bi-PL homeomorphisms agreeing on the
  overlap (`PLHomeo.glue`).
* `FCT.Alexander.PseudoRadial`: pseudo-radial projection between the frontiers of two bounded
  polyhedra (`exists_plHomeo_frontier_setOf_forall_le_one`), keeping the cones over the faces of
  the second; hence the simplex/cube comparison (`exists_plHomeo_frontier_diskBoundary`) and the
  unconditional filling of bounded polyhedra (`isPLBallFilling_setOf_forall_le_one`), with charts
  marking the faces of the cube (`exists_plHomeo_closedDisk_cubeFace`).
* `FCT.Alexander.Prism`: prisms `I × X`, the prism extension of a bi-PL homeomorphism of `X`
  (`PLHomeo.prism`, frontier-preserving), and the adjustment of one of two charts carrying a set
  onto a level so that they agree there (`PLHomeo.levelDiscrepancy`, `PLHomeo.adjust`).
* `FCT.Alexander.Tests`: a tetrahedron (filled unconditionally), a triangle with a marked edge,
  and two cubes glued along a
  square, with the frontier of the glued box computed (`frontier_box`) and a twisted chart of one
  cube adjusted and pasted with the identity chart of the other (`exists_glued_chart`).

Every file imports only Mathlib, `TauCeti` and `FCT.Geometry.CollarModel` (for `PLHomeo`), and
is written to move to Tau Ceti.
-/
