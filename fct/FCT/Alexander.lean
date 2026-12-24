module

public import FCT.Alexander.ConeExtension
public import FCT.Alexander.Filling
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
* `FCT.Alexander.Tests`: a tetrahedron, and two cubes glued along a square with the frontier of
  the glued box computed (`frontier_box`).

Every file imports only Mathlib, `TauCeti` and `FCT.Geometry.CollarModel` (for `PLHomeo`), and
is written to move to Tau Ceti.
-/
