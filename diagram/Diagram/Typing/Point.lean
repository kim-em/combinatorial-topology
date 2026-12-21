module

public import Diagram.Core.Address

/-!
# Diagram.Typing.Point — points of a code and their labels

A *point* of an `n`-diagram is a coordinate vector of `n` heights, outermost first (the
open explosion of PLAN §7.1: every regular and singular height at every level).  Its label
is the `Cell0` reached by slicing: `labelAt d p`.

`portGen cones g fl` reads off the generator sitting at a frame label `fl` of `g`, from the
atomic cone of `g`: the boundary of the cone along `fl.path`, evaluated at the coordinates
of `fl`.  This *types* the ports: an incidence into `g` labelled `fl` must come from that
generator (`Diagram.Typing.Label`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core

variable (sig : Signature)

/-- The slice of an `(n+1)`-diagram at a height (regular `i` is `Rᵢ`, singular `i` is `Sᵢ`). -/
def sliceAt {n : Nat} (d : Diag (n + 1)) (h : Height) : Option (Diag n) :=
  match Diag.slices sig d with
  | .ok sl => sl[h.toNat]?
  | .error _ => none

/-- The label at a point (`none` if the coordinates do not fit). -/
def labelAt : (n : Nat) → Diag n → List Height → Option Cell0
  | 0, c, [] => some c
  | n + 1, d, h :: rest => (sliceAt sig d h).bind fun s => labelAt n s rest
  | _, _, _ => none

/-- All points of an `n`-diagram (coordinate vectors), outermost height first. -/
def points : (n : Nat) → Diag n → List (List Height)
  | 0, _ => [[]]
  | n + 1, d =>
    match Diag.slices sig d with
    | .ok sl => (sl.zipIdx).flatMap fun (s, i) =>
        (points n s).map fun p => Height.ofNat i :: p
    | .error _ => []

/-- The iterated boundary of an `n`-diagram along a boundary path (`depth` extra steps). -/
def bdryAt : (n : Nat) → Diag n → Boundary → Nat → Option (Σ m, Diag m)
  | 0, _, _, _ => none
  | n + 1, d, b, 0 =>
    match Diag.boundary sig d b with
    | .ok e => some ⟨n, e⟩
    | .error _ => none
  | n + 1, d, b, k + 1 =>
    match Diag.boundary sig d b with
    | .ok e => bdryAt n e b k
    | .error _ => none

/-- The generator at a port of a cone: all coordinates of the class must carry it. -/
def portOf (cone : Σ n, Diag n) (fl : FrameLabel) : Option Gen :=
  match bdryAt sig cone.1 cone.2 fl.path.boundary fl.path.depth with
  | some ⟨m, e⟩ =>
    match fl.coords.map (labelAt sig m e) with
    | some a :: rest => if rest.all (· == some a) then some a.gen else none
    | _ => none
  | none => none

/-- Port typing from a list of atomic cones indexed by generator id (K1's `Compiled.diags`). -/
def portGen (cones : List (Option (Σ n, Diag n))) (g : Gen) (fl : FrameLabel) : Option Gen :=
  match cones[g.id]? with
  | some (some c) => if c.1 = g.dim then portOf sig c fl else none
  | _ => none

end Diagram.Typing
