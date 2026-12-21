module

public import Diagram.Core.Basic

/-!
# Diagram.Core.Code — the compact first-order code

This is the sparse representation of iterated zigzags, after homotopy-rs
(`homotopy-core/src/diagram.rs`, `rewrite.rs`), written fresh as a
dimension-indexed family:

* `Diag 0 = Cell0` — a point: generator and orientation.
* `Diag (n+1) = DiagN (Diag n) (Rew n)` — the initial (regular) slice `R0` and an
  ordered list of cospans of `n`-rewrites.  All other slices are recomputed by
  applying forward legs and matching backward legs.  The empty list is the
  identity (length-0 zigzag), a single identity cospan is the weak unit.
* `Rew 0 = Rew0` — identity, or a typed incidence arrow `src → tgt` between points
  of strictly increasing dimension carrying a frame label.
* `Rew (n+1) = List (Cone (Rew n))` — a *sparse* list of cones.  A cone at source
  index `i` replaces the contiguous block of `m = source.length` source cospans by
  the single `target` cospan, with `m` singular and `m+1` regular slice witnesses.
  `m = 0` inserts a level.  Unmentioned source cospans are identities — in this
  restricted representation only; the dense form lives in `Diagram.Theory.Shape`.

The code is the *data* only; validity is the total check in `Diagram.Core.Check`.
Structural equality of codes (`DecidableEq`) is the first of the five relations
of PLAN §2.2 and nothing more.
-/

@[expose] public section

namespace Diagram.Core

/-! ## Frame labels and signatures -/

/-- A frame label on an incidence `a → g` (homotopy-rs `Label`): the boundary of
`g` in which the source point lies and the class of its coordinates in that
boundary diagram.  A class (rather than a single vector) because coordinates that
are identified in the boundary are lumped together.  Canonical form: the class is
non-empty and strictly increasing for `Height.lexLt`, and every vector has length
`g.dim - 1 - path.depth`. -/
structure FrameLabel where
  path : BoundaryPath
  coords : List (List Height)
  deriving DecidableEq, Repr, Inhabited

/-- One generator of a signature, with its admissible incoming frame labels
(the *ports*), each typed by the generator that sits at it in the boundary.  K1 computes
`ports` from the generator's boundary; K0 takes them as given data and checks against them:
an incidence `a → b` labelled `l` needs `(l, a.gen)` among `b`'s ports.  An unframed
(merely oriented) generator has `framed = false` and its incidences carry no label.
An *invertible* generator (`invertible = true`, decision 13; homotopy-rs `Generator::invertible`)
may also occur with negative and zero orientation; K1 copies the flag from the declaration. -/
structure GenEntry where
  gen : Gen
  framed : Bool := true
  ports : List (FrameLabel × Gen) := []
  invertible : Bool := false
  deriving DecidableEq, Repr

/-- A row of the label composition table: an incidence `a → mid` labelled `first`
followed by `mid → tgt` labelled `second` composes to `a → tgt` labelled `result`.
Composition is substitution of port maps; it is never allowed to erase a label, so
a missing row is an error, not a silent `none`. -/
structure LabelRule where
  first : Option FrameLabel
  mid : Gen
  second : Option FrameLabel
  tgt : Gen
  result : Option FrameLabel
  deriving DecidableEq, Repr

/-- A finite signature for level-zero checking: generator table and label
composition table. -/
structure Signature where
  gens : List GenEntry
  rules : List LabelRule := []
  deriving DecidableEq, Repr

namespace Signature

/-- Look up a generator entry by name; the dimension must match too. -/
def find? (sig : Signature) (g : Gen) : Option GenEntry :=
  sig.gens.find? (fun e => e.gen == g)

/-- Look up a composition rule. -/
def compose? (sig : Signature) (l₁ : Option FrameLabel) (mid : Gen) (l₂ : Option FrameLabel)
    (tgt : Gen) : Option (Option FrameLabel) :=
  (sig.rules.find? (fun r => r.first == l₁ && r.mid == mid && r.second == l₂ && r.tgt == tgt)).map
    LabelRule.result

end Signature

/-! ## Level zero -/

/-- A point of a 0-diagram: generator with orientation. -/
structure Cell0 where
  gen : Gen
  ori : Orientation := .pos
  deriving DecidableEq, Repr, Inhabited

/-- A 0-rewrite: identity or a labelled incidence. -/
inductive Rew0 where
  | id
  | step (src tgt : Cell0) (label : Option FrameLabel)
  deriving DecidableEq, Repr, Inhabited

/-! ## Successor levels -/

/-- A cospan of rewrites `r ⟶ s ⟵ r'`: `fwd : r → s`, `bwd : r' → s`. -/
structure Cospan (R : Type) where
  fwd : R
  bwd : R
  deriving DecidableEq, Repr, Inhabited

/-- The index-free content of a cone.  `sing.length = source.length` and
`reg.length = source.length + 1` are checked, not typed. -/
structure ConeBody (R : Type) where
  source : List (Cospan R)
  target : Cospan R
  reg : List R
  sing : List R
  deriving DecidableEq, Repr, Inhabited

/-- A sparse cone: its first source singular height and its body. -/
structure Cone (R : Type) where
  index : Nat
  body : ConeBody R
  deriving DecidableEq, Repr, Inhabited

/-- A diagram of positive dimension over a lower level `D` with rewrites `R`. -/
structure DiagN (D R : Type) where
  source : D
  cospans : List (Cospan R)
  deriving DecidableEq, Repr, Inhabited

/-- `n`-rewrites (between `n`-diagrams). -/
def Rew : Nat → Type
  | 0 => Rew0
  | n + 1 => List (Cone (Rew n))

/-- `n`-diagrams. -/
def Diag : Nat → Type
  | 0 => Cell0
  | n + 1 => DiagN (Diag n) (Rew n)

instance instDecEqRew : (n : Nat) → DecidableEq (Rew n)
  | 0 => inferInstanceAs (DecidableEq Rew0)
  | n + 1 =>
    have := instDecEqRew n
    inferInstanceAs (DecidableEq (List (Cone (Rew n))))

instance instDecEqDiag : (n : Nat) → DecidableEq (Diag n)
  | 0 => inferInstanceAs (DecidableEq Cell0)
  | n + 1 =>
    have := instDecEqDiag n
    have := instDecEqRew n
    inferInstanceAs (DecidableEq (DiagN (Diag n) (Rew n)))

instance instReprRew : (n : Nat) → Repr (Rew n)
  | 0 => inferInstanceAs (Repr Rew0)
  | n + 1 =>
    have := instReprRew n
    inferInstanceAs (Repr (List (Cone (Rew n))))

instance instReprDiag : (n : Nat) → Repr (Diag n)
  | 0 => inferInstanceAs (Repr Cell0)
  | n + 1 =>
    have := instReprDiag n
    have := instReprRew n
    inferInstanceAs (Repr (DiagN (Diag n) (Rew n)))

/-- The identity `n`-rewrite. -/
def Rew.id : (n : Nat) → Rew n
  | 0 => Rew0.id
  | _ + 1 => ([] : List (Cone _))

/-- The identity (length-0) `(n+1)`-diagram on an `n`-diagram. -/
def Diag.identity {n : Nat} (d : Diag n) : Diag (n + 1) :=
  ({ source := d, cospans := [] } : DiagN (Diag n) (Rew n))

/-- The weak unit: one cospan whose legs are both identities. -/
def Diag.weakUnit {n : Nat} (d : Diag n) : Diag (n + 1) :=
  ({ source := d, cospans := [⟨Rew.id n, Rew.id n⟩] } : DiagN (Diag n) (Rew n))

/-- A 0-diagram. -/
def Diag.point (c : Cell0) : Diag 0 := c

/-- Build an `(n+1)`-diagram from its parts. -/
def Diag.mk {n : Nat} (source : Diag n) (cospans : List (Cospan (Rew n))) : Diag (n + 1) :=
  ({ source, cospans } : DiagN (Diag n) (Rew n))

/-- Build an `(n+1)`-rewrite from cones. -/
def Rew.mk {n : Nat} (cones : List (Cone (Rew n))) : Rew (n + 1) := cones

/-- Number of cospans (length of the top zigzag). -/
def Diag.size {n : Nat} (d : Diag (n + 1)) : Nat := (show DiagN (Diag n) (Rew n) from d).cospans.length

/-! ## Segments: the sparse ↔ dense bridge

Walking along the source singular heights of a rewrite, each target singular
height is either `keep` (an unmentioned source cospan, identity component) or a
cone body consuming `source.length` source heights.  `Segs` are the index-free
dense form of the *shape* of a sparse rewrite; `Diagram.Theory.Shape.DenseSparse`
proves both round trips and identifies the induced map with a monotone map. -/

/-- One target singular height of a sparse rewrite. -/
inductive Seg (R : Type) where
  | keep
  | cone (b : ConeBody R)
  deriving DecidableEq, Repr, Inhabited

namespace Seg

variable {R : Type}

/-- Number of source singular heights consumed. -/
def width : Seg R → Nat
  | keep => 1
  | cone b => b.source.length

end Seg

/-- Sparse → segments, for a source of `k` singular heights, starting at source
position `pos`.  Fails if cones are out of order, overlap or leave the range. -/
def segsOf {R : Type} (pos k : Nat) : List (Cone R) → Option (List (Seg R))
  | [] => if pos ≤ k then some (List.replicate (k - pos) .keep) else none
  | c :: cs =>
    if pos ≤ c.index ∧ c.index + c.body.source.length ≤ k then
      (segsOf (c.index + c.body.source.length) k cs).map
        (fun s => List.replicate (c.index - pos) .keep ++ .cone c.body :: s)
    else none

/-- Segments → sparse, starting at source position `pos`. -/
def conesOf {R : Type} (pos : Nat) : List (Seg R) → List (Cone R)
  | [] => []
  | .keep :: s => conesOf (pos + 1) s
  | .cone b :: s => ⟨pos, b⟩ :: conesOf (pos + b.source.length) s

/-- Total number of source heights consumed by a segment list. -/
def segsWidth {R : Type} : List (Seg R) → Nat
  | [] => 0
  | s :: ss => s.width + segsWidth ss

/-! ## Dense one-level form

The dense form of a rewrite out of a domain with cospans `dom` gives *every*
target singular height its cone body; a `keep` becomes the identity body on the
corresponding source cospan.  The sparse form forgets identity bodies. -/

/-- The identity cone body on a cospan. -/
def idBody {R : Type} (idR : R) (c : Cospan R) : ConeBody R :=
  { source := [c], target := c, reg := [c.fwd, c.bwd], sing := [idR] }

/-- Is a body an identity (the test used to strip cones, as in homotopy-rs)? -/
def isIdBody {R : Type} [DecidableEq R] (idR : R) (b : ConeBody R) : Bool :=
  decide (b.source = [b.target]) && decide (b.sing = [idR])

/-- Expand segments over the domain cospans `dom`. -/
def expandSegs {R : Type} (idR : R) : List (Cospan R) → List (Seg R) → List (ConeBody R)
  | _, [] => []
  | c :: dom, .keep :: s => idBody idR c :: expandSegs idR dom s
  | [], .keep :: s => expandSegs idR [] s
  | dom, .cone b :: s => b :: expandSegs idR (dom.drop b.source.length) s

/-- Forget identity bodies. -/
def compressBodies {R : Type} [DecidableEq R] (idR : R) (bs : List (ConeBody R)) : List (Seg R) :=
  bs.map (fun b => if isIdBody idR b then .keep else .cone b)

/-- Sparse → dense: decode a cone list against the domain cospans. -/
def sparseToDense {R : Type} (idR : R) (dom : List (Cospan R)) (cs : List (Cone R)) :
    Option (List (ConeBody R)) :=
  (segsOf 0 dom.length cs).map (expandSegs idR dom)

/-- Dense → sparse. -/
def denseToSparse {R : Type} [DecidableEq R] (idR : R) (bs : List (ConeBody R)) : List (Cone R) :=
  conesOf 0 (compressBodies idR bs)

/-- The dense singular map of a list of bodies: the target height of each
source singular height. -/
def bodiesMap {R : Type} (t : Nat) : List (ConeBody R) → List Nat
  | [] => []
  | b :: bs => List.replicate b.source.length t ++ bodiesMap (t + 1) bs

end Diagram.Core
