module

public import Diagram.Internal.Cell
public import Diagram.Theory.Contract.Delta
public import Diagram.Theory.Contract.Lub

/-!
# Diagram.Internal.Contract — contraction of codes (K4)

Contraction (`1902.03831` §3, `section3-contraction.tex`; homotopy-rs `contraction.rs`) turns
an interval of adjacent cospans of a diagram into one cospan: the colimit of the zigzag-shaped
diagram `Rᵢ → Sᵢ ← Rᵢ₊₁ → ⋯ ← R_{i+len}` of its slices.  This file is the **proposer** and the
**checker**; nothing the proposer does is trusted.

## Proposer (`colimit`, `contractBase`, `contractIn`)

The RV colimit scheme on graphs of codes (`CGraph`: nodes and rewrite edges), recursively in
the dimension:

* **level zero** (`colimit0`): the apex is the point of maximal dimension, which must be
  unique (homotopy-rs `colimit_base`; for thin labels this is a least upper bound,
  `Diagram.Theory.Contract.isLUB_unique_max`).  The endpoints of identity edges and all apex
  points are identified (the identity part of homotopy-rs `collapse`); then legs of classes are
  propagated against the edges between classes: every edge `p → q` gives the candidate
  `e ≫ leg q` (labels composed by the signature's table), and all candidates must agree
  (`labelInconsistency` otherwise).  When the points of maximal dimension are one generator
  with several orientations, the homotopy-rs orientation count (`orientationCount`, per
  coordinate prefix; node coordinates are carried in `CGraph.coords`) decides the apex. When
  the orientations cancel (count `zero`) and the generator is invertible (decision 13), the apex
  is its zero-oriented point and every top point reaches it by a cancellation step (the
  level-zero directed identity, the only incidence between equal generators the core admits).
  Otherwise (count `pos`/`neg` with mixed orientations, no count, or a directed generator) it is
  reported in `CErr.orientation`: unsupported, since the core has no other arrow between
  orientations of one generator.
* **successor level** (`colimitSucc`): (1) the singular ordinal constraints of all nodes and
  edges form a `DDiag`, solved by SCC and reachability (`DDiag.solve`); an incomparable pair
  of components is reported with its proof certificate (`noDeltaColimit`); (2) for each
  colimit height `k`, the dual regular maps (`regDual`, the cut convention of
  `Diagram.Theory.Shape.regDual`) cut out the window `[reg k, reg (k+1)]` of every node: the
  RV restriction `D(j)_{c'(k,k+1)}`; (3) the exploded graph (slices, cospan legs, sparse
  identities, regular and singular slices of the edge rewrites, as homotopy-rs `explode`)
  restricted to the windows is solved recursively; (4) the height-`k` cospan comes from a node
  with a non-empty fibre, and every node with an empty fibre forces `fwd = bwd` there
  (`emptyFibre` otherwise: a sparse cone with no source must have equal legs); (5) the apex is
  the concatenation and each leg is assembled from the windows (`denseToSparse`).
* `contractBase d i len bias?`: the contraction cone of cospans `i … i+len-1` (`len ≥ 2`),
  without smoothing.  A bias (homotopy-rs `Bias`, `len = 2` only) tags the two singular slices
  (`contractGraph`); step (1) then solves the singular ordinal diagram with the bias's
  precedence edges (`biasedDelta`, `DDiag.biasPrec`), and only the bias `same` is passed down to
  the subproblems, as in homotopy-rs.  `contractIn` contracts inside a slice (homotopy-rs `contract_in_path`
  with the identity expansion): through a regular slice by a unit cone, through a singular
  slice by composing the legs.

## Checker (`contractCert`, `checkContract`)

`checkContract sig t i len w` accepts a proposed contraction `w` of `t` (one cone, at `i`, of
width `len`) when

* `Rew.check sig w t` succeeds: apex, legs (the cone's witnesses) and commutativity of the
  cocone (`checkCone`'s equations `srcⱼ.fwd ≫ singⱼ = regⱼ`, `srcⱼ.bwd ≫ singⱼ = regⱼ₊₁`); and
* the singular maps of the legs are a colimit of the singular ordinal diagram
  (`DDiag.checkTight`), i.e. RV step (1) is verified with **universal factorisation**
  (`checkContract_sound`).  With a bias, the diagram is the biased one (with precedence edges):
  a different problem, whose colimit is certified the same way.

For 1-diagrams (point slices) `checkContract0` checks instead that the apex is the unique
point of maximal dimension, a least upper bound of the slices in RV's label order
(`checkContract0_sound`).

Universality of the full colimit in `Zⁿ` for enriched labels (frames, orientation) is not
claimed: RV's theorem is not formalised here, and its "only if" needs a terminal object.
`deltaNoColim? t i len` exposes no-colimit evidence only for the top-level singular ordinal
diagram, where it is proved (`deltaNoColim?_sound`).  Whether the contracted cell is
*well typed* is a separate question (K2, `Diagram.Typing.checkLocal`): RV's two-endomorphism
fusion contracts, but is not a homotopy.
-/

@[expose] public section

namespace Diagram.Internal.Contract

open Diagram.Core Diagram.Internal Diagram.Theory.Contract Diagram.Theory.Shape

/-- Why a contraction was not produced. -/
inductive CErr where
  | outOfBounds
  /-- The singular ordinal diagram has no colimit: certificate for `DDiag.noColim_of_cert`. -/
  | noDeltaColimit (D : DDiag) (a b : Elem) (Sa Sb : List Elem)
  | deltaUnknown
  /-- Two distinct points share the maximal dimension (unsupported, not "no colimit"). -/
  | nonUniqueMax
  | notConnected
  | labelInconsistency
  /-- A node with an empty fibre over height `k`, where the legs differ. -/
  | emptyFibre (k : Nat)
  /-- The points of maximal dimension are one generator with several orientations.  The
  homotopy-rs count (`colimit_base`) gives the apex orientation (`some o`), or fails (`none`: the
  orientations of a subslice do not cancel to one, or subslices disagree).  Unsupported either
  way: the legs would be arrows between orientations of one generator, which the core rejects. -/
  | orientation (g : Gen) (o : Option Orientation)
  /-- A bias is given, but it does not order two components of equal priority (one of them
  has no bias, or mixed ones). -/
  | biasAmbiguous
  /-- A bias is given for a contraction of other than two cospans. -/
  | biasArity
  | invalid (msg : String)
  | core (e : CoreError)
  deriving Repr, Inhabited

/-- The contraction monad. -/
abbrev CM := Except CErr

/-- Lift a core result. -/
def liftC {α : Type} : Except CoreError α → CM α
  | .ok a => .ok a
  | .error e => .error (.core e)

/-- Array lookup with an error. -/
def getE {α : Type} (a : Array α) (i : Nat) (msg : String) : CM α :=
  match a[i]? with
  | some x => .ok x
  | none => .error (.invalid msg)

/-- A graph of codes: nodes and edges `(src, tgt, rewrite)`, and optionally a bias per node
(homotopy-rs `ContractNode.bias`; none when absent). -/
structure CGraph (A B : Type) where
  nodes : Array A
  edges : Array (Nat × Nat × B)
  tags : Array (Option Bias) := #[]
  /-- The coordinate of each node (homotopy-rs `ContractNode.coordinate`): its height in the
  contraction diagram, then its slice heights through the explosion (interleaved). -/
  coords : Array (List Nat) := #[]

instance (n : Nat) : Inhabited (Rew n) := ⟨Rew.id n⟩

/-- A default code in every dimension (iterated identities on the default point). -/
def defaultDiag : (n : Nat) → Diag n
  | 0 => (default : Cell0)
  | n + 1 => Diag.identity (defaultDiag n)

instance (n : Nat) : Inhabited (Diag n) := ⟨defaultDiag n⟩

variable (sig : Signature)

/-! ## Level zero -/

/-- The homotopy-rs orientation count (`colimit_base`): the points of maximal dimension `dmax`
are grouped by the first `codim` coordinates (`codim` = coordinate length minus `dmax`); in each
group `#pos - #neg` must be `1`, `0` or `-1` (orientation `pos`, `zero`, `neg`), and all groups must
agree.  `none` when they do not. -/
def orientationCount (G : CGraph Cell0 Rew0) (dmax : Nat) : Option Orientation := do
  let idx := (List.range G.nodes.size).filter fun i => (G.nodes[i]?.map (·.gen.dim)) == some dmax
  let coord (i : Nat) : List Nat := G.coords.getD i []
  let codim := (idx.head?.map fun i => (coord i).length - dmax).getD 0
  let keys := (idx.map fun i => (coord i).take codim).eraseDups
  let os ← keys.mapM fun k =>
    let mem := idx.filter fun i => (coord i).take codim == k
    let cnt (o : Orientation) : Nat := (mem.filter fun i => (G.nodes[i]?.map (·.ori)) == some o).length
    let p := cnt .pos
    let q := cnt .neg
    if p = q then some Orientation.zero
    else if p = q + 1 then some .pos
    else if q = p + 1 then some .neg
    else none
  match os with
  | o :: rest => if rest.all (· == o) then some o else none
  | [] => none

/-- The colimit of a graph of points. -/
def colimit0 (G : CGraph Cell0 Rew0) : CM (Cell0 × Array Rew0) := do
  if G.nodes.isEmpty then throw (.invalid "empty colimit diagram")
  let dmax := G.nodes.foldl (fun m c => max m c.gen.dim) 0
  let tops := G.nodes.filter (·.gen.dim == dmax)
  let some top := tops[0]? | throw (.invalid "no point of maximal dimension")
  unless tops.all (·.gen == top.gen) do throw .nonUniqueMax
  -- several orientations of one generator: the homotopy-rs count (decision 13).  When they cancel
  -- (count `zero`) and the generator is invertible, the apex is its zero-oriented point and the
  -- other top points reach it by cancellation steps; otherwise there is no arrow between them.
  let apex : Cell0 ← if tops.all (· == top) then pure top else
    match orientationCount G dmax with
    | some .zero =>
      if isInvertible sig top.gen then pure ⟨top.gen, .zero⟩
      else throw (.orientation top.gen (some .zero))
    | o => throw (.orientation top.gen o)
  let isTop (c : Cell0) : Bool := c.gen == apex.gen
  let N := G.nodes.size
  -- collapse: identify the endpoints of identity edges, and all top points
  let some a₀ := (List.range N).find? (fun i => (G.nodes[i]?.map isTop) == some true)
    | throw (.invalid "no apex")
  let links : Array (Nat × Nat) :=
    (G.edges.filterMap fun (s, t, r) => if r == .id then some (s, t) else none) ++
    ((Array.range N).filterMap fun i => if (G.nodes[i]?.map isTop) == some true then some (i, a₀) else none)
  let mut rep : Array Nat := Array.range N
  for _ in [0:N + 1] do
    for (s, t) in links do
      let r := min (rep.getD s s) (rep.getD t t)
      rep := (rep.set! s r).set! t r
  let ra := rep.getD a₀ a₀
  -- the leg of a node of the apex class: the identity, or a cancellation step onto the apex
  let apexLeg (i : Nat) : Rew0 := match G.nodes[i]? with
    | some c => if c == apex then .id else .step c apex none
    | none => .id
  -- legs of classes, propagated against the edges between classes
  let mut legs : Array (Option Rew0) := (Array.range N).map fun i =>
    if rep.getD i i == ra then some .id else none
  let legOf (legs : Array (Option Rew0)) (t : Nat) : Option Rew0 :=
    if rep.getD t t == ra then some (apexLeg t) else legs[rep.getD t t]?.join
  for _ in [0:N + 1] do
    for c in [0:N] do
      if rep.getD c c == c && (legs[c]?.join).isNone then
        let outs := G.edges.filter fun (s, t, _) => rep.getD s s == c && rep.getD t t != c
        if !outs.isEmpty && outs.all (fun (_, t, _) => (legOf legs t).isSome) then
          let cands ← outs.toList.mapM fun (_, t, r) =>
            liftC ((ops0 sig).comp default r ((legOf legs t).getD .id))
          match cands with
          | l :: ls =>
            if ls.all (· == l) then legs := legs.set! c (some l) else throw .labelInconsistency
          | [] => pure ()
  let out ← (Array.range N).mapM fun i => match legOf legs i with
    | some r => pure r
    | none => throw .notConnected
  return (apex, out)

/-! ## Successor levels -/

/-- The dense cone bodies of a rewrite out of `x`, one per target singular height. -/
def bodiesOf {n : Nat} (x : Diag (n + 1)) (r : Rew (n + 1)) : CM (List (ConeBody (Rew n))) :=
  match segsOf 0 (Diag.cospans x).length (show List (Cone (Rew n)) from r) with
  | some s => pure (expandSegs (Rew.id n) (Diag.cospans x) s)
  | none => throw (.invalid "rewrite cones out of range")

/-- The singular map of a rewrite out of `x`: the target height of each source height. -/
def singMap {n : Nat} (x : Diag (n + 1)) (r : Rew (n + 1)) : CM (List Nat) :=
  (bodiesMap 0 ·) <$> bodiesOf x r

/-- The singular ordinal diagram of a graph of codes (RV step 1: `J → Z_C → Δ`). -/
def deltaOf {n : Nat} (G : CGraph (Diag (n + 1)) (Rew (n + 1))) : CM DDiag := do
  let sizes := G.nodes.toList.map fun x => (Diag.cospans x).length
  let arrows ← G.edges.toList.mapM fun (x, y, r) => do
    let dx ← getE G.nodes x "edge source"
    let f ← singMap dx r
    pure (x, y, f)
  pure { sizes, arrows }

/-- The singular ordinal diagram of a graph of codes with its bias: when some node has a bias,
the precedence edges of `DDiag.biasPrec` (sinks: the nodes with no outgoing edge). -/
def biasedDelta {n : Nat} (G : CGraph (Diag (n + 1)) (Rew (n + 1))) : CM DDiag := do
  let D ← deltaOf G
  if G.tags.any (·.isSome) then
    let sink (x : Nat) : Bool := !(G.edges.any fun (s, _, _) => s == x)
    match D.biasPrec (fun x => G.tags.getD x none) sink with
    | some p => pure { D with prec := p }
    | none => throw .biasAmbiguous
  else pure D

/-- The Wraith dual of a singular map given as values: `reg i = #{j | f j < i}`, `i ≤ m`. -/
def regOf (f : List Nat) (m : Nat) : List Nat :=
  (List.range (m + 1)).map fun i => (f.filter (· < i)).length

/-- Edges of the explosion of a graph of `(n+1)`-codes, on global slice ids. -/
def explodeEdges {n : Nat} (G : CGraph (Diag (n + 1)) (Rew (n + 1)))
    (off : Array Nat) (bods : Array (List (ConeBody (Rew n)))) :
    CM (Array (Nat × Nat × Rew n)) := do
  let mut out : Array (Nat × Nat × Rew n) := #[]
  -- internal edges: the legs of every cospan
  for x in [0:G.nodes.size] do
    let d ← getE G.nodes x "node"
    let o ← getE off x "offset"
    for (c, i) in (Diag.cospans d).zipIdx do
      out := out.push (o + 2 * i, o + 2 * i + 1, c.fwd)
      out := out.push (o + 2 * i + 2, o + 2 * i + 1, c.bwd)
  -- external edges: the components of every edge rewrite
  for (e, ei) in G.edges.toList.zipIdx do
    let (x, y, _) := e
    let ox ← getE off x "offset"
    let oy ← getE off y "offset"
    let bs ← getE bods ei "bodies"
    let mut pos := 0
    for (b, t) in bs.zipIdx do
      let L := b.source.length
      out := out.push (ox + 2 * pos, oy + 2 * t, Rew.id n)
      for (w, q) in b.reg.zipIdx do
        out := out.push (ox + 2 * (pos + q), oy + 2 * t + 1, w)
      for (w, u) in b.sing.zipIdx do
        out := out.push (ox + 2 * (pos + u) + 1, oy + 2 * t + 1, w)
      pos := pos + L
    out := out.push (ox + 2 * pos, oy + 2 * bs.length, Rew.id n)
  return out

/-- Successor level of the colimit, given the colimit one level down. -/
def colimitSucc (n : Nat) (rec : CGraph (Diag n) (Rew n) → CM (Diag n × Array (Rew n)))
    (G : CGraph (Diag (n + 1)) (Rew (n + 1))) : CM (Diag (n + 1) × Array (Rew (n + 1))) := do
  if G.nodes.isEmpty then throw (.invalid "empty colimit diagram")
  -- slices, sizes, offsets
  let sls ← G.nodes.mapM fun x => liftC (Diag.slices sig x)
  let sizes := G.nodes.map fun x => (Diag.cospans x).length
  let off := (sizes.foldl (fun (acc : Array Nat × Nat) k => (acc.1.push acc.2, acc.2 + 2 * k + 1))
    (#[], 0)).1
  let bods ← G.edges.mapM fun (x, _, r) => do bodiesOf (← getE G.nodes x "edge source") r
  -- (1) the singular ordinal constraints (with the precedence of a bias)
  let D ← biasedDelta G
  let (m, c) ← match D.solve with
    | .colim m c => pure (m, c)
    | .noColim a b Sa Sb => throw (.noDeltaColimit D a b Sa Sb)
    | .unknown => throw .deltaUnknown
  if m = 0 then
    -- every node is an identity diagram; the colimit is the common source
    let x ← getE G.nodes 0 "node"
    return (Diag.identity (Diag.src x), G.nodes.map fun _ => Rew.id (n + 1))
  -- (2) dual regular maps
  let regs : Array (List Nat) := (Array.range G.nodes.size).map fun x => regOf (c.getD x []) m
  let X ← explodeEdges G off bods
  let total := sls.foldl (fun s l => s + l.length) 0
  let allSlices : Array (Diag n) := sls.foldl (fun acc l => acc ++ l.toArray) #[]
  -- (3) one subproblem per colimit height
  let mut cones : Array (Cospan (Rew n)) := #[]
  let mut subs : Array (Array (Option Nat) × Array (Rew n)) := #[]
  for k in [0:m] do
    let mut loc : Array (Option Nat) := Array.replicate total none
    let mut nodes : Array (Diag n) := #[]
    let mut tags : Array (Option Bias) := #[]
    let mut coords : Array (List Nat) := #[]
    for x in [0:G.nodes.size] do
      let r := regs.getD x []
      let a := r.getD k 0
      let b := r.getD (k + 1) 0
      let o := off.getD x 0
      -- only the bias `same` is passed down (homotopy-rs: the restriction keeps `Bias::Same`)
      let tag : Option Bias := if G.tags.getD x none == some .same then some .same else none
      for h in [2 * a:2 * b + 1] do
        loc := loc.set! (o + h) (some nodes.size)
        nodes := nodes.push (allSlices.getD (o + h) default)
        tags := tags.push tag
        coords := coords.push (G.coords.getD x [] ++ [h])
    let edges := X.filterMap fun (s, t, w) => match loc[s]?.join, loc[t]?.join with
      | some s', some t' => some (s', t', w)
      | _, _ => none
    let (_, legs) ← rec { nodes, edges, tags := if tags.any (·.isSome) then tags else #[], coords }
    -- (4) the height-`k` cospan, from a node with a non-empty fibre
    let pick := (List.range G.nodes.size).find? fun x =>
      let r := regs.getD x []
      decide (r.getD k 0 < r.getD (k + 1) 0)
    let some x := pick | throw (.invalid "empty colimit height")
    let r := regs.getD x []
    let o := off.getD x 0
    let fwd ← getE legs ((loc[o + 2 * r.getD k 0]?.join).getD 0) "leg"
    let bwd ← getE legs ((loc[o + 2 * r.getD (k + 1) 0]?.join).getD 0) "leg"
    cones := cones.push ⟨fwd, bwd⟩
    subs := subs.push (loc, legs)
  -- (5) assemble the apex and the legs
  let x0 := ((List.range G.nodes.size).find? fun x =>
    let r := regs.getD x []
    decide (r.getD 0 0 < r.getD 1 0)).getD 0
  let src := (sls.getD x0 []).headD default
  let apex : Diag (n + 1) := Diag.mk src cones.toList
  let legs ← (Array.range G.nodes.size).mapM fun x => do
    let d ← getE G.nodes x "node"
    let r := regs.getD x []
    let o := off.getD x 0
    let bodies ← (List.range m).mapM fun k => do
      let (loc, legs) ← getE subs k "subproblem"
      let leg (h : Nat) : CM (Rew n) := getE legs ((loc[o + h]?.join).getD 0) "leg"
      let a := r.getD k 0
      let b := r.getD (k + 1) 0
      let reg ← (List.range (b - a + 1)).mapM fun q => leg (2 * (a + q))
      let sing ← (List.range (b - a)).mapM fun u => leg (2 * (a + u) + 1)
      let tgt ← getE cones k "cospan"
      if a = b ∧ tgt.fwd ≠ tgt.bwd then throw (.emptyFibre k)
      pure ({ source := ((Diag.cospans d).drop a).take (b - a), target := tgt, reg, sing } :
        ConeBody (Rew n))
    pure (show Rew (n + 1) from denseToSparse (Rew.id n) bodies)
  return (apex, legs)

/-- **The colimit of a graph of codes** (proposer; see the module docstring). -/
def colimit : (n : Nat) → CGraph (Diag n) (Rew n) → CM (Diag n × Array (Rew n))
  | 0, G => colimit0 sig G
  | n + 1, G => colimitSucc sig n (colimit n) G

/-! ## Contraction -/

/-- The contraction diagram of cospans `i … i+len-1`: slices `R_i … R_{i+len}` in interleaved
order and the legs between them.  A bias `b` (two cospans only, homotopy-rs `contract_base`
with `step = 1`) tags the singular slices: `S_i` with `b.flip` and `S_{i+1}` with `b`, so
`b = higher` puts the components of `S_i` above those of `S_{i+1}` where they are unordered. -/
def contractGraph {n : Nat} (d : Diag (n + 1)) (i len : Nat) (bias : Option Bias := none) :
    CM (CGraph (Diag n) (Rew n)) := do
  let cs := Diag.cospans d
  if len < 2 ∨ cs.length < i + len then throw .outOfBounds
  let sl ← liftC (Diag.slices sig d)
  let nodes := ((sl.drop (2 * i)).take (2 * len + 1)).toArray
  let edges := (((cs.drop i).take len).zipIdx.flatMap fun (c, j) =>
    [(2 * j, 2 * j + 1, c.fwd), (2 * j + 2, 2 * j + 1, c.bwd)]).toArray
  let coords := (Array.range nodes.size).map fun j => [j]
  match bias with
  | none => pure { nodes, edges, coords }
  | some b =>
    if len ≠ 2 then throw .biasArity
    pure { nodes, edges, coords, tags := #[none, some b.flip, none, some b, none] }

/-- **Contract cospans `i … i+len-1`**: the contraction rewrite out of `d` (one cone), with an
optional bias. -/
def contractBase {n : Nat} (d : Diag (n + 1)) (i len : Nat) (bias : Option Bias := none) :
    CM (Rew (n + 1)) := do
  let G ← contractGraph sig d i len bias
  let (_, legs) ← colimit sig n G
  let leg (h : Nat) : CM (Rew n) := getE legs h "leg"
  let reg ← (List.range (len + 1)).mapM fun q => leg (2 * q)
  let sing ← (List.range len).mapM fun u => leg (2 * u + 1)
  let tgt : Cospan (Rew n) := ⟨← leg 0, ← leg (2 * len)⟩
  pure (show Rew (n + 1) from
    [⟨i, { source := ((Diag.cospans d).drop i).take len, target := tgt, reg, sing }⟩])

/-- Contract inside the slice at `path` (outermost height first), then cospans `i … i+len-1`
of that slice.  Through a regular slice the contraction is inserted as a unit cone; through a
singular slice the legs of its cospan are composed with it. -/
def contractInB (bias : Option Bias) :
    (n : Nat) → Diag (n + 1) → List Height → Nat → Nat → CM (Rew (n + 1))
  | _, d, [], i, len => contractBase sig d i len bias
  | 0, _, _ :: _, _, _ => throw .outOfBounds
  | n + 1, d, h :: rest, i, len => do
    let sl ← liftC (Diag.slices sig d)
    let some s := sl[h.toNat]? | throw .outOfBounds
    let cb ← contractInB bias n s rest i len
    match h with
    | .regular j =>
      pure (show Rew (n + 2) from
        [⟨j, { source := [], target := ⟨cb, cb⟩, reg := [cb], sing := [] }⟩])
    | .singular j =>
      let some c := (Diag.cospans d)[j]? | throw .outOfBounds
      let some rp := sl[2 * j]? | throw .outOfBounds
      let some rn := sl[2 * j + 2]? | throw .outOfBounds
      let fwd ← liftC (Rew.comp sig rp c.fwd cb)
      let bwd ← liftC (Rew.comp sig rn c.bwd cb)
      pure (show Rew (n + 2) from
        [⟨j, { source := [c], target := ⟨fwd, bwd⟩, reg := [fwd, bwd], sing := [cb] }⟩])

/-- `contractInB` without a bias. -/
def contractIn (n : Nat) (d : Diag (n + 1)) (path : List Height) (i len : Nat) : CM (Rew (n + 1)) :=
  contractInB sig none n d path i len

/-! ## Smoothing (homotopy-rs `contract_base`, the `expand` part)

After a contraction with target cospan `T = ⟨F, B⟩`, homotopy-rs attaches `⟨contract, smooth⟩`
instead of `⟨contract, id⟩`: `smooth : t'' → t'` removes redundant structure from the contracted
target `t'`.  A rewrite is *redundant* when every point it reaches is zero-oriented (an identity
is redundant).

* **coarse**: when `F = B` and `F` is redundant, the cospan is removed (a unit cone);
* **cone-wise**: over each height of the apex, a forward and a backward cone with the same body
  that is redundant are removed together; the rest of the legs form the new cospan.

Like the contraction itself this is a proposal: the move checks `smooth` as an expansion of the
contracted target (`Expand.checkExpand`) and gates the whole move cell. -/

/-- A redundant rewrite (homotopy-rs `Rewrite::is_redundant`): every target point it reaches is
zero-oriented. -/
def redundant : (n : Nat) → Rew n → Bool
  | 0, r => match (show Rew0 from r) with
    | .id => true
    | .step _ b _ => b.ori == .zero
  | n + 1, r => (show List (Cone (Rew n)) from r).all fun c =>
      (c.body.sing ++ c.body.reg).all (redundant n)

/-- Does a rewrite reach a zero-oriented point?  Only an invertible generator has one
(decision 13), so for a directed signature this is always `false`. -/
def reachesZero : (n : Nat) → Rew n → Bool
  | 0, r => match (show Rew0 from r) with
    | .id => false
    | .step _ b _ => b.ori == .zero
  | n + 1, r => (show List (Cone (Rew n)) from r).any fun c =>
      (c.body.sing ++ c.body.reg).any (reachesZero n)

/-- A contraction `w` (one cone) *cancels* when its target cospan reaches a zero-oriented point,
e.g. `α ; α⁻¹` whose apex is `α⁰`.  homotopy-rs always smooths a contraction
(`contract_base`), so it never leaves such a cospan: `α ; α⁻¹` contracts to `id f`, not to the
zero cone `f → α⁰ ← f`, which its typechecker rejects.  The move smooths a cancelling
contraction even without `smooth`. -/
def cancels : (n : Nat) → Rew n → Bool
  | 0, _ => false
  | m + 1, w => match (show List (Cone (Rew m)) from w) with
    | [c] => reachesZero m c.body.target.fwd || reachesZero m c.body.target.bwd
    | _ => false

/-- The target heights of a sparse cone list. -/
def coneTargets {R : Type} (cs : List (Cone R)) : List Nat :=
  (cs.foldl (fun (acc : List Nat × Int) c =>
    (acc.1 ++ [(c.index + acc.2).toNat], acc.2 + 1 - c.body.source.length)) ([], 0)).1

/-- Cone-wise smoothing of the legs `F`, `B` of a cospan: `(F', B', smooth)` with
`F = F' ≫ smooth` and `B = B' ≫ smooth` (when it succeeds). -/
def smoothCones {m : Nat} (F B : Rew (m + 1)) : Rew (m + 1) × Rew (m + 1) × Rew (m + 1) :=
  let _ : DecidableEq (Rew m) := instDecEqRew m
  let fs : List (Cone (Rew m)) := show List (Cone (Rew m)) from F
  let bs : List (Cone (Rew m)) := show List (Cone (Rew m)) from B
  let ft := fs.zip (coneTargets fs)
  let bt := bs.zip (coneTargets bs)
  let hs := ((ft.map (·.2) ++ bt.map (·.2)).mergeSort (· ≤ ·)).eraseDups
  let step := fun (acc : List (Cone (Rew m)) × List (Cone (Rew m)) × List (Cone (Rew m)) × Int)
      (h : Nat) =>
    let (f', b', s, off) := acc
    match (ft.find? (·.2 = h)).map (·.1), (bt.find? (·.2 = h)).map (·.1) with
    | some fc, some bc =>
      if fc.body = bc.body && redundant (m + 1) (show Rew (m + 1) from [fc]) then
        (f', b', s ++ [⟨(h + off).toNat, fc.body⟩], off + fc.body.source.length - 1)
      else (f' ++ [fc], b' ++ [bc], s, off)
    | some fc, none => (f' ++ [fc], b', s, off)
    | none, some bc => (f', b' ++ [bc], s, off)
    | none, none => acc
  let (f', b', s, _) := hs.foldl step ([], [], [], 0)
  (show Rew (m + 1) from f', show Rew (m + 1) from b', show Rew (m + 1) from s)

/-- **The coarse smoothing** of the cospan `T` at height `i` (homotopy-rs `contract_base`, the
`is_redundant` arm, which runs after every contraction): the unit cone over `T` when its legs are
equal and redundant, the identity otherwise.  Below the top of a path homotopy-rs smooths only
coarsely (`contract_in_path` passes `cone_wise_smooth = false`). -/
def coarseSmoothing (n : Nat) (i : Nat) (T : Cospan (Rew n)) : Rew (n + 1) :=
  let _ : DecidableEq (Rew n) := instDecEqRew n
  if T.fwd = T.bwd && redundant n T.fwd then
    show List (Cone (Rew n)) from [⟨i, { source := [], target := T, reg := [T.fwd], sing := [] }⟩]
  else Rew.id (n + 1)

/-- **The smoothing** of the cospan `T` at height `i` of a contracted diagram (homotopy-rs
`contract_base`): a rewrite into it, the identity when nothing is redundant. -/
def smoothing : (n : Nat) → Nat → Cospan (Rew n) → Rew (n + 1)
  | n, i, T =>
    let _ : DecidableEq (Rew n) := instDecEqRew n
    if T.fwd = T.bwd && redundant n T.fwd then coarseSmoothing n i T
    else match n, T with
      | 0, _ => Rew.id 1
      | m + 1, T =>
        let (f', b', s) := smoothCones T.fwd T.bwd
        if (show List (Cone (Rew m)) from s).isEmpty then Rew.id (m + 2)
        else if (show List (Cone (Rew m)) from f').isEmpty && (show List (Cone (Rew m)) from b').isEmpty then
          show List (Cone (Rew (m + 1))) from
            [⟨i, { source := [], target := T, reg := [s], sing := [] }⟩]
        else
          show List (Cone (Rew (m + 1))) from
            [⟨i, { source := [⟨f', b'⟩], target := T, reg := [T.fwd, T.bwd], sing := [s] }⟩]

/-! ## The checker -/

/-- The certificate data of a proposed contraction `w` of cospans `i … i+len-1` of `t`: the
singular ordinal diagram of the contraction graph, the apex's length and the singular maps of
the legs.  Fails unless `w` is one cone at `i` of width `len`. -/
def contractCert {n : Nat} (t : Diag (n + 2)) (i len : Nat) (w : Rew (n + 2))
    (bias : Option Bias := none) : CM (DDiag × Nat × List (List Nat)) := do
  match (show List (Cone (Rew (n + 1))) from w) with
  | [cone] =>
    if cone.index ≠ i ∨ cone.body.source.length ≠ len then throw (.invalid "cone shape")
    let G ← contractGraph sig t i len bias
    let D ← biasedDelta G
    let r₀ ← getE G.nodes 0 "slice"
    let apex ← liftC ((ops sig (n + 1)).fwd cone.body.target.fwd r₀)
    let m := (Diag.cospans apex).length
    let legs := (List.range (2 * len + 1)).map fun h =>
      if h % 2 = 0 then cone.body.reg.getD (h / 2) default else cone.body.sing.getD (h / 2) default
    let cs ← (List.range (2 * len + 1)).mapM fun h => do
      singMap (← getE G.nodes h "slice") (legs.getD h default)
    pure (D, m, cs)
  | _ => throw (.invalid "not a single cone")

/-- **The contraction checker**: `w` is a valid rewrite out of `t` (apex, legs and commuting
cocone, by `Rew.check`), and its singular maps are a colimit of the singular ordinal diagram
(with a bias: of that diagram with the bias's precedence edges, `biasedDelta`). -/
def checkContract {n : Nat} (t : Diag (n + 2)) (i len : Nat) (w : Rew (n + 2))
    (bias : Option Bias := none) : Bool :=
  isOk (Rew.check sig w t) &&
  match contractCert sig t i len w bias with
  | .ok (D, m, cs) => D.checkTight m cs
  | .error _ => false

theorem checkContract_sound {n : Nat} {t : Diag (n + 2)} {i len : Nat} {w : Rew (n + 2)}
    {bias : Option Bias}
    (h : checkContract sig t i len w bias = true) :
    (∃ t', Rew.check sig w t = .ok t') ∧
    ∃ D m cs, contractCert sig t i len w bias = .ok (D, m, cs) ∧ D.IsColimit m (DDiag.cfun cs) := by
  unfold checkContract at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · revert h₁; cases Rew.check sig w t <;> simp [isOk]
  · revert h₂
    rcases contractCert sig t i len w bias with _ | ⟨D, m, cs⟩
    · simp
    · intro h₂; exact ⟨D, m, cs, rfl, DDiag.colim_of_tight h₂⟩

/-- Points of a 1-diagram as RV labels. -/
def rvLab (c : Cell0) : RVLab := ⟨c.gen.id, c.gen.dim⟩

/-- The apex of a contraction of a 1-diagram is the unique point of maximal dimension among
the slices of the contraction graph. -/
def uniqueMaxB (S : List RVLab) (g : RVLab) : Bool :=
  decide (g ∈ S) && S.all fun x => decide (x.dim ≤ g.dim) && (!decide (x.dim = g.dim) || decide (x = g))

/-- **The contraction checker for 1-diagrams**: `w` is a valid rewrite out of `t`, and its
apex is the least upper bound of the slices in RV's label order. -/
def checkContract0 (t : Diag 1) (i len : Nat) (w : Rew 1) : Bool :=
  isOk (Rew.check sig w t) &&
  match (show List (Cone (Rew 0)) from w), contractGraph sig t i len with
  | [cone], .ok G =>
    decide (cone.index = i) && decide (cone.body.source.length = len) &&
    match (ops0 sig).fwd cone.body.target.fwd (G.nodes.getD 0 default) with
    | .ok apex => uniqueMaxB (G.nodes.toList.map rvLab) (rvLab apex)
    | .error _ => false
  | _, _ => false

theorem isLUB_of_uniqueMaxB {S : List RVLab} {g : RVLab} (h : uniqueMaxB S g = true) :
    IsLUB {x | x ∈ S} g := by
  simp only [uniqueMaxB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact isLUB_unique_max h.1 (fun x hx => (h.2 x hx).1)
    (fun x hx e => ((h.2 x hx).2.resolve_left (not_not.mpr e)))

theorem checkContract0_sound {t : Diag 1} {i len : Nat} {w : Rew 1}
    (h : checkContract0 sig t i len w = true) :
    (∃ t', Rew.check sig w t = .ok t') ∧
    ∃ G apex, contractGraph sig t i len = .ok G ∧
      IsLUB {x | x ∈ G.nodes.toList.map rvLab} (rvLab apex) := by
  unfold checkContract0 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · revert h₁; cases Rew.check sig w t <;> simp [isOk]
  · revert h₂
    split
    · rename_i cone G _ hG
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      split
      · rename_i apex _
        intro h; exact ⟨G, apex, hG, isLUB_of_uniqueMaxB h.2⟩
      · simp
    · simp

/-- **Proved no-colimit evidence**: the singular ordinal diagram of the contraction graph has
no colimit.  `none` whenever this is not proved (including every other failure). -/
def deltaNoColim? {n : Nat} (t : Diag (n + 2)) (i len : Nat) :
    Option (DDiag × Elem × Elem × List Elem × List Elem) :=
  match contractGraph sig t i len with
  | .ok G => match deltaOf G with
    | .ok D => match D.solve with
      | .noColim a b Sa Sb => if D.checkNoColim a b Sa Sb then some (D, a, b, Sa, Sb) else none
      | _ => none
    | .error _ => none
  | .error _ => none

theorem deltaNoColim?_sound {n : Nat} {t : Diag (n + 2)} {i len : Nat} {D : DDiag} {a b : Elem}
    {Sa Sb : List Elem} (h : deltaNoColim? sig t i len = some (D, a, b, Sa, Sb)) :
    ∃ G, contractGraph sig t i len = .ok G ∧ deltaOf G = .ok D ∧ ¬ ∃ m c, D.IsColimit m c := by
  unfold deltaNoColim? at h
  split at h
  · rename_i G hG
    split at h
    · rename_i D' hD
      split at h
      · split at h
        · cases h
          exact ⟨G, hG, hD, DDiag.noColim_of_cert (by assumption)⟩
        · cases h
      · cases h
    · cases h
  · cases h

end Diagram.Internal.Contract
