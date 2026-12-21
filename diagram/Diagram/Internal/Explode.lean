module

public import Diagram.Core.Check

/-!
# Diagram.Internal.Explode — points and incidences of a code

The *explosion* of an `n`-diagram lists every point (a coordinate vector, one raw
`Height` per dimension, outermost first, with its `Cell0`) and every incidence between
points, in every direction, together with its `Rew0` component.  Incidences come from

* the legs of every cospan at every level (`R i → S i ← R (i+1)` along that level's axis),
* the components of a rewrite (`pointMap`): a singular height of the domain goes to the
  target singular height of its cone (or of its `keep` segment), an interior regular height
  of a cone goes to the cone's singular height by its regular witness, and the regular
  heights bounding a segment go to the codomain's regular heights by identities (rewrites
  are globular: regular components are identities).

Identity components are recorded as `Rew0.id` edges.  K1 uses them to compute the strata of
a generator boundary (`Diagram.Internal.Presentation`).  This is the *open* explosion of the
code: boundary regular heights are included, nothing is collapsed.

Lean/Std only, structurally recursive, kernel-reducible.
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core

/-- A point of an explosion. -/
structure Pt where
  coord : List Height
  cell : Cell0
  deriving DecidableEq, Repr

/-- An incidence of an explosion, `src → tgt`, with its 0-rewrite component. -/
structure Edge where
  src : List Height
  tgt : List Height
  rew : Rew0
  deriving DecidableEq, Repr

/-- Prefix both endpoints of an edge. -/
def Edge.pre (h h' : Height) (e : Edge) : Edge := ⟨h :: e.src, h' :: e.tgt, e.rew⟩

/-- Identity edges `h :: c → h' :: c` on all points `c` of a slice. -/
def idEdges (h h' : Height) (ps : List Pt) : List Edge :=
  ps.map fun p => ⟨h :: p.coord, h' :: p.coord, .id⟩

section

variable (sig : Signature)

/-- Prefix the points of each slice by its interleaved height. -/
def prefixPoints {D : Type} (f : D → Except CoreError (List Pt)) :
    Nat → List D → Except CoreError (List Pt)
  | _, [] => pure []
  | p, x :: xs => do
    let a ← f x
    let b ← prefixPoints f (p + 1) xs
    pure (a.map (fun q => ⟨Height.ofNat p :: q.coord, q.cell⟩) ++ b)

/-- All points of an `n`-diagram. -/
def points : (n : Nat) → Diag n → Except CoreError (List Pt)
  | 0, d => pure [⟨[], d⟩]
  | n + 1, d => do
    let sl ← Diag.slices sig d
    prefixPoints (points n) 0 sl

/-- Edges of the components of a rewrite, walking its segments.  `p` is the source and `t`
the target singular position.  `pm` explodes a lower rewrite out of a lower diagram and
`pts` lists the points of a lower diagram. -/
def segEdges {D R : Type} (dim : Nat) (pm : R → D → Except CoreError (List Edge))
    (pts : D → Except CoreError (List Pt)) (sl : List D) :
    Nat → Nat → List (Seg R) → Except CoreError (List Edge)
  | _, _, [] => pure []
  | p, t, .keep :: ss => do
    let ps ← pts (← nthE dim sl (2 * p + 1))
    let pr ← pts (← nthE dim sl (2 * p + 2))
    let rest ← segEdges dim pm pts sl (p + 1) (t + 1) ss
    pure (idEdges (.singular p) (.singular t) ps ++
      idEdges (.regular (p + 1)) (.regular (t + 1)) pr ++ rest)
  | p, t, .cone b :: ss => do
    let m := b.source.length
    let se ← witnessEdges pm sl (fun u => 2 * (p + u) + 1) (fun u => .singular (p + u)) t 0 b.sing
    let re ← witnessEdges pm sl (fun q => 2 * (p + q)) (fun q => .regular (p + q)) t 0 b.reg
    let pr ← pts (← nthE dim sl (2 * (p + m)))
    let rest ← segEdges dim pm pts sl (p + m) (t + 1) ss
    pure (se ++ re ++ idEdges (.regular (p + m)) (.regular (t + 1)) pr ++ rest)
where
  /-- Edges of a list of witnesses into the target singular height `t`. -/
  witnessEdges (pm : R → D → Except CoreError (List Edge)) (sl : List D) (pos : Nat → Nat)
      (hgt : Nat → Height) (t : Nat) : Nat → List R → Except CoreError (List Edge)
    | _, [] => pure []
    | u, w :: ws => do
      let es ← pm w (← nthE dim sl (pos u))
      let rest ← witnessEdges pm sl pos hgt t (u + 1) ws
      pure (es.map (Edge.pre (hgt u) (.singular t)) ++ rest)

/-- The components of an `n`-rewrite out of `d`, as edges from points of `d` to points of
its codomain (coordinates relative to the two diagrams). -/
def pointMap : (n : Nat) → Rew n → Diag n → Except CoreError (List Edge)
  | 0, r, _ => pure [⟨[], [], r⟩]
  | n + 1, r, d => do
    let d' : DiagN (Diag n) (Rew n) := d
    let r' : List (Cone (Rew n)) := r
    let sl ← slicesAux (ops sig n) d'.source d'.cospans
    let segs ← match segsOf 0 d'.cospans.length r' with
      | some s => pure s
      | none => raise (n + 1) .decode
    let p0 ← points sig n (← nthE (n + 1) sl 0)
    let rest ← segEdges (n + 1) (pointMap n) (points sig n) sl 0 0 segs
    pure (idEdges (.regular 0) (.regular 0) p0 ++ rest)

/-- Edges of the legs of the cospans of a diagram, starting at cospan `i`. -/
def legEdges {D R : Type} (dim : Nat) (pm : R → D → Except CoreError (List Edge)) (sl : List D) :
    Nat → List (Cospan R) → Except CoreError (List Edge)
  | _, [] => pure []
  | i, c :: cs => do
    let ef ← pm c.fwd (← nthE dim sl (2 * i))
    let eb ← pm c.bwd (← nthE dim sl (2 * i + 2))
    let rest ← legEdges dim pm sl (i + 1) cs
    pure (ef.map (Edge.pre (.regular i) (.singular i)) ++
      eb.map (Edge.pre (.regular (i + 1)) (.singular i)) ++ rest)

/-- Prefix the edges of each slice by its interleaved height. -/
def prefixEdges {D : Type} (f : D → Except CoreError (List Edge)) :
    Nat → List D → Except CoreError (List Edge)
  | _, [] => pure []
  | p, x :: xs => do
    let a ← f x
    let b ← prefixEdges f (p + 1) xs
    pure (a.map (Edge.pre (Height.ofNat p) (Height.ofNat p)) ++ b)

/-- All edges of an `n`-diagram: inside every slice, and along every level's legs. -/
def edges : (n : Nat) → Diag n → Except CoreError (List Edge)
  | 0, _ => pure []
  | n + 1, d => do
    let d' : DiagN (Diag n) (Rew n) := d
    let sl ← slicesAux (ops sig n) d'.source d'.cospans
    let inner ← prefixEdges (edges n) 0 sl
    let legs ← legEdges (n + 1) (pointMap sig n) sl 0 d'.cospans
    pure (inner ++ legs)

end

end Diagram.Internal
