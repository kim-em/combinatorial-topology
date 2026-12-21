module

public import Diagram.Collapse.Graph
public import Diagram.Typing.Decode

/-!
# Diagram.Collapse.Explode — the open explosion of a dense diagram as a graph

H collapses the *fully exploded scaffold* of a diagram (`scaffold.rs:199–391`,
`Diagram::fully_explode`, and the loop in `typecheck.rs:445–459`): repeatedly replace every
`(k+1)`-diagram by its interior slices and every `(k+1)`-rewrite by the induced `k`-rewrites
between slices, until only points and 0-rewrites remain.  Boundary slices are dropped (the
*open* explosion).  This file defines that operation on our dense model (`Level.zz`,
`Diagram.Theory.Shape`), independently of H's sparse cones.

A scaffold over a level `L` (`Scaf L`) is a list of keyed objects and a list of edges between
them labelled by morphisms.  `explode` takes a scaffold over `Z(L)` to one over `L`:

* a node `X` (a zigzag of length `k`) with key `c` becomes the `2k+1` nodes `c ++ [h]`, one per
  height `h`, with the internal edges `rⱼ → sⱼ` (`fwd j`) and `rⱼ₊₁ → sⱼ` (`bwd j`);
* an edge `f : X → Y` (a dense zigzag map) becomes, for every regular height `i` of `Y`, the
  edge `r_{f.reg i} → rᵢ` labelled `f.regC i` (H's sparse identities); and for every singular
  height `i` of `Y`, with fibre `[s, t)` (`s = f.reg i`, `t = f.reg (i+1)`):
  - if the fibre is empty, `r_s → sᵢ` labelled `f.regC i ≫ fwd i` (H's unit slice);
  - otherwise `sⱼ → sᵢ` labelled `f.singC j` for `s ≤ j < t`, `rⱼ → sᵢ` labelled
    `fwd j ≫ f.singC j` for `s ≤ j < t`, and the last flange `r_t → sᵢ` labelled
    `bwd (t-1) ≫ f.singC (t-1)`.

For valid maps these labels are H's cone slices (the ZMap laws `left`, `right` and `inner`
identify the different composites).  `explodeAll n` iterates `n` times, and `graphOf` keeps
the keys and edges as a `Graph` for `Diagram.Collapse.Graph`.
-/

@[expose] public section

namespace Diagram.Collapse

open Diagram.Theory.Shape Diagram.Core Diagram.Typing

/-- A scaffold: keyed objects and labelled edges between them. -/
structure Scaf (L : Level) where
  nodes : List (List Height × L.Obj)
  edges : List (Nat × Nat × L.Mor)

variable {L : Level}

/-- The slice of a zigzag at interleaved height `h` (`2i` regular, `2i+1` singular). -/
def sliceAtH (X : Zigzag L) (h : Fin (2 * X.len + 1)) : L.Obj :=
  if e : h.val % 2 = 0 then X.reg ⟨h.val / 2, by omega⟩ else X.sing ⟨h.val / 2, by omega⟩

/-- The `2k+1` slices of a zigzag, keyed. -/
def sliceNodes (c : List Height) (X : Zigzag L) : List (List Height × L.Obj) :=
  List.ofFn fun h : Fin (2 * X.len + 1) => (c ++ [Height.ofNat h.val], sliceAtH X h)

/-- The internal edges of a zigzag whose slices start at index `o`. -/
def innerEdges (o : Nat) (X : Zigzag L) : List (Nat × Nat × L.Mor) :=
  (List.ofFn fun j : Fin X.len =>
    [(o + 2 * j.val, o + 2 * j.val + 1, X.fwd j), (o + 2 * j.val + 2, o + 2 * j.val + 1, X.bwd j)]).flatten

/-- The edges induced by a zigzag map whose domain slices start at `oa` and codomain slices at
`ob`. -/
def mapEdges (oa ob : Nat) (f : ZMap L) : List (Nat × Nat × L.Mor) :=
  (List.ofFn fun i : Fin (f.cod.len + 1) => (oa + 2 * (f.reg i).val, ob + 2 * i.val, f.regC i)) ++
  (List.ofFn fun i : Fin f.cod.len =>
    let s := (f.reg i.castSucc).val
    let t := (f.reg i.succ).val
    let tgt := ob + 2 * i.val + 1
    if s < t then
      ((List.range (t - s)).filterMap fun k =>
        if h : s + k < f.dom.len then
          some [(oa + 2 * (s + k) + 1, tgt, f.singC ⟨s + k, h⟩),
                (oa + 2 * (s + k), tgt, L.comp (f.dom.fwd ⟨s + k, h⟩) (f.singC ⟨s + k, h⟩))]
        else none).flatten ++
      (if h : t - 1 < f.dom.len then
        [(oa + 2 * t, tgt, L.comp (f.dom.bwd ⟨t - 1, h⟩) (f.singC ⟨t - 1, h⟩))] else [])
    else [(oa + 2 * s, tgt, L.comp (f.regC i.castSucc) (f.cod.fwd i))]).flatten

/-- Start index of each node's slices. -/
def offsets (S : Scaf L.zz) : List Nat :=
  (S.nodes.foldl (fun (acc : List Nat × Nat) x => (acc.1 ++ [acc.2], acc.2 + 2 * x.2.len + 1))
    ([], 0)).1

/-- One explosion step. -/
def explode (S : Scaf L.zz) : Scaf L :=
  let off := offsets S
  { nodes := (S.nodes.map fun x => sliceNodes x.1 x.2).flatten
    edges := ((S.nodes.zip off).map fun (x, o) => innerEdges o x.2).flatten ++
      (S.edges.map fun e => mapEdges (off.getD e.1 0) (off.getD e.2.1 0) e.2.2).flatten }

/-- `n` explosion steps: from `n`-diagrams to points. -/
def explodeAll : (n : Nat) → Scaf (L.iter n) → Scaf L
  | 0, S => S
  | n + 1, S => explodeAll n (explode S)

/-- The scaffold of a single dense `n`-diagram. -/
def Scaf.single {L : Level} (X : L.Obj) : Scaf L := ⟨[([], X)], []⟩

/-- The fully exploded scaffold of a dense `n`-diagram. -/
def explodeD (n : Nat) (X : (L.iter n).Obj) : Scaf L := explodeAll n (Scaf.single X)

/-- The graph of a scaffold (keys and edges). -/
def Scaf.graph (S : Scaf L) : Graph Height L.Mor := ⟨S.nodes.map (·.1), S.edges⟩

/-! ## Over the label level -/

/-- H's edge operations on the label level: the frame label, and eligibility when source and
target have the same generator (`collapse.rs:294`). -/
def labOps : EOps LMor (Option FrameLabel) where
  lab m := m.2.1
  elig m := m.1.gen == m.2.2.gen

/-- The fully exploded graph of a dense diagram over the label level of `sig`. -/
def graphOf (sig : Signature) (n : Nat) (X : (LL sig n).Obj) : Graph Height LMor :=
  (explodeD (L := labLevel sig) n X).graph

/-- The cell at each node of the fully exploded graph. -/
def cellsOf (sig : Signature) (n : Nat) (X : (LL sig n).Obj) : List Cell0 :=
  (explodeD (L := labLevel sig) n X).nodes.map (·.2)

end Diagram.Collapse
