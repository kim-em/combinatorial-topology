module

public meta import Diagram.Conventional.PermBraid
public import Diagram.Conventional.PermBraid
public meta import Diagram.Theory.Decide.Braid
public import Diagram.Theory.Decide.Braid
public meta import Diagram.Theory.Decide.PlanarFast
public import Diagram.Theory.Decide.PlanarFast

/-!
# Deciding planar and positive-braid equality of layered diagrams (PLAN §7.2 N5)

`planarDecide lhs rhs` reads both sides as layered diagrams (`reify`) and then as syntactic
diagrams of `Diagram.Decide.Planar` (atoms identified up to reducible defeq; a layer is its
offset and its atom).  It searches the interchange class of the left side breadth first:

* if the right side is in it, the path of interchanges is replayed as `exchangeLayers` steps
  and closed by `proveCoherent`, so the proof is an ordinary kernel-checked term;
* if the class is exhausted without it, the proved checker `Planar.refutes` confirms the search
  (`Planar.not_equiv_of_refutes`): the two sides are **not equal in the free monoidal category
  on their atoms**.  This refutes planar equivalence, not the Lean equation, which may hold by
  relations between the atoms;
* if the class has more than `classCap` diagrams, the answer is inconclusive.

Before the class search, the polynomial checks of `Diagram.Decide.PlanarFast` run: equal bubble
forms (`Planar.bubblePath`; both sides are then put in that form by `exchangeNormalize`, which
takes the same interchanges, a block at a time) prove the goal, and
different readings in the free symmetric monoidal category (`Planar.refutesSym`) refute it.  The
class search is only needed when neither applies, which in the bounded corpus of
`Tests/Decide/PlanarFast.lean` happens only when the diagram has both an atom with no inputs and
an atom with no outputs.

`braidDecide` first expands crossings of compound strands (`expandAll`), then treats every
crossing of single strands of the majority sign as the crossing atom of `Diagram.Decide.Braid`,
adding Yang–Baxter moves (`ybRule`, `rewriteBlock`).  It is complete when both sides are pure
braids of one sign (the positive braid monoid); otherwise a negative answer is inconclusive.
Braids of single strands with crossings of both signs are decided by `decideBraidWords`
(`Diagram.Conventional.BraidDecide`), which `decide braided` tries first.

`planarNormalize e` rewrites `e` to the least diagram of its class (`Planar.key` order), the
canonical form of `Planar.nf`, falling back to the bubble form `exchangeNormalize` for a class
above the cap.
-/

public meta section

namespace Diagram.Conventional

open Lean Meta
open Diagram.Decide
open Diagram.Tactic.MathlibCompat (objWires)

/-- The largest interchange class searched. -/
def classCap : Nat := 2000

/-- Syntactic atoms: the expressions and their arities. -/
structure SynAtoms where
  atoms : Array Expr := #[]
  ar : Array (Nat × Nat) := #[]
  /-- The number of reserved atoms (the crossing, in braided mode), never matched. -/
  reserved : Nat := 0

/-- The atoms of braided mode: atom `0` is the crossing. -/
def SynAtoms.braided : SynAtoms := { atoms := #[mkConst `crossing], ar := #[(2, 2)], reserved := 1 }

/-- The index of an atom, adding it if new. -/
def SynAtoms.index (s : SynAtoms) (ℓ : Layer) : MetaM (SynAtoms × Nat) := do
  for h : i in [s.reserved:s.atoms.size] do
    if ← withNewMCtxDepth (withReducible (isDefEq s.atoms[i] ℓ.atom)) then return (s, i)
  return ({ s with atoms := s.atoms.push ℓ.atom, ar := s.ar.push (ℓ.src.length, ℓ.tgt.length) },
    s.atoms.size)

/-- The arity function of `Diagram.Decide.Planar`. -/
def SynAtoms.arF (s : SynAtoms) : Nat → Nat × Nat := fun i => s.ar.getD i (0, 0)

/-- The syntactic diagram of a layered diagram.  With `cross? = some sign`, every crossing of
single strands of that sign is atom `0`. -/
def synOf (s : SynAtoms) (D : LDiagram) (cross? : Option Bool := none) :
    MetaM (SynAtoms × List Decide.Planar.Layer) := do
  let mut s := s
  let mut out := #[]
  for ℓ in D.layers do
    let mut idx? : Option Nat := none
    if let some sign := cross? then
      if let some c ← crossing? ℓ.atom then
        if c.inv == sign && (← objWires c.A).length == 1 && (← objWires c.B).length == 1 then
          idx? := some 0
    let idx ← match idx? with
      | some i => pure i
      | none => do let (s', i) ← s.index ℓ; s := s'; pure i
    out := out.push (ℓ.left.length, idx)
  return (s, out.toList)

/-- A labelled move: an interchange of layers `i, i+1` (1-based) with the lower atom passing
left or right, or a Yang–Baxter move on layers `i..i+2` from the pattern `k, k+1, k` (`up`). -/
inductive PMove where
  | ex (i : Nat) (left : Bool)
  | yb (i : Nat) (up : Bool)
  deriving Inhabited, Repr

/-- The Yang–Baxter moves of `Braid.yb`, labelled. -/
def ybMoves (X : Nat) : Nat → List Decide.Planar.Layer → List (PMove × List Decide.Planar.Layer)
  | i, x :: y :: z :: rest =>
    let here :=
      if x.2 = X ∧ y.2 = X ∧ z.2 = X ∧ z.1 = x.1 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) then
        [(.yb i (y.1 = x.1 + 1), (y.1, X) :: (x.1, X) :: (y.1, X) :: rest)]
      else []
    here ++ (ybMoves X (i + 1) (y :: z :: rest)).map fun (m, w) => (m, x :: w)
  | _, _ => []

/-- All labelled moves (`braid? = some X`: with Yang–Baxter on atom `X`). -/
def pmoves (ar : Nat → Nat × Nat) (braid? : Option Nat) (l : List Decide.Planar.Layer) :
    List (PMove × List Decide.Planar.Layer) :=
  (Decide.Planar.moves ar 1 l).map (fun (i, c, z) => (.ex i c, z)) ++
    match braid? with
    | some X => ybMoves X 1 l
    | none => []

/-- The result of a class search. -/
structure ClassSearch where
  /-- The explored diagrams, in order of discovery. -/
  seen : Array (List Decide.Planar.Layer)
  /-- The parent of each explored diagram, and the move from it. -/
  parent : Std.HashMap (List Decide.Planar.Layer) (List Decide.Planar.Layer × PMove)
  /-- Whether the class was exhausted (not cut off at `classCap`). -/
  complete : Bool

/-- Breadth-first search of the class of `D`, stopping early at `stop`. -/
def searchClass (ar : Nat → Nat × Nat) (braid? : Option Nat) (D : List Decide.Planar.Layer)
    (stop : List Decide.Planar.Layer → Bool := fun _ => false) : ClassSearch := Id.run do
  let mut seen : Array (List Decide.Planar.Layer) := #[D]
  let mut parent : Std.HashMap (List Decide.Planar.Layer) (List Decide.Planar.Layer × PMove) := {}
  let mut visited : Std.HashSet (List Decide.Planar.Layer) := Std.HashSet.emptyWithCapacity.insert D
  let mut k := 0
  if stop D then return { seen, parent, complete := false }
  while k < seen.size do
    let x := seen[k]!
    k := k + 1
    for (m, y) in pmoves ar braid? x do
      unless visited.contains y do
        visited := visited.insert y
        parent := parent.insert y (x, m)
        seen := seen.push y
        if stop y then return { seen, parent, complete := false }
        if seen.size > classCap then return { seen, parent, complete := false }
  return { seen, parent, complete := true }

/-- The moves from the start of the search to `E` (which was found). -/
def ClassSearch.path (s : ClassSearch) (E : List Decide.Planar.Layer) : List PMove := Id.run do
  let mut out := []
  let mut cur := E
  for _ in [0:s.seen.size] do
    match s.parent.get? cur with
    | some (p, m) => out := m :: out; cur := p
    | none => break
  return out

/-- Replay moves on `e`, returning `(e', proof of e = e')`. -/
def replayMoves (e : Expr) (ms : List PMove) : MetaM (Expr × Expr) := do
  let mut cur := e
  let mut pf ← mkEqRefl e
  for m in ms do
    let (c, p) ← match m with
      | .ex i left => exchangeLayers cur i (some left)
      | .yb i up => do rewriteBlock cur i (i + 2) (← ybRule (← reify cur) i up)
    cur := c
    pf ← mkEqTrans pf p
  return (cur, pf)

/-- The outcome of a decision. -/
inductive Decision where
  /-- A proof of `lhs = rhs`. -/
  | equal (pf : Expr)
  /-- Not equivalent, with the explanation of the fragment in which this is a refutation. -/
  | refuted (why : MessageData)
  /-- No conclusion. -/
  | inconclusive (why : MessageData)

/-- Decide `lhs = rhs` up to coherence and interchange (`braid? = none`), or also the braid
relations of crossings of sign `s` (`braid? = some s`). -/
def decideLayered (lhs rhs : Expr) (braid? : Option Bool := none) : MetaM Decision := do
  let ((l, pl), (r, pr)) ← match braid? with
    | some _ => pure (← expandAll lhs, ← expandAll rhs)
    | none => pure ((lhs, ← mkEqRefl lhs), (rhs, ← mkEqRefl rhs))
  let Dl ← reify l
  let Dr ← reify r
  -- Atom `0` is reserved for the crossing in braided mode.
  let s₀ : SynAtoms := if braid?.isSome then .braided else {}
  let (s, wl) ← synOf s₀ Dl braid?
  let (s, wr) ← synOf s Dr braid?
  let ar := s.arF
  let X? := braid?.map fun _ => 0
  if braid?.isNone && wl != wr then
    -- the polynomial checks of `Diagram.Decide.Planar.fastDec` first
    let fuel := wl.length * wl.length + 1
    if let (some (_, nl), some (_, nr)) :=
        (Planar.bubblePath ar fuel wl, Planar.bubblePath ar fuel wr) then
      if nl == nr then
        -- `exchangeNormalize` takes the same interchanges (`bubbleRuns`), moving blocks
        let (cl, ql) ← exchangeNormalize l
        let (cr, qr) ← exchangeNormalize r
        let pc ← proveCoherent cl cr
        return .equal (← mkEqTrans (← mkEqTrans ql pc) (← mkEqSymm qr))
    let N := (← objWires Dl.tgt).length
    if Planar.refutesSym ar N wl wr then
      return .refuted m!"the two sides are not equal in the free monoidal category on their \
        {s.atoms.size} atoms: their readings in the free symmetric monoidal category differ \
        (checked by `Diagram.Decide.Planar.not_equiv_of_refutesSym`). Relations between the \
        atoms are not used"
  let srch := searchClass ar X? wl (· == wr)
  if wl == wr || srch.parent.contains wr then
    let (cur, p) ← replayMoves l (srch.path wr)
    let pc ← proveCoherent cur r
    return .equal (← mkEqTrans (← mkEqTrans (← mkEqTrans pl p) pc) (← mkEqSymm pr))
  unless srch.complete do
    return .inconclusive m!"the class of the left side has more than {classCap} diagrams"
  let S := srch.seen.toList
  let ok := match X? with
    | some X => Braid.refutes ar X S wl wr
    | none => Planar.refutes ar S wl wr
  unless ok do throwError "diagram: internal error: the class certificate was rejected"
  let n := srch.seen.size
  match braid? with
  | none => return .refuted m!"the two sides are not equal in the free monoidal category on \
      their {s.atoms.size} atoms: the class of the left side under interchange has {n} \
      diagram(s) and does not contain the right side (certificate checked by \
      `Diagram.Decide.Planar.not_equiv_of_refutes`). Relations between the atoms are not used"
  | some _ =>
    if wl.all (·.2 == 0) && wr.all (·.2 == 0) then
      return .refuted m!"the two sides are different positive braids: the class of the left \
        side under far commutation and Yang–Baxter has {n} word(s) and does not contain the \
        right side (certificate checked by `Diagram.Decide.Braid.not_equiv_of_refutes`)"
    else
      return .inconclusive m!"the two sides are not equal up to interchange and Yang–Baxter \
        moves ({n} diagram(s) in the class), but they are not braids of single strands, and \
        naturality of crossings, hexagons and cancellation of crossings are not searched"

/-- The sign of the first crossing of single strands in `e` (positive if none). -/
def crossingSign (e : Expr) : MetaM Bool := do
  for ℓ in (← reify e).layers do
    if let some c ← crossing? ℓ.atom then return c.inv
  return false

/-- Renumber the atoms (after the reserved ones) in the structural order `Expr.lt`, so that the
least diagram of a class does not depend on the order in which the atoms were met. -/
def SynAtoms.canonical (s : SynAtoms) (reserved : Nat) (w : List Decide.Planar.Layer) :
    SynAtoms × List Decide.Planar.Layer :=
  let idx := (List.range s.atoms.size).drop reserved |>.toArray
  let sorted := idx.qsort fun i j => Expr.lt s.atoms[i]! s.atoms[j]!
  -- `new[i]` is the new index of atom `i`.
  let new := (List.range s.atoms.size).toArray.map fun i =>
    if i < reserved then i else reserved + (sorted.findIdx? (· == i)).getD 0
  let s' : SynAtoms :=
    { reserved
      atoms := (List.range reserved).toArray.map (s.atoms[·]!) ++ sorted.map (s.atoms[·]!)
      ar := (List.range reserved).toArray.map (s.ar[·]!) ++ sorted.map (s.ar[·]!) }
  (s', w.map fun (p, a) => (p, new[a]!))

/-- Rewrite `e` to the least diagram of its class (the canonical form of `Planar.nf`, or of
`Braid.nf` with `braid = true` after expanding compound crossings), or, above `classCap`, to the
bubble form `exchangeNormalize`.  Returns `(e', proof of e = e')`. -/
def planarNormalize (e : Expr) (braid : Bool := false) : MetaM (Expr × Expr) := do
  let (e₁, p₁) ← if braid then expandAll e else pure (e, ← mkEqRefl e)
  let b? ← if braid then pure (some (← crossingSign e₁)) else pure none
  let D ← reify e₁
  let s₀ : SynAtoms := if braid then .braided else {}
  let (s, w) ← synOf s₀ D b?
  let (s, w) := s.canonical s₀.atoms.size w
  let srch := searchClass s.arF (b?.map fun _ => 0) w
  unless srch.complete do
    let (e₂, p₂) ← exchangeNormalize e₁
    return (e₂, ← mkEqTrans p₁ p₂)
  let best := srch.seen.foldl (fun b x => if Planar.key x < Planar.key b then x else b) w
  let (e₂, p₂) ← replayMoves e₁ (srch.path best)
  return (e₂, ← mkEqTrans p₁ p₂)

/-- Prove `lhs = rhs` by `decideLayered`, failing with its explanation. -/
def provePlanarDecided (lhs rhs : Expr) (braid : Bool := false) : MetaM Expr := do
  let b? ← if braid then pure (some (← crossingSign lhs)) else pure none
  match ← decideLayered lhs rhs b? with
  | .equal pf => return pf
  | .refuted why => throwError "diagram: {why}"
  | .inconclusive why => throwError "diagram: no decision: {why}"

end Diagram.Conventional
