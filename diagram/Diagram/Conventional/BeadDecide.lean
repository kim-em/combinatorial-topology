module

public meta import Diagram.Conventional.BraidDecide
public import Diagram.Conventional.BraidDecide
public meta import Diagram.Theory.Decide.Bead
public import Diagram.Theory.Decide.Bead

/-!
# Deciding braids with beads (PLAN §7.2 N5)

`decideBeaded lhs rhs` applies when, after expanding crossings of compound strands
(`expandAll`), every layer of both sides is a crossing of single strands, of either sign, or a
*bead*: an atom with one input and one output wire.  These are the words of
`Diagram.Decide.Bead`, whose equivalence is equality in the free braided monoidal category on the
beads; atoms are identified up to reducible defeq.

* **Refutation.** `Bead.refutes` compares the braids by Artin's action and the beads carried by
  each strand (`Bead.not_equiv_of_refutes`).
* **Proof.** Every bead is pushed to the top, by naturality of the crossings
  (`braiding_naturality_left`, …, one `rewriteBlock` per crossing passed) and interchange
  (`exchangeLayers`); the beads at the top are then sorted by strand.  Each side becomes `B ≫ T`
  with `B` its braid and `T` the beads of the final strands, strand by strand, which is the same
  for both sides.  The braids are decided by `decideBraidWords` (Garside's method, by
  reflection), and the two sides are joined by coherence.

By `Bead.equiv_iff`, the two sides are equal in the free braided monoidal category on the beads
exactly when their braids are equal in `B_n` and the strands carry the same beads, so the
decision is as complete as the braid decision (see `Diagram.Conventional.BraidDecide`): a
positive answer is a proof, a negative one a checked certificate, and an inconclusive one can
only come from the braids.

`beadNormalize?` (`side normalize braided`) gives the form `B' ≫ T`, with `B'` Garside's normal
form of the braid (`braidNormalize?`).

`decideBraided` and `braidedNormalize`, the entry points of the `braided` profile, try braids,
then braids with beads, then the class search `decideLayered` / `planarNormalize`.
-/

public meta section

namespace Diagram.Conventional

open Lean Meta
open CategoryTheory MonoidalCategory
open Diagram.Decide
open Diagram.Decide.Bead (BL)
open Diagram.Tactic.MathlibCompat (objWires)

/-- The word of a layered diagram whose layers are crossings of single strands or beads (atoms
with one input and one output wire), the beads numbered in `s`. -/
def beadWord? (s : SynAtoms) (D : LDiagram) : MetaM (Option (SynAtoms × List BL)) := do
  let mut s := s
  let mut w := #[]
  for ℓ in D.layers do
    if let some c ← crossing? ℓ.atom then
      unless (← objWires c.A).length == 1 && (← objWires c.B).length == 1 do return none
      w := w.push (.cross ℓ.left.length c.inv)
    else if ℓ.src.length == 1 && ℓ.tgt.length == 1 then
      let (s', i) ← s.index ℓ
      s := s'
      w := w.push (.bead ℓ.left.length i)
    else return none
  return some (s, w.toList)

/-- The state of the push: the expression, the proof from the start, its word. -/
structure PState where
  e : Expr
  pf : Expr
  w : Array BL

/-- Exchange the letters `i, i + 1` (0-based), on disjoint wires. -/
def PState.exch (s : PState) (i : Nat) : MetaM PState := do
  let (e, p) ← exchangeLayers s.e (i + 1)
  return { e, pf := ← mkEqTrans s.pf p, w := (s.w.set! i s.w[i + 1]!).set! (i + 1) s.w[i]! }

/-- The naturality rule for the bead of layer `i` (0-based) below the crossing of layer `i + 1`,
on its left (`right = false`) or right input. -/
def slideRule (D : LDiagram) (i : Nat) (right : Bool) : MetaM Expr := do
  let f := D.layers[i]!.atom
  let some c ← crossing? D.layers[i + 1]!.atom | throwError "diagram: internal error: not a crossing"
  match c.inv, right with
  | false, false => mkAppM ``BraidedCategory.braiding_naturality_left #[f, c.B]
  | false, true => mkAppM ``BraidedCategory.braiding_naturality_right #[c.A, f]
  | true, false => mkAppM ``BraidedCategory.braiding_inv_naturality_left #[f, c.A]
  | true, true => mkAppM ``BraidedCategory.braiding_inv_naturality_right #[c.B, f]

/-- Slide the bead of letter `i` up through the crossing of letter `i + 1`, which touches its
strand. -/
def PState.slide (s : PState) (i : Nat) : MetaM PState := do
  let .bead q a := s.w[i]! | throwError "diagram: internal error: not a bead"
  let .cross p sg := s.w[i + 1]! | throwError "diagram: internal error: not a crossing"
  let right := q == p + 1
  let rule ← slideRule (← reify s.e) i right
  let (e, pr) ← rewriteBlock s.e (i + 1) (i + 2) rule
  let q' := if right then p else p + 1
  return { e, pf := ← mkEqTrans s.pf pr,
           w := (s.w.set! i (.cross p sg)).set! (i + 1) (.bead q' a) }

/-- Push every bead to the top, then sort the beads at the top by strand (stably). -/
def PState.push (s : PState) : MetaM PState := do
  let mut s := s
  let cap := s.w.size * s.w.size + 10
  for _ in [0:cap] do
    let some i := (List.range (s.w.size - 1)).find? fun i =>
        s.w[i]!.isBead && !s.w[i + 1]!.isBead
      | break
    let .bead q _ := s.w[i]! | unreachable!
    let .cross p _ := s.w[i + 1]! | unreachable!
    s ← if q == p || q == p + 1 then s.slide i else s.exch i
  for _ in [0:cap] do
    let some i := (List.range (s.w.size - 1)).find? fun i =>
        s.w[i]!.isBead && s.w[i + 1]!.isBead && s.w[i + 1]!.strand < s.w[i]!.strand
      | break
    s ← s.exch i
  return s

/-- Check that the recorded word is the word of the expression. -/
def PState.check (s : PState) (atoms : SynAtoms) : MetaM Unit := do
  let some (atoms', w) ← beadWord? atoms (← reify s.e)
    | throwError "diagram: internal error: not a braid with beads{indentExpr s.e}"
  unless atoms'.atoms.size == atoms.atoms.size && w == s.w.toList do
    throwError "diagram: internal error: the word {repr s.w} is not the word of{indentExpr s.e}"

/-- `X₁ ⊗ (X₂ ⊗ ⋯)`, or the unit. -/
def tensorOfWires (unit : Expr) : List Expr → MetaM Expr
  | [] => pure unit
  | [x] => pure x
  | x :: xs => do mkAppM ``MonoidalCategoryStruct.tensorObj #[x, ← tensorOfWires unit xs]

/-- A side with its beads at the top: `e = B ≫ T` with `B` the first `k` layers (crossings) and `T`
the rest (beads), through the object `mid`. -/
def splitAt (e mid : Expr) (k : Nat) : MetaM (Expr × Expr × Expr) := do
  let D ← reify e
  let ls ← D.layers.toList.mapM (·.toExpr)
  let B ← glue D.src mid (ls.take k)
  let T ← glue mid D.tgt (ls.drop k)
  let BT ← mkAppM ``CategoryStruct.comp #[B, T]
  return (B, T, ← proveCoherent e BT)

/-- The object between the braid (the first `k` layers) and the beads. -/
def midObject (e : Expr) (k : Nat) : MetaM Expr := do
  let D ← reify e
  let W ← D.boundaryWires k
  let (X, _) ← homEnds e
  let C ← inferType X
  let unit ← mkAppOptM ``MonoidalCategoryStruct.tensorUnit #[C, none, none]
  tensorOfWires unit W

/-- Decide `lhs = rhs` when both sides are braids with beads, with at least one bead (`none`
otherwise). -/
def decideBeaded (lhs rhs : Expr) : MetaM (Option Decision) := do
  let (l, pl) ← expandAll lhs
  let (r, pr) ← expandAll rhs
  let some (atoms, wl) ← beadWord? {} (← reify l) | return none
  let some (atoms, wr) ← beadWord? atoms (← reify r) | return none
  unless wl.any (·.isBead) || wr.any (·.isBead) do return none
  if Bead.refutes wl wr then
    return some <| .refuted m!"the two sides are different braids with beads: their braids act \
      differently on the free group, or a strand carries different beads (checked by \
      `Diagram.Decide.Bead.not_equiv_of_refutes`), so they are not equal in the free braided \
      monoidal category on the beads"
  let sl ← PState.push { e := l, pf := ← mkEqRefl l, w := wl.toArray }
  let sr ← PState.push { e := r, pf := ← mkEqRefl r, w := wr.toArray }
  sl.check atoms; sr.check atoms
  let kl := (sl.w.filter (!·.isBead)).size
  let kr := (sr.w.filter (!·.isBead)).size
  unless sl.w.extract kl sl.w.size == sr.w.extract kr sr.w.size do
    throwError "diagram: internal error: the strands carry the same beads, but the tops differ"
  let mid ← midObject sl.e kl
  let (Bl, T, pL) ← splitAt sl.e mid kl
  let (D, _) ← homEnds sl.e
  let Dr ← reify sr.e
  let lsr ← Dr.layers.toList.mapM (·.toExpr)
  let Br ← glue D mid (lsr.take kr)
  let pR ← proveCoherent (← mkAppM ``CategoryStruct.comp #[Br, T]) sr.e
  let pB ← if kl == 0 && kr == 0 then proveCoherent Bl Br else
    match ← decideBraidWords Bl Br with
    | some (.equal pB) => pure pB
    | some (.inconclusive why) => return some (.inconclusive why)
    | some (.refuted _) | none =>
      throwError "diagram: internal error: the braids of the sides are not decided as braids"
  let ty ← inferType Bl
  let pBT ← withLocalDeclD `B ty fun B => do
    mkCongrArg (← mkLambdaFVars #[B] (← mkAppM ``CategoryStruct.comp #[B, T])) pB
  let pf ← mkEqTrans (← mkEqTrans (← mkEqTrans pl sl.pf) pL) pBT
  let pf ← mkEqTrans (← mkEqTrans pf pR) (← mkEqSymm sr.pf)
  return some (.equal (← mkEqTrans pf (← mkEqSymm pr)))

/-- The canonical form of a braid with beads: `B' ≫ T`, with `T` the beads of the final strands,
strand by strand, and `B'` Garside's normal form of the braid (`braidNormalize?`), displayed in
layers.  Returns `none` if `e` is not a braid with beads, or has no bead. -/
def beadNormalize? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (e₁, p₁) ← expandAll e
  let some (atoms, w) ← beadWord? {} (← reify e₁) | return none
  unless w.any (·.isBead) do return none
  let s ← PState.push { e := e₁, pf := ← mkEqRefl e₁, w := w.toArray }
  s.check atoms
  let k := (s.w.filter (!·.isBead)).size
  let mid ← midObject s.e k
  let (B, T, pS) ← splitAt s.e mid k
  let (B', pB) ← match ← braidNormalize? B (replay := !diagram.braidReflect.get (← getOptions)) with
    | some r => pure r
    | none => pure (B, ← mkEqRefl B)
  let ty ← inferType B
  let pBT ← withLocalDeclD `B ty fun x => do
    mkCongrArg (← mkLambdaFVars #[x] (← mkAppM ``CategoryStruct.comp #[x, T])) pB
  let BT' ← mkAppM ``CategoryStruct.comp #[B', T]
  let D ← reify BT'
  let disp ← glue D.src D.tgt (← D.layers.toList.mapM (·.toExpr))
  let pD ← proveCoherent BT' disp
  let pf ← mkEqTrans (← mkEqTrans (← mkEqTrans (← mkEqTrans p₁ s.pf) pS) pBT) pD
  return some (disp, pf)

/-- Decide `lhs = rhs` in `braided`: braids of single strands by `decideBraidWords`, braids with
beads by `decideBeaded`, otherwise `decideLayered` with the crossings of the sign of the first
one. -/
def decideBraided (lhs rhs : Expr) : MetaM Decision := do
  if let some d ← decideBraidWords lhs rhs then return d
  if let some d ← decideBeaded lhs rhs then return d
  decideLayered lhs rhs (some (← crossingSign lhs))

/-- `side normalize braided`: the canonical form of a braid of single strands
(`braidNormalize?`) or of a braid with beads (`beadNormalize?`), otherwise the least diagram of
its class (`planarNormalize`). -/
def braidedNormalize (e : Expr) : MetaM (Expr × Expr) := do
  if let some r ← braidNormalize? e (replay := !diagram.braidReflect.get (← getOptions)) then
    return r
  if let some r ← beadNormalize? e then return r
  planarNormalize e (braid := true)

end Diagram.Conventional
