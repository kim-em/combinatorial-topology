module

public meta import Diagram.Conventional.BeadDecide
public import Diagram.Conventional.BeadDecide
public meta import Diagram.Theory.Decide.Coupon
public import Diagram.Theory.Decide.Coupon

/-!
# Deciding braided diagrams on atoms of any arity (PLAN §7.2 N5)

`decideCoupons lhs rhs` applies when, after expanding crossings of compound strands and
crossings with the unit (`expandAllU`), every layer of both sides is a crossing of single
strands, of either sign, or an atom with any numbers of input and output wires (a *coupon*:
states, effects, scalars and many-wire atoms included).  These are the words of
`Diagram.Decide.Coupon`, whose equivalence is equality in the free braided monoidal category on
the atoms; atoms are identified up to reducible defeq.

* **Refutation.** `Coupon.refutes` reads both sides in the free symmetric monoidal category, as
  terms on the strands and a log of the atoms without outputs; different readings are different
  string diagrams (`Coupon.not_equiv_of_refutes`).
* **Proof.** Both sides are *pushed* by naturality of the crossings: an atom with one output wire
  passes up through a crossing of its output (a state with no inputs absorbs it), and an atom with
  one input wire passes down through a crossing of its input (an effect absorbs it), with
  interchanges to bring the crossing next to it.  Each slide is one `rewriteBlock` with the
  naturality rule, its bundle crossing expanded into crossings of strands.  The pushed sides are
  then joined by coherence, by interchange, or by the class search with Yang–Baxter moves
  (`decideLayered`).

A positive answer is a proof and a negative one a checked certificate.  When the pushed sides
differ only in their braiding the result is inconclusive.
-/

public meta section

namespace Diagram.Conventional

open Lean Meta
open CategoryTheory MonoidalCategory
open Diagram.Decide
open Diagram.Decide.Coupon (CL)
open Diagram.Tactic.MathlibCompat (objWires)

/-! ## Crossings with the unit -/

/-- The rule removing a crossing with the unit object, if `atom` is one. -/
def unitCrossingRule? (atom : Expr) : MetaM (Option Expr) := do
  let some c ← crossing? atom | return none
  if (← objWires c.A).isEmpty then
    let n := if c.inv then ``braiding_inv_tensorUnit_left else ``braiding_tensorUnit_left
    return some (← mkAppM n #[c.B])
  if (← objWires c.B).isEmpty then
    let n := if c.inv then ``braiding_inv_tensorUnit_right else ``braiding_tensorUnit_right
    return some (← mkAppM n #[c.A])
  return none

/-- `expandAll`, then remove the crossings with the unit, until neither applies.  Returns
`(e', proof of e = e')`. -/
def expandAllU (e : Expr) : MetaM (Expr × Expr) := do
  let mut (cur, pf) ← expandAll e
  for _ in [0:200] do
    let D ← reify cur
    let mut hit? : Option (Nat × Expr) := none
    for h : k in [0:D.layers.size] do
      if let some r ← unitCrossingRule? D.layers[k].atom then
        hit? := some (k + 1, r)
        break
    let some (k, r) := hit? | return (cur, pf)
    let (c, p) ← rewriteBlock cur k k r
    let (c, p') ← expandAll c
    cur := c
    pf ← mkEqTrans (← mkEqTrans pf p) p'
  throwError "diagram: expansion did not terminate"

/-! ## Words -/

/-- The word of a layered diagram whose layers are crossings of single strands or atoms, the
atoms numbered in `s`. -/
def couponWord? (s : SynAtoms) (D : LDiagram) : MetaM (Option (SynAtoms × List CL)) := do
  let mut s := s
  let mut w := #[]
  for ℓ in D.layers do
    if let some c ← crossing? ℓ.atom then
      unless (← objWires c.A).length == 1 && (← objWires c.B).length == 1 do return none
      w := w.push (.cross ℓ.left.length c.inv)
    else
      let (s', i) ← s.index ℓ
      s := s'
      w := w.push (.atom ℓ.left.length i ℓ.src.length ℓ.tgt.length)
  return some (s, w.toList)

/-- Does letter `x` read or write the strand `q` (on its input side, `input = true`, or its
output side)? -/
def touches (x : CL) (q : Nat) (input : Bool) : Bool :=
  let w := if input then x.ins else x.outs
  x.pos ≤ q && q < x.pos + w

/-- The position of strand `q` after (`up = true`) or before letter `x`, which does not touch
it. -/
def across (x : CL) (q : Nat) (up : Bool) : Nat :=
  if q < x.pos then q else if up then q - x.ins + x.outs else q - x.outs + x.ins

/-! ## The push -/

/-- The state of the push: the expression, the proof from the start, its word. -/
structure CState where
  e : Expr
  pf : Expr
  w : Array CL

/-- Re-read the word after a step. -/
def CState.reread (s : CState) (atoms : SynAtoms) (e pf : Expr) : MetaM CState := do
  let some (atoms', w) ← couponWord? atoms (← reify e)
    | throwError "diagram: internal error: not a braided word{indentExpr e}"
  unless atoms'.atoms.size == atoms.atoms.size do
    throwError "diagram: internal error: a step introduced a new atom{indentExpr e}"
  return { e, pf := ← mkEqTrans s.pf pf, w := w.toArray }

/-- Exchange the letters `i, i + 1` (0-based), on disjoint strands. -/
def CState.exch (s : CState) (atoms : SynAtoms) (i : Nat) : MetaM CState := do
  let x := s.w[i]!
  let y := s.w[i + 1]!
  -- `y` right of `x` (or both are possible: keep `exchangeLayers`' default, right).
  let left? := if x.pos + x.outs ≤ y.pos then some false else some true
  let (e, p) ← exchangeLayers s.e (i + 1) left?
  s.reread atoms e p

/-- The naturality rule moving the atom `f` (one output wire) of layer `i` (0-based) up through
the crossing of layer `i + 1`, entering it on its left (`right = false`) or right input. -/
def upRule (D : LDiagram) (i : Nat) (right : Bool) : MetaM Expr := do
  let f := D.layers[i]!.atom
  let some c ← crossing? D.layers[i + 1]!.atom | throwError "diagram: internal error: not a crossing"
  match c.inv, right with
  | false, false => mkAppM ``BraidedCategory.braiding_naturality_left #[f, c.B]
  | false, true => mkAppM ``BraidedCategory.braiding_naturality_right #[c.A, f]
  | true, false => mkAppM ``BraidedCategory.braiding_inv_naturality_left #[f, c.A]
  | true, true => mkAppM ``BraidedCategory.braiding_inv_naturality_right #[c.B, f]

/-- The naturality rule moving the atom `g` (one input wire) of layer `i + 1` (0-based) down
through the crossing of layer `i`, leaving it on its left (`right = false`) or right output. -/
def downRule (D : LDiagram) (i : Nat) (right : Bool) : MetaM Expr := do
  let g := D.layers[i + 1]!.atom
  let some c ← crossing? D.layers[i]!.atom | throwError "diagram: internal error: not a crossing"
  mkEqSymm <| ← match c.inv, right with
    | false, true => mkAppM ``BraidedCategory.braiding_naturality_left #[g, c.B]
    | false, false => mkAppM ``BraidedCategory.braiding_naturality_right #[c.A, g]
    | true, false => mkAppM ``BraidedCategory.braiding_inv_naturality_right #[c.B, g]
    | true, true => mkAppM ``BraidedCategory.braiding_inv_naturality_left #[g, c.A]

/-- A rule `l = r` whose right side has its crossings of compound strands, or with the unit,
expanded. -/
def expandRuleRhs (h : Expr) : MetaM Expr := do
  let some (_, _, r) := (← whnfR (← inferType h)).eq? | throwError "diagram: not an equation"
  let (_, p) ← expandAllU r
  mkEqTrans h p

/-- Slide: the layers `i, i + 1` (0-based) by a naturality rule. -/
def CState.slide (s : CState) (atoms : SynAtoms) (i : Nat) (up right : Bool) : MetaM CState := do
  let D ← reify s.e
  let rule ← if up then upRule D i right else downRule D i right
  let (e, p) ← rewriteBlock s.e (i + 1) (i + 2) (← expandRuleRhs rule)
  let (e, p') ← expandAllU e
  s.reread atoms e (← mkEqTrans p p')

/-- Does the atom move up (one output wire) or down (one input wire, other than one output)? -/
def dirOf : CL → Option Bool
  | .atom _ _ _ 1 => some true
  | .atom _ _ 1 _ => some false
  | .cross .. => none
  | .atom .. => none

/-- The crossing that the atom of letter `i` moves through next: the first letter above it
touching its output strand (up), or below it touching its input strand (down), if that letter is
a crossing.  Returns its index and whether the atom's strand is the crossing's left strand. -/
def target? (w : Array CL) (i : Nat) : Option (Nat × Bool) := Id.run do
  match dirOf w[i]! with
  | some true =>
    let mut q := w[i]!.pos
    for j in [i + 1:w.size] do
      let y := w[j]!
      if touches y q true then
        return match y with
          | .cross c _ => some (j, q == c)
          | _ => none
      q := across y q true
    return none
  | some false =>
    let mut q := w[i]!.pos
    let mut j := i
    while j > 0 do
      j := j - 1
      let y := w[j]!
      if touches y q false then
        return match y with
          | .cross c _ => some (j, q == c)
          | _ => none
      q := across y q false
    return none
  | none => return none

/-- The next push step, if any: `(index, kind)`.  Kinds: `0` exchange letters `i, i + 1`; `1`
slide the atom `i` up through the crossing `i + 1` on its left input; `2` on its right input; `3`
slide the atom `i + 1` down through the crossing `i` from its left output; `4` from its right
output.  An atom is exchanged towards its crossing with the next letter, unless that letter is an
atom moving the same way with a crossing of its own to reach, which goes first. -/
def nextPush (w : Array CL) : Option (Nat × Nat) := Id.run do
  for i in [0:w.size] do
    let some (j, left) := target? w i | continue
    if dirOf w[i]! == some true then
      if j == i + 1 then return some (i, if left then 1 else 2)
      let y := w[i + 1]!
      unless dirOf y == some true && (target? w (i + 1)).isSome do return some (i, 0)
    else
      if j + 1 == i then return some (j, if left then 3 else 4)
      let y := w[i - 1]!
      unless dirOf y == some false && (target? w (i - 1)).isSome do return some (i - 1, 0)
  return none

/-- Push the atoms with one output wire up and the atoms with one input wire down through the
crossings of their strands. -/
def CState.push (s : CState) (atoms : SynAtoms) : MetaM CState := do
  let mut s := s
  let cap := 20 * (s.w.size + 4) * (s.w.size + 4)
  for _ in [0:cap] do
    let some (i, k) := nextPush s.w | return s
    s ← match k with
      | 0 => s.exch atoms i
      | 1 => s.slide atoms i true false
      | 2 => s.slide atoms i true true
      | 3 => s.slide atoms i false false
      | _ => s.slide atoms i false true
  throwError "diagram: the push of the atoms through the crossings did not terminate"

/-! ## The decision -/

/-- Decide `lhs = rhs` when both sides are braided words on atoms of any arity, with at least
one atom that is not a bead (`none` otherwise). -/
def decideCoupons (lhs rhs : Expr) : MetaM (Option Decision) := do
  let (l, pl) ← expandAllU lhs
  let (r, pr) ← expandAllU rhs
  let Dl ← reify l
  let Dr ← reify r
  let some (atoms, wl) ← couponWord? {} Dl | return none
  let some (atoms, wr) ← couponWord? atoms Dr | return none
  let isCoupon : CL → Bool := fun
    | .atom _ _ m k => !(m == 1 && k == 1)
    | .cross .. => false
  unless wl.any isCoupon || wr.any isCoupon do return none
  let N := (← Dl.boundaryWires Dl.layers.size).length
  if Coupon.refutes N wl wr then
    return some <| .refuted m!"the two sides are different string diagrams: read in the free \
      symmetric monoidal category, their strands or their atoms without outputs carry different \
      terms (checked by `Diagram.Decide.Coupon.not_equiv_of_refutes`), so they are not equal in \
      the free braided monoidal category on their {atoms.atoms.size} atoms"
  let sl ← CState.push { e := l, pf := ← mkEqRefl l, w := wl.toArray } atoms
  let sr ← CState.push { e := r, pf := ← mkEqRefl r, w := wr.toArray } atoms
  let join (p : Expr) : MetaM Decision := do
    let pf ← mkEqTrans (← mkEqTrans (← mkEqTrans pl sl.pf) p) (← mkEqSymm sr.pf)
    return .equal (← mkEqTrans pf (← mkEqSymm pr))
  if sl.w == sr.w then
    return some (← join (← proveCoherent sl.e sr.e))
  try
    return some (← join (← proveCoherentModExchange sl.e sr.e))
  catch _ => pure ()
  match ← decideLayered sl.e sr.e (some (← crossingSign sl.e)) with
  | .equal p => return some (← join p)
  | .refuted _ | .inconclusive _ =>
    return some (.inconclusive m!"after pushing the atoms through the crossings by naturality, \
      the two sides are the same string diagram, but their braidings are not matched by \
      interchange and Yang–Baxter moves of one sign; equality of such braidings is not decided")

/-- Decide `lhs = rhs` in `braided`: braids of single strands by `decideBraidWords`, braids with
beads by `decideBeaded`, braided words on atoms of any arity by `decideCoupons`, otherwise
`decideLayered` with the crossings of the sign of the first one. -/
def decideBraided (lhs rhs : Expr) : MetaM Decision := do
  if let some d ← decideBraidWords lhs rhs then return d
  if let some d ← decideBeaded lhs rhs then return d
  let coupons? ← try decideCoupons lhs rhs catch ex =>
    pure (some (.inconclusive m!"pushing the atoms through the crossings failed: \
      {ex.toMessageData}"))
  if let some d := coupons? then
    match d with
    | .equal _ | .refuted _ => return d
    | .inconclusive why =>
      match ← decideLayered lhs rhs (some (← crossingSign lhs)) with
      | .equal p => return .equal p
      | _ => return .inconclusive why
  decideLayered lhs rhs (some (← crossingSign lhs))

/-- The pushed form of a braided word on atoms of any arity, with at least one atom that is not
a bead: the atoms pushed through the crossings (`CState.push`), then the least diagram of its
class under interchange and Yang–Baxter moves (`planarNormalize`).  Returns `none` otherwise. -/
def couponNormalize? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (e₁, p₁) ← expandAllU e
  let some (atoms, w) ← couponWord? {} (← reify e₁) | return none
  unless w.any fun | .atom _ _ m k => !(m == 1 && k == 1) | .cross .. => false do return none
  let s ← CState.push { e := e₁, pf := ← mkEqRefl e₁, w := w.toArray } atoms
  let (e₂, p₂) ← planarNormalize s.e (braid := true)
  return some (e₂, ← mkEqTrans (← mkEqTrans p₁ s.pf) p₂)

/-- `side normalize braided`: the canonical form of a braid of single strands
(`braidNormalize?`) or of a braid with beads (`beadNormalize?`), the pushed form of a braided
word on other atoms (`couponNormalize?`), otherwise the least diagram of its class
(`planarNormalize`). -/
def braidedNormalize (e : Expr) : MetaM (Expr × Expr) := do
  if let some r ← braidNormalize? e (replay := !diagram.braidReflect.get (← getOptions)) then
    return r
  if let some r ← beadNormalize? e then return r
  if let some r ← (try couponNormalize? e catch _ => pure none) then return r
  planarNormalize e (braid := true)

end Diagram.Conventional
