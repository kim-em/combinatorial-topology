module

public meta import Diagram.Conventional.BeadDecide
public import Diagram.Conventional.BeadDecide
public meta import Diagram.Theory.Decide.Coupon
public import Diagram.Theory.Decide.Coupon
public meta import Diagram.Theory.Decide.CouponLink
public import Diagram.Theory.Decide.CouponLink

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
  string diagrams (`Coupon.not_equiv_of_refutes`).  When the string diagrams agree,
  `Coupon.Link.refutes` compares the phases of the crossings in graded modules with the braiding
  of a bicharacter (`Coupon.Link.not_equiv_of_refutes`).  The charges are chosen by `linkCharges`:
  the most general ones under which no atom without outputs receives a nonzero charge.
* **Proof.** Both sides are *pushed* by naturality of the crossings: an atom with one output wire
  passes up through a crossing of its output (a state with no inputs absorbs it), and an atom with
  one input wire passes down through a crossing of its input (an effect absorbs it), with
  interchanges to bring the crossing next to it.  The other atoms move by whole bundles, see
  below.  Each slide is one `rewriteBlock` with the
  naturality rule, its bundle crossing expanded into crossings of strands.  The pushed sides are
  then joined by coherence, or by interchange; or they are sorted by interchange (`CState.sort`:
  atoms below the crossings they do not touch, the left one of two atoms first) and, when the
  sorted sides have the same atoms at the same places, joined braid by braid between the atoms
  (`blockJoin`: Garside's normal form, `decideBraidWords`); or by the class search with
  Yang–Baxter moves (`decideLayered`).

A positive answer is a proof and a negative one a checked certificate.  Otherwise the result is
inconclusive.  The pushed and sorted form is not canonical:

* the other atoms move by whole bundles (`nextBundle`): an atom without outputs and several
  inputs (a pairing) absorbs a strand crossing its input bundle below it, an atom without inputs
  and several outputs (a copairing) one crossing its output bundle above it, and an atom with at
  least two inputs and two outputs trades a crossing of its output bundle above it for one of
  its input bundle below it.  Only bundle crossings that are consecutive letters of one sign
  next to the atom are found, not ones split by other letters or hidden by braid relations;
* the sorting moves atoms past crossings as letters, not up to the braid relations: a crossing
  that commutes with an atom only after a braid relation stays on its side, so braids that
  differ by such a crossing moving past an atom are compared as different braids.  A canonical
  form needs canonical coset representatives for the parabolic subgroups of the braid groups
  between the atoms.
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

/-! ## Charges for the braided reading -/

/-- A basis of the integer solutions `x` of `rows · x = 0`, for vectors of length `P`
(Gauss–Jordan elimination over the rationals, each basis vector scaled to integers). -/
def kernelBasis (rows : Array (Array Int)) (P : Nat) : Array (Array Int) := Id.run do
  let mut M : Array (Array Rat) := rows.map (·.map fun z => Rat.ofInt z)
  let mut pivots : Array Nat := #[]
  let mut r := 0
  for c in [0:P] do
    if r ≥ M.size then break
    let some pr := (List.range (M.size - r)).find? (fun i => M[r + i]![c]! != 0) | continue
    let pr := r + pr
    let rowP := M[pr]!
    M := (M.set! pr M[r]!).set! r rowP
    let piv := rowP[c]!
    let rowR := rowP.map (· / piv)
    M := M.set! r rowR
    for i in [0:M.size] do
      if i != r then
        let fct := M[i]![c]!
        if fct != 0 then
          M := M.set! i ((M[i]!.zip rowR).map fun (a, b) => a - fct * b)
    pivots := pivots.push c
    r := r + 1
  let mut basis := #[]
  for fc in [0:P] do
    if pivots.contains fc then continue
    let mut v : Array Rat := (Array.replicate P 0).set! fc 1
    for i in [0:pivots.size] do
      v := v.set! pivots[i]! (-(M[i]![fc]!))
    let l := v.foldl (fun acc q => Nat.lcm acc q.den) 1
    basis := basis.push (v.map fun q => (q * (l : Rat)).num)
  return basis

/-- Charges for `Coupon.Link.refutes` on words with `N` source strands: the number of
coordinates, the charges of the sources, and the table of charges of the outputs of atoms with
several outputs.

Every source strand, and every output but the last of an atom, is a parameter.  In the reading
with a separate coordinate for each parameter, the charge entering an atom without outputs is a
linear form in the parameters, which must vanish for the reading to be nonzero.  The charges are a
basis of the solutions: the most general charges under which neither reading is zero. -/
def linkCharges (N : Nat) (ws : List (List CL)) :
    Nat × List (List Int) × List (List Nat × List Int) := Id.run do
  let mut keys : Array (List Nat) := #[]
  for w in ws do
    let mut f := Coupon.init
    for x in w do
      if let .atom _ _ _ k := x then
        for j in [0:k - 1] do
          let t := Coupon.loc x (Coupon.inw x f) j
          unless keys.contains t do keys := keys.push t
      f := Coupon.stepF x f
  let P := N + keys.size
  let unit (p : Nat) : List Int := (List.range P).map fun q => if q == p then 1 else 0
  let fr := Coupon.Link.frOf (keys.toList.zipIdx.map fun (t, i) => (t, unit (N + i)))
  let mut rows : Array (Array Int) := #[]
  for w in ws do
    let mut f := Coupon.Link.srcOf ((List.range N).map unit)
    for x in w do
      if let .atom _ _ m 0 := x then
        let g := Coupon.Link.inwV x f
        rows := rows.push ((Array.range P).map fun i => Coupon.Link.csum (fun t => (g t).2) m i)
      f := Coupon.Link.stepV fr x f
  let K := kernelBasis rows P
  let col (p : Nat) : List Int := K.toList.map (·[p]!)
  return (K.size, (List.range N).map col, keys.toList.zipIdx.map fun (t, i) => (t, col (N + i)))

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

/-! ### Bundle crossings at the other atoms -/

/-- Is `w[j], …, w[j + n - 1]` the bundle crossing `rcross p n s` (`right`) or `lcross p n s`? -/
def isBundle (w : Array CL) (j n p : Nat) (s right : Bool) : Bool :=
  j + n ≤ w.size && (List.range n).all fun t =>
    w[j + t]! == .cross (if right then p + n - 1 - t else p + t) s

/-- The next naturality move of a whole bundle at an atom that the push does not move: an atom
without outputs and with at least two inputs absorbs a strand crossing its input bundle below
it, an atom without inputs and with at least two outputs absorbs a strand crossing its output
bundle above it, and an atom with at least two inputs and two outputs trades a crossing of its
output bundle above it for one of its input bundle below it.  Returns `(j, n, fwd, right, s)`:
the block starts at letter `j` and has `n` letters; `fwd` when the atom is its first letter
(the crossing moves below the atom), `right` when the strand is on the right of the atom. -/
def nextBundle (w : Array CL) : Option (Nat × Nat × Bool × Bool × Bool) := Id.run do
  for i in [0:w.size] do
    let .atom p _ m k := w[i]! | continue
    if (k == 0 && m ≥ 2) then
      -- the crossing below: `rcross (p - 1) m s ++ [atom p]` or `lcross p m s ++ [atom p]`
      if i ≥ m then
        for s in [false, true] do
          if p ≥ 1 && isBundle w (i - m) m (p - 1) s true then
            return some (i - m, m + 1, false, true, s)
          if isBundle w (i - m) m p s false then return some (i - m, m + 1, false, false, s)
    if (m == 0 && k ≥ 2) || (m ≥ 2 && k ≥ 2) then
      -- the crossing above: `atom p :: rcross p k s` or `atom p :: lcross (p - 1) k s`
      for s in [false, true] do
        if isBundle w (i + 1) k p s true then return some (i, k + 1, true, true, s)
        if p ≥ 1 && isBundle w (i + 1) k (p - 1) s false then return some (i, k + 1, true, false, s)
  return none

/-- The naturality move `nextBundle` found, as one `rewriteBlock` whose rule has its bundle
crossings expanded on both sides. -/
def CState.bundle (s : CState) (atoms : SynAtoms) (j n : Nat) (fwd right sgn : Bool) :
    MetaM CState := do
  let D ← reify s.e
  let ai := if fwd then j else j + n - 1
  let f := D.layers[ai]!.atom
  let .atom p _ m _ := s.w[ai]! | throwError "diagram: internal error: not an atom"
  -- The strand crossing the bundle, from the boundary below the block.
  let idx := if right then (if fwd then p + m else p - 1 + m) else (if fwd then p - 1 else p)
  let W := (← D.boundaryWires j)[idx]!
  let h ← match right, sgn with
    | true, false => mkAppM ``BraidedCategory.braiding_naturality_left #[f, W]
    | true, true => mkAppM ``BraidedCategory.braiding_inv_naturality_left #[f, W]
    | false, false => mkAppM ``BraidedCategory.braiding_naturality_right #[W, f]
    | false, true => mkAppM ``BraidedCategory.braiding_inv_naturality_right #[W, f]
  let h ← if fwd then pure h else mkEqSymm h
  let some (_, l, _) := (← whnfR (← inferType h)).eq? | throwError "diagram: not an equation"
  let (_, pl) ← expandAllU l
  let rule ← expandRuleRhs (← mkEqTrans (← mkEqSymm pl) h)
  let (e, pf) ← rewriteBlock s.e (j + 1) (j + n) rule
  let (e, pf') ← expandAllU e
  s.reread atoms e (← mkEqTrans pf pf')

/-- Push the atoms with one output wire up and the atoms with one input wire down through the
crossings of their strands. -/
def CState.push (s : CState) (atoms : SynAtoms) : MetaM CState := do
  let mut s := s
  let cap := 20 * (s.w.size + 4) * (s.w.size + 4)
  for _ in [0:cap] do
    if let some (j, n, fwd, right, sgn) := nextBundle s.w then
      s ← s.bundle atoms j n fwd right sgn
      continue
    let some (i, k) := nextPush s.w | return s
    s ← match k with
      | 0 => s.exch atoms i
      | 1 => s.slide atoms i true false
      | 2 => s.slide atoms i true true
      | 3 => s.slide atoms i false false
      | _ => s.slide atoms i false true
  throwError "diagram: the push of the atoms through the crossings did not terminate"

/-! ## Comparing the braids between the atoms -/

/-- Should the letters `x` (below) and `y` (above) be exchanged when sorting: an atom goes below a
crossing on other strands, and of two atoms on disjoint strands the left one goes first. -/
def sortSwap (x y : CL) : Bool :=
  match x, y with
  | .cross .., .atom .. => x.pos + x.outs ≤ y.pos || y.pos + y.ins ≤ x.pos
  | .atom .., .atom .. => y.pos + y.ins ≤ x.pos
  | _, _ => false

/-- Sort the letters by interchange (`sortSwap`), one `exchangeLayers` per exchange. -/
def CState.sort (s : CState) (atoms : SynAtoms) : MetaM CState := do
  let mut s := s
  let cap := (s.w.size + 1) * (s.w.size + 1)
  for _ in [0:cap] do
    let some i := (List.range (s.w.size - 1)).find? fun i => sortSwap s.w[i]! s.w[i + 1]!
      | return s
    s ← s.exch atoms i
  throwError "diagram: sorting the letters by interchange did not terminate"

/-- The cuts of a word around its atoms: `0`, the index of each atom and the index after it, and
the length of the word.  The pieces between consecutive cuts alternate: a braid (possibly empty),
an atom, a braid, …, a braid. -/
def cutsOf (w : Array CL) : Array Nat := Id.run do
  let mut cs := #[0]
  for h : i in [0:w.size] do
    if w[i].isAtom then cs := (cs.push i).push (i + 1)
  return cs.push w.size

/-- `e` as the composite of its pieces between consecutive cuts: the pieces, and a proof of
`e = p₀ ≫ (p₁ ≫ ⋯)`. -/
def piecesOf (e : Expr) (cs : Array Nat) : MetaM (Array Expr × Expr) := do
  let D ← reify e
  let ls ← D.layers.toList.mapM (·.toExpr)
  let (X, Y) ← homEnds e
  let objs := ((← cs.mapM (midObject e)).set! 0 X).set! (cs.size - 1) Y
  let mut ps := #[]
  for i in [0:cs.size - 1] do
    ps := ps.push (← glue objs[i]! objs[i + 1]! ((ls.drop cs[i]!).take (cs[i + 1]! - cs[i]!)))
  let some last := ps.back? | throwError "diagram: internal error: no pieces"
  let mut comp := last
  for i in (List.range (ps.size - 1)).reverse do
    comp ← mkAppM ``CategoryStruct.comp #[ps[i]!, comp]
  return (ps, ← proveCoherent e comp)

/-- From proofs `pᵢ = qᵢ`, a proof of `p₀ ≫ (p₁ ≫ ⋯) = q₀ ≫ (q₁ ≫ ⋯)`. -/
def compCongr (ps pfs : Array Expr) : MetaM Expr := do
  let some pf := pfs.back? | throwError "diagram: internal error: no pieces"
  let mut pf := pf
  let mut p := ps.back!
  for i in (List.range (ps.size - 1)).reverse do
    let a ← inferType ps[i]!
    let b ← inferType p
    let f ← withLocalDeclD `a a fun x => withLocalDeclD `b b fun y => do
      mkLambdaFVars #[x, y] (← mkAppM ``CategoryStruct.comp #[x, y])
    pf ← mkCongr (← mkCongrArg f pfs[i]!) pf
    p ← mkAppM ``CategoryStruct.comp #[ps[i]!, p]
  return pf

/-- Join two sorted pushed sides with the same atoms at the same places: each braid between
consecutive atoms is decided as a braid of single strands (`decideBraidWords`, Garside's normal
form), each atom by coherence.  `none` if the atoms differ or a braid is not proved equal. -/
def blockJoin (sl sr : CState) : MetaM (Option Expr) := do
  let al := sl.w.filter (·.isAtom)
  let ar := sr.w.filter (·.isAtom)
  unless al == ar do return none
  let cl := cutsOf sl.w
  let cr := cutsOf sr.w
  let (pl, hl) ← piecesOf sl.e cl
  let (pr, hr) ← piecesOf sr.e cr
  let mut pfs := #[]
  for i in [0:pl.size] do
    unless ← isDefEq (← inferType pl[i]!) (← inferType pr[i]!) do return none
    if i % 2 == 1 || sl.w.extract cl[i]! cl[i + 1]! == sr.w.extract cr[i]! cr[i + 1]! then
      pfs := pfs.push (← proveCoherent pl[i]! pr[i]!)
    else
      match ← decideBraidWords pl[i]! pr[i]! with
      | some (.equal p) => pfs := pfs.push p
      | _ => return none
  let pm ← compCongr pl pfs
  return some (← mkEqTrans (← mkEqTrans hl pm) (← mkEqSymm hr))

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
  let (D, src, tbl) := linkCharges (← Dl.boundaryWires 0).length [wl, wr]
  if Coupon.Link.refutes D src tbl wl wr then
    return some <| .refuted m!"the two sides are the same string diagram with different \
      braidings: read in graded modules with the braiding of a bicharacter, their crossings carry \
      different phases (checked by `Diagram.Decide.Coupon.Link.not_equiv_of_refutes`), so they \
      are not equal in the free braided monoidal category on their {atoms.atoms.size} atoms"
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
  let ql ← sl.sort atoms
  let qr ← sr.sort atoms
  if let some p ← (try blockJoin ql qr catch _ => pure none) then
    let pf ← mkEqTrans (← mkEqTrans (← mkEqTrans pl ql.pf) p) (← mkEqSymm qr.pf)
    return some (.equal (← mkEqTrans pf (← mkEqSymm pr)))
  match ← decideLayered sl.e sr.e (some (← crossingSign sl.e)) with
  | .equal p => return some (← join p)
  | .refuted _ | .inconclusive _ =>
    return some (.inconclusive m!"after pushing the atoms through the crossings by naturality, \
      the two sides are the same string diagram and their crossings carry the same phases, but \
      their braidings are not matched by interchange and Yang–Baxter moves of one sign, nor \
      braid by braid between their atoms; equality of such braidings is not decided")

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
