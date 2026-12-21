module

public meta import Diagram.Conventional.Layered
public import Diagram.Conventional.Layered
public meta import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Crossings as first-class diagram elements (braided monoidal categories)

Mathlib's coherence machinery sees `(β_ X Y).hom`, `(β_ X Y).inv` and `tensorμ` as opaque atoms.
This file recognises them as *crossings* of the layered diagrams of `Diagram.Conventional.Layered`
and provides proof-producing moves on them:

* `slideThrough e i`: slide the morphism at layer `i` down through the crossing at layer `i + 1`,
  or the morphism at layer `i + 1` up through the crossing at layer `i` (naturality of the
  braiding, in all eight hom/inv × left/right × above/below forms).  The moving morphism may sit on
  part of a compound strand; it is whiskered by the rest of the strand.
* `expandStep`/`expandAll`: expand a crossing of a compound strand into crossings of its parts
  (the hexagon identities `braiding_tensor_left_hom`, …), and unfold `tensorμ` into its middle
  crossing.  Folding is the reverse rewrite, e.g. `diagram_rw [← braiding_tensor_left_hom] at i j`
  or `diagram_rw [← tensorμ_unfold] at i i`, whose arguments are found from the selection.

Each move is an ordinary `rewriteBlock` with an explicitly constructed instance of a Mathlib lemma,
so it inherits the factor-by-coherence / `congrArg` / canonicalise proof strategy.
-/

@[expose] public section

namespace Diagram.Conventional

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

section Lemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `tensorμ` is the crossing of the two middle strands. -/
theorem tensorμ_unfold (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ =
      (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫ (X₁ ◁ (α_ X₂ Y₁ Y₂).inv) ≫ (X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂) ≫
        (X₁ ◁ (α_ Y₁ X₂ Y₂).hom) ≫ (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv :=
  rfl

/-- `tensorδ` is the inverse crossing of the two middle strands. -/
theorem tensorδ_unfold (X₁ X₂ Y₁ Y₂ : C) :
    tensorδ X₁ X₂ Y₁ Y₂ =
      (α_ X₁ Y₁ (X₂ ⊗ Y₂)).hom ≫ (X₁ ◁ (α_ Y₁ X₂ Y₂).inv) ≫ (X₁ ◁ (β_ X₂ Y₁).inv ▷ Y₂) ≫
        (X₁ ◁ (α_ X₂ Y₁ Y₂).hom) ≫ (α_ X₁ X₂ (Y₁ ⊗ Y₂)).inv :=
  rfl

end Lemmas

meta section

open Lean Meta
open Diagram.Tactic.MathlibCompat (objWires)

/-- A crossing atom: `(β_ A B).hom : A ⊗ B ⟶ B ⊗ A` (`inv = false`) or
`(β_ A B).inv : B ⊗ A ⟶ A ⊗ B` (`inv = true`). -/
structure Crossing where
  /-- Whether the atom is `(β_ A B).inv`. -/
  inv : Bool
  /-- The first argument of `β_`. -/
  A : Expr
  /-- The second argument of `β_`. -/
  B : Expr

/-- Recognise `(β_ A B).hom` and `(β_ A B).inv`. -/
def crossing? (e : Expr) : MetaM (Option Crossing) := do
  let e ← instantiateMVars e
  let (inv, i) ← match e.getAppFnArgs with
    | (``Iso.hom, #[_, _, _, _, i]) => pure (false, i)
    | (``Iso.inv, #[_, _, _, _, i]) => pure (true, i)
    | _ => return none
  match i.getAppFnArgs with
  | (``BraidedCategory.braiding, #[_, _, _, _, A, B]) => return some ⟨inv, A, B⟩
  | _ => return none

/-- Input strands of a crossing, left to right, as `(object, is it A?)`. -/
def Crossing.inputs (c : Crossing) : List (Expr × Bool) :=
  if c.inv then [(c.B, false), (c.A, true)] else [(c.A, true), (c.B, false)]

/-- Output strands of a crossing, left to right, as `(object, is it A?)`. -/
def Crossing.outputs (c : Crossing) : List (Expr × Bool) :=
  if c.inv then [(c.A, true), (c.B, false)] else [(c.B, false), (c.A, true)]

/-- Find the strand of `strands` (laid out from wire `start`) containing the window
`[p, p + w)`.  Returns `(object, isA, first wire of the strand, its width)`.  A zero-width window
on the boundary between two strands matches both; the left one is tried first. -/
def findStrand (strands : List (Expr × Bool)) (start p w : Nat) :
    MetaM (List (Expr × Bool × Nat × Nat)) := do
  let mut s := start
  let mut out := #[]
  for (X, isA) in strands do
    let n := (← objWires X).length
    if s ≤ p ∧ p + w ≤ s + n then out := out.push (X, isA, s, n)
    s := s + n
  return out.toList

/-- Precompose `f : X' ⟶ Y` with the coherence isomorphism `X ⟶ X'` if `X` and `X'` differ. -/
def withSource (X f : Expr) : MetaM Expr := do
  let (X', _) ← homEnds f
  if ← withReducible <| isDefEq X X' then return f
  mkAppM ``CategoryStruct.comp #[← coherenceHom X X', f]

/-- Postcompose `f : X ⟶ Y'` with the coherence isomorphism `Y' ⟶ Y` if `Y'` and `Y` differ. -/
def withTarget (f Y : Expr) : MetaM Expr := do
  let (_, Y') ← homEnds f
  if ← withReducible <| isDefEq Y Y' then return f
  mkAppM ``CategoryStruct.comp #[f, ← coherenceHom Y' Y]

/-- The naturality rule moving `f` (a morphism of the strand `isA`) *down* through the crossing
`c`; `f` ends at that strand's object.  The rule reads `(f on input strand) ≫ crossing = …`. -/
def slideDownRule (c : Crossing) (isA : Bool) (f : Expr) : MetaM Expr :=
  match c.inv, isA with
  | false, true => mkAppM ``braiding_naturality_left #[f, c.B]
  | false, false => mkAppM ``braiding_naturality_right #[c.A, f]
  | true, false => mkAppM ``braiding_inv_naturality_left #[f, c.A]
  | true, true => mkAppM ``braiding_inv_naturality_right #[c.B, f]

/-- The naturality rule moving `f` (a morphism out of the strand `isA`) *up* through the crossing
`c`.  The rule reads `crossing ≫ (f on output strand) = …`. -/
def slideUpRule (c : Crossing) (isA : Bool) (f : Expr) : MetaM Expr := do
  mkEqSymm <| ← match c.inv, isA with
    | false, true => mkAppM ``braiding_naturality_left #[f, c.B]
    | false, false => mkAppM ``braiding_naturality_right #[c.A, f]
    | true, true => mkAppM ``braiding_inv_naturality_right #[c.B, f]
    | true, false => mkAppM ``braiding_inv_naturality_left #[f, c.A]

/-- Slide through a crossing, using layers `i` and `i + 1` (1-based) of `e`: if layer `i + 1` is a
crossing and the output of layer `i` lies inside one of its input strands, move layer `i` down
through it; otherwise, if layer `i` is a crossing and the input of layer `i + 1` lies inside one of
its output strands, move layer `i + 1` up through it.  Returns `(e', proof of e = e')`. -/
def slideThrough (e : Expr) (i : Nat) : MetaM (Expr × Expr) := do
  let D ← reify e
  let (_, block, _) ← splitBlock D i (i + 1)
  let [a, b] := block | unreachable!
  let mut errs : Array MessageData := #[]
  -- `a` moves down through the crossing `b`.
  if let some c ← crossing? b.atom then
    let mid := a.tgtWires
    for (S, isA, s, n) in ← findStrand c.inputs b.pos a.pos a.tgt.length do
      try
        let f ← wrap ((mid.drop s).take (a.pos - s)) a.atom
          ((mid.drop (a.pos + a.tgt.length)).take (s + n - a.pos - a.tgt.length))
        return ← rewriteBlock e i (i + 1) (← slideDownRule c isA (← withTarget f S))
      catch ex => errs := errs.push ex.toMessageData
  -- `b` moves up through the crossing `a`.
  if let some c ← crossing? a.atom then
    let mid := b.srcWires
    for (S, isA, s, n) in ← findStrand c.outputs a.pos b.pos b.src.length do
      try
        let f ← wrap ((mid.drop s).take (b.pos - s)) b.atom
          ((mid.drop (b.pos + b.src.length)).take (s + n - b.pos - b.src.length))
        return ← rewriteBlock e i (i + 1) (← slideUpRule c isA (← withSource S f))
      catch ex => errs := errs.push ex.toMessageData
  if errs.isEmpty then
    throwError "diagram: cannot slide layers {i} and {i + 1}: neither is a crossing whose strand \
      carries the other{indentExpr a.atom}{indentExpr b.atom}"
  throwError "diagram: sliding layers {i} and {i + 1} failed:\
    {indentD (MessageData.joinSep errs.toList Format.line)}"

/-- Is `X` syntactically `X₁ ⊗ X₂` with both factors carrying at least one wire? -/
def splitTensorObj? (X : Expr) : MetaM (Option (Expr × Expr)) := do
  match (← instantiateMVars X).getAppFnArgs with
  | (``MonoidalCategoryStruct.tensorObj, #[_, _, _, X₁, X₂]) =>
    if (← objWires X₁).isEmpty || (← objWires X₂).isEmpty then return none
    return some (X₁, X₂)
  | _ => return none

/-- The expansion rule for an atom, if it is `tensorμ`/`tensorδ` or a crossing of a compound
strand (the left strand is split first). -/
def expansionRule? (atom : Expr) : MetaM (Option Expr) := do
  let atom ← instantiateMVars atom
  match atom.getAppFnArgs with
  | (``MonoidalCategory.tensorμ, #[_, _, _, _, X₁, X₂, Y₁, Y₂]) =>
    return some (← mkAppM ``tensorμ_unfold #[X₁, X₂, Y₁, Y₂])
  | (``MonoidalCategory.tensorδ, #[_, _, _, _, X₁, X₂, Y₁, Y₂]) =>
    return some (← mkAppM ``tensorδ_unfold #[X₁, X₂, Y₁, Y₂])
  | _ =>
  let some c ← crossing? atom | return none
  if let some (A₁, A₂) ← splitTensorObj? c.A then
    let n := if c.inv then ``braiding_tensor_left_inv else ``braiding_tensor_left_hom
    return some (← mkAppM n #[A₁, A₂, c.B])
  if let some (B₁, B₂) ← splitTensorObj? c.B then
    let n := if c.inv then ``braiding_tensor_right_inv else ``braiding_tensor_right_hom
    return some (← mkAppM n #[c.A, B₁, B₂])
  return none

/-- Expand the first expandable atom at a layer in `range` (all layers if `none`).  Returns `none`
if there is nothing to expand. -/
def expandStep (e : Expr) (range : Option (Nat × Nat) := none) :
    MetaM (Option (Expr × Expr)) := do
  let D ← reify e
  let (lo, hi) := range.getD (1, D.layers.size)
  for k in [lo:hi + 1] do
    let some ℓ := D.layers[k - 1]? | continue
    if let some h ← expansionRule? ℓ.atom then
      return some (← rewriteBlock e k k h)
  return none

/-- Expand all crossings of compound strands and all `tensorμ`/`tensorδ` (only those at layer `k`
and the layers it expands into, if `at? = some k`), until every crossing is between single wires.
Returns `(e', proof of e = e')`. -/
def expandAll (e : Expr) (at? : Option Nat := none) : MetaM (Expr × Expr) := do
  let mut cur := e
  let mut pf ← mkEqRefl e
  -- `range` tracks the layers coming from the selected one.
  let mut range : Option (Nat × Nat) := at?.map fun k => (k, k)
  for _ in [0:200] do
    let n₀ := (← reify cur).layers.size
    let some (c, p) ← expandStep cur range | return (cur, pf)
    let n₁ := (← reify c).layers.size
    range := range.map fun (lo, hi) => (lo, hi + n₁ - n₀)
    cur := c
    pf ← mkEqTrans pf p
  throwError "diagram: expansion did not terminate"

end

end Diagram.Conventional
