module

public meta import Diagram.Conventional.Braided
public import Diagram.Conventional.Braided

/-!
# Deciding equality of permutation braids

A *permutation braid* is a composite of crossings, all positive (`(β_ A B).hom`) or all inverse
(`(β_ A B).inv`), between single strands, in which no two strands cross twice. Two permutation
braids with the same underlying permutation are equal in every braided monoidal category. This is
Matsumoto's theorem: any two reduced words for a permutation are related by braid moves, namely
far commutation `σᵢσⱼ = σⱼσᵢ` (`|i - j| ≥ 2`) and Yang–Baxter `σᵢσᵢ₊₁σᵢ = σᵢ₊₁σᵢσᵢ₊₁`.

`provePermBraid lhs rhs` expands crossings of compound strands (hexagons, `diagram_expand`), reads
both sides as words in the crossings, and checks that they are permutation braids of the same
permutation. It then turns the word of `lhs` into the word of `rhs` by braid moves, each of which
is a proved step:

* far commutation is `exchangeLayers` (interchange of independent layers);
* Yang–Baxter is `rewriteBlock` with Mathlib's `yang_baxter` (positive crossings) or
  `yang_baxter_inv` below (inverse crossings), in either direction.

The moves come from the constructive proof of Matsumoto's theorem: to bring a left descent `s` of
a reduced word `t·v` to the front, bring `s` to the front of `v`, and, when `s` and `t` are adjacent,
then `t` to the front of the rest, and finish with one commutation or one Yang–Baxter move.

A permutation does not determine a braid in general (PLAN N5): double crossings, mixed signs and
twists are rejected with an explanation, not decided.
-/

@[expose] public section

namespace Diagram.Conventional

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

section Lemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The Yang–Baxter equation for inverse crossings. -/
theorem yang_baxter_inv (X Y Z : C) :
    (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫
      (α_ Y X Z).inv ≫ (β_ X Y).inv ▷ Z ≫ (α_ X Y Z).hom =
      Z ◁ (β_ X Y).inv ≫ (α_ Z X Y).inv ≫ (β_ X Z).inv ▷ Y ≫ (α_ X Z Y).hom ≫
        X ◁ (β_ Y Z).inv := by
  have h := congrArg Iso.inv (yang_baxter_iso X Y Z)
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Category.assoc] using h

end Lemmas

meta section

open Lean Meta
open Diagram.Tactic.MathlibCompat (objWires)

/-- A braid move on a word of crossings, at a 0-based position of the word. -/
inductive BraidMove where
  /-- Exchange letters `i` and `i + 1`, which are far apart. -/
  | comm (i : Nat)
  /-- Replace letters `i, i+1, i+2` (`s t s`, `s` and `t` adjacent) by `t s t`. -/
  | yb (i : Nat)
  deriving Inhabited, Repr

/-- Apply a move to a word. -/
def BraidMove.apply : BraidMove → List Nat → List Nat
  | .comm i, w => (w.take i) ++ [w[i + 1]!, w[i]!] ++ w.drop (i + 2)
  | .yb i, w => (w.take i) ++ [w[i + 1]!, w[i]!, w[i + 1]!] ++ w.drop (i + 3)

/-- The permutation of positions `0..n-1` produced by the word `w` (letter `k` swaps `k, k+1`). -/
def wordPerm (n : Nat) (w : List Nat) : Array Nat := Id.run do
  let mut a := (List.range n).toArray
  for k in w do
    if h : k + 1 < a.size then a := a.swap k (k + 1) (by omega) h
  return a

/-- The number of inversions of `a`. -/
def inversions (a : Array Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:a.size] do
    for j in [i + 1:a.size] do
      if a[i]! > a[j]! then c := c + 1
  return c

/-- Moves bringing the left descent `s` of the reduced word `w` (starting at offset `off`) to the
front. Returns the moves and the rest of the word after `s`. -/
partial def moveFront (s : Nat) (w : List Nat) (off : Nat) : Option (List BraidMove × List Nat) :=
  match w with
  | [] => none
  | t :: v =>
    if t == s then some ([], v)
    else if t + 1 == s || s + 1 == t then do
      -- `t v → t s v' → t s t v'' → s t s v''`
      let (m₁, v') ← moveFront s v (off + 1)
      let (m₂, v'') ← moveFront t v' (off + 2)
      some (m₁ ++ m₂ ++ [.yb off], t :: s :: v'')
    else do
      -- `t v → t s v' → s t v'`
      let (m₁, v') ← moveFront s v (off + 1)
      some (m₁ ++ [.comm off], t :: v')

/-- Moves turning the reduced word `w` into the reduced word `target` of the same permutation. -/
partial def braidMoves (w target : List Nat) (off : Nat := 0) : Option (List BraidMove) :=
  match target with
  | [] => if w.isEmpty then some [] else none
  | s :: target' => do
    let (m₁, rest) ← moveFront s w off
    let m₂ ← braidMoves rest target' (off + 1)
    some (m₁ ++ m₂)

/-- The word of a layered diagram whose layers are all crossings of single strands: the positions
of the crossings, and whether they are inverse crossings (`none` for the empty word). Throws an
explanation otherwise. -/
def crossingWord (what : String) (D : LDiagram) : MetaM (List Nat × Option Bool) := do
  let mut w := #[]
  let mut sign : Option Bool := none
  for ℓ in D.layers do
    let some c ← crossing? ℓ.atom |
      throwError "diagram_braid: the {what} is not a braid: it has the layer{indentExpr ℓ.atom}"
    unless (← objWires c.A).length == 1 && (← objWires c.B).length == 1 do
      throwError "diagram_braid: the {what} has a crossing with the unit strand{indentExpr ℓ.atom}"
    if let some s := sign then
      unless s == c.inv do
        throwError "diagram_braid: the {what} mixes positive and inverse crossings. Its braid is \
          not determined by a permutation, so `diagram_braid` does not decide it."
    sign := some c.inv
    w := w.push ℓ.left.length
  return (w.toList, sign)

/-- The Yang–Baxter rule for the three crossings at layers `i..i+2` of `D` (1-based), oriented
from the pattern `k, k+1, k` (`up = true`) or `k+1, k, k+1`. -/
def ybRule (D : LDiagram) (i : Nat) (up : Bool) : MetaM Expr := do
  let some c₁ ← crossing? D.layers[i - 1]!.atom | throwError "diagram_braid: not a crossing"
  let some c₂ ← crossing? D.layers[i]!.atom | throwError "diagram_braid: not a crossing"
  -- Read `X Y Z` of the lemma statements from the first two crossings.
  match c₁.inv, up with
  | false, true => mkAppM ``yang_baxter #[c₁.A, c₁.B, c₂.B]
  | false, false => mkEqSymm (← mkAppM ``yang_baxter #[c₂.A, c₁.A, c₁.B])
  | true, true => mkAppM ``yang_baxter_inv #[c₂.A, c₁.A, c₁.B]
  | true, false => mkEqSymm (← mkAppM ``yang_baxter_inv #[c₁.A, c₁.B, c₂.B])

/-- Prove `lhs = rhs` for two permutation braids of the same permutation. -/
def provePermBraid (lhs rhs : Expr) : MetaM Expr := do
  let (l, pl) ← expandAll lhs
  let (r, pr) ← expandAll rhs
  let Dl ← reify l
  let Dr ← reify r
  let n := (← wiresOf Dl.src).length
  let (wl, sl) ← crossingWord "left side" Dl
  let (wr, sr) ← crossingWord "right side" Dr
  if let (some a, some b) := (sl, sr) then
    unless a == b do
      throwError "diagram_braid: one side has positive crossings and the other inverse ones"
  let reduced (side : String) (w : List Nat) : MetaM Unit := do
    unless inversions (wordPerm n w) == w.length do
      throwError "diagram_braid: on the {side}, two strands cross twice. Only permutation braids \
        are decided: a double crossing is not the identity in a braided category."
  reduced "left side" wl
  reduced "right side" wr
  unless wordPerm n wl == wordPerm n wr do
    throwError "diagram_braid: the two sides permute the strands differently \
      ({wordPerm n wl} and {wordPerm n wr}), so they are different braids"
  let mut cur := l
  let mut pf := pl
  let mut w := wl
  for _ in [0:10000] do
    if w == wr then break
    let some (m :: _) := braidMoves w wr |
      throwError "diagram_braid: internal error: no braid moves from {w} to {wr}"
    let (c, p) ← match m with
      | .comm i => exchangeLayers cur (i + 1)
      | .yb i => do
        let D ← reify cur
        rewriteBlock cur (i + 1) (i + 3) (← ybRule D (i + 1) (w[i]! < w[i + 1]!))
    cur := c
    pf ← mkEqTrans pf p
    let (w', _) ← crossingWord "left side" (← reify cur)
    unless w' == m.apply w do
      throwError "diagram_braid: internal error: the move {repr m} gave {w'}, not {m.apply w}"
    w := w'
  unless w == wr do throwError "diagram_braid: internal error: braid moves did not terminate"
  let pc ← proveCoherentModExchange cur r
  mkEqTrans (← mkEqTrans pf pc) (← mkEqSymm pr)

end

end Diagram.Conventional
