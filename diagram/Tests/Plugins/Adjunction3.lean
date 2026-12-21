import Diagram.Tactic.Internal
import Diagram.Widget

/-!
# An original plugin stressing 3-cells: an adjunction with cusps (PLAN §8.1, M4)

A third-party-style plugin, written in one downstream file with no change to the core syntax,
the tactics or the frontend (PLAN §8.1, "Extension acceptance test" and table row "Pivotal
3-category extension").  It declares a **small typed fragment** of a 3-category with an
adjunction, and is *not* a definition of a pivotal 3-category or of a coherent adjunction:

* 0-cells `x y`; 1-cells `f : x → y`, `g : y → x`;
* 2-cells: the unit `eta : id x ⇒ f g` (a cup), the counit `eps : g f ⇒ id y` (a cap), an
  endomorphism `alpha : f ⇒ f` and a cell `alphaM : g ⇒ g` standing for its mate;
* 3-cells: the **cusps** `cuspL : (eta f) ; (f eps) ⇛ id f`, `cuspR : (g eta) ; (eps g) ⇛ id g`
  (straightening the two snakes), their inverses `cuspL'`, `cuspR'`, and two **rotations**:
  `rotCup` slides `alpha` around the cup, turning it into `alphaM` on the other strand, and
  `rotCap` slides `alphaM` around the cap back to `alpha`;
* explicit coherence hypotheses, as relations between parallel 3-diagrams: each cusp and its
  inverse cancel in both orders (`cuspL_inv`, …).  Relations are recorded and checked parallel;
  they are never usable as cells (below).

Everything is computed by the generic machinery: the K1 presentation and its label table
(`diagram_signature`), the T0 registry entry (ports of a 3-cell are the 2-cells its source
consumes and its target produces; generic shape `movie`), the cells built by
`diagram internal using` (literal codes rechecked by the kernel), and the n-dimensional
viewer's slices (`Diagram.Widget.NScene`, `#diagram_view`).

**Not expressible yet (recorded, not faked).** The swallowtail equations compare
`eta ; (cuspL g)` with `eta ; (f cuspR)`, whose sources `eta ; (eta f g) ; (f eps g)` and
`eta ; (f g eta) ; (f eps g)` differ by an interchanger.  Boundary terms of
`diagram_signature` have no interchanger, and `diagram internal using` has no `contract` /
`expand` step (reserved words in `docs/Syntax.md`), so the swallowtail cannot be stated as a
relation here; the hand-written interchange codes of `Tests/Internal/EckmannHilton.lean` show
what such a step would produce.  Likewise the rotations are generators, not consequences of
the cusps.
-/

open Diagram.Core Diagram.Internal Diagram.Widget

namespace Diagram.Tests.Plugins.Adjunction3

/-- An adjunction `f ⊣ g` in a 3-category, with cusps, their inverses and rotation cells. -/
diagram_signature Adj3 where
  object x y
  arrow f : x -> y
  arrow g : y -> x
  cell eta : id x => f g
  cell eps : g f => id y
  cell alpha : f => f
  cell alphaM : g => g
  cell cuspL : (eta f) ; (f eps) => id f
  cell cuspL' : id f => (eta f) ; (f eps)
  cell cuspR : (g eta) ; (eps g) => id g
  cell cuspR' : id g => (g eta) ; (eps g)
  cell rotCup : eta ; (alpha g) => eta ; (f alphaM)
  cell rotCap : (alphaM f) ; eps => (g alpha) ; eps
  relation cuspL_inv : cuspL' ; cuspL = id (id f)
  relation cuspL_inv' : cuspL ; cuspL' = id ((eta f) ; (f eps))
  relation cuspR_inv : cuspR' ; cuspR = id (id g)
  relation cuspR_inv' : cuspR ; cuspR' = id ((g eta) ; (eps g))

/-! ## Registration

One template in T0's registry: the cells keep their dimension, 3-cells get the generic
`movie` shape and ports computed from their boundaries, and the coherences are relations. -/

/--
info: template Diagram.Tests.Plugins.Adjunction3.Adj3 (schema 1, version 1)
binding: none
parents: []
uses: []
telescope:
  ⏎
generators:
  x : [] → [] [box]
  y : [] → [] [box]
  f : [] → [] [box]
  g : [] → [] [box]
  eta : [] → [f, g] [box]
  eps : [g, f] → [] [box]
  alpha : [f] → [f] [box]
  alphaM : [g] → [g] [box]
  cuspL : [eta, eps] → [] [movie] (dimension 3)
  cuspL' : [] → [eta, eps] [movie] (dimension 3)
  cuspR : [eta, eps] → [] [movie] (dimension 3)
  cuspR' : [] → [eta, eps] [movie] (dimension 3)
  rotCup : [eta, alpha] → [eta, alphaM] [movie] (dimension 3)
  rotCap : [alphaM, eps] → [alpha, eps] [movie] (dimension 3)
laws:
  cuspL_inv ↔ : [] ⟶ []
  cuspL_inv' ↔ : [] ⟶ []
  cuspR_inv ↔ : [] ⟶ []
  cuspR_inv' ↔ : [] ⟶ []
-/
#guard_msgs in #diagram_template Adj3

example : (Adj3.pres.gens.map (·.dim)) = [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4] := by
  decide

/-! ## Cusps: straightening snakes by attaching 3-cells -/

/-- The left snake `(eta f) ; (f eps) : f ⇒ f`. -/
def snakeL : Diag 2 := diagram% Adj3 ((eta f) ; (f eps))
/-- The right snake `(g eta) ; (eps g) : g ⇒ g`. -/
def snakeR : Diag 2 := diagram% Adj3 ((g eta) ; (eps g))

/-- Straighten the left snake. -/
def straightenL : Cell Adj3 3 snakeL (diagram% Adj3 (id f)) := by
  diagram internal using Adj3
    start snakeL
    attach cuspL at target
    finish diagram% Adj3 (id f)

/-- Straighten the right snake. -/
def straightenR : Cell Adj3 3 snakeR (diagram% Adj3 (id g)) := by
  diagram internal using Adj3
    start snakeR
    attach cuspR at target
    finish diagram% Adj3 (id g)

/-- Insert a snake below `alpha` and straighten it again.  The identity `id f` occurs at both
regular heights of `alpha`, so the expansion needs `#k` (a bare `attach` is ambiguous, below). -/
def bubbleBelow : Cell Adj3 3 (diagram% Adj3 (alpha)) (diagram% Adj3 (alpha)) := by
  diagram internal using Adj3
    start diagram% Adj3 (alpha)
    attach cuspL' at target #1
    attach cuspL at target
    finish diagram% Adj3 (alpha)

/-- The same above `alpha`: a different 3-cell with the same boundaries. -/
def bubbleAbove : Cell Adj3 3 (diagram% Adj3 (alpha)) (diagram% Adj3 (alpha)) := by
  diagram internal using Adj3
    start diagram% Adj3 (alpha)
    attach cuspL' at target #2
    attach cuspL at target
    finish diagram% Adj3 (alpha)

example : bubbleBelow.code ≠ bubbleAbove.code := by decide

/-- Cells compose along their 2-dimensional boundary (`Cell.comp`, total and proved). -/
def twoBubbles : Cell Adj3 3 (diagram% Adj3 (alpha)) (diagram% Adj3 (alpha)) :=
  bubbleBelow.comp bubbleAbove

example : heightsOf ⟨3, twoBubbles.code⟩ = 9 := by decide

/-- error: diagram [select/ambiguous]: `cuspL'` attaches at 2 positions [[0, 0], [1, 0]]; add #k to choose -/
#guard_msgs in
example : Cell Adj3 3 (diagram% Adj3 (alpha)) (diagram% Adj3 (alpha)) := by
  diagram internal using Adj3
    start diagram% Adj3 (alpha)
    attach cuspL' at target
    attach cuspL at target
    finish diagram% Adj3 (alpha)

/-! ## A rotation movie

`alpha` on the first strand of the left snake slides around the cup (becoming `alphaM` on the
middle strand) and then around the cap (becoming `alpha` on the last strand).  Each attachment
finds its source *whiskered* inside the current target (`rotCup` under `- f`, `rotCap` under
`f -`). -/

/-- `alpha` on the incoming strand of the snake. -/
def snakeA : Diag 2 := diagram% Adj3 ((eta f) ; (alpha g f) ; (f eps))
/-- Its mate on the middle strand. -/
def snakeM : Diag 2 := diagram% Adj3 ((eta f) ; (f alphaM f) ; (f eps))
/-- `alpha` on the outgoing strand. -/
def snakeA' : Diag 2 := diagram% Adj3 ((eta f) ; (f g alpha) ; (f eps))

/-- The movie: two rotation events. -/
def rotation : Cell Adj3 3 snakeA snakeA' := by
  diagram internal using Adj3
    start snakeA
    attach rotCup at target
    attach rotCap at target
    finish snakeA'

/- The viewer's summary (generic: no frontend code knows this plugin). -/
/--
info: rotation : eta ; alpha ; eps ⇒ eta ; alpha ; eps, a 3-diagram over Adj3; outermost axis: 5 heights, 2 event(s): S0 (rotCup), S1 (rotCap)
-/
#guard_msgs in #diagram_view rotation

/-- Five heights (`R0 S0 R1 S1 R2`), events at the singular heights, and the middle regular
frame is the snake with the mate on the middle strand; the ends are the checked boundaries. -/
example : heightsOf ⟨3, rotation.code⟩ = 5 := by decide
example : eventsOf ⟨3, rotation.code⟩ = [1, 3] := by decide
example : (sliceAt Adj3.sig ⟨3, rotation.code⟩ [2]).toOption.bind (asDim 2) = some snakeM := by decide

example : (sliceAt Adj3.sig ⟨3, rotation.code⟩ [0]).toOption.bind (asDim 2) = some snakeA := by
  decide
example : (sliceAt Adj3.sig ⟨3, rotation.code⟩ [4]).toOption.bind (asDim 2) = some snakeA' := by
  decide

/-- The scene document the panel receives (`rpcSlice`): the 3-cell sends 2-dimensional
geometry for its bottom frame, whose 2-cell points are `eta`, `alpha`, `eps` (ids 4, 6, 5). -/
def sceneRot (path : List Nat) : NScene :=
  nsceneAt Adj3.sig "rotation" (gensOf Adj3) ⟨3, rotation.code⟩ path

#guard (sceneRot []).error?.isNone
#guard ((sceneRot []).axes.map (·.eventLabels)) == #[#["rotCup", "rotCap"]]
#guard ((sceneRot [0]).slice?.map (·.dim)) == some 2
#guard ((sceneRot [0]).slice?.map fun s => (s.points.filter (·.dim == 2)).map (·.gen)) ==
  some #[4, 6, 5]
#guard ((sceneRot [2]).slice?.map fun s => (s.points.filter (·.dim == 2)).map (·.gen)) ==
  some #[4, 7, 5]

/-! ## Rejections -/

/- The cap rotation does not apply before the cup rotation: there is no `alphaM` yet. -/
/-- error: diagram [type/parallel]: the source of `rotCap` does not occur in boundary target, which is a 2-diagram of height 3 -/
#guard_msgs in
example : Cell Adj3 3 snakeA snakeA' := by
  diagram internal using Adj3
    start snakeA
    attach rotCap at target
    finish snakeA'

/- A coherence is a relation, never a cell. -/
/-- error: diagram [rule/unlicensed]: `cuspL_inv` is a relation, not a cell -/
#guard_msgs in
example : Cell Adj3 3 snakeL snakeL := by
  diagram internal using Adj3
    start snakeL
    attach cuspL_inv at target
    finish snakeL

/- A 2-cell cannot be attached to a 3-cell. -/
/-- error: diagram [type/dimension]: `eta` has dimension 2, expected 3 -/
#guard_msgs in
example : Cell Adj3 3 snakeL snakeL := by
  diagram internal using Adj3
    start snakeL
    attach eta at target
    finish snakeL

/- An ill-typed cusp (its target is on the wrong strand) is rejected at declaration. -/
/-- error: diagram [type/parallel]: the boundaries of `cusp` are not parallel: their sources differ -/
#guard_msgs in
diagram_signature Bad where
  object x y
  arrow f : x -> y
  arrow g : y -> x
  cell eta : id x => f g
  cell eps : g f => id y
  cell cusp : (eta f) ; (f eps) => id g

/-- **A missing coherence.**  Without the inverse cusp only the contraction exists. -/
diagram_signature Half where
  object x y
  arrow f : x -> y
  arrow g : y -> x
  cell eta : id x => f g
  cell eps : g f => id y
  cell cuspL : (eta f) ; (f eps) => id f

/- Expanding `id f` into the snake needs `cuspL'`: the contraction does not attach at the
target … -/
/-- error: diagram [type/parallel]: the source of `cuspL` does not occur in boundary target, which is a 2-diagram of height 0 -/
#guard_msgs in
example : Cell Half 3 (diagram% Half (id f)) (diagram% Half ((eta f) ; (f eps))) := by
  diagram internal using Half
    start diagram% Half (id f)
    attach cuspL at target
    finish diagram% Half ((eta f) ; (f eps))

/- … and attached at the source it builds the contraction, in the other direction: no inverse
is inferred. -/
/-- error: diagram [type/parallel]: boundary target is a 2-diagram of height 0, expected a 2-diagram of height 2 -/
#guard_msgs in
example : Cell Half 3 (diagram% Half (id f)) (diagram% Half ((eta f) ; (f eps))) := by
  diagram internal using Half
    start diagram% Half (id f)
    attach cuspL at source
    finish diagram% Half ((eta f) ; (f eps))

end Diagram.Tests.Plugins.Adjunction3
