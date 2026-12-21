import Diagram.Tactic.Conventional
import Diagram.Tactic.Action

/-!
# Versioned scene schema for the diagram editor (U0 spike)

A *scene* is the JSON document the InfoView panel renders.  It is computed on the server from a
goal by C0's reifiers (`Diagram.Conventional.reify` for monoidal goals,
`Diagram.Tactic.Action.reifyA` for goals over a `MonoidalLeftAction`) and contains only strings
and numbers: no live metavariable, expression or proof ever reaches the client (PLAN §9.1).

## Schema `diagram.scene`, version 1

```text
Scene      := { schema: "diagram.scene", version: 1, docVersion: Nat, goals: [GoalScene] }
GoalScene  := { index, mode: "monoidal" | "action", goal: String, fingerprint: String,
                sides: [Side], error?: String }
Side       := { name: "lhs" | "rhs", wires: [Wire], boundaries: [[WireId]], layers: [Layer],
                error?: String }
Wire       := { id: Nat, label: String, sort: "C" | "D" }
Layer      := { index: Nat (1-based), label, term, kind: "atom" | "scalar" | "structural",
                left: Nat, inputs: [WireId], outputs: [WireId] }
```

* `boundaries[k]` is the ordered list of wires between layer `k` and layer `k+1`
  (`boundaries[0]` is the source, `boundaries[n]` the target).  Wires through which a layer does
  not pass keep their id, so `id` is a strand identity, not a position.
* `layers[k-1].inputs` is the contiguous slice `boundaries[k-1][left : left + #inputs]`, and
  `outputs` replaces exactly that slice in `boundaries[k]`.  A `"structural"` layer (`αₗ`, `λₗ`)
  with as many outputs as inputs keeps the strand ids (`outputs = inputs`).
* Layer `k` is the `k`-th `≫`-factor of the displayed side (C0's canonical-display invariant), so
  `index` is exactly the number written in a generated `diagram_rw … at i j` line.
* `fingerprint` is a hash of the pretty-printed goal; the edit RPC refuses an action whose
  fingerprint no longer matches the goal it is applied to.
* In `"action"` mode the `D`-strand (sort `"D"`) is always the rightmost wire; scalars
  `φ ⊵ₗ d` act on `C`-wires to its left, and `c ⊴ₗ -` prefixes contribute `C`-wires on the left.
-/

namespace Diagram.Widget

open Lean Meta
open CategoryTheory MonoidalCategory
open Diagram.Conventional
open Diagram.Tactic.MathlibCompat (objWires)

/-- Name of the scene schema. -/
def sceneSchema : String := "diagram.scene"

/-- Version of the scene schema produced by this server. Bump on any incompatible change. -/
def sceneVersion : Nat := 1

/-- A strand of the diagram. -/
structure Wire where
  id : Nat
  label : String
  /-- `"C"` for wires of the (acting) monoidal category, `"D"` for the acted-on strand. -/
  sort : String
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- One non-structural layer `left ◁ (atom ▷ right)`. -/
structure Layer where
  index : Nat
  label : String
  term : String
  kind : String
  left : Nat
  inputs : Array Nat
  outputs : Array Nat
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- One side of an equation goal. -/
structure Side where
  name : String
  wires : Array Wire := #[]
  boundaries : Array (Array Nat) := #[]
  layers : Array Layer := #[]
  error? : Option String := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- The scene of one goal. -/
structure GoalScene where
  index : Nat
  mode : String
  goal : String
  fingerprint : String
  sides : Array Side := #[]
  error? : Option String := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- Pretty-print on one line. -/
def ppOneLine (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty 100000

/-- Fingerprint of a goal: a hash of its pretty-printed target. -/
def fingerprintOf (target : String) : String :=
  let h := hash target
  String.ofList (Nat.toDigits 16 h.toNat)

/-- The fingerprint of the goal `g`. -/
def goalFingerprint (g : MVarId) : MetaM String := g.withContext do
  return fingerprintOf (← ppOneLine (← instantiateMVars (← g.getType)))

/-- A layer before wire numbering: wires are `(expr, sort)`. -/
structure RawSceneLayer where
  atom : Expr
  term : Expr
  kind : String
  left : List (Expr × String)
  src : List (Expr × String)
  tgt : List (Expr × String)
  right : List (Expr × String)

/-- Number the wires of a list of layers.  `src₀` are the source wires (used when there are no
layers).  If two consecutive boundaries have different widths (which C0's normal forms never
produce) the strands are restarted with fresh ids and an error is recorded. -/
def numberSide (name : String) (src₀ : List (Expr × String)) (ls : List RawSceneLayer) :
    MetaM Side := do
  let mut wires : Array Wire := #[]
  let mut next := 0
  let mut errs : Array String := #[]
  let fresh (ws : Array Wire) (n : Nat) (w : Expr × String) : MetaM (Array Wire × Nat × Nat) := do
    return (ws.push { id := n, label := ← ppOneLine w.1, sort := w.2 }, n + 1, n)
  let start := match ls.head? with
    | some ℓ => ℓ.left ++ ℓ.src ++ ℓ.right
    | none => src₀
  let mut cur : Array Nat := #[]
  for w in start do
    let (ws, n, i) ← fresh wires next w
    wires := ws; next := n; cur := cur.push i
  let mut boundaries : Array (Array Nat) := #[cur]
  let mut layers : Array Layer := #[]
  let mut k := 1
  for ℓ in ls do
    let width := ℓ.left.length + ℓ.src.length + ℓ.right.length
    if cur.size != width then
      errs := errs.push s!"layer {k}: boundary width {cur.size} ≠ {width}; strands restarted"
      cur := #[]
      for w in ℓ.left ++ ℓ.src ++ ℓ.right do
        let (ws, n, i) ← fresh wires next w
        wires := ws; next := n; cur := cur.push i
    let L := ℓ.left.length
    let inputs := (cur.extract L (L + ℓ.src.length))
    let mut outputs : Array Nat := #[]
    if ℓ.kind == "structural" && ℓ.src.length == ℓ.tgt.length then
      -- a structural isomorphism (`αₗ`, `λₗ`) does not cut its strands
      outputs := inputs
    else
      for w in ℓ.tgt do
        let (ws, n, i) ← fresh wires next w
        wires := ws; next := n; outputs := outputs.push i
    cur := cur.extract 0 L ++ outputs ++ cur.extract (L + ℓ.src.length) cur.size
    boundaries := boundaries.push cur
    layers := layers.push { index := k, label := ← ppOneLine ℓ.atom, term := ← ppOneLine ℓ.term,
                            kind := ℓ.kind, left := L, inputs, outputs }
    k := k + 1
  return { name, wires, boundaries, layers,
           error? := if errs.isEmpty then none else some (", ".intercalate errs.toList) }

/-! ## Monoidal goals (C0 `LDiagram`) -/

/-- The scene side of a morphism in a monoidal category. -/
def monoidalSide (name : String) (e : Expr) : MetaM Side := do
  let D ← reify e
  let tagC (ws : List Expr) := ws.map (·, "C")
  let ls ← D.layers.toList.mapM fun ℓ => do
    return { atom := ℓ.atom, term := ← ℓ.toExpr, kind := "atom", left := tagC ℓ.left,
             src := tagC ℓ.src, tgt := tagC ℓ.tgt, right := tagC ℓ.right : RawSceneLayer }
  numberSide name (tagC (← objWires D.src)) ls

/-! ## Goals over a left action (C0 `ALayer`) -/

section Action
open Diagram.Tactic.Action

/-- Wires of an object of `D`: `c₁ ⊙ₗ (c₂ ⊙ₗ d)` gives the `C`-wires of `c₁`, `c₂` and then the
`D`-strand `d`. -/
partial def actionWires (x : Expr) : MetaM (List (Expr × String)) := do
  match actionObj? x with
  | some (c, d) => return (← cWires c) ++ (← actionWires d)
  | none => return [(x, "D")]
where
  cWires (c : Expr) : MetaM (List (Expr × String)) := do
    try return (← objWires c).map (·, "C") catch _ => return [(c, "C")]

/-- The scene side of a morphism of `D`, for `C` acting on `D`. -/
def actionSide (name : String) (C e : Expr) : MetaM Side := do
  let R ← reifyA C e
  let ls ← R.layers.mapM fun ℓ => do
    let pfx ← ℓ.pfx.flatMapM actionWires.cWires
    match ℓ.core with
    | .atom g =>
      let (X, Y) ← homEnds g
      return { atom := g, term := ← ℓ.toExpr,
               kind := if isStructural g then "structural" else "atom",
               left := pfx, src := ← actionWires X, tgt := ← actionWires Y, right := []
               : RawSceneLayer }
    | .scalar φ d =>
      let (c, c') ← homEnds φ
      return { atom := φ, term := ← ℓ.toExpr, kind := "scalar", left := pfx,
               src := ← actionWires.cWires c, tgt := ← actionWires.cWires c',
               right := ← actionWires d }
  numberSide name (← actionWires R.src) ls

end Action

/-! ## Goals -/

/-- Is this goal over a `MonoidalLeftAction`?  Returns the acting category. -/
def actingCategory? (g : MVarId) : MetaM (Option Expr) := do
  return Diagram.Tactic.Action.findActingCat? (← instantiateMVars (← g.getType))

/-- The scene of goal number `index`.  Failures are reported in the scene, never thrown, so a
goal the reifier does not understand still leaves the panel (and the text proof) usable. -/
def sceneOfGoal (index : Nat) (g : MVarId) : MetaM GoalScene := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let goal ← ppOneLine ty
  let fingerprint := fingerprintOf goal
  let C? ← actingCategory? g
  let mode := if C?.isSome then "action" else "monoidal"
  let some (_, l, r) := (← whnfR ty).eq?
    | return { index, mode, goal, fingerprint, error? := some "the goal is not an equation" }
  let mkSide (name : String) (e : Expr) : MetaM Side := do
    try
      match C? with
      | some C => actionSide name C e
      | none => monoidalSide name e
    catch ex => return { name, error? := some (← ex.toMessageData.toString) }
  return { index, mode, goal, fingerprint, sides := #[← mkSide "lhs" l, ← mkSide "rhs" r] }

end Diagram.Widget
