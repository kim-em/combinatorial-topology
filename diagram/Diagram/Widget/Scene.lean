module

public meta import Diagram.Tactic.Conventional
public import Diagram.Tactic.Conventional
public meta import Diagram.Tactic.Action
public import Diagram.Tactic.Action
public meta import Diagram.Tactic.Template.Registry
public import Diagram.Tactic.Template.Registry

/-!
# Versioned scene schema for the diagram editor

A *scene* is the JSON document the InfoView panel renders.  It is computed on the server from a
goal by C0's reifiers (`Diagram.Conventional.reify` for monoidal goals,
`Diagram.Tactic.Action.reifyA` for goals over a `MonoidalLeftAction`) and contains only strings
and numbers: no live metavariable, expression or proof ever reaches the client (PLAN §9.1).

## Schema `diagram.scene`, version 2

```text
Scene      := { schema: "diagram.scene", version: 2, docVersion: Nat, goals: [GoalScene] }
GoalScene  := { index, mode: "monoidal" | "action" | "bicategory", goal: String, fingerprint: String,
                sides: [Side], error?: String }
Side       := SubDiagram & { name: "lhs" | "rhs", structural?: SubDiagram, scalars: [ScalarView] }
SubDiagram := { wires: [Wire], boundaries: [[WireId]], layers: [Layer], error?: String,
                regions?: [[String]] }
ScalarView := { layer: Nat, diagram: SubDiagram, structural?: SubDiagram }
Wire       := { id: Nat, label: String, sort: "C" | "D" | "U" }
Layer      := { index: Nat (1-based), label, term, kind: "atom" | "scalar" | "structural",
                left: Nat, inputs: [WireId], outputs: [WireId],
                canon?: Nat, braid?: Nat, braidOver?: "first" | "second",
                cut?: Nat, cutWire?: Nat, glyph?: String }
```

* `boundaries[k]` is the ordered list of wires between layer `k` and layer `k+1`
  (`boundaries[0]` is the source, `boundaries[n]` the target).  Wires through which a layer does
  not pass keep their id, so `id` is a strand identity, not a position.
* `layers[k-1].inputs` is the contiguous slice `boundaries[k-1][left : left + #inputs]`, and
  `outputs` replaces exactly that slice in `boundaries[k]`.  A strand id that is both an input and
  an output of a layer passes *through* it: structural isomorphisms keep the ids of their
  non-unit strands, and a braiding (`braid? = p`, its first `p` inputs cross the others) permutes
  its input ids.  `braidOver` says which block of inputs is drawn in front.
* The main view (`wires`, `boundaries`, `layers`) is C0's canonical diagram: layer `k` is the
  `k`-th `≫`-factor of the displayed side (C0's canonical-display invariant), so `index` is
  exactly the number written in a generated `diagram_rw … at i j` line.  Unitors and associators
  are not cells of it and unit objects `𝟙_` have no wires.
* `structural?` (monoidal goals) is the *literal* view of the side as written: every `≫`-factor,
  associator, unitor and `⊗≫` is a layer (`kind = "structural"` for the structural ones) and
  `𝟙_` is a wire of sort `"U"`.  Its non-structural layers carry `canon? = k`, the canonical
  layer they are, when the two views have the same atoms in the same order.
* `cut?`/`cutWire?` (structural layers of literal views): the structural layer sits after `cut`
  canonical layers, with `cutWire` non-unit wires on its left.  Selecting it selects that cut of
  the canonical diagram (the place where `diagram_insert … at cut wire cutWire` acts).
* `regions?` (bicategory goals): for each boundary `k` with `n` wires, the `n + 1` objects of the
  regions between them, left to right.
* In action goals the literal view keeps the unit wires of the acting category (`𝟙_ ⊙ₗ d`, the
  inputs of a unit `η ⊵ₗ d`), and every layer keeps its canonical number.
* `scalars` (action goals) holds, for each scalar layer `φ ⊵ₗ d`, the monoidal diagram of `φ`
  (canonical, plus its literal view).  Its layer numbers are those of
  `action_scalar_rw … at k i j` / `action_scalar_exchange … at k i`.
* `glyph?` (M4, additive): the glyph shape declared by a registered template for the generator
  whose head is the atom's head (`glyph coevaluation "cup"`), so that the panel can draw cups
  and caps as turning strands instead of boxes.  Absent when no template declares one, so
  scenes without such generators are unchanged.
* `fingerprint` is a hash of the pretty-printed goal; the edit RPC refuses an action whose
  fingerprint no longer matches the goal it is applied to.
* In `"action"` mode the `D`-strand (sort `"D"`) is always the rightmost wire; scalars
  `φ ⊵ₗ d` act on `C`-wires to its left, and `c ⊴ₗ -` prefixes contribute `C`-wires on the left.
-/

public meta section

namespace Diagram.Widget

open Lean Meta
open CategoryTheory MonoidalCategory
open Diagram.Conventional
open Diagram.Tactic.MathlibCompat (objWires)

/-- Name of the scene schema. -/
def sceneSchema : String := "diagram.scene"

/-- Version of the scene schema produced by this server. Bump on any incompatible change. -/
def sceneVersion : Nat := 2

/-- A strand of the diagram. -/
structure Wire where
  id : Nat
  label : String
  /-- `"C"` for wires of the (acting) monoidal category, `"D"` for the acted-on strand, `"U"` for
  a unit wire `𝟙_` (literal views only). -/
  sort : String
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- One layer `left ◁ (atom ▷ right)`. -/
structure Layer where
  index : Nat
  label : String
  term : String
  kind : String
  left : Nat
  inputs : Array Nat
  outputs : Array Nat
  /-- In a literal view: the canonical layer this layer is. -/
  canon? : Option Nat := none
  /-- A braiding: the number of inputs in its first block. -/
  braid? : Option Nat := none
  /-- A braiding: `"first"` or `"second"`, the block of inputs drawn in front. -/
  braidOver? : Option String := none
  /-- A structural layer of a literal view: the number of canonical layers before it. -/
  cut? : Option Nat := none
  /-- A structural layer of a literal view: the number of non-unit wires on its left. -/
  cutWire? : Option Nat := none
  /-- The glyph shape a registered template declares for the atom's generator. -/
  glyph? : Option String := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- A diagram: wires, boundaries and layers. -/
structure SubDiagram where
  wires : Array Wire := #[]
  boundaries : Array (Array Nat) := #[]
  layers : Array Layer := #[]
  error? : Option String := none
  /-- Bicategories: the objects of the regions at each boundary. -/
  regions? : Option (Array (Array String)) := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- The inside of a scalar layer `φ ⊵ₗ d`: the diagram of `φ`. -/
structure ScalarView where
  layer : Nat
  diagram : SubDiagram
  structural? : Option SubDiagram := none
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- One side of an equation goal. -/
structure Side where
  name : String
  wires : Array Wire := #[]
  boundaries : Array (Array Nat) := #[]
  layers : Array Layer := #[]
  error? : Option String := none
  /-- The literal view (monoidal goals). -/
  structural? : Option SubDiagram := none
  /-- The insides of the scalar layers (action goals). -/
  scalars : Array ScalarView := #[]
  /-- Bicategories: the objects of the regions at each boundary. -/
  regions? : Option (Array (Array String)) := none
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

/-- A side with the given main view. -/
def Side.ofSub (name : String) (d : SubDiagram) : Side :=
  { name, wires := d.wires, boundaries := d.boundaries, layers := d.layers, error? := d.error?,
    regions? := d.regions? }

/-- The canonical layers of a side, as text (used to compare goals before and after a step). -/
def Side.signature (s : Side) : Array String := s.layers.map (·.term)

/-- Pretty-print on one line. -/
def ppOneLine (e : Expr) : MetaM String := do
  return ((← ppExpr e).pretty 100000).trimAscii.toString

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
  canon? : Option Nat := none
  /-- `(p, over)`: a braiding whose first `p` inputs cross the others. -/
  braid? : Option (Nat × String) := none
  cut? : Option Nat := none
  cutWire? : Option Nat := none

/-- The glyph shape declared (explicitly, with `glyph n "shape"`) by a registered template for
the generator whose head constant is the head of `atom`. -/
def glyphOf? (atom : Expr) : MetaM (Option String) := do
  let some h := atom.getAppFn.constName? | return none
  for t in Diagram.Tactic.Template.allTemplates (← getEnv) do
    for g in t.generators do
      if g.head == some h then
        if let some s := g.glyph.shape then return some s
  return none

/-- `(X, Y, inv)` if `atom` is `(β_ X Y).hom` (`inv = false`) or `(β_ X Y).inv`. -/
def braidingOf? (atom : Expr) : Option (Expr × Expr × Bool) :=
  let parts : Option (Expr × Bool) := match atom.getAppFnArgs with
    | (``Iso.hom, #[_, _, _, _, i]) => some (i, false)
    | (``Iso.inv, #[_, _, _, _, i]) => some (i, true)
    | _ => none
  parts.bind fun (i, inv) => match i.getAppFnArgs with
    | (`CategoryTheory.BraidedCategory.braiding, #[_, _, _, _, X, Y]) => some (X, Y, inv)
    | _ => none

/-- The braid data of a layer whose atom is a braiding, given the wires of an object. -/
def braidData (atom : Expr) (src : List (Expr × String))
    (wiresOf : Expr → MetaM (List (Expr × String))) : MetaM (Option (Nat × String)) := do
  let some (X, Y, inv) := braidingOf? atom | return none
  try
    -- `β_ X Y : X ⊗ Y ⟶ Y ⊗ X`, `(β_ X Y).inv : Y ⊗ X ⟶ X ⊗ Y`; `X` is drawn in front.
    let p := (← wiresOf (if inv then Y else X)).length
    unless p ≤ src.length do return none
    return some (p, if inv then "second" else "first")
  catch _ => return none

/-- Number the wires of a list of layers.  `src₀` are the source wires (used when there are no
layers).  If two consecutive boundaries have different widths (which C0's normal forms never
produce) the strands are restarted with fresh ids and an error is recorded. -/
def numberSub (src₀ : List (Expr × String)) (ls : List RawSceneLayer)
    (regions? : Option ((Expr → MetaM (Expr × Expr)) × Expr) := none) : MetaM SubDiagram := do
  let mut wires : Array Wire := #[]
  -- the expression of each wire id (for the regions of a bicategory)
  let mut exprs : Array Expr := #[]
  let mut errs : Array String := #[]
  let start := match ls.head? with
    | some ℓ => ℓ.left ++ ℓ.src ++ ℓ.right
    | none => src₀
  let mut cur : Array Nat := #[]
  for w in start do
    cur := cur.push wires.size
    wires := wires.push { id := wires.size, label := ← ppOneLine w.1, sort := w.2 }
    exprs := exprs.push w.1
  let mut boundaries : Array (Array Nat) := #[cur]
  let mut layers : Array Layer := #[]
  let mut k := 1
  for ℓ in ls do
    let width := ℓ.left.length + ℓ.src.length + ℓ.right.length
    if cur.size != width then
      errs := errs.push s!"layer {k}: boundary width {cur.size} ≠ {width}; strands restarted"
      cur := #[]
      for w in ℓ.left ++ ℓ.src ++ ℓ.right do
        cur := cur.push wires.size
        wires := wires.push { id := wires.size, label := ← ppOneLine w.1, sort := w.2 }
        exprs := exprs.push w.1
    let L := ℓ.left.length
    let inputs := (cur.extract L (L + ℓ.src.length))
    let mut outputs : Array Nat := #[]
    let mut freshOut : Array (Expr × String) := #[]
    let nonUnit (ws : List (Expr × String)) := ws.filter (·.2 != "U")
    let mut braid := ℓ.braid?
    if let some (p, _) := braid then
      if ℓ.src.length != ℓ.tgt.length || p == 0 || p ≥ ℓ.src.length then braid := none
      else
        -- a crossing keeps its strands, permuted
        outputs := inputs.extract p inputs.size ++ inputs.extract 0 p
    if braid.isNone then
      if ℓ.kind == "structural" && ℓ.src.map (·.2) == ℓ.tgt.map (·.2) then
        -- same wires up to bracketing (an associator, a coherence): every strand passes
        outputs := inputs
      else if ℓ.kind == "structural" && (nonUnit ℓ.src).length == (nonUnit ℓ.tgt).length then
        -- a structural isomorphism keeps its non-unit strands; unit wires end or begin at it
        let kept := (inputs.toList.zip ℓ.src).filter (·.2.2 != "U") |>.map (·.1)
        let mut rest := kept
        for w in ℓ.tgt do
          if w.2 != "U" then
            outputs := outputs.push rest.head!
            rest := rest.tail
          else
            outputs := outputs.push (wires.size + freshOut.size)
            freshOut := freshOut.push w
      else
        for w in ℓ.tgt do
          outputs := outputs.push (wires.size + freshOut.size)
          freshOut := freshOut.push w
    for w in freshOut do
      wires := wires.push { id := wires.size, label := ← ppOneLine w.1, sort := w.2 }
      exprs := exprs.push w.1
    cur := cur.extract 0 L ++ outputs ++ cur.extract (L + ℓ.src.length) cur.size
    boundaries := boundaries.push cur
    layers := layers.push { index := k, label := ← ppOneLine ℓ.atom, term := ← ppOneLine ℓ.term,
                            kind := ℓ.kind, left := L, inputs, outputs, canon? := ℓ.canon?,
                            braid? := braid.map (·.1), braidOver? := braid.map (·.2),
                            cut? := ℓ.cut?, cutWire? := ℓ.cutWire?,
                            glyph? := ← if ℓ.kind == "atom" then glyphOf? ℓ.atom else pure none }
    k := k + 1
  -- regions of a bicategory: the source object, then the target of each wire
  let regions ← match regions? with
    | none => pure none
    | some (ends, base) => do
      try
        let b ← ppOneLine base
        some <$> boundaries.mapM fun bd => do
          let ts ← bd.mapM fun w => do ppOneLine (← ends exprs[w]!).2
          return #[b] ++ ts
      catch _ => pure none
  return { wires, boundaries, layers, regions? := regions,
           error? := if errs.isEmpty then none else some (", ".intercalate errs.toList) }

/-! ## Monoidal goals (C0 `LDiagram`) -/

/-- The canonical diagram of a morphism in a monoidal category. -/
def monoidalSub (e : Expr) : MetaM SubDiagram := do
  let D ← reify e
  let tagC (ws : List Expr) := ws.map (·, "C")
  let wiresOf (X : Expr) : MetaM (List (Expr × String)) := return tagC (← objWires X)
  let ls ← D.layers.toList.mapM fun ℓ => do
    return { atom := ℓ.atom, term := ← ℓ.toExpr, kind := "atom", left := tagC ℓ.left,
             src := tagC ℓ.src, tgt := tagC ℓ.tgt, right := tagC ℓ.right,
             braid? := ← braidData ℓ.atom (tagC ℓ.src) wiresOf : RawSceneLayer }
  numberSub (tagC (← objWires D.src)) ls

/-! ## The literal view: structural morphisms and unit wires -/

/-- The wires of an object as written, keeping the unit objects (sort `"U"`). -/
partial def literalWires (X : Expr) : MetaM (List (Expr × String)) := do
  let X ← instantiateMVars X
  match X.getAppFnArgs with
  | (``MonoidalCategoryStruct.tensorObj, #[_, _, _, a, b]) =>
    return (← literalWires a) ++ (← literalWires b)
  | (``MonoidalCategoryStruct.tensorUnit, _) => return [(X, "U")]
  | _ => return [(X, "C")]

/-- The layers of a morphism as written: every `≫`-factor under its whiskers, with associators,
unitors and the coherence isomorphisms of `⊗≫` as structural layers. -/
partial def literalLayers (e : Expr) : MetaM (List RawSceneLayer) := do
  let e ← instantiateMVars e
  let whisker (ls : List RawSceneLayer) (l r : List (Expr × String)) : MetaM (List RawSceneLayer) :=
    return ls.map fun ℓ => { ℓ with left := l ++ ℓ.left, right := ℓ.right ++ r }
  match e.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    return (← literalLayers f) ++ (← literalLayers g)
  | (``monoidalComp, #[_, _, _, _, _, _, _, f, g]) =>
    let (_, Y) ← homEnds f
    let (Y', _) ← homEnds g
    let mid ← if ← withReducible (isDefEq Y Y') then pure [] else
      try
        let c ← coherenceHom Y Y'
        pure [{ atom := c, term := c, kind := "structural", left := [], right := [],
                src := ← literalWires Y, tgt := ← literalWires Y' : RawSceneLayer }]
      catch _ => pure []
    return (← literalLayers f) ++ mid ++ (← literalLayers g)
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, W, _, _, f]) =>
    whisker (← literalLayers f) (← literalWires W) []
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, W]) =>
    whisker (← literalLayers f) [] (← literalWires W)
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let (_, Y) ← homEnds f
    let (X', _) ← homEnds g
    return (← whisker (← literalLayers f) [] (← literalWires X')) ++
      (← whisker (← literalLayers g) (← literalWires Y) [])
  | (``CategoryStruct.id, _) => return []
  | _ =>
    let (X, Y) ← homEnds e
    let structural := match e.getAppFnArgs with
      | (``Iso.hom, #[_, _, _, _, i]) | (``Iso.inv, #[_, _, _, _, i]) => isStructuralIso i
      | _ => false
    let src ← literalWires X
    return [{ atom := e, term := e, kind := if structural then "structural" else "atom",
              left := [], right := [], src, tgt := ← literalWires Y,
              braid? := ← braidData e src literalWires }]

/-- The literal view of a morphism, with each non-structural layer mapped to its canonical layer
when the two views agree on the sequence of atoms. -/
def literalSub (e : Expr) (canonical : SubDiagram)
    (layersOf : Expr → MetaM (List RawSceneLayer) := literalLayers)
    (wiresOf : Expr → MetaM (List (Expr × String)) := literalWires)
    (wrapIn : List Expr → Expr → List Expr → MetaM Expr := wrap)
    (regions? : Option ((Expr → MetaM (Expr × Expr)) × Expr) := none) : MetaM SubDiagram := do
  let (X, _) ← homEnds e
  let ls ← layersOf e
  -- the layer term of the literal view: the atom under its (literal) whiskers, as written
  let ls ← ls.mapM fun ℓ => do
    let term ← try
        wrapIn (ℓ.left.map (·.1)) ℓ.atom (ℓ.right.map (·.1))
      catch _ => pure ℓ.atom
    return { ℓ with term }
  let atoms ← (ls.filter (·.kind == "atom")).mapM fun ℓ => ppOneLine ℓ.atom
  let canonAtoms := canonical.layers.map (·.label)
  let agree := atoms.toArray == canonAtoms
  let mut k := 0
  let mut out := #[]
  for ℓ in ls do
    if ℓ.kind == "atom" then
      k := k + 1
      out := out.push { ℓ with canon? := if agree then some k else none }
    else
      -- a structural layer: the cut of the canonical diagram it sits in
      out := out.push { ℓ with cut? := if agree then some k else none,
                               cutWire? := some (ℓ.left.filter (·.2 != "U")).length }
  let d ← numberSub (← wiresOf X) out.toList regions?
  if agree then return d
  let note := "the literal and canonical views have different atoms; select in the canonical view"
  return { d with error? := some (d.error?.map (· ++ "; " ++ note) |>.getD note) }

/-! ## Goals between 2-cells of a bicategory (T1; the shared engine of `Diagram.Conventional`) -/

/-- The wires of a 1-cell as written: `f ≫ g` gives the wires of `f` then `g`, and an identity
`𝟙 a` is a unit wire (sort `"U"`). -/
partial def literalWires₁ (f : Expr) : MetaM (List (Expr × String)) := do
  let f ← instantiateMVars f
  match f.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, a, b]) =>
    return (← literalWires₁ a) ++ (← literalWires₁ b)
  | (``CategoryStruct.id, #[_, _, _]) => return [(f, "U")]
  | _ => return [(f, "C")]

/-- The layers of a 2-cell as written: every `≫`-factor under its whiskers, with the
associators, unitors and the coherences of `⊗≫` as structural layers. -/
partial def literalLayersBicat (e : Expr) : MetaM (List RawSceneLayer) := do
  let e ← instantiateMVars e
  let whisker (ls : List RawSceneLayer) (l r : List (Expr × String)) : List RawSceneLayer :=
    ls.map fun ℓ => { ℓ with left := l ++ ℓ.left, right := ℓ.right ++ r }
  match e.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    return (← literalLayersBicat f) ++ (← literalLayersBicat g)
  | (``bicategoricalComp, args) =>
    if args.size < 2 then return [] else
    let f := args[args.size - 2]!
    let g := args[args.size - 1]!
    let (_, Y) ← homEnds f
    let (Y', _) ← homEnds g
    let mid ← if ← withReducible (isDefEq Y Y') then pure [] else
      try
        let c ← coherenceHom Y Y'
        pure [{ atom := c, term := c, kind := "structural", left := [], right := [],
                src := ← literalWires₁ Y, tgt := ← literalWires₁ Y' : RawSceneLayer }]
      catch _ => pure []
    return (← literalLayersBicat f) ++ mid ++ (← literalLayersBicat g)
  | (``Bicategory.whiskerLeft, args) =>
    if args.size < 9 then return [] else
    return whisker (← literalLayersBicat args[8]!) (← literalWires₁ args[5]!) []
  | (``Bicategory.whiskerRight, args) =>
    if args.size < 9 then return [] else
    return whisker (← literalLayersBicat args[7]!) [] (← literalWires₁ args[8]!)
  | (``CategoryStruct.id, _) => return []
  | _ =>
    let (X, Y) ← homEnds e
    let structural := match e.getAppFnArgs with
      | (``Iso.hom, #[_, _, _, _, i]) | (``Iso.inv, #[_, _, _, _, i]) => isStructuralIso i
      | _ => false
    return [{ atom := e, term := e, kind := if structural then "structural" else "atom",
              left := [], right := [], src := ← literalWires₁ X, tgt := ← literalWires₁ Y }]

/-- The canonical diagram of a 2-cell of a bicategory (wires are atomic 1-cells, with the objects
of the regions between them), and its literal view.  The layer numbering is that of the
bicategory `diagram_*` tactics (T1). -/
def bicategorySide (name : String) (e : Expr) : MetaM Side := do
  let D ← reify e
  let tagC (ws : List Expr) := ws.map (·, "C")
  let ls ← D.layers.toList.mapM fun ℓ => do
    let term ← ℓ.toExpr
    return { atom := ℓ.atom, term, kind := "atom", left := tagC ℓ.left, src := tagC ℓ.src,
             tgt := tagC ℓ.tgt, right := tagC ℓ.right : RawSceneLayer }
  let (a, _) ← homEnds D.src
  let regions := some (homEnds, a)
  let d ← numberSub (tagC (← D.boundaryWires 0)) ls regions
  let lit ← try some <$> literalSub e d literalLayersBicat literalWires₁ wrap regions
    catch ex => pure (some { error? := some (← ex.toMessageData.toString) })
  return { Side.ofSub name d with structural? := lit }

/-- The scene side of a morphism in a monoidal category: canonical and literal views. -/
def monoidalSide (name : String) (e : Expr) : MetaM Side := do
  let d ← monoidalSub e
  let lit ← try some <$> literalSub e d catch ex =>
    pure (some { error? := some (← ex.toMessageData.toString) })
  return { Side.ofSub name d with structural? := lit }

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

/-- `actionWires`, keeping the unit wires of the acting category (sort `"U"`). -/
partial def actionWiresLit (x : Expr) : MetaM (List (Expr × String)) := do
  match actionObj? x with
  | some (c, d) => return (← literalWires c) ++ (← actionWiresLit d)
  | none => return [(x, "D")]

/-- In the literal view of an action side, the unitor `λₗ` (either direction) is drawn as
structure too, next to C1's structural `αₗ`. -/
def isLitStructural (g : Expr) : Bool :=
  isStructural g || (if g.isAppOf ``Iso.hom || g.isAppOf ``Iso.inv then
    g.appArg!.isAppOf ``MonoidalLeftActionStruct.actionUnitIso else false)

/-- The scene side of a morphism of `D`, for `C` acting on `D`, with the insides of its scalars. -/
def actionSide (name : String) (C e : Expr) : MetaM Side := do
  let R ← reifyA C e
  let mut scalars : Array ScalarView := #[]
  let mut k := 1
  let mut ls : Array RawSceneLayer := #[]
  let mut lits : Array RawSceneLayer := #[]
  for ℓ in R.layers do
    let pfx ← ℓ.pfx.flatMapM actionWires.cWires
    let pfxL ← ℓ.pfx.flatMapM literalWires
    match ℓ.core with
    | .atom g =>
      let (X, Y) ← homEnds g
      let raw : RawSceneLayer :=
        { atom := g, term := ← ℓ.toExpr,
          kind := if isStructural g then "structural" else "atom",
          left := pfx, src := ← actionWires X, tgt := ← actionWires Y, right := [] }
      ls := ls.push raw
      lits := lits.push { raw with left := pfxL, src := ← actionWiresLit X,
                                   tgt := ← actionWiresLit Y, canon? := some k,
                                   kind := if isLitStructural g then "structural" else raw.kind }
    | .scalar φ d =>
      let (c, c') ← homEnds φ
      let raw : RawSceneLayer :=
        { atom := φ, term := ← ℓ.toExpr, kind := "scalar", left := pfx,
          src := ← actionWires.cWires c, tgt := ← actionWires.cWires c', right := ← actionWires d }
      ls := ls.push raw
      lits := lits.push { raw with left := pfxL, src := ← literalWires c, tgt := ← literalWires c',
                                   right := ← actionWiresLit d, canon? := some k }
      let inner ← try monoidalSub φ catch ex =>
        pure { error? := some (← ex.toMessageData.toString) }
      let lit ← try some <$> literalSub φ inner catch _ => pure none
      scalars := scalars.push { layer := k, diagram := inner, structural? := lit }
    k := k + 1
  let d ← numberSub (← actionWires R.src) ls.toList
  let lit ← try some <$> numberSub (← actionWiresLit R.src) lits.toList catch ex =>
    pure (some { error? := some (← ex.toMessageData.toString) })
  return { Side.ofSub name d with scalars, structural? := lit }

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
  let some (_, l, r) := (← whnfR ty).eq?
    | return { index, mode := if C?.isSome then "action" else "monoidal", goal, fingerprint,
               error? := some "the goal is not an equation" }
  let bicat ← if C?.isSome then pure false else
    try Diagram.Tactic.MathlibCompat.isBicategoryCell l catch _ => pure false
  let mode := if C?.isSome then "action" else if bicat then "bicategory" else "monoidal"
  let mkSide (name : String) (e : Expr) : MetaM Side := do
    try
      match C? with
      | some C => actionSide name C e
      | none => if bicat then bicategorySide name e else monoidalSide name e
    catch ex => return { name, error? := some (← ex.toMessageData.toString) }
  return { index, mode, goal, fingerprint, sides := #[← mkSide "lhs" l, ← mkSide "rhs" r] }

end Diagram.Widget
