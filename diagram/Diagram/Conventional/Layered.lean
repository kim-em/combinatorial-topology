module

public meta import Diagram.Tactic.MathlibCompat
public import Diagram.Tactic.MathlibCompat
public meta import Diagram.Conventional.Lemmas
public import Diagram.Conventional.Lemmas
public import Diagram.Conventional.CoherenceLemmas
public meta import DiagramCoherence

/-!
# Layered (generic-position) string diagrams for morphisms in a monoidal category

`Diagram.Conventional.reify e` reads a morphism `e : X ⟶ Y` in a monoidal category as a
*layered diagram*: a list of layers `l₁ ◁ … ◁ (a ▷ r₁ ▷ … ▷ rₖ)`, each with exactly one
non-structural atom `a`, whose ordered input/output wires are recorded.  Associators and unitors are
forgotten in the representation (they are not cells of the diagram) and reinstated by the
denotation, which composes the layers with `≫` when the boundary objects agree syntactically and
with `⊗≫` otherwise.

The denotation is *proof producing*: `reifyWithProof e` also returns a proof of
`e = denote (reify e)`, assembled from

* the `split_*` congruence lemmas (splitting `f ⊗ₘ g` in the structural skeleton into
  `f ▷ _ ≫ _ ◁ g`, never inside atoms), and
* Mathlib's `monoidal` coherence tactic for the remaining structural difference.

Layers are numbered from `1`, so that in a displayed goal produced by these tactics, layer `k` is
the `k`-th `≫`-factor (as with `slice_lhs`).
-/

public meta section

namespace Diagram.Conventional

open Lean Meta Elab
open CategoryTheory MonoidalCategory
open Diagram.Tactic.MathlibCompat

/-- A layer of a generic-position string diagram: `left ◁ (atom ▷ right)` with ordered wires. -/
abbrev Layer := RawLayer

instance : Inhabited Layer := ⟨⟨[], default, [], [], []⟩⟩

/-- A layered diagram: boundary objects and the list of layers, top to bottom. -/
structure LDiagram where
  /-- The source object (as written in the goal). -/
  src : Expr
  /-- The target object (as written in the goal). -/
  tgt : Expr
  /-- The layers, top (applied first) to bottom. -/
  layers : Array Layer

/-- Source and target objects of a morphism expression. -/
def homEnds (e : Expr) : MetaM (Expr × Expr) := do
  match (← whnfR (← instantiateMVars (← inferType e))).getAppFnArgs with
  | (``Quiver.Hom, #[_, _, X, Y]) => return (X, Y)
  | _ => throwError "diagram: {e} is not a morphism"

/-! ### Monoidal categories and bicategories

The same engine serves morphisms of a monoidal category and 2-cells of a bicategory (T1; the
tactics of `Diagram.Tactic.Bicategory` are the monoidal ones).  The kind of an expression is read off its type: a 2-cell is a
morphism between morphisms `f g : a ⟶ b` of a bicategory, whose wires are 1-cells.  Constructions
(whiskering, `⊗≫`, connectors, exchange lemmas, the coherence closer, the reader) dispatch on it;
recognisers accept both vocabularies, whose constants are distinct. -/

/-- Whether the morphisms of a category (keyed by its object type and `Quiver` instance) are
2-cells of a bicategory, as decided by `isBicategoryCell`. -/
initialize kindCache : IO.Ref (Array ((Expr × Expr) × Bool)) ← IO.mkRef #[]

/-- Is `f` a 2-cell of a bicategory (handled with bicategory operations and `bicategory`), rather
than a morphism of a monoidal category?  Decided once per category by `isBicategoryCell`. -/
def isTwoCell (f : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars (← inferType f))
  unless ty.isAppOfArity ``Quiver.Hom 4 do return false
  let key := (ty.getArg! 0, ty.getArg! 1)
  if let some (_, b) := (← kindCache.get).find? (·.1 == key) then return b
  let b ← try withNewMCtxDepth (isBicategoryCell f) catch _ => pure false
  unless key.1.hasMVar || key.2.hasMVar do
    kindCache.modify fun c => (if c.size ≥ 32 then c.extract 1 c.size else c).push (key, b)
  return b

/-- Whether the objects of a type are 1-cells of a bicategory (keyed by the type). -/
initialize oneCellCache : IO.Ref (Array (Expr × Bool)) ← IO.mkRef #[]

/-- Is `X` a 1-cell of a bicategory (a wire of a 2-cell diagram)? -/
def isOneCell (X : Expr) : MetaM Bool := do
  let T ← instantiateMVars (← inferType X)
  if let some (_, b) := (← oneCellCache.get).find? (·.1 == T) then return b
  let b ← try isTwoCell (← mkAppM ``CategoryStruct.id #[X]) catch _ => pure false
  unless T.hasMVar do
    oneCellCache.modify fun c => (if c.size ≥ 32 then c.extract 1 c.size else c).push (T, b)
  return b

/-- The wires of an object (of a 1-cell, for a bicategory), as seen by Mathlib's recogniser. -/
def wiresOf (X : Expr) : MetaM (List Expr) := do
  if ← isOneCell X then morWires X else objWires X

/-- The structural isomorphisms (associators, unitors, coherence isomorphisms, identities). -/
def isStructuralIsoName (n : Name) : Bool :=
  n == ``MonoidalCategoryStruct.associator || n == ``MonoidalCategoryStruct.leftUnitor ||
  n == ``MonoidalCategoryStruct.rightUnitor || n == ``MonoidalCoherence.iso ||
  n == ``Bicategory.associator || n == ``Bicategory.leftUnitor ||
  n == ``Bicategory.rightUnitor || n == ``BicategoricalCoherence.iso || n == ``Iso.refl

/-- `W ◁ f` (monoidal or bicategorical whiskering, after the kind of `f`). -/
def mkWhiskerLeft (W f : Expr) : MetaM Expr := do
  if ← isTwoCell f then mkAppM ``Bicategory.whiskerLeft #[W, f]
  else mkAppM ``MonoidalCategoryStruct.whiskerLeft #[W, f]

/-- `f ▷ W`. -/
def mkWhiskerRight (f W : Expr) : MetaM Expr := do
  if ← isTwoCell f then mkAppM ``Bicategory.whiskerRight #[f, W]
  else mkAppM ``MonoidalCategoryStruct.whiskerRight #[f, W]

/-- `w₁ ◁ … ◁ wₙ ◁ (x ▷ r₁ ▷ … ▷ rₖ)`. -/
def wrap (left : List Expr) (x : Expr) (right : List Expr) : MetaM Expr := do
  let x ← right.foldlM (fun acc r => mkWhiskerRight acc r) x
  left.foldrM (fun l acc => mkWhiskerLeft l acc) x

/-- The expression of a single layer. -/
def Layer.toExpr (ℓ : Layer) : MetaM Expr := wrap ℓ.left ℓ.atom ℓ.right

/-- Index of the first input wire of the atom. -/
def Layer.pos (ℓ : Layer) : Nat := ℓ.left.length

/-- The input wires of a layer. -/
def Layer.srcWires (ℓ : Layer) : List Expr := ℓ.left ++ ℓ.src ++ ℓ.right

/-- The output wires of a layer. -/
def Layer.tgtWires (ℓ : Layer) : List Expr := ℓ.left ++ ℓ.tgt ++ ℓ.right

/-! ### `MonoidalCoherence` instances without typeclass search

Building `⊗≫` displays synthesises a `MonoidalCoherence X Y` instance per gap, and that search
(2–6 ms each) was about half of the time of the R5 re-proofs.  `monCohInst?` finds the same
instance directly: a depth-first search over Mathlib's instances, matched structurally, trying
them in the order `synthInstance` would (`getInstancesLazy`, last first).  For goals without
metavariables tabled resolution then returns the same first answer.  Anything unexpected (a
local or unknown instance, a non-canonical tensor, metavariables) gives `none`, and the caller
falls back to `synthInstance`; `diagram.coherenceInst.check` compares the two. -/

register_option diagram.compiledCoherenceInst : Bool := {
  defValue := true
  descr := "diagram: build MonoidalCoherence instances without typeclass search"
}

register_option diagram.compiledCoherenceInst.check : Bool := {
  defValue := false
  descr := "diagram: check compiled MonoidalCoherence instances against synthInstance"
}

/-- The monoidal structure `(C, cat, mon, struct)` and levels `[v, u]` read off the first
tensor product or unit in `es`. -/
private partial def monStructIn? (es : List Expr) :
    Option (Expr × Expr × Expr × Expr × List Level) :=
  es.firstM fun e => go e
where
  go (e : Expr) : Option (Expr × Expr × Expr × Expr × List Level) :=
    let s? : Option Expr :=
      if e.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 ||
        e.isAppOfArity ``MonoidalCategoryStruct.tensorUnit 3 then some (e.getArg! 2) else none
    match s? with
    | some s =>
      if s.isAppOfArity ``MonoidalCategory.toMonoidalCategoryStruct 3 then
        some (e.getArg! 0, e.getArg! 1, s.getArg! 2, s, e.getAppFn.constLevels!)
      else none
    | none =>
      if e.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 then none
      else e.getAppArgs.toList.firstM go

/-- `MonoidalCoherence X Y` by the search described above; `none` to fall back. -/
partial def monCohInst? (X Y : Expr) : MetaM (Option Expr) := do
  if X.hasMVar || Y.hasMVar then return none
  if (← getLocalInstances).any (·.className == ``MonoidalCoherence) then return none
  let some (C, cat, mon, st, lv) := monStructIn? [X, Y] |
    trace[Diagram.coherence] "monCohInst: no structure in {X} / {Y}"; return none
  let tensor? (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 && e.getArg! 2 == st then
      some (e.getArg! 3, e.getArg! 4) else none
  let isUnit (e : Expr) : Bool :=
    e.isAppOfArity ``MonoidalCategoryStruct.tensorUnit 3 && e.getArg! 2 == st
  let unit := mkApp3 (mkConst ``MonoidalCategoryStruct.tensorUnit lv) C cat st
  let tensor (a b : Expr) := mkApp5 (mkConst ``MonoidalCategoryStruct.tensorObj lv) C cat st a b
  let inst (n : Name) (args : Array Expr) := mkAppN (mkConst n lv) (#[C, cat, mon] ++ args)
  -- An object whose head is some other reducible constant might unfold to a tensor product,
  -- which the discrimination tree would see and we would not.
  let isOpaque (e : Expr) : MetaM Bool := do
    if (tensor? e).isSome || isUnit e then return true
    if e.isAppOf ``MonoidalCategoryStruct.tensorObj ||
      e.isAppOf ``MonoidalCategoryStruct.tensorUnit then return false
    match e.getAppFn with
    | .const n _ => return !(← isReducible n)
    | .fvar _ | .proj .. => return true
    | _ => return false
  -- Do `a` and `b` unify, as the instance's conclusion would need?
  let same (a b : Expr) : MetaM Bool := do
    if a == b then return true
    withTransparency .instances <| isDefEq a b
  let memo ← IO.mkRef (∅ : Std.HashMap (Expr × Expr) (Option Expr))
  let rec search (fuel : Nat) (X Y : Expr) : OptionT MetaM (Option Expr) := do
    if let some r := (← memo.get)[(X, Y)]? then return r
    let fuel + 1 := fuel | failure
    unless (← isOpaque X) && (← isOpaque Y) do
      trace[Diagram.coherence] "monCohInst: not opaque {X} / {Y}"; failure
    let goal := mkApp4 (mkConst ``MonoidalCoherence lv) C cat X Y
    let cands ← SynthInstance.getInstancesLazy goal
    let mut res := none
    for c in cands.reverse do
      let .const n _ := c.val | failure
      -- Parenthesised, so the arms are terms rather than part of this `do` block.
      let r? : Option Expr ← (match n with
        | ``MonoidalCoherence.refl => do
          let ok ← same X Y
          let true := ok | pure none
          pure (some (mkApp3 (mkConst n lv) C cat X))
        | ``MonoidalCoherence.whiskerLeft => do
          let some (a, b) := tensor? X | pure none
          let some (a', c) := tensor? Y | pure none
          let ok ← same a a'
          let true := ok | pure none
          let some i ← search fuel b c | pure none
          pure (some (inst n #[a, b, c, i]))
        | ``MonoidalCoherence.whiskerRight => do
          let some (a, c) := tensor? X | pure none
          let some (b, c') := tensor? Y | pure none
          let ok ← same c c'
          let true := ok | pure none
          let some i ← search fuel a b | pure none
          pure (some (inst n #[a, b, c, i]))
        | ``MonoidalCoherence.tensor_right => do
          let some (a', b) := tensor? Y | pure none
          let ok ← same X a'
          let true := ok | pure none
          let some i ← search fuel unit b | pure none
          pure (some (inst n #[X, b, i]))
        | ``MonoidalCoherence.tensor_right' => do
          let some (a, b) := tensor? X | pure none
          let ok ← same a Y
          let true := ok | pure none
          let some i ← search fuel b unit | pure none
          pure (some (inst n #[Y, b, i]))
        | ``MonoidalCoherence.left => do
          let some (u, a) := tensor? X | pure none
          let true := isUnit u | pure none
          let some i ← search fuel a Y | pure none
          pure (some (inst n #[a, Y, i]))
        | ``MonoidalCoherence.left' => do
          let some (u, b) := tensor? Y | pure none
          let true := isUnit u | pure none
          let some i ← search fuel X b | pure none
          pure (some (inst n #[X, b, i]))
        | ``MonoidalCoherence.right => do
          let some (a, u) := tensor? X | pure none
          let true := isUnit u | pure none
          let some i ← search fuel a Y | pure none
          pure (some (inst n #[a, Y, i]))
        | ``MonoidalCoherence.right' => do
          let some (b, u) := tensor? Y | pure none
          let true := isUnit u | pure none
          let some i ← search fuel X b | pure none
          pure (some (inst n #[X, b, i]))
        | ``MonoidalCoherence.assoc => do
          let some (ab, c) := tensor? X | pure none
          let some (a, b) := tensor? ab | pure none
          let some i ← search fuel (tensor a (tensor b c)) Y | pure none
          pure (some (inst n #[a, b, c, Y, i]))
        | ``MonoidalCoherence.assoc' => do
          let some (ab, c) := tensor? Y | pure none
          let some (a, b) := tensor? ab | pure none
          let some i ← search fuel X (tensor a (tensor b c)) | pure none
          pure (some (inst n #[X, a, b, c, i]))
        | _ => do trace[Diagram.coherence] "monCohInst: unknown instance {n}"; failure)
      if let some r := r? then
        res := some r
        break
    memo.modify (·.insert (X, Y) res)
    return res
  match ← (search 256 X Y).run with
  | some (some i) => return some i
  | _ => return none

/-- A `MonoidalCoherence X Y` instance: `monCohInst?` if possible, else `synthInstance`. -/
def synthMonCoh (X Y : Expr) : MetaM Expr := do
  let opts ← getOptions
  let viaTC : MetaM Expr := do synthInstance (← mkAppM ``MonoidalCoherence #[X, Y])
  unless diagram.compiledCoherenceInst.get opts do return ← viaTC
  let some i ← perfNode "monCohInst" <| monCohInst? X Y | viaTC
  if diagram.compiledCoherenceInst.check.get opts then
    let j ← instantiateMVars (← viaTC)
    unless i == j do
      IO.eprintln s!"COMPILED-COHERENCE-INST-MISMATCH {← ppExpr X} → {← ppExpr Y}:\n  \
        {← ppExpr i}\nvs\n  {← ppExpr j}"
      throwError "diagram: compiled MonoidalCoherence instance differs:{indentExpr i}\
        \nvs{indentExpr j}"
  return i

/-- The structural isomorphism `⊗𝟙.hom : X ⟶ Y` chosen by `MonoidalCoherence` (by
`BicategoricalCoherence` for 1-cells `X Y`). -/
def coherenceHom (X Y : Expr) : MetaM Expr := do
  if ← isOneCell X then
    let inst ← synthInstance (← mkAppM ``BicategoricalCoherence #[X, Y])
    let iso ← mkAppOptM ``BicategoricalCoherence.iso #[none, none, none, none, X, Y, inst]
    return ← mkAppM ``Iso.hom #[iso]
  let inst ← synthMonCoh X Y
  let iso ← mkAppOptM ``MonoidalCoherence.iso #[none, none, X, Y, inst]
  mkAppM ``Iso.hom #[iso]

/-- `f ⊗≫ g`, with the instance from `synthMonCoh` (`mkAppM` would search for it). -/
def mkMonoidalComp (f g : Expr) : MetaM Expr := do
  let (W, X) ← homEnds f
  let (Y, Z) ← homEnds g
  let inst ← synthMonCoh X Y
  mkAppOptM ``monoidalComp #[none, none, W, X, Y, Z, inst, f, g]

private def sameObj (X Y : Expr) : MetaM Bool := withReducible <| isDefEq X Y

/-- Compose a list of morphisms from `src` to `tgt`, using `≫` where the boundaries agree up to
reducible defeq and `⊗≫` (or an explicit `⊗𝟙`) where they only agree up to coherence. -/
def glue (src tgt : Expr) (fs : List Expr) : MetaM Expr := do
  match fs with
  | [] =>
    if ← sameObj src tgt then mkAppM ``CategoryStruct.id #[src] else coherenceHom src tgt
  | f₀ :: _ =>
    let (s₀, _) ← homEnds f₀
    let fs ← if ← sameObj src s₀ then pure fs else pure ((← coherenceHom src s₀) :: fs)
    let (_, t₁) ← homEnds fs.getLast!
    let fs ← if ← sameObj t₁ tgt then pure fs else pure (fs ++ [← coherenceHom t₁ tgt])
    go fs
where
  go : List Expr → MetaM Expr
    | [] => unreachable!
    | [f] => return f
    | f :: rest => do
      let g ← go rest
      let (_, t) ← homEnds f
      let (s, _) ← homEnds g
      if ← sameObj t s then mkAppM ``CategoryStruct.comp #[f, g]
      else if ← isTwoCell f then mkAppM ``bicategoricalComp #[f, g]
      else mkMonoidalComp f g

/-- The denotation of a layered diagram. -/
def LDiagram.denote (D : LDiagram) : MetaM Expr := do
  glue D.src D.tgt (← D.layers.toList.mapM Layer.toExpr)

/-! ## Splitting `⊗ₘ` in the structural skeleton -/

/-- Split every `f ⊗ₘ g` reachable through `≫`, `◁`, `▷`, `⊗ₘ` and `⊗≫` into
`f ▷ _ ≫ _ ◁ g`.  Returns the new expression and a proof of `e = e'` (`none` if unchanged). -/
partial def split (e : Expr) : MetaM (Expr × Option Expr) := do
  let e ← instantiateMVars e
  let refl? (x : Expr) (p : Option Expr) : MetaM Expr := do
    match p with | some p => pure p | none => mkEqRefl x
  match e.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    let (f', pf) ← split f
    let (g', pg) ← split g
    if pf.isNone && pg.isNone then return (e, none)
    return (← mkAppM ``CategoryStruct.comp #[f', g'],
      some (← mkAppM ``split_comp #[← refl? f pf, ← refl? g pg]))
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, W, _, _, f]) =>
    let (f', pf) ← split f
    let some pf := pf | return (e, none)
    return (← mkAppM ``MonoidalCategoryStruct.whiskerLeft #[W, f'],
      some (← mkAppM ``split_whiskerLeft #[W, pf]))
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, W]) =>
    let (f', pf) ← split f
    let some pf := pf | return (e, none)
    return (← mkAppM ``MonoidalCategoryStruct.whiskerRight #[f', W],
      some (← mkAppM ``split_whiskerRight #[pf, W]))
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let (f', pf) ← split f
    let (g', pg) ← split g
    let (_, Y) ← homEnds f
    let (X', _) ← homEnds g
    let e' ← mkAppM ``CategoryStruct.comp #[
      ← mkAppM ``MonoidalCategoryStruct.whiskerRight #[f', X'],
      ← mkAppM ``MonoidalCategoryStruct.whiskerLeft #[Y, g']]
    return (e', some (← mkAppM ``split_tensorHom #[← refl? f pf, ← refl? g pg]))
  | (``monoidalComp, #[_, _, _, _, _, _, _, f, g]) =>
    let (f', pf) ← split f
    let (g', pg) ← split g
    if pf.isNone && pg.isNone then return (e, none)
    -- Same ends, so `e`'s own instance still fits.
    return (mkAppN e.getAppFn (e.getAppArgs.set! 7 f' |>.set! 8 g'),
      some (← mkAppM ``split_monoidalComp #[← refl? f pf, ← refl? g pg]))
  | _ => return (e, none)

register_option diagram.auxCoherence : Bool := {
  defValue := true
  descr := "diagram tactics: prove each coherence step as an auxiliary lemma"
}

register_option diagram.compiledCoherence : Bool := {
  defValue := true
  descr := "diagram tactics: try the compiled coherence prover (DiagramCoherence) before `monoidal`"
}

register_option diagram.compiledCoherence.kernelCheck : Bool := {
  defValue := false
  descr := "diagram tactics: check each compiled coherence proof in the kernel before using it, \
    falling back to `monoidal` if it is rejected (slow: the check waits for the kernel \
    environment; for debugging the compiled prover)"
}

/-- Prove `lhs = rhs` where both sides have the same layered diagram, i.e. they differ only by
structural isomorphisms and by the splitting of `⊗ₘ`. -/
def proveCoherent (lhs rhs : Expr) : MetaM Expr := perfNode "proveCoherent" do
  if ← withReducible <| isDefEq lhs rhs then return ← mkEqRefl lhs
  let aux := diagram.auxCoherence.get (← getOptions)
  if ← isTwoCell lhs then
    -- As below: the compiled prover first (`DiagramCoherence.Bicategory`), Mathlib's
    -- `bicategory` as the fallback.
    if diagram.compiledCoherence.get (← getOptions) then
      if let some p ← perfNode "compiled" <| Diagram.Coherence.Bicat.prove? lhs rhs then
        let ty ← mkEq lhs rhs
        let ok ← if diagram.compiledCoherence.kernelCheck.get (← getOptions) then
            perfNode "kernel" <| Diagram.Coherence.kernelAccepts ty p
          else pure true
        if ok then
          return ← if aux then perfNode "auxLemma" <| mkAuxTheorem ty p else pure p
        trace[Diagram.perf] "compiled coherence proof rejected by the kernel"
    let m ← mkFreshExprMVar (← mkEq lhs rhs)
    try perfNode "bicategory" <| closeByBicategory m.mvarId!
    catch ex => throwError "diagram: the two sides are not equal up to coherence:{indentExpr lhs}\
        \nand{indentExpr rhs}\n{ex.toMessageData}"
    let p ← instantiateMVars m
    return ← if aux then perfNode "auxLemma" <| mkAuxTheorem (← mkEq lhs rhs) p else pure p
  let (l', pl) ← split lhs
  let (r', pr) ← split rhs
  -- The compiled prover first (`DiagramCoherence`), Mathlib's `monoidal` as the fallback when the
  -- goal is outside its fragment.  Its proofs are well typed by construction (it reads only
  -- operations over the goal's own instances); the kernel checks them with the theorem.
  if diagram.compiledCoherence.get (← getOptions) then
    if let some q ← perfNode "compiled" <| Diagram.Coherence.prove? l' r' then
      let mut p := q
      if let some pl := pl then p ← mkEqTrans pl p
      if let some pr := pr then p ← mkEqTrans p (← mkEqSymm pr)
      let ty ← mkEq lhs rhs
      let ok ← if diagram.compiledCoherence.kernelCheck.get (← getOptions) then
          perfNode "kernel" <| Diagram.Coherence.kernelAccepts ty p
        else pure true
      if ok then
        if aux then return ← perfNode "auxLemma" <| mkAuxTheorem ty p
        return p
      trace[Diagram.perf] "compiled coherence proof rejected by the kernel"
  let m ← mkFreshExprMVar (← mkEq l' r')
  try closeByMonoidal m.mvarId!
  catch ex => throwError "diagram: the two sides are not equal up to coherence:{indentExpr lhs}\
      \nand{indentExpr rhs}\n{ex.toMessageData}"
  let mut p ← instantiateMVars m
  if let some pl := pl then p ← mkEqTrans pl p
  if let some pr := pr then p ← mkEqTrans p (← mkEqSymm pr)
  -- Coherence proofs are large; checking each as its own auxiliary lemma keeps the proof term of
  -- the theorem small (and identical coherence steps are shared).
  if aux then
    p ← perfNode "auxLemma" <| mkAuxTheorem (← mkEq lhs rhs) p
  return p

/-! ## Canonical displays as chains of factors

A canonical display `glue src tgt layers` is a right-nested composite whose factors are the layers,
with a coherence connector `⊗𝟙.hom` wherever two boundaries differ syntactically (written
`f ⊗≫ g`, which unfolds to `f ≫ ⊗𝟙.hom ≫ g`).  Reading a canonical display back needs no
normalisation (`reifyCanon?`), and a step that only changes a window of layers is proved on that
window and lifted to the whole chain by reassociation and congruence (`liftCore`), instead of
running coherence over the whole diagram.  All terms here are built with explicit arguments
(`ChainCtx`), without unification. -/

/-- Is `f` a coherence connector `⊗𝟙.hom`? -/
def isConnector (f : Expr) : Bool :=
  f.isAppOfArity ``Iso.hom 5 && ((f.getArg! 4).isAppOfArity ``MonoidalCoherence.iso 5 ||
    (f.getArg! 4).isAppOfArity ``BicategoricalCoherence.iso 7)

/-- A factor of a chain with its source and target. -/
structure Fac where
  /-- The morphism. -/
  e : Expr
  /-- Its source. -/
  src : Expr
  /-- Its target. -/
  tgt : Expr
deriving Inhabited

/-- A factor, with its ends computed by type inference. -/
def Fac.of (e : Expr) : MetaM Fac := do
  let (X, Y) ← homEnds e
  return { e, src := X, tgt := Y }

/-- The factors of a right-nested composite, unfolding `f ⊗≫ g` to `f ≫ ⊗𝟙.hom ≫ g`, together
with the subterm (*node*) of `e` that starts at each non-connector factor. -/
partial def chainFactorsNodes (e : Expr) : MetaM (Array Expr × Array (Option Expr)) := do
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    let (fs, ns) ← chainFactorsNodes (e.getArg! 6)
    return (#[e.getArg! 5] ++ fs, #[some e] ++ ns)
  if e.isAppOfArity ``monoidalComp 9 || e.isAppOfArity ``bicategoricalComp 11 then
    if let some e' ← unfoldDefinition? e then
      if e'.isAppOfArity ``CategoryStruct.comp 7 && (e'.getArg! 6).isAppOfArity
          ``CategoryStruct.comp 7 then
        let c := (e'.getArg! 6).getArg! 5
        let k := e.getAppNumArgs
        let (fs, ns) ← chainFactorsNodes (e.getArg! (k - 1))
        return (#[e.getArg! (k - 2), c] ++ fs, #[some e, none] ++ ns)
  return (#[e], #[some e])

/-- The factors of a right-nested composite (see `chainFactorsNodes`). -/
def chainFactors (e : Expr) : MetaM (Array Expr) := return (← chainFactorsNodes e).1

/-- The category data needed to build composites and chain lemmas with explicit arguments. -/
structure ChainCtx where
  /-- Hom universe. -/
  v : Level
  /-- Object universe. -/
  u : Level
  /-- The category. -/
  C : Expr
  /-- Its `Category` instance. -/
  cat : Expr
  /-- The `CategoryStruct` instance used by the compositions of the display. -/
  cs : Expr

/-- The category data of a morphism `e`, reusing the composition instance of `e` if any. -/
def ChainCtx.of (e : Expr) : MetaM ChainCtx := do
  let ty ← whnfR (← inferType e)
  unless ty.isAppOfArity ``Quiver.Hom 4 do throwError "diagram: {e} is not a morphism"
  let C := ty.getArg! 0
  let q := ty.getArg! 1
  let cs ← if e.isAppOfArity ``CategoryStruct.comp 7 then pure (e.getArg! 1)
    else if q.isAppOfArity ``CategoryStruct.toQuiver 2 then pure (q.getArg! 1)
    else
      let .const _ [v', u] := ty.getAppFn | throwError "diagram: {e} is not a morphism"
      let some v := v'.dec | throwError "diagram: unexpected universe of morphisms in{indentExpr e}"
      synthInstance (mkApp (.const ``CategoryStruct [v, u]) C)
  let .const _ [v, u] := (← whnfR (← inferType cs)).getAppFn
    | throwError "diagram: unexpected category structure{indentExpr cs}"
  let cat ← synthInstance (mkApp (.const ``Category [v, u]) C)
  return { v, u, C, cat, cs }

/-- `f ≫ g`. -/
def ChainCtx.comp (x : ChainCtx) (f g : Fac) : Fac :=
  let e := mkAppN (.const ``CategoryStruct.comp [x.v, x.u]) #[x.C, x.cs, f.src, f.tgt, g.tgt, f.e, g.e]
  ⟨e, f.src, g.tgt⟩

/-- `f₁ ≫ (f₂ ≫ … ≫ fₙ)` for a nonempty list. -/
def ChainCtx.chain (x : ChainCtx) : List Fac → Fac
  | [] => default
  | [f] => f
  | f :: fs => x.comp f (x.chain fs)

/-- An equation between two morphisms, with its proof. -/
structure PEq where
  /-- Left-hand side. -/
  lhs : Fac
  /-- Right-hand side. -/
  rhs : Fac
  /-- The proof. -/
  pf : Expr

/-- `chain ws ≫ R = chain (ws ++ [R])`. -/
def ChainCtx.assoc (x : ChainCtx) : List Fac → Fac → MetaM PEq
  | [], R => do return ⟨R, R, ← mkEqRefl R.e⟩
  | [w], R => do let t := x.comp w R; return ⟨t, t, ← mkEqRefl t.e⟩
  | w :: ws, R => do
    let c := x.chain ws
    let q ← x.assoc ws R
    let pf := mkAppN (.const ``chain_assoc_step [x.v, x.u])
      #[x.C, x.cat, w.src, w.tgt, c.tgt, R.tgt, w.e, c.e, R.e, q.rhs.e, q.pf]
    return ⟨x.comp (x.comp w c) R, x.comp w q.rhs, pf⟩

/-- `f ≫ lhs = f ≫ rhs`. -/
def ChainCtx.congrLeft (x : ChainCtx) (f : Fac) (p : PEq) : PEq :=
  ⟨x.comp f p.lhs, x.comp f p.rhs, mkAppN (.const ``chain_congr_left [x.v, x.u])
    #[x.C, x.cat, f.src, f.tgt, p.lhs.tgt, f.e, p.lhs.e, p.rhs.e, p.pf]⟩

/-- `lhs ≫ g = rhs ≫ g`. -/
def ChainCtx.congrRight (x : ChainCtx) (p : PEq) (g : Fac) : PEq :=
  ⟨x.comp p.lhs g, x.comp p.rhs g, mkAppN (.const ``chain_congr_right [x.v, x.u])
    #[x.C, x.cat, p.lhs.src, p.lhs.tgt, g.tgt, p.lhs.e, p.rhs.e, p.pf, g.e]⟩

/-- Given `hW : chain W = chain G` (up to definitional unfolding), prove
`chain (pre ++ W ++ [R]) = chain (pre ++ G ++ [R])` (without `R` if `R? = none`). -/
def ChainCtx.liftCore (x : ChainCtx) (pre W G : List Fac) (hW : Expr) (R? : Option Fac) :
    MetaM PEq := perfNode "liftWindow" do
  let lW := x.chain W
  let lG := x.chain G
  let mut p : PEq := ⟨lW, lG, ← mkExpectedTypeHint hW (← mkEq lW.e lG.e)⟩
  if let some R := R? then
    let q₁ ← x.assoc W R
    let q₂ := x.congrRight p R
    let q₃ ← x.assoc G R
    p := ⟨q₁.rhs, q₃.rhs, ← mkEqTrans (← mkEqTrans (← mkEqSymm q₁.pf) q₂.pf) q₃.pf⟩
  for f in pre.reverse do
    p := x.congrLeft f p
  return p

/-- The display of a list of factors followed by an optional display `R?`: `f ⊗≫ g` where a
layer is followed by a connector, `f ≫ g` otherwise.  Also returns the node of each layer factor
(the display subterm starting at it). -/
def ChainCtx.display (x : ChainCtx) (fs : List Fac) (R? : Option Fac) : Fac × List Expr :=
  go fs
where
  go : List Fac → Fac × List Expr
    | [] => match R? with | some R => (R, []) | none => (default, [])
    | [f] => match R? with
      | some R => let t := x.comp f R; (t, if isConnector f.e then [] else [t.e])
      | none => (f, if isConnector f.e then [] else [f.e])
    | f :: c :: gs =>
      if !isConnector f.e && isConnector c.e && (!gs.isEmpty || R?.isSome) then
        let (g, ns) := go gs
        let iso := c.e.getArg! 4
        let comp := if iso.isAppOfArity ``MonoidalCoherence.iso 5 then
            mkAppN (.const ``monoidalComp iso.getAppFn.constLevels!)
              #[x.C, iso.getArg! 1, f.src, f.tgt, g.src, g.tgt, iso.getArg! 4, f.e, g.e]
          else  -- `BicategoricalCoherence.iso B inst a b f g self`
            mkAppN (.const ``bicategoricalComp iso.getAppFn.constLevels!)
              #[iso.getArg! 0, iso.getArg! 1, iso.getArg! 2, iso.getArg! 3, f.src, f.tgt, g.src,
                g.tgt, iso.getArg! 6, f.e, g.e]
        let t : Fac := ⟨comp, f.src, g.tgt⟩
        (t, t.e :: ns)
      else
        let (g, ns) := go (c :: gs)
        let t := x.comp f g
        (t, if isConnector f.e then ns else t.e :: ns)

/-- The wires of an object, syntactically where possible (free variables are single wires),
otherwise as seen by Mathlib's recogniser. -/
partial def wiresFast (X : Expr) : MetaM (List Expr) := do
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 then
    return (← wiresFast (X.getArg! 3)) ++ (← wiresFast (X.getArg! 4))
  if X.isAppOf ``MonoidalCategoryStruct.tensorUnit then return []
  if X.isFVar then return [X]
  wiresOf X

/-- A whiskering object that is a single wire of a canonical layer. -/
private def isWireLeaf (W : Expr) : Bool :=
  !(W.isAppOf ``MonoidalCategoryStruct.tensorObj || W.isAppOf ``MonoidalCategoryStruct.tensorUnit ||
    W.isAppOf ``CategoryStruct.comp || W.isAppOf ``CategoryStruct.id)

/-- Could `f` be the atom of a layer (not composite, whiskered, an identity or structural)? -/
private def isAtomCandidate (f : Expr) : Bool :=
  let structural := (f.isAppOfArity ``Iso.hom 5 || f.isAppOfArity ``Iso.inv 5) &&
    match (f.getArg! 4).getAppFn.constName? with
    | some n => isStructuralIsoName n
    | none => false
  !(structural || f.isAppOf ``CategoryStruct.comp || f.isAppOf ``monoidalComp ||
    f.isAppOf ``bicategoricalComp ||
    f.isAppOf ``MonoidalCategoryStruct.whiskerLeft ||
    f.isAppOf ``MonoidalCategoryStruct.whiskerRight ||
    f.isAppOf ``Bicategory.whiskerLeft || f.isAppOf ``Bicategory.whiskerRight ||
    f.isAppOf ``MonoidalCategoryStruct.tensorHom || f.isAppOf ``CategoryStruct.id ||
    f.isMVar)

/-- Read a factor `l₁ ◁ … ◁ (a ▷ r₁ ▷ … ▷ rₖ)` of a canonical display as a layer. -/
def parseLayer? (f : Expr) : MetaM (Option Layer) := do
  let mut x := f
  let mut left : Array Expr := #[]
  -- `MonoidalCategoryStruct.whiskerLeft C cat st W Y Z g` / `Bicategory.whiskerLeft B inst a b c W g h η`
  let isWL (x : Expr) := x.isAppOfArity ``MonoidalCategoryStruct.whiskerLeft 7 ||
    x.isAppOfArity ``Bicategory.whiskerLeft 9
  let isWR (x : Expr) := x.isAppOfArity ``MonoidalCategoryStruct.whiskerRight 7 ||
    x.isAppOfArity ``Bicategory.whiskerRight 9
  while isWL x do
    let k := x.getAppNumArgs
    let W := x.getArg! (k - 4)
    unless isWireLeaf W do return none
    left := left.push W
    x := x.getArg! (k - 1)
  let mut right : List Expr := []
  while isWR x do
    let k := x.getAppNumArgs
    let W := x.getArg! (k - 1)
    unless isWireLeaf W do return none
    right := W :: right
    x := x.getArg! (k - 2)
  unless isAtomCandidate x do return none
  -- A reducible head (e.g. `leftZigzag`, an `abbrev`) is not an atom: Mathlib's reader sees
  -- through it.
  if let some n := x.getAppFn.constName? then
    if (← getReducibilityStatus n) matches .reducible then
      unless (← getEnv).isProjectionFn n do return none
  let (X, Y) ← homEnds x
  return some { left := left.toList, atom := x, src := ← wiresFast X, tgt := ← wiresFast Y, right }

/-- A display read as a chain of whiskered atoms: its layered diagram, its factors (connectors
explicit), the factor index of each layer and the display subterm starting at each layer. -/
structure Canon where
  /-- The layered diagram. -/
  D : LDiagram
  /-- The factors of the display (connectors explicit). -/
  F : Array Fac
  /-- `pos[k]` is the index in `F` of layer `k` (0-based). -/
  pos : Array Nat
  /-- `nodes[k]` is the subterm of the display starting at layer `k`. -/
  nodes : Array Expr
  /-- The category data. -/
  ctx : ChainCtx

/-- Recently produced or read displays (keyed by the display expression), so that consecutive
steps do not re-read the diagram.  Expressions mention the free variables of their own goal, so a
hit is the same diagram. -/
initialize canonCache : IO.Ref (Array (Expr × Canon)) ← IO.mkRef #[]

/-- Remember the reading of a display. -/
def Canon.remember (disp : Expr) (C : Canon) : MetaM Unit := do
  canonCache.modify fun c => (if c.size ≥ 16 then c.extract 1 c.size else c).push (disp, C)

/-- If `e` is a chain of whiskered atoms and connectors (as produced by `LDiagram.denote`), read it
without normalisation. -/
def reifyCanon? (e : Expr) : MetaM (Option Canon) := perfNode "reifyCanon?" do
  let e ← instantiateMVars e
  if e.hasExprMVar then return none
  if let some (_, C) := (← canonCache.get).find? (·.1 == e) then return some C
  let (fs, ns) ← chainFactorsNodes e
  let (X, Y) ← homEnds e
  let mut layers : Array Layer := #[]
  let mut pos : Array Nat := #[]
  let mut nodes : Array Expr := #[]
  let mut F : Array Fac := #[]
  for k in [0:fs.size] do
    let f := fs[k]!
    F := F.push (← Fac.of f)
    if isConnector f then continue
    let some ℓ ← parseLayer? f | return none
    let some n := ns[k]! | return none
    layers := layers.push ℓ
    pos := pos.push k
    nodes := nodes.push n
  if layers.isEmpty then return none
  let C : Canon := { D := { src := X, tgt := Y, layers }, F, pos, nodes, ctx := ← ChainCtx.of e }
  C.remember e
  return some C

/-- First factor index of the window around layer `k` (including a connector above it). -/
def Canon.start (C : Canon) (k : Nat) : Nat :=
  let p := C.pos[k]!
  if p > 0 && isConnector C.F[p - 1]!.e then p - 1 else p

/-- Last factor index of the window around layer `k` (including a connector below it). -/
def Canon.stop (C : Canon) (k : Nat) : Nat :=
  let p := C.pos[k]!
  if p + 1 < C.F.size && isConnector C.F[p + 1]!.e then p + 1 else p

/-! ## Reification -/

/-- Recently normalised morphisms that are not canonical displays (typically the goal as
written), so that the several readings of one step normalise it once. -/
initialize reifyCache : IO.Ref (Array (Expr × LDiagram)) ← IO.mkRef #[]

register_option diagram.compiledReader : Bool := {
  defValue := true
  descr := "diagram tactics: read layers with the compiled normaliser (DiagramCoherence) before \
    Mathlib's `BicategoryLike.eval`"
}

register_option diagram.compiledReader.check : Bool := {
  defValue := false
  descr := "diagram tactics: check that the compiled layer reader agrees with Mathlib's \
    `BicategoryLike.eval` (for debugging the reader)"
}

/-- The layers of a morphism (after splitting `⊗ₘ`), read by Mathlib's `BicategoryLike.eval`. -/
def mathlibLayers (e : Expr) : MetaM (List RawLayer) := do
  if ← isTwoCell e then normalLayersBicat e else normalLayers (← split e).1

/-- The layers of a morphism: by the compiled normaliser of `DiagramCoherence` (the normal form of
its coherence prover), falling back to Mathlib's `BicategoryLike.eval`. -/
private def structuralHomNames : List Name :=
  [``CategoryStruct.id, ``CategoryStruct.comp, ``MonoidalCategoryStruct.whiskerLeft,
    ``MonoidalCategoryStruct.whiskerRight, ``MonoidalCategoryStruct.tensorHom, ``monoidalComp,
    ``Bicategory.whiskerLeft, ``Bicategory.whiskerRight, ``bicategoricalComp]

private def structuralIsoBuilders : List Name :=
  [``Iso.symm, ``Iso.trans, ``whiskerLeftIso, ``whiskerRightIso, ``tensorIso,
    ``Bicategory.whiskerLeftIso, ``Bicategory.whiskerRightIso]

/-- Is `a` (an atom read by the compiled reader) a structural morphism after all? -/
private def structuralAtom (a : Expr) : Bool :=
  match a.getAppFn.constName? with
  | some n =>
    structuralHomNames.contains n ||
    ((n == ``Iso.hom || n == ``Iso.inv) && a.getAppNumArgs == 5 &&
      match (a.getArg! 4).getAppFn.constName? with
      | some m => isStructuralIsoName m || structuralIsoBuilders.contains m
      | none => false)
  | none => false

/-- Is `w` (a wire read by the compiled reader) a tensor product, unit or composite after all? -/
private def structuralWire (w : Expr) : Bool :=
  match w.getAppFn.constName? with
  | some n => n == ``MonoidalCategoryStruct.tensorObj || n == ``MonoidalCategoryStruct.tensorUnit ||
      n == ``CategoryStruct.comp || n == ``CategoryStruct.id
  | none => false

def readLayers (e : Expr) : MetaM (List RawLayer) := do
  let opts ← getOptions
  unless diagram.compiledReader.get opts do return ← mathlibLayers e
  let two ← isTwoCell e
  let r ← perfNode "compiledReader" <|
    if two then Diagram.Coherence.Bicat.layers? e else Diagram.Coherence.layers? e
  let some ls := r | mathlibLayers e
  -- The compiled reader recognises structure only over the canonical instance path.  Under
  -- another path, defeq but not syntactically equal (e.g. `Quotient.monoidalCategoryStruct` for a
  -- presented category), an associator would come back as an atom and a tensor product as one
  -- wire.  Mathlib reads those, so defer to it.
  if ls.any fun ℓ => structuralAtom ℓ.atom ||
      (ℓ.left ++ ℓ.src ++ ℓ.tgt ++ ℓ.right).any structuralWire then
    trace[Diagram.perf] "compiled reader: structure over a non-canonical instance; using Mathlib"
    return ← mathlibLayers e
  let ls := ls.map fun ℓ =>
    ({ left := ℓ.left, atom := ℓ.atom, src := ℓ.src, tgt := ℓ.tgt, right := ℓ.right } : RawLayer)
  if diagram.compiledReader.check.get opts then
    let ms ← mathlibLayers e
    let key (ℓ : RawLayer) := (ℓ.left, ℓ.atom, ℓ.src, ℓ.tgt, ℓ.right)
    unless ls.map key == ms.map key do
      let fmt (ℓ : RawLayer) : MessageData := m!"{ℓ.left} {ℓ.atom} {ℓ.src} {ℓ.tgt} {ℓ.right}"
      let msg := m!"diagram: the compiled layer reader disagrees with Mathlib on{indentExpr e}\n\
        compiled:{indentD (MessageData.joinSep (ls.map fmt) Format.line)}\n\
        Mathlib:{indentD (MessageData.joinSep (ms.map fmt) Format.line)}"
      -- printed directly, since callers may catch errors and fall back
      IO.eprintln s!"COMPILED-READER-MISMATCH {← msg.toString}"
      throwError msg
  return ls

/-- Read a morphism as a layered diagram. -/
def reify (e : Expr) : MetaM LDiagram := perfNode "reify" do
  if let some C ← reifyCanon? e then return C.D
  let e ← instantiateMVars e
  if let some (_, D) := (← reifyCache.get).find? (·.1 == e) then return D
  let (X, Y) ← homEnds e
  let layers ← readLayers e
  let D : LDiagram := { src := X, tgt := Y, layers := layers.toArray }
  unless e.hasMVar do
    reifyCache.modify fun c => (if c.size ≥ 8 then c.extract 1 c.size else c).push (e, D)
  return D

/-- Read a morphism as a layered diagram, and prove `e = denote (reify e)`. -/
def reifyWithProof (e : Expr) : MetaM (LDiagram × Expr × Expr) := do
  let D ← reify e
  let d ← D.denote
  return (D, d, ← proveCoherent e d)

/-- Replace `e` by the canonical display `denote (reify e)`, with proof. -/
def canonicalize (e : Expr) : MetaM (Expr × Expr) := perfNode "canonicalize" do
  let (_, d, p) ← reifyWithProof e
  return (d, p)

/-! ## Windowed steps -/

/-- The factors `a..b` (inclusive) of `F`. -/
def sliceF {α : Type} (F : Array α) (a b : Nat) : List α := (F.toList.drop a).take (b + 1 - a)

/-- Replace the layers `wi..wj` (0-based, inclusive) of the display `e` (read as `C`) by `new`,
given `hW : chain W = new` where `W` is the window of factors of those layers (with their adjacent
connectors, `Canon.windowChain`).  The new material is canonicalised locally (widening the window by
one layer on each side if no layer is left), and the result is lifted to the whole diagram, whose
untouched suffix is reused as it is.  Returns the new display and a proof of `e = display`. -/
def replaceWindow (e : Expr) (C : Canon) (wi wj : Nat) (new hW : Expr) :
    MetaM (Expr × Expr) := perfNode "replaceWindow" do
  let x := C.ctx
  let n := C.D.layers.size
  let a := C.start wi
  let b := C.stop wj
  let W := sliceF C.F a b
  let G ← (← chainFactors new).toList.mapM Fac.of
  let Dn ← reify new
  -- `q : chain F[a'..b'] = chain H`, with `H` canonical; the layers `lo..hi-1` are replaced by `segL`.
  let widen := Dn.layers.isEmpty && (wi > 0 || wj + 1 < n)
  let (a', b', lo, hi) :=
    if widen then
      (if wi > 0 then C.start (wi - 1) else a, if wj + 1 < n then C.stop (wj + 1) else b,
        if wi > 0 then wi - 1 else wi, if wj + 1 < n then wj + 2 else wj + 1)
    else (a, b, wi, wj + 1)
  let preW := sliceF C.F a' (a - 1)
  let preW := if a' < a then preW else []
  let postW := if b < b' then sliceF C.F (b + 1) b' else []
  let p₀ ← x.liftCore preW W G hW (if postW.isEmpty then none else some (x.chain postW))
  let mid := x.chain (preW ++ G ++ postW)
  let segL ← if widen then pure (← reify mid.e).layers else pure Dn.layers
  let d ← glue mid.src mid.tgt (← segL.toList.mapM Layer.toExpr)
  let H ← (← chainFactors d).toList.mapM Fac.of
  let q ← if !widen && (H.map (·.e)) == (G.map (·.e)) then pure p₀.pf
    else mkEqTrans p₀.pf (← mkExpectedTypeHint (← proveCoherent mid.e d)
      (← mkEq mid.e (x.chain H).e))
  -- Lift to the whole diagram.
  let R? : Option Fac := if hi < n then
      some ⟨C.nodes[hi]!, C.F[C.pos[hi]!]!.src, C.D.tgt⟩ else none
  let pre := (C.F.extract 0 a').toList
  let p ← x.liftCore pre (sliceF C.F a' b') H q R?
  let (disp, newNodes) := x.display (pre ++ H) R?
  -- The reading of the new display.
  let F₂ := C.F.extract 0 a' ++ H.toArray ++ C.F.extract (b' + 1) C.F.size
  let pos₂ := (List.range F₂.size).filter (fun k => !isConnector F₂[k]!.e) |>.toArray
  let layers := C.D.layers.extract 0 lo ++ segL ++ C.D.layers.extract hi n
  let nodes := newNodes.toArray ++ C.nodes.extract hi n
  unless pos₂.size == layers.size && nodes.size == layers.size do
    throwError "diagram: internal error: inconsistent windowed display"
  if !layers.isEmpty then
    Canon.remember disp.e { D := { C.D with layers }, F := F₂, pos := pos₂, nodes, ctx := x }
  return (disp.e, ← mkExpectedTypeHint p.pf (← mkEq e disp.e))

/-- The source and target of the window of layers `wi..wj` of a canonical display. -/
def Canon.windowEnds (C : Canon) (wi wj : Nat) : Expr × Expr :=
  (C.F[C.start wi]!.src, C.F[C.stop wj]!.tgt)

/-- The layer expressions `wi..wj` (0-based, inclusive; empty if `wj < wi`). -/
def Canon.layerExprs (C : Canon) (wi wj : Nat) : List Expr :=
  ((List.range (wj + 1)).drop wi).map fun k => C.F[C.pos[k]!]!.e

/-- The chain of factors of the window of layers `wi..wj`. -/
def Canon.windowChain (C : Canon) (wi wj : Nat) : Expr :=
  (C.ctx.chain (sliceF C.F (C.start wi) (C.stop wj))).e

/-- A description of where layer `ℓ` sits, with 1-based wire numbers: the input wires it uses, or,
for a layer without inputs (a unit such as `η`), the wires it creates. -/
def Layer.describe (ℓ : Layer) : MessageData :=
  let w := ℓ.srcWires.length
  let p := ℓ.pos
  let range (a b : Nat) : MessageData := if a == b then m!"wire {a}" else m!"wires {a}–{b}"
  let outs := match ℓ.tgt.length with
    | 0 => m!"no outputs" | 1 => m!"1 output" | n => m!"{n} outputs"
  if ℓ.src.isEmpty then
    let between : MessageData :=
      if w == 0 then m!"on the empty boundary"
      else if p == 0 then m!"left of wire 1 of {w}"
      else if p == w then m!"right of wire {w} of {w}"
      else m!"between wires {p} and {p + 1} of {w}"
    m!"{ℓ.atom} creates {range (p + 1) (p + ℓ.tgt.length)} {between}"
  else
    m!"{ℓ.atom} on {range (p + 1) (p + ℓ.src.length)} of {w}, {outs}"

/-- A human-readable table of the layers: each line shows the displayed factor (which can be
named in a selection, e.g. `diagram_rw [rule] including A ◁ Δ`) and where its atom sits. -/
def LDiagram.toMessageData (D : LDiagram) : MetaM MessageData := do
  let mut lines : Array MessageData := #[]
  let mut k : Nat := 1
  for ℓ in D.layers do
    -- for a 2-cell, also the regions (objects of the bicategory) on either side of the atom
    let regions : MessageData ← if ← isTwoCell ℓ.atom then do
        let (s, _) ← homEnds ℓ.atom
        let (a, b) ← homEnds s
        pure m!", regions {a} | {b}"
      else pure m!""
    lines := lines.push m!"{k}: {← ℓ.toExpr}  — {ℓ.describe}{regions}"
    k := k + 1
  if lines.isEmpty then lines := #[m!"(no non-structural layers)"]
  return m!"{D.src} ⟶ {D.tgt}{indentD (MessageData.joinSep lines.toList Format.line)}"

/-! ## Selected rewrites and exchanges -/

/-- Split a list of layers into `before`, the block `i..j` (1-based, inclusive), and `after`. -/
def splitBlock (D : LDiagram) (i j : Nat) : MetaM (List Layer × List Layer × List Layer) := do
  let n := D.layers.size
  unless 1 ≤ i ∧ i ≤ j ∧ j ≤ n do
    throwError "diagram: layer range {i}..{j} is out of bounds (the diagram has {n} layers)"
  let ls := D.layers.toList
  return (ls.take (i - 1), (ls.drop (i - 1)).take (j - i + 1), ls.drop j)

/-- Synthesise the instance metavariables of a rule that matching did not determine (e.g. the
`[BimonObj N]` of `Δ[N]` on the side that was not matched, or a hypothesis such as
`[IsCommMonObj A]` that occurs in neither side).  Fails if such an instance cannot be
synthesised. -/
def synthRemainingInstances (h : Expr) : MetaM Unit := do
  for m in (← getMVars (← inferType h)) ++ (← getMVars h) do
    if ← m.isAssigned then continue
    let ty ← instantiateMVars (← m.getType)
    if ty.hasExprMVar then continue
    if (← isClass? ty).isNone then continue
    let some inst ← synthInstance? ty
      | throwError "diagram: the rule needs an instance of{indentExpr ty}\nwhich cannot be \
          synthesized here"
    unless ← isDefEq (.mvar m) inst do
      throwError "diagram: instance mismatch for{indentExpr ty}"

/-- `X₁ ⊗ (X₂ ⊗ … )` for a nonempty list of wires (`X₁ ≫ (X₂ ≫ …)` for 1-cells). -/
private def tensorWires : List Expr → MetaM (Option Expr)
  | [] => return none
  | [x] => return some x
  | x :: xs => do
    let some t ← tensorWires xs | unreachable!
    if ← isOneCell x then return some (← mkAppM ``CategoryStruct.comp #[x, t])
    return some (← mkAppM ``MonoidalCategoryStruct.tensorObj #[x, t])

/-- `exchange_right` or `exchange_left` (or their bicategory forms) for `f` and `g`. -/
private def mkExchange (right : Bool) (f g : Expr) : MetaM Expr := do
  if ← isTwoCell f then
    mkAppM (if right then ``bicat_exchange_right else ``bicat_exchange_left) #[f, g]
  else mkAppM (if right then ``exchange_right else ``exchange_left) #[f, g]

/-- Exchange layers `i` and `i+1` (1-based) of `e`, when their atoms are on disjoint wires.
Returns `(e', proof of e = e')`.  When both atoms have no wires at their common boundary and meet
at one point, the lower one can pass on either side: `left? = some true` puts it left of the upper
one, `some false` right, and `none` right (`Diagram.Decide.Planar.swapAt`). -/
def exchangeLayers (e : Expr) (i : Nat) (left? : Option Bool := none) :
    MetaM (Expr × Expr) := perfNode "exchangeLayers" do
  let C? ← reifyCanon? e
  let D ← match C? with | some C => pure C.D | none => reify e
  let (before, block, after) ← splitBlock D i (i + 1)
  let [a, b] := block | unreachable!
  let fa := a.atom
  let fb := b.atom
  let (_, Xa') ← homEnds fa
  -- In the middle boundary, `a` occupies `[p, p + |a.tgt|)` and `b` occupies `[q, q + |b.src|)`.
  let p := a.pos
  let q := b.pos
  let (Lt, Rt, inner₀, pf, la, lb) ←
    if p + a.tgt.length ≤ q && left? != some true then do
      -- `b` is to the right of `a`: `fa ▷ (M ⊗ Yb) ≫ Xa' ◁ (M ◁ fb) = …`
      let mid := b.left.drop (p + a.tgt.length)
      let g ← match ← tensorWires mid with
        | none => pure fb
        | some M => mkWhiskerLeft M fb
      let (gY, _) ← homEnds g
      let inner₀ ← mkAppM ``CategoryStruct.comp #[
        ← mkWhiskerRight fa gY, ← mkWhiskerLeft Xa' g]
      let pf ← mkExchange true fa g
      let lb : Layer := { b with left := a.left ++ a.src ++ mid }
      let la : Layer := { a with right := mid ++ b.tgt ++ b.right }
      pure (a.left, b.right, inner₀, pf, la, lb)
    else if q + b.src.length ≤ p then do
      -- `b` is to the left of `a`: `(Yb ⊗ M) ◁ fa ≫ (fb ▷ M) ▷ Xa' = …`
      let mid := a.left.drop (q + b.src.length)
      let f ← match ← tensorWires mid with
        | none => pure fb
        | some M => mkWhiskerRight fb M
      let (fW, _) ← homEnds f
      let inner₀ ← mkAppM ``CategoryStruct.comp #[
        ← mkWhiskerLeft fW fa, ← mkWhiskerRight f Xa']
      let pf ← mkExchange false f fa
      let lb : Layer := { b with right := mid ++ a.src ++ a.right }
      let la : Layer := { a with left := b.left ++ b.tgt ++ mid }
      pure (b.left, a.right, inner₀, pf, la, lb)
    else
      throwError "diagram: layers {i} and {i+1} cannot be exchanged: the atom{indentExpr fb}\n\
        uses an output wire of{indentExpr fa}"
  let some (_, _, inner₁) := (← inferType pf).eq? | unreachable!
  if let some C := C? then
    -- Windowed proof: only the two exchanged layers are involved in coherence.
    let s ← saveState
    try
      let wi := i - 1
      let (wX, wY) := C.windowEnds wi (wi + 1)
      let mkLoc (x : Expr) : MetaM Expr := do glue wX wY [← wrap Lt x Rt]
      let eB ← mkLoc inner₀
      let p₁ ← proveCoherent (C.windowChain wi (wi + 1)) eB
      let lam ← withLocalDeclD `x (← inferType inner₀) fun x => do
        mkLambdaFVars #[x] (← mkLoc x)
      let eA ← mkLoc inner₁
      let p₂ ← mkExpectedTypeHint (← mkCongrArg lam pf) (← mkEq eB eA)
      let new ← glue wX wY [← lb.toExpr, ← la.toExpr]
      let p₃ ← proveCoherent eA new
      return ← replaceWindow e C wi (wi + 1) new (← mkEqTrans (← mkEqTrans p₁ p₂) p₃)
    catch ex =>
      trace[Diagram.perf] "exchangeLayers: windowed proof failed, retrying globally: \
        {ex.toMessageData}"
      s.restore
  let pre ← before.mapM Layer.toExpr
  let post ← after.mapM Layer.toExpr
  let mkSide (x : Expr) : MetaM Expr := do
    glue D.src D.tgt (pre ++ [← wrap Lt x Rt] ++ post)
  let eBefore ← mkSide inner₀
  let p₁ ← proveCoherent e eBefore
  let lam ← withLocalDeclD `x (← inferType inner₀) fun x => do
    mkLambdaFVars #[x] (← mkSide x)
  let eAfter ← mkSide inner₁
  let p₂ ← mkExpectedTypeHint (← mkCongrArg lam pf) (← mkEq eBefore eAfter)
  let eDisplay ← glue D.src D.tgt (pre ++ [← lb.toExpr, ← la.toExpr] ++ post)
  let p₃ ← proveCoherent eAfter eDisplay
  return (eDisplay, ← mkEqTrans (← mkEqTrans p₁ p₂) p₃)

/-! ## Interchange normal form -/

/-- Does the lower layer `b` lie strictly to the left of the upper layer `a` (at their common
boundary), so that the exchange normal form moves it up? -/
def Layer.leftOfAbove (a b : Layer) : Bool :=
  b.pos + b.src.length ≤ a.pos && !(a.pos + a.tgt.length ≤ b.pos)

/-- Put `e` in *exchange normal form*: repeatedly exchange adjacent independent layers when the
lower one lies strictly to the left of the upper one.  Two diagrams that differ only by
interchange of independent layers have the same normal form.  Returns `(e', proof of e = e')`.
One `exchangeLayers` per interchange; `exchangeNormalize` (below) moves blocks. -/
def exchangeNormalizeBasic (e : Expr) : MetaM (Expr × Expr) := perfNode "exchangeNormalize" do
  let mut cur := e
  let mut pf ← mkEqRefl e
  let n := (← reify e).layers.size
  for _ in [0:n * n + 1] do
    let D ← reify cur
    let some j := (List.range (D.layers.size - 1)).find? fun j =>
        D.layers[j]!.leftOfAbove D.layers[j + 1]!
      | return (cur, pf)
    let (c, p) ← exchangeLayers cur (j + 1)
    cur := c; pf ← mkEqTrans pf p
  throwError "diagram: exchange normalisation did not terminate"

/-- Prove `lhs = rhs` up to coherence *and interchange of independent layers*: first as in
`proveCoherent`, otherwise after putting both sides in exchange normal form
(`exchangeNormalizeBasic`; used by `rewriteSplit`, which `exchangeNormalize` depends on). -/
def proveCoherentModExchangeBasic (lhs rhs : Expr) : MetaM Expr := do
  try proveCoherent lhs rhs
  catch ex₀ =>
    let (l', pl) ← exchangeNormalizeBasic lhs
    let (r', pr) ← exchangeNormalizeBasic rhs
    try
      let p ← proveCoherent l' r'
      mkEqTrans (← mkEqTrans pl p) (← mkEqSymm pr)
    catch _ => throw ex₀

/-! ### Instantiating rules with metavariables

A rule such as `Iso.hom_inv_id` or `← BraidedCategory.braiding_tensor_left_hom` is elaborated with
its explicit arguments as metavariables.  They are determined, in this order, by

1. matching the non-structural atoms of the rule's left-hand side against the atoms of the
   selected layers, one by one (`instantiateRuleByAtoms`);
2. matching the whole left-hand side against the stripped selection (the original C0 heuristic);
3. matching the wires of the rule's source against each candidate window of the selection's
   input wires (inside `rewriteSplit`), where an object metavariable counts as one wire.
-/

/-- Is `i` (an isomorphism expression) one of the structural isomorphisms that Mathlib's
`monoidal` treats as coherence data? -/
def isStructuralIso (i : Expr) : Bool :=
  match i.getAppFn.constName? with
  | some n => isStructuralIsoName n
  | none => false

/-- The non-structural leaves of a morphism expression, in the order in which they appear as
layers (composition left to right; `f ⊗ₘ g` as `f` then `g`).  Unlike `reify`, this works on
expressions with metavariables. -/
partial def ruleAtoms (e : Expr) : MetaM (List Expr) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) => return (← ruleAtoms f) ++ (← ruleAtoms g)
  | (``monoidalComp, #[_, _, _, _, _, _, _, f, g]) => return (← ruleAtoms f) ++ (← ruleAtoms g)
  | (``bicategoricalComp, #[_, _, _, _, _, _, _, _, _, f, g]) =>
    return (← ruleAtoms f) ++ (← ruleAtoms g)
  | (``Bicategory.whiskerLeft, #[_, _, _, _, _, _, _, _, f]) => ruleAtoms f
  | (``Bicategory.whiskerRight, #[_, _, _, _, _, _, _, f, _]) => ruleAtoms f
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    return (← ruleAtoms f) ++ (← ruleAtoms g)
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, _, _, _, f]) => ruleAtoms f
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, _]) => ruleAtoms f
  | (``CategoryStruct.id, _) => return []
  | (``Iso.hom, #[_, _, _, _, i]) | (``Iso.inv, #[_, _, _, _, i]) =>
    return if isStructuralIso i then [] else [e]
  | _ => return [e]

/-- Try to instantiate the metavariables of `l` by unifying its atoms with the atoms of the
selected layers, in order.  On failure the metavariable context is restored. -/
def instantiateRuleByAtoms (l : Expr) (block : List Layer) : MetaM Bool := do
  let as ← ruleAtoms l
  unless as.length == block.length do return false
  let s ← saveState
  for (a, ℓ) in as.zip block do
    unless (← isDefEq (← inferType a) (← inferType ℓ.atom)) && (← isDefEq a ℓ.atom) do
      s.restore
      return false
  return true

/-- The wires of an object that may contain metavariables: an object metavariable (or any
subterm with metavariables that is not syntactically `⊗` or `𝟙_`) counts as a single wire. -/
partial def patternWires (X : Expr) : MetaM (List Expr) := do
  let X ← instantiateMVars X
  if !X.hasExprMVar then return ← wiresOf X
  match X.getAppFnArgs with
  | (``MonoidalCategoryStruct.tensorObj, #[_, _, _, a, b]) =>
    return (← patternWires a) ++ (← patternWires b)
  | (``MonoidalCategoryStruct.tensorUnit, _) => return []
  | (``CategoryStruct.comp, #[_, _, _, _, _, a, b]) =>
    if ← isOneCell X then return (← patternWires a) ++ (← patternWires b) else return [X]
  | (``CategoryStruct.id, _) => if ← isOneCell X then return [] else return [X]
  | _ => return [X]

/-- The placement loop of `rewriteSplit`: try each placement of the rule on the wires `srcW`.
With a canonical display `C? = some C` the coherence proofs are local to the window of the
selection (`replaceWindow`); otherwise they are global. -/
def rewriteSplitLoop (e : Expr) (D : LDiagram) (before block after : List Layer) (srcW : List Expr)
    (maxLeft maxRight : Nat) (h : Expr) (onlyLeft : Option Nat) (ruleW : List Expr)
    (C? : Option Canon) : MetaM (Option (Expr × Expr) × Array MessageData) := do
  let width := srcW.length
  let pre ← before.mapM Layer.toExpr
  let post ← after.mapM Layer.toExpr
  let n := D.layers.size
  -- The window of layers (0-based) and the unselected layers inside it.
  let window? : Option (Nat × Nat × List Expr × List Expr) := C?.bind fun C =>
    let bl := before.length
    if !block.isEmpty then some (bl, bl + block.length - 1, [], [])
    else if bl ≥ 1 then some (bl - 1, bl - 1, C.layerExprs (bl - 1) (bl - 1), [])
    else if n ≥ 1 then some (0, 0, [], C.layerExprs 0 0)
    else none
  let mut errs : Array MessageData := #[]
  let mut k := maxLeft + 1
  while k > 0 do
    k := k - 1
    if let some o := onlyLeft then if k != o then continue
    if k + ruleW.length > width then continue
    let rLen := width - k - ruleW.length
    if rLen > maxRight then continue
    let s ← saveState
    let window := (srcW.drop k).take ruleW.length
    let ok ← (window.zip ruleW).allM fun (a, b) => sameObj a b
    unless ok do s.restore; continue
    try synthRemainingInstances h
    catch ex => errs := errs.push m!"with {k} wire(s) on the left: {ex.toMessageData}"; s.restore; continue
    let h ← instantiateMVars h
    let some (_, l, r) := (← whnfR (← inferType h)).eq? | unreachable!
    if l.hasExprMVar || r.hasExprMVar || h.hasExprMVar then
      errs := errs.push m!"with {k} wire(s) on the left: the rule has uninstantiated \
        metavariables{indentExpr (← inferType h)}\n(supply its arguments explicitly)"
      s.restore; continue
    let Lt := srcW.take k
    let Rt := srcW.drop (k + ruleW.length)
    try
      if let (some C, some (wi, wj, preE, postE)) := (C?, window?) then
        let (wX, wY) := C.windowEnds wi wj
        let mkSide (x : Expr) : MetaM Expr := do glue wX wY (preE ++ [← wrap Lt x Rt] ++ postE)
        let eBefore ← mkSide l
        let p₁ ← proveCoherentModExchangeBasic (C.windowChain wi wj) eBefore
        let lam ← withLocalDeclD `x (← inferType l) fun x => do
          mkLambdaFVars #[x] (← mkSide x)
        let eAfter ← mkSide r
        let p₂ ← mkExpectedTypeHint (← mkCongrArg lam h) (← mkEq eBefore eAfter)
        return (some (← replaceWindow e C wi wj eAfter (← mkEqTrans p₁ p₂)), errs)
      let mkSide (x : Expr) : MetaM Expr := do
        glue D.src D.tgt (pre ++ [← wrap Lt x Rt] ++ post)
      let eBefore ← mkSide l
      -- Up to interchange, so that `f ⊗ₘ g` in a rule matches either orientation of its layers.
      let p₁ ← proveCoherentModExchangeBasic e eBefore
      let lam ← withLocalDeclD `x (← inferType l) fun x => do
        mkLambdaFVars #[x] (← mkSide x)
      let eAfter ← mkSide r
      let p₂ ← mkExpectedTypeHint (← mkCongrArg lam h) (← mkEq eBefore eAfter)
      let (eCanon, p₃) ← canonicalize eAfter
      return (some (eCanon, ← mkEqTrans (← mkEqTrans p₁ p₂) p₃), errs)
    catch ex =>
      errs := errs.push m!"with {k} wire(s) on the left: {ex.toMessageData}"
      s.restore
  return (none, errs)

/-- The common core of selected rewrites: rewrite `e`, whose diagram `D` has been split as
`before ++ block ++ after`, by `h : l = r` placed on a window of the wires `srcW` (the input wires of
the block, or the boundary wires if the block is empty).  `maxLeft`/`maxRight` bound the number of
wires that may be left of / right of the rule (the common whiskering of the block); `onlyLeft`
restricts to one placement.  Returns `(e', proof of e = e')`. -/
def rewriteSplit (e : Expr) (D : LDiagram) (before block after : List Layer) (srcW : List Expr)
    (maxLeft maxRight : Nat) (h : Expr) (onlyLeft : Option Nat := none) (what : MessageData) :
    MetaM (Expr × Expr) := perfNode "rewriteSplit" do
  let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq?
    | throwError "diagram: rule is not an equation: {← inferType h}"
  if (← instantiateMVars l).hasExprMVar && !block.isEmpty then
    unless ← instantiateRuleByAtoms l block do
      -- Fall back to matching the whole left-hand side against the stripped selection.
      let inner ← block.mapM fun ℓ =>
        wrap (ℓ.left.drop maxLeft) ℓ.atom (ℓ.right.take (ℓ.right.length - maxRight))
      let (iX, _) ← homEnds inner.head!
      let (_, iY) ← homEnds inner.getLast!
      let innerE ← glue iX iY inner
      let s ← saveState
      unless ← isDefEq l innerE do s.restore
  let (lX, _) ← homEnds l
  let ruleW ← patternWires lX
  -- Windowed (local) proofs when `e` is a canonical display; on failure, retry globally.
  let s₀ ← saveState
  -- A goal that is not yet a canonical display is first canonicalised (one global coherence
  -- proof), so that the step itself is windowed.
  let (e₀, p₀?, C?) ← do
    if let some C ← reifyCanon? e then pure (e, none, some C) else
    try
      let (d, p) ← canonicalize e
      match ← reifyCanon? d with
      | some C => pure (d, some p, some C)
      | none => pure (e, none, none)
    catch _ => pure (e, none, none)
  if let some C := C? then
    let (res?, _) ← rewriteSplitLoop e₀ C.D before block after srcW maxLeft maxRight h onlyLeft
      ruleW (some C)
    if let some (e', p) := res? then
      return (e', ← match p₀? with | some p₀ => mkEqTrans p₀ p | none => pure p)
    trace[Diagram.perf] "rewriteSplit: windowed attempt failed, retrying globally"
    s₀.restore
  let (res?, errs) ← rewriteSplitLoop e D before block after srcW maxLeft maxRight h onlyLeft ruleW
    none
  if let some res := res? then return res
  throwError "diagram: {what} do not match the left-hand side of the rule\
    {indentExpr (← instantiateMVars l)}\
    {indentD (MessageData.joinSep errs.toList Format.line)}"

/-- Given a rule `h : l = r`, rewrite the block of layers `i..j` of `e`.
The block is factored as `Lt ◁ (block') ▷ Rt` for the widest common whiskering compatible with the
input wires of `l`; the factorisation is proved by coherence, the rule is applied under the
whiskers by congruence, and the result is canonicalised.  Metavariables in the rule are determined
from the selection (see `instantiateRuleByAtoms`).  Returns `(e', proof of e = e')`. -/
def rewriteBlock (e : Expr) (i j : Nat) (h : Expr) : MetaM (Expr × Expr) := perfNode "rewriteBlock" do
  let D ← reify e
  let (before, block, after) ← splitBlock D i j
  let some first := block.head? | unreachable!
  let minLeft := (block.map (·.left.length)).min?.getD 0
  let minRight := (block.map (·.right.length)).min?.getD 0
  rewriteSplit e D before block after first.srcWires minLeft minRight h
    (what := m!"layers {i}..{j}")

/-- The wires of the boundary below the first `k` layers of `D` (`k = 0`: the source). -/
def LDiagram.boundaryWires (D : LDiagram) (k : Nat) : MetaM (List Expr) := do
  if k = 0 then wiresOf D.src else return D.layers[k - 1]!.tgtWires

/-- Insert material between layers `k` and `k + 1` (`k = 0`: at the top), using a rule
`h : l = r` whose left-hand side `l` has no layers (typically `𝟙 X = f ≫ g`, such as
`(Iso.hom_inv_id e).symm`).  With `left := some n` the rule is placed with `n` wires to its left;
otherwise the rightmost placement whose wires match is used. -/
def insertAt (e : Expr) (k : Nat) (h : Expr) (left : Option Nat := none) :
    MetaM (Expr × Expr) := perfNode "insertAt" do
  let D ← reify e
  unless k ≤ D.layers.size do
    throwError "diagram: position {k} is out of bounds (the diagram has {D.layers.size} layers)"
  let ls := D.layers.toList
  let srcW ← D.boundaryWires k
  rewriteSplit e D (ls.take k) [] (ls.drop k) srcW srcW.length srcW.length h left
    (what := m!"the wires below layer {k}")

/-- Exchange a single layer with an adjacent block of layers in one move, when the layer lies
entirely to one side of the block (so that the block, as one morphism `g`, and the layer are on
disjoint wires).  With `up = true` the layer is `hi` and the block `lo..hi-1` (the layer moves
up); otherwise the layer is `lo` and the block `lo+1..hi` (it moves down).  This is one
`whisker_exchange` of the composite `g`, so it costs two windowed coherence proofs instead of two
per layer of the block.  Returns `none` if the layer is not on one side of the block. -/
def exchangeBlock? (e : Expr) (lo hi : Nat) (up : Bool) : MetaM (Option (Expr × Expr)) :=
    perfNode "exchangeBlock" do
  let D ← reify e
  let (_, sel, _) ← splitBlock D lo hi
  let (u, block) := if up then (sel.getLast!, sel.dropLast) else (sel.head!, sel.tail)
  if block.length < 2 then return none
  let s := (block.map (·.left.length)).min?.getD 0
  let r := (block.map (·.right.length)).min?.getD 0
  -- The boundary shared by the layer and the block, and the layer's wires there.
  let (w, uPos, uLen) := if up then (u.srcWires.length, u.pos, u.src.length)
    else (u.tgtWires.length, u.pos, u.tgt.length)
  let right := uPos ≥ w - r && w ≥ r
  let left := uPos + uLen ≤ s
  unless right || left do return none
  -- The block as one morphism on its own wires.
  let inner ← block.mapM fun ℓ => wrap (ℓ.left.drop s) ℓ.atom (ℓ.right.take (ℓ.right.length - r))
  let (gX, _) ← homEnds inner.head!
  let (_, gY) ← homEnds inner.getLast!
  let g ← glue gX gY inner
  -- The layer's atom, whiskered by the wires between it and the block.
  let mid := if right then u.left.drop (w - r)
    else ((if up then u.srcWires else u.tgtWires).drop (uPos + uLen)).take (s - uPos - uLen)
  let h ← if right then wrap mid u.atom [] else wrap [] u.atom mid
  let rule ← match up, right with
    | true, true => mkExchange true g h    -- g ▷ _ ≫ _ ◁ h = _ ◁ h ≫ g ▷ _
    | true, false => mkExchange false h g    -- _ ◁ g ≫ h ▷ _ = h ▷ _ ≫ _ ◁ g
    | false, true => mkEqSymm (← mkExchange true g h)   -- _ ◁ h ≫ g ▷ _ = …
    | false, false => mkEqSymm (← mkExchange false h g)   -- h ▷ _ ≫ _ ◁ g = …
  return some (← rewriteBlock e lo hi rule)

/-- The oriented interchanges of the exchange normal form, planned on the layer table
`(offset, inputs, outputs)`: the lower layer moves up when it lies strictly left of the upper
one and not also right of it (`Layer.leftOfAbove`, `Diagram.Decide.Planar.lift?`).  The first
such pair from the top is exchanged, as in `exchangeNormalizeBasic` and
`Diagram.Decide.Planar.bubblePath`; a layer that has moved up keeps moving while it can, so the
plan is a list of runs `(k, i)` (1-based): the layer at `i + 1` moves up to `k ≤ i`, past the
block `k … i`.  `none` if `fuel` interchanges do not suffice. -/
def bubbleRuns (tbl : Array (Nat × Nat × Nat)) (fuel : Nat) : Option (List (Nat × Nat)) := Id.run do
  let lift (x y : Nat × Nat × Nat) : Option ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
    if y.1 + y.2.1 ≤ x.1 && !(x.1 + x.2.2 ≤ y.1) then some (y, (x.1 - y.2.1 + y.2.2, x.2))
    else none
  let mut cur := tbl
  let mut runs : Array (Nat × Nat) := #[]
  let mut left := fuel
  while true do
    let some j := (List.range (cur.size - 1)).find? fun j => (lift cur[j]! cur[j + 1]!).isSome
      | return some runs.toList
    let mut k := j
    let mut go := true
    while go do
      if left = 0 then return none
      left := left - 1
      match lift cur[k]! cur[k + 1]! with
      | some (u, v) =>
        cur := (cur.set! k u).set! (k + 1) v
        if k = 0 then go := false else
          if (lift cur[k - 1]! cur[k]!).isSome then k := k - 1 else go := false
      | none => go := false
    runs := runs.push (k + 1, j + 1)
  return none

/-- Put `e` in exchange normal form (the result of `exchangeNormalizeBasic`), planned on the
layer table by `bubbleRuns` and replayed with one `exchangeBlock?` per run (one
`whisker_exchange` past the whole block), or single `exchangeLayers` steps where the block move
does not apply.  Returns `(e', proof of e = e')`. -/
def exchangeNormalize (e : Expr) : MetaM (Expr × Expr) := perfNode "exchangeNormalizeRuns" do
  let D ← reify e
  let n := D.layers.size
  let tbl := D.layers.map fun ℓ => (ℓ.pos, ℓ.src.length, ℓ.tgt.length)
  let some runs := bubbleRuns tbl (n * n + 1) | exchangeNormalizeBasic e
  let mut cur := e
  let mut pf ← mkEqRefl e
  for (k, i) in runs do
    let block? ← if k < i then exchangeBlock? cur k (i + 1) true else pure none
    match block? with
    | some (c, p) => cur := c; pf ← mkEqTrans pf p
    | none =>
      for t in (List.range' k (i + 1 - k)).reverse do
        let (c, p) ← exchangeLayers cur t
        cur := c; pf ← mkEqTrans pf p
  -- the plan is a simulation: finish with the checked loop (normally no further step)
  let (c, p) ← exchangeNormalizeBasic cur
  return (c, ← mkEqTrans pf p)

/-- Prove `lhs = rhs` up to coherence *and interchange of independent layers*: first as in
`proveCoherent`, otherwise after putting both sides in exchange normal form. -/
def proveCoherentModExchange (lhs rhs : Expr) : MetaM Expr := do
  try proveCoherent lhs rhs
  catch ex₀ =>
    let (l', pl) ← exchangeNormalize lhs
    let (r', pr) ← exchangeNormalize rhs
    try
      let p ← proveCoherent l' r'
      mkEqTrans (← mkEqTrans pl p) (← mkEqSymm pr)
    catch _ => throw ex₀

/-- Insert material directly above (`below = false`) or below the unique layer whose atom or
displayed factor is `t`, on that layer's input (resp. output) wires: the name-based form of
`insertAt`.  The rule `h : l = r` has a left-hand side without layers, as for `insertAt`. -/
def insertNear (e t h : Expr) (below : Bool) : MetaM (Expr × Expr) := perfNode "insertNear" do
  let D ← reify e
  let mut hits : Array Nat := #[]
  for k in [0:D.layers.size] do
    let ℓ := D.layers[k]!
    let ok ← withReducible <| withNewMCtxDepth do
      pure ((← isDefEq ℓ.atom t) || (← isDefEq (← ℓ.toExpr) t))
    if ok then hits := hits.push k
  let k ← match hits.toList with
    | [k] => pure k
    | [] => throwError "diagram: no layer is{indentExpr t}"
    | ks => throwError "diagram: {ks.length} layers match{indentExpr t}
at {ks.map (· + 1)}; \
        use `diagram_insert … at k wire n`"
  let ℓ := D.layers[k]!
  let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq?
    | throwError "diagram: rule is not an equation: {← inferType h}"
  let (lX, _) ← homEnds l
  let ruleW := (← patternWires lX).length
  let span := if below then ℓ.tgt.length else ℓ.src.length
  let mut errs : Array MessageData := #[]
  for c in List.range (span + 1 - ruleW) do
    if ruleW > span then break
    let s ← saveState
    try return ← insertAt e (if below then k + 1 else k) h (some (ℓ.pos + c))
    catch ex => errs := errs.push ex.toMessageData; s.restore
  throwError "diagram: the rule does not fit on the {if below then "outputs" else "inputs"} of \
    layer {k + 1}{indentExpr ℓ.atom}{indentD (MessageData.joinSep errs.toList Format.line)}"

/-! ## Selections modulo interchange -/

/-- Swap entries `j` and `j + 1` of an array. -/
private def swapAdj {α : Type} [Inhabited α] (a : Array α) (j : Nat) : Array α :=
  (a.set! j a[j + 1]!).set! (j + 1) a[j]!

/-- Make the selected layers `sel` (1-based) of `e` contiguous by proved exchanges of independent
layers.  Each unselected layer lying between selected ones is moved out of the way, upwards if
possible and downwards otherwise.  Returns `(e', proof of e = e', i, j)` where `i..j` is the
selected block of `e'`. -/
def gatherLayers (e : Expr) (sel : List Nat) : MetaM (Expr × Expr × Nat × Nat) := perfNode "gatherLayers" do
  let D ← reify e
  let n := D.layers.size
  for k in sel do
    unless 1 ≤ k ∧ k ≤ n do
      throwError "diagram: layer {k} is out of bounds (the diagram has {n} layers)"
  if sel.isEmpty then throwError "diagram: empty selection"
  let mut tags : Array Bool := (Array.range n).map fun k => sel.contains (k + 1)
  let mut cur := e
  let mut pf ← mkEqRefl e
  for _ in [0:n * n + 1] do
    let some first := tags.findIdx? id | unreachable!
    let last := n - 1 - ((tags.reverse.findIdx? id).getD 0)
    let some u := (List.range n).find? fun u => first < u ∧ u < last ∧ !tags[u]!
      | return (cur, pf, first + 1, last + 1)
    -- Try to move layer `u` above the selected layers `first..u-1`.
    let up : MetaM (Expr × Expr × Array Bool) := do
      let mut c := cur; let mut p := pf; let mut t := tags
      if let some (c', p') ← exchangeBlock? cur (first + 1) (u + 1) true then
        let mut j := u
        while j > first do
          j := j - 1; t := swapAdj t j
        return (c', ← mkEqTrans p p', t)
      let mut j := u
      while j > first do
        j := j - 1
        let (c', p') ← exchangeLayers c (j + 1)
        c := c'; p ← mkEqTrans p p'; t := swapAdj t j
      return (c, p, t)
    let down : MetaM (Expr × Expr × Array Bool) := do
      let mut c := cur; let mut p := pf; let mut t := tags
      if let some (c', p') ← exchangeBlock? cur (u + 1) (last + 1) false then
        for j in [u:last] do t := swapAdj t j
        return (c', ← mkEqTrans p p', t)
      for j in [u:last] do
        let (c', p') ← exchangeLayers c (j + 1)
        c := c'; p ← mkEqTrans p p'; t := swapAdj t j
      return (c, p, t)
    let (c, p, t) ← try up catch _ => try down catch ex =>
      throwError "diagram: cannot make the selection contiguous: layer {u + 1} can be moved \
        neither above nor below the selected layers\n{ex.toMessageData}"
    cur := c; pf := p; tags := t
  throwError "diagram: gathering the selection did not terminate"

end Diagram.Conventional
