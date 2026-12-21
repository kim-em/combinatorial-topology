module

public meta import Diagram.Conventional.Select
public import Diagram.Conventional.Select

/-!
# Layered string diagrams for 2-cells of a bicategory (T1 breadth)

The bicategory backend of the conventional adapter.  A 2-cell `η : f ⟶ g` between 1-cells
`f g : a ⟶ b` of a bicategory `B` is read as a layered diagram exactly as in the monoidal case
(`Diagram.Conventional.reify`): one non-structural atom per layer, with ordered wires (atomic
1-cells).  The *regions* between the wires are the objects of `B`; they are recorded in the types
of the wires and printed by `diagram_show`.

* whiskering is `Bicategory.whiskerLeft` / `whiskerRight`, composition with coherence is
  `bicategoricalComp` (`⊗≫`), structural isomorphisms are `BicategoricalCoherence.iso`;
* there is no `⊗ₘ` to split;
* the coherence closer is Mathlib's `bicategory`.

The proof discipline is unchanged (PLAN §8.2 C2): factor by coherence, `congrArg` on an explicit
one-hole context, redisplay by coherence.  The data types (`Layer`, `LDiagram`) and the
backend-independent helpers (`splitBlock`, `synthRemainingInstances`, `homEnds`, `Layer.pos`, …)
are shared with `Diagram.Conventional.Layered`.
-/

public meta section

namespace Diagram.Conventional.Bicat

open Lean Meta Elab
open CategoryTheory Bicategory
open Diagram.Tactic.MathlibCompat
open Diagram.Conventional (Layer LDiagram homEnds splitBlock synthRemainingInstances Occurrence
  ExposePlan matchAtoms planExpose offsetsMatch withMVarsAsFVars)

/-- `f₁ ◁ … ◁ fₙ ◁ (x ▷ g₁ ▷ … ▷ gₖ)` in a bicategory. -/
def wrap (left : List Expr) (x : Expr) (right : List Expr) : MetaM Expr := do
  let x ← right.foldlM (fun acc r => mkAppM ``Bicategory.whiskerRight #[acc, r]) x
  left.foldrM (fun l acc => mkAppM ``Bicategory.whiskerLeft #[l, acc]) x

/-- The expression of a single layer. -/
def layerExpr (ℓ : Layer) : MetaM Expr := wrap ℓ.left ℓ.atom ℓ.right

/-- The structural 2-isomorphism `⊗𝟙.hom : f ⟶ g` chosen by `BicategoricalCoherence`. -/
def coherenceHom (f g : Expr) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``BicategoricalCoherence #[f, g])
  let iso ← mkAppOptM ``BicategoricalCoherence.iso
    #[none, none, none, none, f, g, inst]
  mkAppM ``Iso.hom #[iso]

private def sameObj (X Y : Expr) : MetaM Bool := withReducible <| isDefEq X Y

/-- Compose 2-cells from `src` to `tgt`, with `≫` where the boundaries agree and `⊗≫` where they
only agree up to coherence. -/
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
      else mkAppM ``bicategoricalComp #[f, g]

/-- The denotation of a layered diagram of 2-cells. -/
def denote (D : LDiagram) : MetaM Expr := do
  glue D.src D.tgt (← D.layers.toList.mapM layerExpr)

/-- Prove `lhs = rhs` between 2-cells with the same layered diagram, by `bicategory`. -/
def proveCoherent (lhs rhs : Expr) : MetaM Expr := do
  if ← withReducible <| isDefEq lhs rhs then return ← mkEqRefl lhs
  let m ← mkFreshExprMVar (← mkEq lhs rhs)
  try closeByBicategory m.mvarId!
  catch ex => throwError "diagram: the two sides are not equal up to coherence:{indentExpr lhs}\
      \nand{indentExpr rhs}\n{ex.toMessageData}"
  instantiateMVars m

/-- Read a 2-cell as a layered diagram. -/
def reify (e : Expr) : MetaM LDiagram := do
  let (X, Y) ← homEnds e
  return { src := X, tgt := Y, layers := (← normalLayersBicat e).toArray }

/-- Replace `e` by the canonical display `denote (reify e)`, with proof. -/
def canonicalize (e : Expr) : MetaM (Expr × Expr) := do
  let d ← denote (← reify e)
  return (d, ← proveCoherent e d)

/-- The objects `a, b` of a 1-cell `f : a ⟶ b`. -/
def morEnds (f : Expr) : MetaM (Expr × Expr) := homEnds f

/-- A human-readable table of the layers, with the regions (objects) on either side of each
atom. -/
def toMessageData (D : LDiagram) : MetaM MessageData := do
  let mut lines : Array MessageData := #[]
  let mut k : Nat := 1
  for ℓ in D.layers do
    let (s, _) ← homEnds ℓ.atom
    let (a, b) ← morEnds s
    lines := lines.push m!"{k}: {ℓ.atom}  — wires {ℓ.pos}..{ℓ.pos + ℓ.src.length} of \
      {ℓ.left.length + ℓ.src.length + ℓ.right.length} ({ℓ.src.length} → {ℓ.tgt.length}), \
      regions {a} | {b}"
    k := k + 1
  if lines.isEmpty then lines := #[m!"(no non-structural layers)"]
  return m!"{D.src} ⟶ {D.tgt}{indentD (MessageData.joinSep lines.toList Format.line)}"

/-! ## Exchange -/

/-- `X₁ ≫ (X₂ ≫ … )` for a nonempty list of 1-cells. -/
private def compWires : List Expr → MetaM (Option Expr)
  | [] => return none
  | [x] => return some x
  | x :: xs => do
    let some t ← compWires xs | unreachable!
    return some (← mkAppM ``CategoryStruct.comp #[x, t])

/-- Exchange layers `i` and `i+1` (1-based) of the 2-cell `e`, when their atoms are on disjoint
wires (`Bicategory.whisker_exchange`).  Returns `(e', proof of e = e')`. -/
def exchangeLayers (e : Expr) (i : Nat) : MetaM (Expr × Expr) := do
  let D ← reify e
  let (before, block, after) ← splitBlock D i (i + 1)
  let [a, b] := block | unreachable!
  let fa := a.atom
  let fb := b.atom
  let (_, Xa') ← homEnds fa
  let p := a.pos
  let q := b.pos
  let (Lt, Rt, inner₀, pf, la, lb) ←
    if p + a.tgt.length ≤ q then do
      let mid := b.left.drop (p + a.tgt.length)
      let g ← match ← compWires mid with
        | none => pure fb
        | some M => mkAppM ``Bicategory.whiskerLeft #[M, fb]
      let (gY, _) ← homEnds g
      let inner₀ ← mkAppM ``CategoryStruct.comp #[
        ← mkAppM ``Bicategory.whiskerRight #[fa, gY],
        ← mkAppM ``Bicategory.whiskerLeft #[Xa', g]]
      let pf ← mkEqSymm (← mkAppM ``Bicategory.whisker_exchange #[fa, g])
      let lb : Layer := { b with left := a.left ++ a.src ++ mid }
      let la : Layer := { a with right := mid ++ b.tgt ++ b.right }
      pure (a.left, b.right, inner₀, pf, la, lb)
    else if q + b.src.length ≤ p then do
      let mid := a.left.drop (q + b.src.length)
      let f ← match ← compWires mid with
        | none => pure fb
        | some M => mkAppM ``Bicategory.whiskerRight #[fb, M]
      let (fW, _) ← homEnds f
      let inner₀ ← mkAppM ``CategoryStruct.comp #[
        ← mkAppM ``Bicategory.whiskerLeft #[fW, fa],
        ← mkAppM ``Bicategory.whiskerRight #[f, Xa']]
      let pf ← mkAppM ``Bicategory.whisker_exchange #[f, fa]
      let lb : Layer := { b with right := mid ++ a.src ++ a.right }
      let la : Layer := { a with left := b.left ++ b.tgt ++ mid }
      pure (b.left, a.right, inner₀, pf, la, lb)
    else
      throwError "diagram: layers {i} and {i+1} cannot be exchanged: the atom{indentExpr fb}\n\
        uses an output wire of{indentExpr fa}"
  let some (_, _, inner₁) := (← inferType pf).eq? | unreachable!
  let pre ← before.mapM layerExpr
  let post ← after.mapM layerExpr
  let mkSide (x : Expr) : MetaM Expr := do
    glue D.src D.tgt (pre ++ [← wrap Lt x Rt] ++ post)
  let eBefore ← mkSide inner₀
  let p₁ ← proveCoherent e eBefore
  let lam ← withLocalDeclD `x (← inferType inner₀) fun x => do
    mkLambdaFVars #[x] (← mkSide x)
  let eAfter ← mkSide inner₁
  let p₂ ← mkExpectedTypeHint (← mkCongrArg lam pf) (← mkEq eBefore eAfter)
  let eDisplay ← glue D.src D.tgt (pre ++ [← layerExpr lb, ← layerExpr la] ++ post)
  let p₃ ← proveCoherent eAfter eDisplay
  return (eDisplay, ← mkEqTrans (← mkEqTrans p₁ p₂) p₃)

/-- Exchange normal form (as `Diagram.Conventional.exchangeNormalize`). -/
def exchangeNormalize (e : Expr) : MetaM (Expr × Expr) := do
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

/-- Prove `lhs = rhs` up to coherence and interchange of independent layers. -/
def proveCoherentModExchange (lhs rhs : Expr) : MetaM Expr := do
  try proveCoherent lhs rhs
  catch ex₀ =>
    let (l', pl) ← exchangeNormalize lhs
    let (r', pr) ← exchangeNormalize rhs
    try
      let p ← proveCoherent l' r'
      mkEqTrans (← mkEqTrans pl p) (← mkEqSymm pr)
    catch _ => throw ex₀

/-! ## Rewriting -/

/-- Is `i` one of the structural 2-isomorphisms of a bicategory? -/
def isStructuralIso (i : Expr) : Bool :=
  match i.getAppFn.constName? with
  | some n => n == ``Bicategory.associator || n == ``Bicategory.leftUnitor ||
      n == ``Bicategory.rightUnitor || n == ``BicategoricalCoherence.iso || n == ``Iso.refl
  | none => false

/-- The non-structural leaves of a 2-cell expression, in layer order (works with
metavariables). -/
partial def ruleAtoms (e : Expr) : MetaM (List Expr) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) => return (← ruleAtoms f) ++ (← ruleAtoms g)
  | (``bicategoricalComp, args) =>
    if args.size ≥ 2 then
      return (← ruleAtoms args[args.size - 2]!) ++ (← ruleAtoms args[args.size - 1]!)
    else return [e]
  | (``Bicategory.whiskerLeft, args) =>
    if h : args.size > 0 then ruleAtoms args[args.size - 1] else return [e]
  | (``Bicategory.whiskerRight, args) =>
    if args.size ≥ 2 then ruleAtoms args[args.size - 2]! else return [e]
  | (``CategoryStruct.id, _) => return []
  | (``Iso.hom, #[_, _, _, _, i]) | (``Iso.inv, #[_, _, _, _, i]) =>
    return if isStructuralIso i then [] else [e]
  | _ => return [e]

/-- Instantiate the metavariables of `l` by unifying its atoms with those of `block`. -/
def instantiateRuleByAtoms (l : Expr) (block : List Layer) : MetaM Bool := do
  let as ← ruleAtoms l
  unless as.length == block.length do return false
  let s ← saveState
  for (a, ℓ) in as.zip block do
    unless (← isDefEq (← inferType a) (← inferType ℓ.atom)) && (← isDefEq a ℓ.atom) do
      s.restore
      return false
  return true

/-- The wires of a 1-cell that may contain metavariables (a metavariable counts as one wire). -/
partial def patternWires (f : Expr) : MetaM (List Expr) := do
  let f ← instantiateMVars f
  if !f.hasExprMVar then return ← morWires f
  match f.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, a, b]) =>
    return (← patternWires a) ++ (← patternWires b)
  | (``CategoryStruct.id, _) => return []
  | _ => return [f]

/-- The bicategory analogue of `Diagram.Conventional.rewriteSplit`. -/
def rewriteSplit (e : Expr) (D : LDiagram) (before block after : List Layer) (srcW : List Expr)
    (maxLeft maxRight : Nat) (h : Expr) (onlyLeft : Option Nat := none) (what : MessageData) :
    MetaM (Expr × Expr) := do
  let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq?
    | throwError "diagram: rule is not an equation: {← inferType h}"
  if (← instantiateMVars l).hasExprMVar && !block.isEmpty then
    unless ← instantiateRuleByAtoms l block do
      let inner ← block.mapM fun ℓ =>
        wrap (ℓ.left.drop maxLeft) ℓ.atom (ℓ.right.take (ℓ.right.length - maxRight))
      let (iX, _) ← homEnds inner.head!
      let (_, iY) ← homEnds inner.getLast!
      let innerE ← glue iX iY inner
      let s ← saveState
      unless ← isDefEq l innerE do s.restore
  let (lX, _) ← homEnds l
  let ruleW ← patternWires lX
  let width := srcW.length
  let pre ← before.mapM layerExpr
  let post ← after.mapM layerExpr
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
    let mkSide (x : Expr) : MetaM Expr := do
      glue D.src D.tgt (pre ++ [← wrap Lt x Rt] ++ post)
    try
      let eBefore ← mkSide l
      let p₁ ← proveCoherentModExchange e eBefore
      let lam ← withLocalDeclD `x (← inferType l) fun x => do
        mkLambdaFVars #[x] (← mkSide x)
      let eAfter ← mkSide r
      let p₂ ← mkExpectedTypeHint (← mkCongrArg lam h) (← mkEq eBefore eAfter)
      let (eCanon, p₃) ← canonicalize eAfter
      return (eCanon, ← mkEqTrans (← mkEqTrans p₁ p₂) p₃)
    catch ex =>
      errs := errs.push m!"with {k} wire(s) on the left: {ex.toMessageData}"
      s.restore
  throwError "diagram: {what} do not match the left-hand side of the rule\
    {indentExpr (← instantiateMVars l)}\
    {indentD (MessageData.joinSep errs.toList Format.line)}"

/-- Rewrite layers `i..j` of the 2-cell `e` with `h : l = r` (see `rewriteSplit`). -/
def rewriteBlock (e : Expr) (i j : Nat) (h : Expr) : MetaM (Expr × Expr) := do
  let D ← reify e
  let (before, block, after) ← splitBlock D i j
  let some first := block.head? | unreachable!
  let minLeft := (block.map (·.left.length)).min?.getD 0
  let minRight := (block.map (·.right.length)).min?.getD 0
  rewriteSplit e D before block after first.srcWires minLeft minRight h
    (what := m!"layers {i}..{j}")

/-- The wires of the boundary below the first `k` layers. -/
def boundaryWires (D : LDiagram) (k : Nat) : MetaM (List Expr) := do
  if k = 0 then morWires D.src else return D.layers[k - 1]!.tgtWires

/-- Insert the right-hand side of a rule with no layers on its left-hand side, below layer `k`. -/
def insertAt (e : Expr) (k : Nat) (h : Expr) (left : Option Nat := none) :
    MetaM (Expr × Expr) := do
  let D ← reify e
  unless k ≤ D.layers.size do
    throwError "diagram: position {k} is out of bounds (the diagram has {D.layers.size} layers)"
  let ls := D.layers.toList
  let srcW ← boundaryWires D k
  rewriteSplit e D (ls.take k) [] (ls.drop k) srcW srcW.length srcW.length h left
    (what := m!"the wires below layer {k}")

/-! ## Pattern-directed rewriting (as `Diagram.Conventional.rewriteAuto`) -/

/-- The layers of the left-hand side of a rule, which may contain metavariables. -/
def reifyPattern (l : Expr) : MetaM (Array Layer) := do
  if !(← instantiateMVars l).hasExprMVar then return (← reify l).layers
  withMVarsAsFVars l fun l' back => do
    let P ← reify l'
    return P.layers.map fun ℓ => { ℓ with atom := back ℓ.atom }

/-- The occurrences of the left-hand side of `h : l = r` in the 2-cell `e` that can be exposed
by interchanges. -/
def findOccurrences (e h : Expr) : MetaM (LDiagram × Array Occurrence) := do
  let D ← reify e
  let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq?
    | throwError "diagram: rule is not an equation: {← inferType h}"
  let P ← reifyPattern l
  if P.isEmpty then
    throwError "diagram: the left-hand side of the rule{indentExpr l}\nhas no non-structural \
      layers; use `diagram_insert` to insert a structural identity"
  let cands ← matchAtoms D.layers (P.toList.map (·.atom)) h
  let mut out := #[]
  for (sel, hInst) in cands do
    let some (_, lInst, _) := (← whnfR (← inferType hInst)).eq? | continue
    if lInst.hasExprMVar then continue
    let R ← reify lInst
    let some plan := planExpose D.layers sel | continue
    let block := (plan.layers.toList.drop plan.start).take R.layers.size
    if offsetsMatch block R.layers.toList then
      out := out.push { sel, rule := hInst, plan }
  return (D, out)

/-- Rewrite with `h` at the unique (or `occ`-th) occurrence of its left-hand side, exposing it by
the planned interchanges. -/
def rewriteAuto (e h : Expr) (occ : Option Nat := none) : MetaM (Expr × Expr) := do
  let (_, occs) ← findOccurrences e h
  let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq? | unreachable!
  let o ← match occ, occs.toList with
    | none, [o] => pure o
    | none, [] => throwError "diagram: no occurrence of{indentExpr l}\nthat can be exposed by \
        exchanges of independent layers"
    | none, os => throwError "diagram: {os.length} occurrences of{indentExpr l}\nat layers \
        {os.map (·.sel.map (· + 1))}; choose one with `occ n`"
    | some n, os =>
      if 1 ≤ n ∧ n ≤ os.length then pure os[n - 1]!
      else throwError "diagram: occurrence {n} requested but there are {os.length}"
  unless ← isDefEq h o.rule do
    throwError "diagram: internal error: could not commit the chosen occurrence"
  let mut cur := e
  let mut pf ← mkEqRefl e
  for j in o.plan.swaps do
    let (c, p) ← exchangeLayers cur (j + 1)
    cur := c; pf ← mkEqTrans pf p
  let (e', p) ← rewriteBlock cur (o.plan.start + 1) (o.plan.start + o.sel.length) o.rule
  return (e', ← mkEqTrans pf p)

end Diagram.Conventional.Bicat
