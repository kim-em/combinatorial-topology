import Diagram.Tactic.MathlibCompat
import Diagram.Conventional.Lemmas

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

namespace Diagram.Conventional

open Lean Meta Elab
open CategoryTheory MonoidalCategory
open Diagram.Tactic.MathlibCompat

/-- A layer of a generic-position string diagram: `left ◁ (atom ▷ right)` with ordered wires. -/
abbrev Layer := RawLayer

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

/-- `w₁ ◁ … ◁ wₙ ◁ (x ▷ r₁ ▷ … ▷ rₖ)`. -/
def wrap (left : List Expr) (x : Expr) (right : List Expr) : MetaM Expr := do
  let x ← right.foldlM (fun acc r => mkAppM ``MonoidalCategoryStruct.whiskerRight #[acc, r]) x
  left.foldrM (fun l acc => mkAppM ``MonoidalCategoryStruct.whiskerLeft #[l, acc]) x

/-- The expression of a single layer. -/
def Layer.toExpr (ℓ : Layer) : MetaM Expr := wrap ℓ.left ℓ.atom ℓ.right

/-- Index of the first input wire of the atom. -/
def Layer.pos (ℓ : Layer) : Nat := ℓ.left.length

/-- The input wires of a layer. -/
def Layer.srcWires (ℓ : Layer) : List Expr := ℓ.left ++ ℓ.src ++ ℓ.right

/-- The output wires of a layer. -/
def Layer.tgtWires (ℓ : Layer) : List Expr := ℓ.left ++ ℓ.tgt ++ ℓ.right

/-- The structural isomorphism `⊗𝟙.hom : X ⟶ Y` chosen by `MonoidalCoherence`. -/
def coherenceHom (X Y : Expr) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``MonoidalCoherence #[X, Y])
  let iso ← mkAppOptM ``MonoidalCoherence.iso #[none, none, X, Y, inst]
  mkAppM ``Iso.hom #[iso]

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
      else mkAppM ``monoidalComp #[f, g]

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
    return (← mkAppM ``monoidalComp #[f', g'],
      some (← mkAppM ``split_monoidalComp #[← refl? f pf, ← refl? g pg]))
  | _ => return (e, none)

/-- Prove `lhs = rhs` where both sides have the same layered diagram, i.e. they differ only by
structural isomorphisms and by the splitting of `⊗ₘ`. -/
def proveCoherent (lhs rhs : Expr) : MetaM Expr := do
  if ← withReducible <| isDefEq lhs rhs then return ← mkEqRefl lhs
  let (l', pl) ← split lhs
  let (r', pr) ← split rhs
  let m ← mkFreshExprMVar (← mkEq l' r')
  try closeByMonoidal m.mvarId!
  catch ex => throwError "diagram: the two sides are not equal up to coherence:{indentExpr lhs}\
      \nand{indentExpr rhs}\n{ex.toMessageData}"
  let mut p ← instantiateMVars m
  if let some pl := pl then p ← mkEqTrans pl p
  if let some pr := pr then p ← mkEqTrans p (← mkEqSymm pr)
  return p

/-! ## Reification -/

/-- Read a morphism as a layered diagram. -/
def reify (e : Expr) : MetaM LDiagram := do
  let (X, Y) ← homEnds e
  let (e', _) ← split e
  let layers ← normalLayers e'
  return { src := X, tgt := Y, layers := layers.toArray }

/-- Read a morphism as a layered diagram, and prove `e = denote (reify e)`. -/
def reifyWithProof (e : Expr) : MetaM (LDiagram × Expr × Expr) := do
  let D ← reify e
  let d ← D.denote
  return (D, d, ← proveCoherent e d)

/-- Replace `e` by the canonical display `denote (reify e)`, with proof. -/
def canonicalize (e : Expr) : MetaM (Expr × Expr) := do
  let (_, d, p) ← reifyWithProof e
  return (d, p)

/-- A human-readable table of the layers. -/
def LDiagram.toMessageData (D : LDiagram) : MetaM MessageData := do
  let mut lines : Array MessageData := #[]
  let mut k : Nat := 1
  for ℓ in D.layers do
    let width := ℓ.srcWires.length
    lines := lines.push m!"{k}: {ℓ.atom}  — wires {ℓ.pos}..{ℓ.pos + ℓ.src.length} of {width} \
      ({ℓ.src.length} → {ℓ.tgt.length})"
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

/-- The non-structural atoms of a rule side, left to right (the left factor of `⊗ₘ` first, as
in `split`); associators, unitors and identities are skipped. -/
partial def patternAtoms (e : Expr) : MetaM (Array Expr) := do
  let e ← instantiateMVars e
  let structural (i : Expr) : Bool :=
    match i.getAppFn.constName? with
    | some n => n == ``MonoidalCategoryStruct.associator ||
        n == ``MonoidalCategoryStruct.leftUnitor || n == ``MonoidalCategoryStruct.rightUnitor ||
        n == ``MonoidalCoherence.iso
    | none => false
  match e.getAppFnArgs with
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    return (← patternAtoms f) ++ (← patternAtoms g)
  | (``monoidalComp, #[_, _, _, _, _, _, _, f, g]) =>
    return (← patternAtoms f) ++ (← patternAtoms g)
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, _, _, _, f]) => patternAtoms f
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, _]) => patternAtoms f
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    return (← patternAtoms f) ++ (← patternAtoms g)
  | (``CategoryStruct.id, _) => return #[]
  | (``Iso.hom, #[_, _, _, _, i]) => return if structural i then #[] else #[e]
  | (``Iso.inv, #[_, _, _, _, i]) => return if structural i then #[] else #[e]
  | _ => return #[e]

/-- Instantiate the metavariables of a rule side by unifying its atoms, in order, with the atoms
of the selected layers (all or nothing).  Used when the rule side has a different structural
shape than the selection, e.g. `f ⊗ₘ g` against `f ▷ _ ≫ _ ◁ g`. -/
def unifyAtoms (l : Expr) (atoms : List Expr) : MetaM Bool := do
  let ps ← patternAtoms l
  unless ps.size == atoms.length do return false
  commitWhen do
    for (p, a) in ps.toList.zip atoms do
      unless ← isDefEq p a do return false
    return true

/-- Synthesise the instance metavariables of a rule that matching did not determine (e.g. the
`[BimonObj N]` of `Δ[N]` on the side that was not matched, or a hypothesis such as
`[IsCommMonObj A]` that occurs in neither side), and fail if any metavariable remains. -/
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
  if (← instantiateMVars h).hasExprMVar then
    throwError "diagram: rule has uninstantiated metavariables{indentExpr (← instantiateMVars h)}"

/-- Given a rule `h : l = r` (fully elaborated), rewrite the block of layers `i..j` of `e`.
The block is factored as `Lt ◁ (block') ▷ Rt` for the widest common whiskering compatible with the
input wires of `l`; the factorisation is proved by coherence, the rule is applied under the
whiskers by congruence, and the result is canonicalised.  Returns `(e', proof of e = e')`. -/
def rewriteBlock (e : Expr) (i j : Nat) (h : Expr) : MetaM (Expr × Expr) := do
  let D ← reify e
  let (before, block, after) ← splitBlock D i j
  let some (_, l, r) := (← whnfR (← instantiateMVars (← inferType h))).eq?
    | throwError "diagram: rule is not an equation: {← inferType h}"
  let some first := block.head? | unreachable!
  let srcW := first.srcWires
  let minLeft := (block.map (·.left.length)).min?.getD 0
  let minRight := (block.map (·.right.length)).min?.getD 0
  -- If the rule still has metavariables, try to determine them from the selected block.
  if (← instantiateMVars l).hasExprMVar then
    let inner ← block.mapM fun ℓ =>
      wrap (ℓ.left.drop minLeft) ℓ.atom (ℓ.right.take (ℓ.right.length - minRight))
    let (iX, _) ← homEnds inner.head!
    let (_, iY) ← homEnds inner.getLast!
    let innerE ← glue iX iY inner
    unless (← isDefEq l innerE) || (← unifyAtoms l (block.map (·.atom))) do
      throwError "diagram: could not instantiate the rule{indentExpr l}\nagainst the selected \
        layers{indentExpr innerE}"
  synthRemainingInstances h
  let l ← instantiateMVars l
  let r ← instantiateMVars r
  let h ← instantiateMVars h
  if l.hasExprMVar || r.hasExprMVar then
    throwError "diagram: rule has uninstantiated metavariables{indentExpr (← inferType h)}"
  let (lX, _) ← homEnds l
  let ruleW ← objWires lX
  let width := srcW.length
  let mut errs : Array MessageData := #[]
  let mut k := minLeft + 1
  while k > 0 do
    k := k - 1
    if k + ruleW.length > width then continue
    let rLen := width - k - ruleW.length
    if rLen > minRight then continue
    let window := (srcW.drop k).take ruleW.length
    let ok ← (window.zip ruleW).allM fun (a, b) => sameObj a b
    unless ok do continue
    let Lt := srcW.take k
    let Rt := srcW.drop (k + ruleW.length)
    let mkSide (x : Expr) : MetaM Expr := do
      let pre ← before.mapM Layer.toExpr
      let post ← after.mapM Layer.toExpr
      glue D.src D.tgt (pre ++ [← wrap Lt x Rt] ++ post)
    try
      let eBefore ← mkSide l
      let p₁ ← proveCoherent e eBefore
      let lam ← withLocalDeclD `x (← inferType l) fun x => do
        mkLambdaFVars #[x] (← mkSide x)
      let eAfter ← mkSide r
      let p₂ ← mkExpectedTypeHint (← mkCongrArg lam h) (← mkEq eBefore eAfter)
      let (eCanon, p₃) ← canonicalize eAfter
      return (eCanon, ← mkEqTrans (← mkEqTrans p₁ p₂) p₃)
    catch ex => errs := errs.push m!"with {k} wire(s) on the left: {ex.toMessageData}"
  throwError "diagram: layers {i}..{j} do not match the left-hand side of the rule{indentExpr l}\
    {indentD (MessageData.joinSep errs.toList Format.line)}"

/-- `X₁ ⊗ (X₂ ⊗ … )` for a nonempty list of wires. -/
private def tensorWires : List Expr → MetaM (Option Expr)
  | [] => return none
  | [x] => return some x
  | x :: xs => do
    let some t ← tensorWires xs | unreachable!
    return some (← mkAppM ``MonoidalCategoryStruct.tensorObj #[x, t])

/-- Exchange layers `i` and `i+1` (1-based) of `e`, when their atoms are on disjoint wires.
Returns `(e', proof of e = e')`. -/
def exchangeLayers (e : Expr) (i : Nat) : MetaM (Expr × Expr) := do
  let D ← reify e
  let (before, block, after) ← splitBlock D i (i + 1)
  let [a, b] := block | unreachable!
  let fa := a.atom
  let fb := b.atom
  let (_, Xa') ← homEnds fa
  -- In the middle boundary, `a` occupies `[p, p + |a.tgt|)` and `b` occupies `[q, q + |b.src|)`.
  let p := a.pos
  let q := b.pos
  let (Lt, Rt, inner₀, pf, la, lb) ←
    if p + a.tgt.length ≤ q then do
      -- `b` is to the right of `a`: `fa ▷ (M ⊗ Yb) ≫ Xa' ◁ (M ◁ fb) = …`
      let mid := b.left.drop (p + a.tgt.length)
      let g ← match ← tensorWires mid with
        | none => pure fb
        | some M => mkAppM ``MonoidalCategoryStruct.whiskerLeft #[M, fb]
      let (gY, _) ← homEnds g
      let inner₀ ← mkAppM ``CategoryStruct.comp #[
        ← mkAppM ``MonoidalCategoryStruct.whiskerRight #[fa, gY],
        ← mkAppM ``MonoidalCategoryStruct.whiskerLeft #[Xa', g]]
      let pf ← mkAppM ``exchange_right #[fa, g]
      let lb : Layer := { b with left := a.left ++ a.src ++ mid }
      let la : Layer := { a with right := mid ++ b.tgt ++ b.right }
      pure (a.left, b.right, inner₀, pf, la, lb)
    else if q + b.src.length ≤ p then do
      -- `b` is to the left of `a`: `(Yb ⊗ M) ◁ fa ≫ (fb ▷ M) ▷ Xa' = …`
      let mid := a.left.drop (q + b.src.length)
      let f ← match ← tensorWires mid with
        | none => pure fb
        | some M => mkAppM ``MonoidalCategoryStruct.whiskerRight #[fb, M]
      let (fW, _) ← homEnds f
      let inner₀ ← mkAppM ``CategoryStruct.comp #[
        ← mkAppM ``MonoidalCategoryStruct.whiskerLeft #[fW, fa],
        ← mkAppM ``MonoidalCategoryStruct.whiskerRight #[f, Xa']]
      let pf ← mkAppM ``exchange_left #[f, fa]
      let lb : Layer := { b with right := mid ++ a.src ++ a.right }
      let la : Layer := { a with left := b.left ++ b.tgt ++ mid }
      pure (b.left, a.right, inner₀, pf, la, lb)
    else
      throwError "diagram: layers {i} and {i+1} cannot be exchanged: the atom{indentExpr fb}\n\
        uses an output wire of{indentExpr fa}"
  let some (_, _, inner₁) := (← inferType pf).eq? | unreachable!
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

end Diagram.Conventional
