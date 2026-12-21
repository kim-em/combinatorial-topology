module

public meta import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public meta import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Pin-specific calls into Mathlib's coherence machinery

All uses of Mathlib's `BicategoryLike` / `Monoidal` meta API are isolated here (PLAN §8.2 C0), so
that a Mathlib bump only touches this file.  Pinned against Mathlib `3b556f815b81`.

We use three things from Mathlib:

* `Mathlib.Tactic.Monoidal.mkContext?` and `MkMor₂.ofExpr`, to recognise composition, whiskering,
  tensor, `⊗≫`, associators and unitors in a morphism expression;
* `Mathlib.Tactic.BicategoryLike.eval`, which returns a `NormalExpr`
  `α₀ ≫ η₀ ≫ α₁ ≫ … ≫ ηₙ ≫ αₙ₊₁` with each `ηᵢ = f₁ ◁ … ◁ (κ ▷ g₁ ▷ … ▷ gₖ)` (one atom per layer
  once `⊗ₘ` has been split) together with a proof of `e = NormalExpr.e`;
* `Mathlib.Tactic.Monoidal.monoidal`, used as the closer for structural residuals.
-/

public meta section

namespace Diagram.Tactic.MathlibCompat

open Lean Meta
open Mathlib.Tactic.BicategoryLike
open Mathlib.Tactic (Monoidal.Context Monoidal.MonoidalM Bicategory.Context)

initialize registerTraceClass `Diagram.coherence
initialize registerTraceClass `Diagram.perf

/-- Run `k` under a `Diagram.perf` trace node (visible with `trace.profiler` or
`trace.Diagram.perf`), for profiling the diagram tactics. -/
@[inline] def perfNode {α : Type} (msg : String) (k : MetaM α) : MetaM α :=
  withTraceNode `Diagram.perf (fun _ => return msg) k

/-- Raw data of one layer `l₁ ◁ … ◁ (atom ▷ r₁ ▷ … ▷ rₖ)` of a monoidal normal form. -/
structure RawLayer where
  /-- Wires (atomic objects) to the left of the atom. -/
  left : List Expr
  /-- The non-structural atom. -/
  atom : Expr
  /-- Input wires of the atom. -/
  src : List Expr
  /-- Output wires of the atom. -/
  tgt : List Expr
  /-- Wires to the right of the atom. -/
  right : List Expr

private def whiskerRightParts : WhiskerRight → Atom × List Atom₁
  | .of η => (η, [])
  | .whisker _ η f => let (a, rs) := whiskerRightParts η; (a, rs ++ [f])

private def horizontalParts : HorizontalComp → MetaM (Atom × List Atom₁)
  | .of η => return whiskerRightParts η
  | .cons e .. => throwError
      "diagram: unexpected horizontal composite {e.e} in normal form (split `⊗ₘ` first)"

private def whiskerLeftParts : WhiskerLeft → MetaM (List Atom₁ × Atom × List Atom₁)
  | .of η => do let (a, r) ← horizontalParts η; return ([], a, r)
  | .whisker _ f η => do let (l, a, r) ← whiskerLeftParts η; return (f :: l, a, r)

/-- Construct the monoidal context for a morphism `e`, failing if there is no monoidal
instance on its category. -/
def monoidalContext (e : Expr) : MetaM Monoidal.Context := do
  let some ctx ← Mathlib.Tactic.Monoidal.mkContext? e
    | throwError "diagram: {e} is not a morphism in a category"
  if ctx.instMonoidal?.isNone then
    throwError "diagram: no `MonoidalCategory` instance for the category of {e}"
  return ctx

/-- The list of atomic wires of an object `X`, as seen by Mathlib's `monoidal` recogniser. -/
def objWires (X : Expr) : MetaM (List Expr) := do
  let ctx ← monoidalContext (← mkAppM ``CategoryTheory.CategoryStruct.id #[X])
  CoherenceM.run (ctx := ctx) do
    let f ← MkMor₁.ofExpr X
    return f.toList.map (·.e)

/-- Normalise a morphism with Mathlib's `BicategoryLike.eval` and read off its layers.
The caller must have split `⊗ₘ` beforehand. -/
def normalLayers (e : Expr) : MetaM (List RawLayer) := perfNode "normalLayers" do
  let ctx ← monoidalContext e
  CoherenceM.run (ctx := ctx) do
    let r ← eval `monoidal (← MkMor₂.ofExpr e)
    r.expr.toList.mapM fun η => do
      let (l, a, rs) ← whiskerLeftParts η
      return { left := l.map (·.e), atom := a.e, src := a.src.toList.map (·.e),
               tgt := a.tgt.toList.map (·.e), right := rs.map (·.e) }

/-- Mathlib's `BicategoryLike.main` for `monoidal`, except that a structural component whose two
sides are syntactically equal is closed by `rfl` before trying `pureCoherence`. -/
def monoidalMain (mvarId : MVarId) : MetaM (List MVarId) := mvarId.withContext do
  let mvarIds ← normalForm Monoidal.Context `monoidal mvarId
  let (mvarIdsCoherence, mvarIdsRefl) :=
    List.splitEvenOdd (← repeat' ofNormalizedEq mvarIds)
  for mvarId in mvarIdsRefl do mvarId.refl
  let mvarIds'' ← mvarIdsCoherence.mapM fun mvarId => do
    if let some (_, l, r) := (← instantiateMVars (← mvarId.getType)).eq? then
      if l == r then
        trace[Diagram.perf] "trivial structural gap"
        mvarId.refl; return []
    try pureCoherence Monoidal.Context `monoidal mvarId
    catch _ => return [mvarId]
  return mvarIds''.flatten

/-- Close `mvarId` with Mathlib's `monoidal` tactic, failing unless no goals remain. -/
def closeByMonoidal (mvarId : MVarId) : MetaM Unit := perfNode "monoidal" do
  trace[Diagram.coherence] "{← mvarId.getType}"
  let gs ← monoidalMain mvarId
  unless gs.isEmpty do
    throwError "diagram: `monoidal` left structural goals:{indentD (MessageData.joinSep
      (← gs.mapM fun g => do return m!"{← g.getType}") Format.line)}"

/-- Close `mvarId` with Mathlib's `bicategory` tactic, failing unless no goals remain.
Used as the coherence closer for left actions, through the collage bicategory
(`Diagram.Conventional.Collage`). -/
def closeByBicategory (mvarId : MVarId) : MetaM Unit := do
  let gs ← Mathlib.Tactic.Bicategory.bicategory mvarId
  unless gs.isEmpty do
    throwError "diagram: `bicategory` left structural goals:{indentD (MessageData.joinSep
      (← gs.mapM fun g => do return m!"{← g.getType}") Format.line)}"

/-! ## Bicategories (T1 breadth)

The same three entry points for 2-cells of a bicategory: the context is Mathlib's
`Bicategory.Context`, the wires are the atomic 1-cells, and the layers are read off
`BicategoryLike.eval` exactly as in the monoidal case (a bicategory has no `⊗ₘ`, so there is
nothing to split). -/

/-- Construct the bicategory context for a 2-cell `e`, failing if `e` is not a 2-cell of a
bicategory. -/
def bicategoryContext (e : Expr) : MetaM Bicategory.Context := do
  let some ctx ← Mathlib.Tactic.Bicategory.mkContext? e
    | throwError "diagram: {e} is not a 2-cell of a bicategory"
  return ctx

/-- Is `e` a 2-cell of a bicategory whose hom-category is not itself monoidal? (Such goals are
handled by the bicategory backend; monoidal goals keep the monoidal one.) -/
def isBicategoryCell (e : Expr) : MetaM Bool := do
  let some _ ← (Mathlib.Tactic.Bicategory.mkContext? e : MetaM _) | return false
  match ← (Mathlib.Tactic.Monoidal.mkContext? e : MetaM _) with
  | some ctx => return ctx.instMonoidal?.isNone
  | none => return true

/-- The atomic 1-cells of a 1-cell `f` (`𝟙 a` has none). -/
def morWires (f : Expr) : MetaM (List Expr) := do
  let ctx ← bicategoryContext (← mkAppM ``CategoryTheory.CategoryStruct.id #[f])
  CoherenceM.run (ctx := ctx) do
    let f ← MkMor₁.ofExpr f
    return f.toList.map (·.e)

/-- Normalise a 2-cell with Mathlib's `BicategoryLike.eval` (bicategory instance) and read off
its layers. -/
def normalLayersBicat (e : Expr) : MetaM (List RawLayer) := do
  let ctx ← bicategoryContext e
  CoherenceM.run (ctx := ctx) do
    let r ← eval `bicategory (← MkMor₂.ofExpr e)
    r.expr.toList.mapM fun η => do
      let (l, a, rs) ← whiskerLeftParts η
      return { left := l.map (·.e), atom := a.e, src := a.src.toList.map (·.e),
               tgt := a.tgt.toList.map (·.e), right := rs.map (·.e) }

end Diagram.Tactic.MathlibCompat
