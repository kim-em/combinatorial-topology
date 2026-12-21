import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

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

namespace Diagram.Tactic.MathlibCompat

open Lean Meta
open Mathlib.Tactic.BicategoryLike
open Mathlib.Tactic (Monoidal.Context Monoidal.MonoidalM)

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

/-- Close `mvarId` with Mathlib's `monoidal` tactic, failing unless no goals remain. -/
def closeByMonoidal (mvarId : MVarId) : MetaM Unit := perfNode "monoidal" do
  let gs ← Mathlib.Tactic.Monoidal.monoidal mvarId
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

end Diagram.Tactic.MathlibCompat
