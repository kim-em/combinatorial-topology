/-
Statement-identity checks for the R0 benchmark baselines (PLAN.md §8.4, §11.1 item 2).

`#assert_same_statement mine theirs` compares the types of two constants after renaming the
universe parameters of `theirs` positionally to those of `mine`.

* If the types are alpha-equivalent (binder names and binder info ignored) it logs
  `identical statement`.
* Otherwise, if they are definitionally equal at reducible transparency, it logs
  `defeq statement (reducible), not syntactically identical`; at default transparency,
  `defeq statement (default), not syntactically identical`.
* Otherwise it fails.

Use it under `#guard_msgs` so that any change in the relationship is reported.
-/
module

public meta import Lean

public section

namespace DiagramTests.MathlibProofs

open Lean Elab Command Meta

/-- The first pair of corresponding subterms (in pre-order) at which `a` and `b` differ,
or `none` if they are alpha-equivalent. Binder bodies are compared without instantiation,
so loose bound variables may appear in the result. -/
meta partial def firstDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  match a, b with
  | .app f x, .app g y =>
    if f.getAppNumArgs == g.getAppNumArgs && f.getAppFn == g.getAppFn then
      (firstDiff f g).orElse fun _ => firstDiff x y
    else if f.getAppNumArgs == g.getAppNumArgs then
      (firstDiff f g).orElse fun _ => firstDiff x y
    else some (a, b)
  | .forallE _ t₁ b₁ _, .forallE _ t₂ b₂ _ => (firstDiff t₁ t₂).orElse fun _ => firstDiff b₁ b₂
  | .lam _ t₁ b₁ _, .lam _ t₂ b₂ _ => (firstDiff t₁ t₂).orElse fun _ => firstDiff b₁ b₂
  | .mdata _ e₁, _ => firstDiff e₁ b
  | _, .mdata _ e₂ => firstDiff a e₂
  | _, _ => some (a, b)

/-- See the module docstring. -/
elab "#assert_same_statement " a:ident ppSpace b:ident : command => do
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let ia ← getConstInfo ca
  let ib ← getConstInfo cb
  unless ia.levelParams.length == ib.levelParams.length do
    throwError "different numbers of universe parameters: {ia.levelParams} vs {ib.levelParams}"
  let tb := ib.type.instantiateLevelParams ib.levelParams (ia.levelParams.map Level.param)
  if ia.type == tb then
    logInfo m!"identical statement"
  else
    liftTermElabM do
      let diff := match firstDiff ia.type tb with
        | some (x, y) => m!"\nfirst difference:{indentExpr x}\nvs{indentExpr y}"
        | none => m!""
      if ← withReducible (isDefEq ia.type tb) then
        logInfo m!"defeq statement (reducible), not syntactically identical{diff}"
      else if ← isDefEq ia.type tb then
        logInfo m!"defeq statement (default), not syntactically identical{diff}"
      else
        throwError "statements differ:{indentExpr ia.type}\nvs{indentExpr tb}"

end DiagramTests.MathlibProofs

end
