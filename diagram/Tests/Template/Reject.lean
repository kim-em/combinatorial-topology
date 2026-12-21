import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Template.Internal

/-!
# Ill-typed template declarations are rejected (T0)

Each declaration below is wrong in one way and is refused with a specific message: an ill-typed
telescope, a generator that is not a morphism family, a law that is not an equation of morphisms,
an unresolved metavariable, a `simp` law with a non-decreasing orientation, a parent instantiated
at an object without the parent's structure or at an argument of the wrong type, an attribute on
an unrelated lemma, a duplicate registration, a port naming an undeclared object, and a relation
between non-parallel free terms.  Rejections are atomic.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open Diagram.Templates

universe v u

namespace Diagram.Tests.Template.Reject

-- 1. A parameter typed by a term that is not a type.
/--
error: type expected, got
  (X : C)
-/
#guard_msgs in
diagram_template Bad₁ (C : Type u) [Category.{v} C] (X : C) (Y : X)

-- 2. A generator that is not a morphism family.
/--
error: diagram_template: generator `obj` is not a family of morphisms or isomorphisms; its type is
  C
-/
#guard_msgs in
diagram_template Bad₂ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : C) [MonObj X] where
  generator obj := X

-- 3. A law that is not an equation of morphisms.
/--
error: diagram_template: law `silly` is not an equation of morphisms:
  X = X
-/
#guard_msgs in
diagram_template Bad₃ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : C) [MonObj X] where
  law silly := (rfl : X = X)

-- 4. A law with an undetermined metavariable.
/--
error: typeclass instance problem is stuck
  MonObj ?m.8

Note: Lean will not try to resolve this typeclass instance problem because the first, second, third, and fourth type arguments to `MonObj` are metavariables. These arguments must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/
#guard_msgs in
diagram_template Bad₄ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : C) [MonObj X] where
  law loose := MonObj.mul_assoc _

-- 5. A `simp` policy whose orientation does not decrease.
/--
error: diagram_template: law `unit` has policy `simp` but its declared orientation does not strictly decrease the number of layers (2 → 0 in the declared direction)
-/
#guard_msgs in
diagram_template Bad₅ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : C) [MonObj X] where
  law unit (simp) (backward) := MonObj.one_mul X

-- 6. Extending a template at an object with no instance of the parent's class.
/--
error: diagram_template: instantiating `Diagram.Templates.MonoidObject`: failed to synthesize
  MonObj Y
-/
#guard_msgs in
diagram_template Bad₆ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X Y : C) [MonObj X] where
  extends MonoidObject Y

-- 7. Extending with an argument of the wrong type.
/--
error: diagram_template: instantiating `Diagram.Templates.MonoidObject`: failed to synthesize
  MonoidalCategory (Type u)
-/
#guard_msgs in
diagram_template Bad₇ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : C) [MonObj X] where
  extends MonoidObject C

-- 8. A law attribute on a lemma unrelated to the template's class.
theorem unrelated : (1 : Nat) + 1 = 2 := rfl
/--
error: diagram_law: `Diagram.Tests.Template.Reject.unrelated` has no hypothesis of class `CategoryTheory.MonObj`
-/
#guard_msgs in
attribute [diagram_law MonoidObject] unrelated

-- 9. Registering the same template twice.
diagram_template Twice from CategoryTheory.ComonObj
/--
error: diagram_template: template `Diagram.Tests.Template.Reject.Twice` is already registered
-/
#guard_msgs in
diagram_template Twice from CategoryTheory.ComonObj

-- 10. Internal: a port that is not a declared object.
/--
error: diagram_template: `b` is not a declared object of `Bad₁₀`
-/
#guard_msgs in
diagram_template Bad₁₀ internal where
  object a
  generator g : a → b

-- 11. Internal: a relation between non-parallel terms.
/--
error: could not synthesize default value for parameter 'sources_agree' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  []
is not definitionally equal to the right-hand side
  [a, a]

⊢ [] = [a, a]
---
error: diagram_template: relation `bad` was rejected (its sides must be parallel free terms); `Bad₁₁` is not registered
-/
#guard_msgs in
diagram_template Bad₁₁ internal where
  object a
  generator mu : a a → a
  generator eta : → a
  relation bad : mu = eta

end Diagram.Tests.Template.Reject

/-! Rejected templates leave nothing behind: no registry entry and no declarations. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [`Bad₁, `Bad₂, `Bad₃, `Bad₄, `Bad₅, `Bad₆, `Bad₇, `Bad₁₀, `Bad₁₁] do
    let full := `Diagram.Tests.Template.Reject ++ n
    if (Diagram.Tactic.Template.findTemplate? env full).isSome then
      throwError "{full} should not be registered"
  if env.contains `Diagram.Tests.Template.Reject.Bad₁₁.sig then
    throwError "Bad₁₁.sig should have been rolled back"
