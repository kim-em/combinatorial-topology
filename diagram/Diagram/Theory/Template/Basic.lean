module

public import Lean

/-!
# Template records (PLAN §8.1, T0)

A *template* is the single declaration of a higher-categorical structure (monoid object,
bimonoid, module object, lax monoidal functor, braided category, a free internal signature, …)
from which the diagram tactics, the palette and the editor learn

* its **parameter telescope** (universes, types, categories, objects, morphisms, instances, cells,
  proofs), each parameter typed in the preceding ones;
* its **generators**: dependent families of boxes with ordered, typed ports;
* its **laws**: equations used as directed rewrite rules, each backed by a Lean theorem;
* its **binding** to the conventional Lean formulation (a Mathlib class), and its parents.

This file contains only the records.  Elaboration, registration and syntax live in
`Diagram.Tactic.Template.*`; the free (internal) signatures and their interpretation in
`Diagram.Theory.Template.Free`.

All expressions stored in a record are **closed**: anything depending on the telescope is stored
as a λ-abstraction over the full telescope (and, for families and laws, over further binders),
so records are stable under serialisation and never capture names.
-/

@[expose] public section

namespace Diagram.Theory.Template

open Lean

/-- The schema version of the records in this file.  Bump on incompatible changes. -/
def schemaVersion : Nat := 1

/-- Kinds of telescope parameters (PLAN §8.1 item 1). -/
inductive ParamKind where
  /-- A type (or sort) with no category structure in the telescope. -/
  | type
  /-- A type carrying a `Category` instance later in the telescope. -/
  | category
  /-- An object of a category (including functors, objects of functor categories). -/
  | object
  /-- A morphism `X ⟶ Y` (in internal mode: a 1-cell). -/
  | morphism
  /-- An instance argument (category structure, monoidal structure, class of the subject…). -/
  | inst
  /-- A higher cell (a morphism between morphisms). -/
  | cell
  /-- A proof of a proposition. -/
  | proof
  /-- Anything else (a term of a non-categorical type). -/
  | other
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- One parameter of a telescope.  The type itself is part of the closed telescope type. -/
structure Param where
  /-- The binder name. -/
  name : Name
  /-- Its kind. -/
  kind : ParamKind
  /-- Its binder info. -/
  binderInfo : BinderInfo
  deriving Inhabited, BEq, Repr

/-- The sort of a port: which region of the diagram the wire lives in. -/
inductive PortSort where
  /-- A strand of a monoidal category (an atomic tensor factor). -/
  | strand
  /-- A strand of the acting category `C` in an action object `c ⊙ₗ d`. -/
  | acting
  /-- The boundary object `d` of `D` in an action object `c ⊙ₗ d`. -/
  | base
  /-- A whole object of a category without (recognised) monoidal structure. -/
  | plain
  /-- A generating object of a free internal signature. -/
  | internal
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- An ordered, typed port.  `obj` is closed: `fun telescope family => X`. -/
structure Port where
  /-- The object carried by the wire, abstracted over the generator's full binder list. -/
  obj : Expr
  /-- The region of the wire. -/
  sort : PortSort
  /-- A short label for display (pretty-printed in the generic context). -/
  label : String
  deriving Inhabited, BEq

/-- Optional, versioned view hints (PLAN §8.1 item 5).  Every field is optional: a template with
no glyphs is rendered generically from arity and dimension (`Generator.defaultShape`). -/
structure Glyph where
  /-- Version of the view record. -/
  version : Nat := 1
  /-- A shape name understood by the renderer (`merge`, `split`, `unit`, `counit`, `crossing`,
  `box`, …). -/
  shape : Option String := none
  /-- A display label (e.g. `μ`). -/
  label : Option String := none
  /-- A colour hint. -/
  color : Option String := none
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- Where a generator or law comes from. -/
inductive Provenance where
  /-- A field of the bound class. -/
  | field (cls : Name)
  /-- A telescope parameter (e.g. the morphism `f` of `IsMonHom f`). -/
  | param (idx : Nat)
  /-- Declared in the template DSL or by attribute. -/
  | declared
  /-- Inherited from a parent template. -/
  | inherited (parent : Name)
  /-- A generator or relation of a free internal signature. -/
  | internal
  deriving Inhabited, BEq, Repr

/-- A dependent generator family (PLAN §8.1 item 2). -/
structure Generator where
  /-- Short name inside the template (e.g. `mul`). -/
  name : Name
  /-- The head constant recognised in goals (index key); `none` for parameter generators, which
  are matched by unification. -/
  head : Option Name
  /-- `fun telescope family => morphism` (closed). -/
  term : Expr
  /-- Number of family binders after the telescope (e.g. `2` for `μ X Y` or `β_ X Y`). -/
  familyArity : Nat
  /-- Ordered input ports. -/
  src : Array Port
  /-- Ordered output ports. -/
  tgt : Array Port
  /-- Is this an isomorphism family (both `.hom` and `.inv` are boxes)? -/
  invertible : Bool := false
  /-- Dimension of the cell: `2` for morphisms of a monoidal category drawn as boxes. -/
  dim : Nat := 2
  /-- Provenance. -/
  origin : Provenance := .declared
  /-- Optional glyph. -/
  glyph : Glyph := {}
  /-- Short description. -/
  doc : String := ""
  deriving Inhabited

/-- Generic rendering by arity and dimension (PLAN §8.1 item 5). -/
def Generator.defaultShape (g : Generator) : String :=
  match g.glyph.shape with
  | some s => s
  | none =>
    -- a cell of dimension ≥ 3 is drawn as an event of a movie of its boundary diagrams
    if g.dim ≥ 3 then "movie" else
    match g.src.size, g.tgt.size with
    | 2, 1 => "merge"
    | 1, 2 => "split"
    | 0, 1 => "unit"
    | 1, 0 => "counit"
    | 2, 2 => if g.invertible then "crossing" else "box"
    | _, _ => "box"

/-- Allowed directions of a rule. -/
inductive Direction where
  /-- Left to right only. -/
  | forward
  /-- Right to left only. -/
  | backward
  /-- Both (interactive search only). -/
  | both
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- Automation policy (PLAN §8.1 item 3). -/
inductive Policy where
  /-- Offered in the palette and usable by name; never applied automatically. -/
  | interactive
  /-- Admitted to a terminating simp set in the declared direction. -/
  | simp
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- Kinds of rule declarations (kept distinct, PLAN §8.1 item 3). -/
inductive LawKind where
  /-- An equation between parallel morphisms, backed by a theorem. -/
  | equation
  /-- A relation of a free signature (a pair of parallel free terms). -/
  | relation
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- A law (PLAN §8.1 item 3). -/
structure Law where
  /-- Short name inside the template (e.g. `mul_assoc`). -/
  name : Name
  /-- The declaration proving it, stated in this template's telescope
  (`∀ telescope, ∀ rule variables, lhs = rhs`), or the relation declaration. -/
  decl : Name
  /-- The original declaration (e.g. `CategoryTheory.MonObj.mul_assoc`). -/
  source : Name
  /-- Kind. -/
  kind : LawKind := .equation
  /-- Allowed directions. -/
  direction : Direction := .both
  /-- Automation policy. -/
  policy : Policy := .interactive
  /-- Generator heads occurring on the left-hand side (index key). -/
  lhsKeys : Array Name := #[]
  /-- Generator heads occurring on the right-hand side (index key). -/
  rhsKeys : Array Name := #[]
  /-- Non-structural layers of each side in the generic telescope, when computable. -/
  lhsLayers : Option Nat := none
  /-- See `lhsLayers`. -/
  rhsLayers : Option Nat := none
  /-- Provenance. -/
  origin : Provenance := .declared
  /-- Short description. -/
  doc : String := ""
  deriving Inhabited

/-- Elaboration mode of a template. -/
inductive Mode where
  /-- Bound to a conventional Lean formulation (Mathlib classes). -/
  | conventional
  /-- A free presentation (`Diagram.Theory.Template.Free`). -/
  | internal
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- A parent reference: the parent template and how its telescope is instantiated in the
child's telescope.  We store one closed λ per parent parameter. -/
structure Parent where
  /-- The parent template. -/
  name : Name
  /-- The parent's universe parameters, in terms of the child's. -/
  levels : List Level
  /-- `fun telescope => argᵢ` for each parameter of the parent telescope. -/
  args : Array Expr
  deriving Inhabited

/-- A compiled template. -/
structure Template where
  /-- Qualified name (also the namespace of its law declarations). -/
  name : Name
  /-- Version of the template (bump when generators or laws change incompatibly). -/
  version : Nat := 1
  /-- Schema version of the record. -/
  schema : Nat := schemaVersion
  /-- Mode. -/
  mode : Mode := .conventional
  /-- Universe parameters of the telescope. -/
  levelParams : List Name := []
  /-- The telescope as a closed Π-type `∀ params, Prop` (the body is irrelevant). -/
  telescope : Expr
  /-- Parameter metadata, in order. -/
  params : Array Param
  /-- Index of the *subject* (the instance of the bound class), if any. -/
  subject : Option Nat := none
  /-- The bound class, if any (e.g. `CategoryTheory.HopfObj`). -/
  binding : Option Name := none
  /-- Parents (`extends`). -/
  parents : Array Parent := #[]
  /-- Templates used by instance parameters (e.g. `ModuleObject` uses `MonoidObject`). -/
  uses : Array Name := #[]
  /-- All generators: own and inherited (instantiated into this telescope). -/
  generators : Array Generator := #[]
  /-- All laws: own and inherited (restated in this telescope). -/
  laws : Array Law := #[]
  /-- Features of the bound class that the compiler did not interpret (declared, not dropped
  silently). -/
  unsupported : Array String := #[]
  /-- Priority for overlapping matches (higher first). -/
  priority : Nat := 1000
  /-- Short description. -/
  doc : String := ""
  deriving Inhabited

/-- The own (non-inherited) laws. -/
def Template.ownLaws (t : Template) : Array Law :=
  t.laws.filter fun l => match l.origin with | .inherited _ => false | _ => true

/-- Look up a law by short name. -/
def Template.findLaw? (t : Template) (n : Name) : Option Law :=
  t.laws.find? (·.name == n)

/-- Look up a generator by short name. -/
def Template.findGenerator? (t : Template) (n : Name) : Option Generator :=
  t.generators.find? (·.name == n)

end Diagram.Theory.Template
