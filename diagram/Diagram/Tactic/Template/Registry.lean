module

public meta import Diagram.Theory.Template.Basic
public import Diagram.Theory.Template.Basic

/-!
# The template registry (PLAN §8.1, T0)

One registry for everything: the tactics (`diagram_rw` by law name), the palette
(`Diagram.Tactic.Template.Palette`), the printer and the editor all read the same
`templateExt`.  There is no second registry.

Entries are added by `diagram_template` (a whole template) and by the `@[diagram_law T]`
attribute (a law added to an existing template from a downstream module, propagated to its
descendants).  The state is keyed by qualified template name, and `order` records registration
order, which is a topological order of the `extends` DAG (a parent must exist before a child is
compiled, so cycles are impossible by construction).
-/

public meta section

namespace Diagram.Tactic.Template

open Lean
open Diagram.Theory.Template

/-- A registry event. -/
inductive Entry where
  /-- A compiled template. -/
  | template (t : Template)
  /-- A law added to an existing template. -/
  | law (template : Name) (l : Law)
  deriving Inhabited

/-- Registry state. -/
structure State where
  /-- Templates by qualified name. -/
  templates : NameMap Template := {}
  /-- Registration order (topological for `extends`). -/
  order : Array Name := #[]
  deriving Inhabited

/-- Apply an entry. -/
def State.add (s : State) : Entry → State
  | .template t =>
    { templates := s.templates.insert t.name t
      order := if s.templates.contains t.name then s.order else s.order.push t.name }
  | .law n l =>
    match s.templates.find? n with
    | some t => { s with templates := s.templates.insert n { t with laws := t.laws.push l } }
    | none => s

/-- The registry (scoped, so `local`/`scoped` registrations are possible). -/
initialize templateExt : ScopedEnvExtension Entry Entry State ←
  registerScopedEnvExtension {
    mkInitial := pure {}
    ofOLeanEntry := fun _ e => pure e
    toOLeanEntry := id
    addEntry := State.add
  }

/-- The registry state in an environment. -/
def getState (env : Environment) : State := templateExt.getState env

/-- Look up a template. -/
def findTemplate? (env : Environment) (n : Name) : Option Template :=
  (getState env).templates.find? n

/-- All templates, in registration order. -/
def allTemplates (env : Environment) : Array Template :=
  let s := getState env
  s.order.filterMap s.templates.find?

/-- The template bound to a class, if any (the most recently registered wins). -/
def templateForClass? (env : Environment) (cls : Name) : Option Template :=
  (allTemplates env).reverse.find? (·.binding == some cls)

/-- Heads of all registered generators. -/
def generatorHeads (env : Environment) : NameSet :=
  (allTemplates env).foldl (init := {}) fun s t =>
    t.generators.foldl (init := s) fun s g => match g.head with
      | some h => s.insert h
      | none => s

/-- Resolve a template name relative to the current namespace and open namespaces. -/
def resolveTemplate? (env : Environment) (ns : Name) (openDecls : List OpenDecl) (n : Name) :
    Option Template := Id.run do
  if let some t := findTemplate? env n then return some t
  let mut cur := ns
  repeat
    if let some t := findTemplate? env (cur ++ n) then return some t
    if cur.isAnonymous then break
    cur := cur.getPrefix
  for o in openDecls do
    if let .simple pre _ := o then
      if let some t := findTemplate? env (pre ++ n) then return some t
  return none

end Diagram.Tactic.Template
