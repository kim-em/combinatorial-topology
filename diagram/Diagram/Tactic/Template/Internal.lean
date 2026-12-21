module

public meta import Diagram.Tactic.Template.Command
public import Diagram.Tactic.Template.Command
public meta import Diagram.Theory.Template.Free
public import Diagram.Theory.Template.Free

/-!
# Internal (free) templates (PLAN §8.1, internal mode)

```
diagram_template IMonoid internal where
  object a
  generator mu : a a → a
  generator eta : → a
  relation assoc : (mu ⊗ᶠ wires [a]) ≫ᶠ mu = (wires [a] ⊗ᶠ mu) ≫ᶠ mu
```

compiles to ordinary declarations

* `IMonoid.Obj` and `IMonoid.Gen` (inductive types: distinct generators stay distinct),
* `IMonoid.sig : Signature` with the declared ordered ports,
* `IMonoid.wires xs`, the identity on a word, and one typed term per generator, `IMonoid.mu : Free.Hom IMonoid.sig [.a, .a] [.a]`,
* one `Free.Rel IMonoid.sig` per relation, whose two sides must be parallel free terms
  (an ill-typed relation is a Lean type error),

and registers a template of mode `internal` with these generators and relations.  Interpretations
in a monoidal category are `IMonoid.sig.Model C`, and a model satisfies a relation by a
theorem (`Signature.Model.Holds`), never by a generated axiom.
-/

public meta section

namespace Diagram.Tactic.Template

open Lean Meta Elab Term Command
open Diagram.Theory.Template

declare_syntax_cat diagramInternalItem (behavior := symbol)

/-- `object a b …`: generating objects. -/
syntax (name := internalObject) &"object" (ppSpace colGt ident)+ : diagramInternalItem
/-- `generator g : a b → c`: a generator with ordered input and output ports. -/
syntax (name := internalGenerator) &"generator" ident " : " (colGt ident)* " → " (colGt ident)* :
  diagramInternalItem
/-- `relation r : lhs = rhs` between parallel free terms. -/
syntax (name := internalRelation) &"relation" ident " : " term : diagramInternalItem

/-- Declare an internal (free) template. -/
syntax (name := diagramTemplateInternal) (docComment)? "diagram_template " ident " internal"
  " where" ppIndent(many1Indent(ppLine diagramInternalItem)) : command

elab_rules : command
  | `(command| $[$doc?:docComment]? diagram_template $n:ident internal where $items*) =>
    atomically do
    let ns := (← getCurrNamespace) ++ n.getId
    let objs : Array Ident := items.foldl (init := #[]) fun acc it =>
      if it.raw.getKind == ``internalObject then acc ++ it.raw[1].getArgs.map (⟨·⟩) else acc
    let gens := items.filter (·.raw.getKind == ``internalGenerator)
    let rels := items.filter (·.raw.getKind == ``internalRelation)
    if objs.isEmpty then throwError "diagram_template: an internal template needs an object"
    if gens.isEmpty then throwError "diagram_template: an internal template needs a generator"
    -- check ports refer to declared objects
    for g in gens do
      for p in g.raw[3].getArgs ++ g.raw[5].getArgs do
        unless objs.any (·.getId == p.getId) do
          throwErrorAt p "diagram_template: `{p.getId}` is not a declared object of `{n.getId}`"
    let mk (s : Name) : Ident := mkIdent (`_root_ ++ ns ++ s)
    let objT := mk `Obj
    let genT := mk `Gen
    let sigI := mk `sig
    let objCtors ← objs.mapM fun o => `(Lean.Parser.Command.ctor| | $o:ident)
    let genIds : Array Ident := gens.map fun g => ⟨g.raw[1]⟩
    let genCtors ← genIds.mapM fun g => `(Lean.Parser.Command.ctor| | $g:ident)
    elabCommand (← `(inductive $objT where $objCtors:ctor* deriving DecidableEq, Repr))
    elabCommand (← `(inductive $genT where $genCtors:ctor* deriving DecidableEq, Repr))
    let word (ps : Array Syntax) : CommandElabM Term := do
      let es ← ps.mapM fun p => `($(mkIdent (ns ++ `Obj ++ p.getId)):ident)
      `([$es,*])
    let alts (k : Nat) : CommandElabM (Array (TSyntax ``Lean.Parser.Term.matchAlt)) :=
      gens.mapM fun g => do
        let c := mkIdent (ns ++ `Gen ++ g.raw[1].getId)
        let w ← word g.raw[k].getArgs
        `(Lean.Parser.Term.matchAltExpr| | $c:ident => $w)
    let srcAlts ← alts 3
    let tgtAlts ← alts 5
    elabCommand (← `(
      /-- The signature of the internal template. -/
      def $sigI : Diagram.Theory.Template.Signature where
        Obj := $objT
        Gen := $genT
        src := fun g => match g with $srcAlts:matchAlt*
        tgt := fun g => match g with $tgtAlts:matchAlt*))
    elabCommand (← `(
      /-- Identity on a word of the internal template. -/
      abbrev $(mk `wires) (xs : List $objT) : Diagram.Theory.Template.Free.Hom $sigI xs xs :=
        Diagram.Theory.Template.Free.Hom.id (S := $sigI) xs))
    for g in gens do
      let gi := g.raw[1].getId
      let s ← word g.raw[3].getArgs
      let t ← word g.raw[5].getArgs
      let c := mkIdent (ns ++ `Gen ++ gi)
      elabCommand (← `(
        /-- A generator of the internal template. -/
        abbrev $(mk gi) : Diagram.Theory.Template.Free.Hom $sigI $s $t :=
          Diagram.Theory.Template.Free.Hom.gen (S := $sigI) $c))
    for r in rels do
      let ri := r.raw[1].getId
      let body : Term := ⟨r.raw[3]⟩
      let (lhs, rhs) ← match body with
        | `($l = $r) => pure (l, r)
        | _ => throwErrorAt body "diagram_template: a relation must be an equation `lhs = rhs`"
      let nsId := mkIdent ns
      let objNs := mkIdent (ns ++ `Obj)
      elabCommand (← `(
        open $nsId:ident $objNs:ident Diagram.Theory.Template.Free in
        /-- A relation of the internal template (two parallel free terms). -/
        def $(mk ri) : Diagram.Theory.Template.Free.Rel $sigI :=
          Diagram.Theory.Template.Free.Rel.of (S := $sigI) $lhs $rhs))
      let ok : Bool := match (← getEnv).find? (ns ++ ri) with
        | some ci => !(ci.value?.any (·.hasSorry))
        | none => false
      unless ok do
        throwErrorAt r "diagram_template: relation `{ri}` was rejected (its sides must be \
          parallel free terms); `{n.getId}` is not registered"
    -- register
    liftTermElabM do
      let objE (o : Name) : Expr := mkConst (ns ++ `Obj ++ o)
      let mkPorts (ps : Array Syntax) : Array Port := ps.map fun p =>
        { obj := objE p.getId, sort := .internal, label := p.getId.toString }
      let generators : Array Generator := gens.map fun g =>
        { name := g.raw[1].getId, head := some (ns ++ g.raw[1].getId),
          term := mkConst (ns ++ g.raw[1].getId), familyArity := 0,
          src := mkPorts g.raw[3].getArgs, tgt := mkPorts g.raw[5].getArgs,
          origin := .internal }
      let laws : Array Law := rels.map fun r =>
        let ri := r.raw[1].getId
        { name := ri, decl := ns ++ ri, source := ns ++ ri, kind := .relation,
          lhsKeys := #[], rhsKeys := #[], origin := .internal }
      let doc := match doc? with | some d => d.getDocString | none => ""
      registerTemplate { name := ns, mode := .internal, telescope := mkConst ``True,
                         params := #[], generators, laws, doc }

end Diagram.Tactic.Template
