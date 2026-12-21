module

public meta import Diagram.Tactic.Template.Compile
public import Diagram.Tactic.Template.Compile

/-!
# `diagram_template`, `@[diagram_law]` and `#diagram_template` (PLAN §8.1, T0)

```
/-- Monoid objects. -/
diagram_template MonoidObject from CategoryTheory.MonObj
  glyph mul "merge"

diagram_template ModuleObject from CategoryTheory.ModObj where
  law assoc_flip := ModObj.assoc_flip (M := M) X

diagram_template LaxTensor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] where
  generator ε := Functor.LaxMonoidal.ε F
  generator μ := Functor.LaxMonoidal.μ F
  law slide := Functor.LaxMonoidal.μ_natural F

attribute [diagram_law ModuleObject] my_downstream_lemma
```

* `from K` extracts the telescope (the class parameters followed by the subject `[K …]`), the
  generators (morphism and isomorphism fields, morphism parameters) and the laws (equational
  fields) of the class `K`, and inherits from the templates bound to the structure parents of `K`.
* With explicit binders the telescope is elaborated in order, the subject is the last instance
  binder, and generators, laws and parents (`extends P args…`) are declared as items.
* Items: `generator n := t`, `law n [(simp)] [(forward|backward)] := t`, `extends P a…`,
  `glyph n "shape"`.  Terms are elaborated in the telescope.
* Every law is declared as a theorem `T.n` over the telescope (`T` the qualified template name),
  so it can be used by name with `diagram_rw [T.n]`.
-/

public meta section

namespace Diagram.Tactic.Template

open Lean Meta Elab Term Command
open Diagram.Theory.Template

declare_syntax_cat diagramTemplateItem (behavior := symbol)

/-- `law n := proof`; optional `(simp)` policy and `(forward)`/`(backward)` direction. -/
syntax (name := itemLaw) &"law" ident (" (" &"simp" ")")? (" (" (&"forward" <|> &"backward") ")")? " := " term :
  diagramTemplateItem
/-- `generator n := term` for a morphism or isomorphism family. -/
syntax (name := itemGenerator) &"generator" ident " := " term : diagramTemplateItem
/-- `extends P a₁ … aₙ`: inherit from `P` with its explicit parameters. -/
syntax (name := itemExtends) &"extends" ident (ppSpace colGt term:max)* : diagramTemplateItem
/-- `glyph n "shape"`: a view hint. -/
syntax (name := itemGlyph) &"glyph" ident str : diagramTemplateItem

/-- Declare a template. -/
syntax (name := diagramTemplateCmd) (docComment)? "diagram_template " ident
  (ppSpace bracketedBinder)* (" from " ident)?
  (" where" ppIndent(many1Indent(ppLine diagramTemplateItem)))? : command

/-- Is `s` the (non-reserved) keyword `k`? -/
def isKw (s : Syntax) (k : String) : Bool :=
  s.getAtomVal == k || s.getKind == Name.mkStr `token k ||
    (s.getNumArgs > 0 && s[0].getAtomVal == k)

/-- Resolve the template referred to by an identifier. -/
def resolveTemplateIdent (id : Ident) : CoreM Template := do
  let env ← getEnv
  match resolveTemplate? env (← getCurrNamespace) (← getOpenDecls) id.getId with
  | some t => return t
  | none => throwErrorAt id "unknown diagram template `{id.getId}`"

/-- Elaborate the items of a template in the telescope. -/
def elabItems (b : Builder) (items : Array (TSyntax `diagramTemplateItem)) : TermElabM Builder := do
  let mut b := b
  for it in items do
    let a := it.raw
    let elabT (t : Syntax) : TermElabM Expr := withRef t do
      let e ← elabTerm t none
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    if a.getKind == ``itemGenerator then
      let n := a[1].getId
      let e ← elabT a[3]
      let head ← lambdaTelescope e fun _ body => pure body.getAppFn.constName?
      b ← withRef it <| b.addGen (← mkGenerator b.xs n e head .declared)
    else if a.getKind == ``itemLaw then
      let n := a[1].getId
      let isSimp := !a[2].isNone
      let dir? := if a[3].isNone then none else some (isKw a[3][1] "backward")
      let e ← elabT a[5]
      let direction := match dir? with
        | some true => .backward
        | some false => .forward
        | none => if isSimp then .forward else .both
      let opts : LawOpts := { direction, policy := if isSimp then .simp else .interactive }
      b ← withRef it <| b.addLaw n e (e.getAppFn.constName?.getD .anonymous) .declared opts
    else if a.getKind == ``itemExtends then
      let P ← resolveTemplateIdent ⟨a[1]⟩
      let es ← a[2].getArgs.mapM fun t => elabTerm t none
      synthesizeSyntheticMVarsNoPostponing
      let es ← es.mapM instantiateMVars
      let (lv, as) ← withRef it <| instantiateExplicit P es
      b ← withRef it <| b.inherit P lv as
    else if a.getKind == ``itemGlyph then
      pure ()
    else throwErrorAt it "unsupported template item"
  return b

/-- Apply `glyph` items. -/
def applyGlyphs (gens : Array Generator) (items : Array (TSyntax `diagramTemplateItem)) :
    CoreM (Array Generator) := do
  let mut gens := gens
  for it in items do
    if it.raw.getKind == ``itemGlyph then
      let n := it.raw[1]
      let some str := it.raw[2].isStrLit? | continue
      let some i := gens.findIdx? (·.name == n.getId)
        | throwErrorAt n "glyph: unknown generator `{n.getId}`"
      gens := gens.modify i fun g => { g with glyph := { g.glyph with shape := some str } }
  return gens

/-- Run a command elaborator, restoring the environment if it fails (a rejected template leaves
no declarations behind). -/
def atomically (k : CommandElabM Unit) : CommandElabM Unit := do
  let env ← getEnv
  try k catch ex => setEnv env; throw ex

/-- The compiler core, in an opened telescope `tele` (subject at index `subject`). -/
def compileCore (tname : Name) (lvls : List Name) (tele : Array Expr) (subject : Option Nat)
    (binding : Option Name) (fromClass : Bool) (items : Array (TSyntax `diagramTemplateItem))
    (doc : String) : TermElabM Template := do
  let telescope ← instantiateMVars (← mkForallFVars tele (mkConst ``True))
  checkTelescope telescope
  let params ← mkParams tele
  let mut b : Builder := { name := tname, lvls, xs := tele }
  let mut unsupported : Array String := #[]
  let env ← getEnv
  -- own fields of the bound class
  if fromClass then
    let some cls := binding | unreachable!
    let some si := subject | unreachable!
    let self := tele[si]!
    let some info := getStructureInfo? env cls
      | throwError "diagram_template: `{cls}` is not a structure class"
    for f in info.fieldNames do
      if (isSubobjectField? env cls f).isSome then continue
      let term ← mkProjection self f
      let ty ← inferType term
      if ← isProp ty then
        try b ← b.addLaw f term (cls ++ f) (.field cls)
        catch ex => unsupported := unsupported.push s!"{f}: {← ex.toMessageData.toString}"
      else
        try b ← b.addGen (← mkGenerator tele f term (cls ++ f) (.field cls))
        catch ex => unsupported := unsupported.push s!"{f}: {← ex.toMessageData.toString}"
  b ← b.addParamGens params
  b ← elabItems b items
  if fromClass then
    let some cls := binding | unreachable!
    let some si := subject | unreachable!
    for (P, p) in ← classParents tele[si]! cls do
      let (lv, as) ← instantiateAtSubject P p
      b ← b.inherit P lv as
  let gens ← applyGlyphs b.gens items
  return { name := tname, levelParams := lvls, telescope, params, subject, binding,
           parents := b.parents, uses := ← usesOf tele subject, generators := gens,
           laws := b.laws, unsupported, doc }

elab_rules : command
  | `(command| $[$doc?:docComment]? diagram_template $n:ident $bs:bracketedBinder* $[from $cls?]?
      $[where $items*]?) => atomically do
    let tname := (← getCurrNamespace) ++ n.getId
    let items := items.getD #[]
    let doc := match doc? with | some d => d.getDocString | none => ""
    let t ← match cls? with
      | some cls =>
        unless bs.isEmpty do
          throwErrorAt bs[0]! "diagram_template: binders are taken from the class with `from`"
        liftTermElabM do
          let cls ← realizeGlobalConstNoOverloadWithInfo cls
          let env ← getEnv
          unless isClass env cls do throwError "diagram_template: `{cls}` is not a class"
          let info ← getConstInfo cls
          let lvls := info.levelParams
          forallTelescope info.type fun xs _ => do
            withLocalDecl `self .instImplicit (mkAppN (mkConst cls (lvls.map .param)) xs)
              fun self => compileCore tname lvls (xs.push self) (some xs.size) (some cls) true
                items doc
      | none =>
        runTermElabM fun _ => do
          elabBinders bs fun xs => do
            synthesizeSyntheticMVarsNoPostponing
            let xs ← xs.mapM instantiateMVars
            -- universe parameters: those declared or auto-bound, in order of occurrence
            let tele ← mkForallFVars xs (mkConst ``True)
            let tele ← instantiateMVars tele
            if tele.hasMVar then
              throwError "diagram_template: the telescope has unresolved metavariables\
                {indentExpr tele}"
            let lvls := (collectLevelParams {} tele).params.toList
            let mut subject := none
            for i in [:xs.size] do
              if (← xs[i]!.fvarId!.getDecl).binderInfo.isInstImplicit then subject := some i
            let binding ← match subject with
              | some i => pure (← inferType xs[i]!).getAppFn.constName?
              | none => pure none
            compileCore tname lvls xs subject binding false items doc
    liftCoreM <| registerTemplate t

/-! ## `@[diagram_law T]` -/

/-- Add a law (a lemma instantiated at `T`'s subject) to template `T`, and restate it in every
registered descendant of `T`. -/
def addLawToTemplate (T : Template) (decl : Name) (opts : LawOpts) (kind : AttributeKind) :
    MetaM Unit := do
  let some cls := T.binding | throwError "diagram_law: template `{T.name}` has no bound class"
  let some si := T.subject | throwError "diagram_law: template `{T.name}` has no subject"
  let short := Name.mkSimple decl.lastComponentAsString
  if T.laws.any (·.name == short) then
    throwError "diagram_law: template `{T.name}` already has a law `{short}`"
  let l ← forallBoundedTelescope T.telescope T.params.size fun xs _ => do
    let pf ← instantiateConstAtSubject decl cls xs[si]!
    mkLaw T.name T.levelParams xs (generatorHeads (← getEnv)) short pf decl .declared opts
  templateExt.add (.law T.name l) kind
  -- propagate to descendants, in registration (= topological) order
  let mut added : NameMap Law := ({} : NameMap Law).insert T.name l
  for D in allTemplates (← getEnv) do
    for p in D.parents do
      let some lp := added.find? p.name | continue
      if D.laws.any (·.name == short) || added.contains D.name then continue
      let l' ← forallBoundedTelescope D.telescope D.params.size fun ys _ => do
        let args := p.args.map (·.beta ys)
        mkLaw D.name D.levelParams ys (generatorHeads (← getEnv)) short
          (mkAppN (mkConst lp.decl p.levels) args) decl (.inherited p.name) opts
      templateExt.add (.law D.name l') kind
      added := added.insert D.name l'

/-- `@[diagram_law T]` adds the lemma to template `T` (and its descendants). -/
syntax (name := diagramLawAttr) "diagram_law " ident (" (" (&"forward" <|> &"backward") ")")? :
  attr

initialize registerBuiltinAttribute {
  name := `diagramLawAttr
  descr := "add a lemma as a law of a diagram template"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => match stx with
    | `(attr| diagram_law $t:ident $[($d)]?) => MetaM.run' do
      let T ← resolveTemplateIdent t
      let direction := match d with
        | some d => if isKw d.raw "backward" then .backward else .forward
        | none => .both
      addLawToTemplate T decl { direction } kind
    | _ => throwUnsupportedSyntax }

/-! ## Printing -/

/-- Short display of a parameter kind. -/
def _root_.Diagram.Theory.Template.ParamKind.str : ParamKind → String
  | .type => "type" | .category => "category" | .object => "object" | .morphism => "morphism"
  | .inst => "instance" | .cell => "cell" | .proof => "proof" | .other => "other"

/-- Short display of a direction. -/
def _root_.Diagram.Theory.Template.Direction.str : Direction → String
  | .forward => "→" | .backward => "←" | .both => "↔"

/-- A readable description of a template. -/
def describeTemplate (t : Template) : MetaM MessageData := do
  forallBoundedTelescope (t.telescope.instantiateLevelParams t.levelParams
      (t.levelParams.map .param)) t.params.size fun xs _ => do
    let mut ps : Array Format := #[]
    for i in [:xs.size] do
      ps := ps.push f!"({← ppExpr xs[i]!} : {← ppExpr (← inferType xs[i]!)}) — {t.params[i]!.kind.str}"
    let gs := t.generators.map fun g =>
      let src := g.src.map (·.label)
      let tgt := g.tgt.map (·.label)
      let org := match g.origin with
        | .inherited p => s!" (from {p})" | .param i => s!" (parameter {i})" | _ => ""
      let fam := if g.familyArity == 0 then "" else s!" (family of arity {g.familyArity})"
      let dim := if g.dim ≥ 3 then s!" (dimension {g.dim})" else ""
      s!"{g.name} : {src.toList} → {tgt.toList} [{g.defaultShape}]{dim}{fam}{org}"
    let ls := t.laws.map fun l =>
      let org := match l.origin with | .inherited p => s!" (from {p})" | _ => ""
      let pol := if l.policy == .simp then ", simp" else ""
      s!"{l.name} {l.direction.str}{pol} : {l.lhsKeys.toList.map (·.lastComponentAsString)} ⟶ \
        {l.rhsKeys.toList.map (·.lastComponentAsString)}{org}"
    let parents := t.parents.map (·.name)
    let un := if t.unsupported.isEmpty then ""
      else s!"\nunsupported: {t.unsupported.toList}"
    let tele := Format.joinSep ps.toList Format.line
    return m!"template {t.name} (schema {t.schema}, version {t.version})\
      \nbinding: {t.binding}\nparents: {parents.toList}\nuses: {t.uses.toList}\
      \ntelescope:{indentD tele}\
      \ngenerators:{indentD (Format.joinSep (gs.toList.map format) Format.line)}\
      \nlaws:{indentD (Format.joinSep (ls.toList.map format) Format.line)}{un}"

/-- `#diagram_template T` prints the compiled template `T`. -/
elab "#diagram_template " t:ident : command => do
  let T ← liftCoreM <| resolveTemplateIdent t
  logInfo (← liftTermElabM (describeTemplate T))

/-- `#diagram_templates` lists the registered templates. -/
elab "#diagram_templates" : command => do
  let ts := allTemplates (← getEnv)
  logInfo m!"{ts.toList.map (·.name)}"

end Diagram.Tactic.Template
