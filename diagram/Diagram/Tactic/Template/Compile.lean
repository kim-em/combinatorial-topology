module

public meta import Diagram.Tactic.Template.Registry
public import Diagram.Tactic.Template.Registry
public meta import Diagram.Conventional.Layered
public import Diagram.Conventional.Layered
public meta import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The template compiler (PLAN §8.1, T0)

Compiles a structure description once into a `Template` record:

* **Telescope.** Every parameter type is checked (`Meta.check`, `isType`) in the preceding
  telescope; unresolved metavariables are refused.  Parameters are classified
  (`ParamKind`).  Stored closed, so binder names cannot be captured.
* **Generators.** Data fields of the bound class whose types are morphism or isomorphism families,
  morphism parameters of the telescope, and declared extras.  Ports are computed in the generic
  telescope: monoidal strands (via Mathlib's recogniser), acting strands and base objects of
  `c ⊙ₗ d`, or whole objects of a plain category.
* **Laws.** Equational fields, declared extras and `@[diagram_law]` lemmas.  Each law is
  *restated in this template's telescope* as a new theorem `T.law`, which the kernel checks against
  the original proof; its two sides are checked to be morphisms (parallel by construction of
  `Eq`), its index keys and layer counts are computed, and a `simp` policy requires a strictly
  decreasing orientation.
* **Inheritance.** Parent templates are found from the structure parents of the class (or given
  explicitly).  The parent telescope is instantiated *at the projection of the subject* (e.g.
  `BimonObj.toMonObj self`), remaining instances are synthesised, and every parent law is restated
  in the child: inherited laws come for free and are checked by the kernel to agree with the
  child's instances.
-/

public meta section

namespace Diagram.Tactic.Template

open Lean Meta Elab Term
open Diagram.Theory.Template
open CategoryTheory MonoidalCategory

/-! ## Telescope -/

/-- Check that each binder type of a telescope is a well-typed type in the preceding telescope,
with no metavariables. -/
def checkTelescope (tele : Expr) : MetaM Unit := do
  if tele.hasMVar then
    throwError "diagram_template: the telescope has unresolved metavariables{indentExpr tele}"
  forallTelescope tele fun xs _ => do
    for x in xs do
      let ty ← inferType x
      Meta.check ty
      unless ← isType ty do
        throwError "diagram_template: parameter `{x}` has type{indentExpr ty}\nwhich is not a type"

/-- Does the type `T` carry a `Category` instance (local or global)? -/
def hasCategory (T : Expr) : MetaM Bool := do
  for li in ← getLocalInstances do
    if li.className == ``Category then
      let ty ← inferType li.fvar
      if ty.getAppArgs.back? == some T then return true
  -- `mkAppM` synthesises the instance with universe metavariables, which `synthInstance?` on a
  -- hand-built `Category.{?v} T` does not.
  withLocalDeclD `x T fun x => do
    try discard <| mkAppM ``CategoryStruct.id #[x]; return true
    catch _ => return false

/-- Classify parameter `i` of a telescope opened as `xs`. -/
def classifyParam (xs : Array Expr) (i : Nat) : MetaM ParamKind := do
  let x := xs[i]!
  let ty ← instantiateMVars (← inferType x)
  if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then return .inst
  if (← isClass? ty).isSome then return .inst
  if ← isProp ty then return .proof
  if ty.isSort then
    for j in [i+1:xs.size] do
      let tj ← inferType xs[j]!
      if tj.isAppOf ``Category && tj.getAppArgs.back? == some x then return .category
    return .type
  match ty.getAppFnArgs with
  | (``Quiver.Hom, #[_, _, X, _]) =>
    if (← whnfR (← inferType X)).isAppOf ``Quiver.Hom then return .cell
    return .morphism
  | _ => pure ()
  if ← hasCategory ty then return .object
  return .other

/-- Parameter metadata. -/
def mkParams (xs : Array Expr) : MetaM (Array Param) := do
  let mut ps := #[]
  for i in [:xs.size] do
    let d ← xs[i]!.fvarId!.getDecl
    ps := ps.push { name := d.userName, kind := ← classifyParam xs i, binderInfo := d.binderInfo }
  return ps

/-! ## Ports and generators -/

/-- Is the category `D` acted on by a left action in the local context? -/
def isActedOn (D : Expr) : MetaM Bool := do
  for li in ← getLocalInstances do
    if li.className == ``MonoidalLeftAction || li.className == ``MonoidalLeftActionStruct then
      if (← inferType li.fvar).getAppArgs.contains D then return true
  return false

/-- The ports of an object: monoidal strands, `c ⊙ₗ d` regions, or a whole object. -/
partial def portsOf (X : Expr) : MetaM (Array (Expr × PortSort)) := do
  let X ← instantiateMVars X
  if X.getAppFn.constName? == some ``MonoidalLeftActionStruct.actionObj && X.getAppNumArgs ≥ 2 then
    let args := X.getAppArgs
    let c := args[args.size - 2]!
    let d := args.back!
    let cs ← portsOf c
    return cs.map (fun (o, _) => (o, PortSort.acting)) |>.push (d, .base)
  try
    return (← Diagram.Tactic.MathlibCompat.objWires X).toArray.map (·, PortSort.strand)
  catch _ =>
    return #[(X, if ← isActedOn (← inferType X) then .base else .plain)]

/-- Build a generator from a term (in the telescope `xs`) whose type is a family
`∀ fam, X ⟶ Y` or `∀ fam, X ≅ Y`. -/
def mkGenerator (xs : Array Expr) (name : Name) (term : Expr) (head : Option Name)
    (origin : Provenance) : MetaM Generator := do
  let term ← instantiateMVars term
  if term.hasMVar then
    throwError "diagram_template: generator `{name}` has unresolved metavariables{indentExpr term}"
  let ty ← inferType term
  forallTelescope ty fun fam body => do
    let body ← whnfR body
    let (X, Y, inv) ← match body.getAppFnArgs with
      | (``Quiver.Hom, #[_, _, X, Y]) => pure (X, Y, false)
      | (``Iso, #[_, _, X, Y]) => pure (X, Y, true)
      | _ => throwError "diagram_template: generator `{name}` is not a family of morphisms or \
          isomorphisms; its type is{indentExpr ty}"
    let all := xs ++ fam
    let mkP (X : Expr) : MetaM (Array Port) := do
      (← portsOf X).mapM fun (o, s) => do
        return { obj := ← instantiateMVars (← mkLambdaFVars all o), sort := s,
                 label := toString (← ppExpr o) }
    return { name, head, term := ← instantiateMVars (← mkLambdaFVars all (mkAppN term fam).headBeta),
             familyArity := fam.size, src := ← mkP X, tgt := ← mkP Y, invertible := inv, origin }

/-! ## Laws -/

/-- Options of a law declaration. -/
structure LawOpts where
  /-- Allowed direction. -/
  direction : Direction := .both
  /-- Automation policy. -/
  policy : Policy := .interactive
  /-- Description. -/
  doc : String := ""
  deriving Inhabited

/-- Generator heads occurring in an expression. -/
def keysOf (heads : NameSet) (e : Expr) : Array Name :=
  e.getUsedConstants.foldl (init := #[]) fun acc c =>
    if heads.contains c && !acc.contains c then acc.push c else acc

/-- Number of non-structural layers, when the expression is in a monoidal category. -/
def layerCount? (e : Expr) : MetaM (Option Nat) := do
  try return some (← Diagram.Conventional.reify e).layers.size catch _ => return none

/-- Check a law proof (in the telescope `xs`) and declare it as `tname.name`, restated over the
telescope.  The kernel checks the restatement. -/
def mkLaw (tname : Name) (lvls : List Name) (xs : Array Expr) (heads : NameSet) (name : Name)
    (proof : Expr) (source : Name) (origin : Provenance) (opts : LawOpts := {}) : MetaM Law := do
  let proof ← instantiateMVars proof
  if proof.hasMVar then
    throwError "diagram_template: law `{name}` has unresolved metavariables{indentExpr proof}"
  let ty ← instantiateMVars (← inferType proof)
  let (lk, rk, ll, rl) ← forallTelescope ty fun _ body => do
    let some (α, l, r) := (← whnfR body).eq?
      | throwError "diagram_template: law `{name}` is not an equation:{indentExpr body}"
    unless (← whnfR α).isAppOf ``Quiver.Hom do
      throwError "diagram_template: law `{name}` is not an equation of morphisms:{indentExpr body}"
    return (keysOf heads l, keysOf heads r, ← layerCount? l, ← layerCount? r)
  if opts.policy == .simp then
    let ok : Bool := match opts.direction, ll, rl with
      | .forward, some a, some b => decide (b < a)
      | .backward, some a, some b => decide (a < b)
      | _, _, _ => false
    unless ok do
      throwError "diagram_template: law `{name}` has policy `simp` but its declared orientation \
        does not strictly decrease the number of layers ({ll.getD 0} → {rl.getD 0} in the \
        declared direction)"
  let decl := tname ++ name
  if (← getEnv).contains decl then
    throwError "diagram_template: `{decl}` is already declared"
  let type ← instantiateMVars (← mkForallFVars xs ty)
  let value ← instantiateMVars (← mkLambdaFVars xs proof)
  addDecl (.thmDecl { name := decl, levelParams := lvls, type, value })
  return { name, decl, source, direction := opts.direction, policy := opts.policy,
           lhsKeys := lk, rhsKeys := rk, lhsLayers := ll, rhsLayers := rl, origin, doc := opts.doc }

/-! ## Instantiating telescopes -/

/-- Synthesise unassigned instance metavariables, then check that all are assigned. -/
def finishInstantiation (what : MessageData) (ms : Array Expr) (bis : Array BinderInfo) :
    MetaM (Array Expr) := do
  for i in [:ms.size] do
    if bis[i]!.isInstImplicit && !(← ms[i]!.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← inferType ms[i]!)
      let some inst ← synthInstance? ty
        | throwError "diagram_template: {what}: failed to synthesize{indentExpr ty}"
      unless ← isDefEq ms[i]! inst do
        throwError "diagram_template: {what}: instance mismatch for{indentExpr ty}"
  let args ← ms.mapM instantiateMVars
  if let some a := args.find? (·.hasMVar) then
    throwError "diagram_template: {what}: could not determine all parameters \
      (no inferred universal choice is made); unresolved{indentExpr a}"
  return args

/-- Instantiate template `P`'s telescope with its subject equal to `inst`. -/
def instantiateAtSubject (P : Template) (inst : Expr) : MetaM (List Level × Array Expr) := do
  let some si := P.subject | throwError "diagram_template: template {P.name} has no subject"
  let lvls ← P.levelParams.mapM fun _ => mkFreshLevelMVar
  let tele := P.telescope.instantiateLevelParams P.levelParams lvls
  let (ms, bis, _) ← forallMetaTelescope tele
  let what := m!"instantiating `{P.name}` at{indentExpr inst}\n"
  unless ← isDefEq (← inferType ms[si]!) (← inferType inst) do
    throwError "diagram_template: {what}the subject types do not agree:{indentExpr (← inferType ms[si]!)}\nand{indentExpr (← inferType inst)}"
  unless ← isDefEq ms[si]! inst do throwError "diagram_template: {what}subject mismatch"
  let args ← finishInstantiation what ms bis
  let lvls ← lvls.mapM instantiateLevelMVars
  if lvls.any (·.hasMVar) then throwError "diagram_template: {what}universe levels undetermined"
  return (lvls, args)

/-- Instantiate template `P`'s telescope with its explicit parameters given in order. -/
def instantiateExplicit (P : Template) (explicit : Array Expr) : MetaM (List Level × Array Expr) := do
  let lvls ← P.levelParams.mapM fun _ => mkFreshLevelMVar
  let tele := P.telescope.instantiateLevelParams P.levelParams lvls
  let (ms, bis, _) ← forallMetaTelescope tele
  let what := m!"instantiating `{P.name}`"
  let exIdx := (List.range ms.size).filter (bis[·]! == .default) |>.toArray
  unless exIdx.size == explicit.size do
    throwError "diagram_template: {what}: expected {exIdx.size} explicit argument(s), got \
      {explicit.size}"
  for k in [:exIdx.size] do
    let m := ms[exIdx[k]!]!
    unless ← isDefEq (← inferType m) (← inferType explicit[k]!) do
      throwError "diagram_template: {what}: argument{indentExpr explicit[k]!}\nhas type\
        {indentExpr (← inferType explicit[k]!)}\nbut is expected to have type\
        {indentExpr (← instantiateMVars (← inferType m))}"
    unless ← isDefEq m explicit[k]! do throwError "diagram_template: {what}: argument mismatch"
  let args ← finishInstantiation what ms bis
  let lvls ← lvls.mapM instantiateLevelMVars
  if lvls.any (·.hasMVar) then throwError "diagram_template: {what}: universe levels undetermined"
  return (lvls, args)

/-- Instantiate a lemma `c` so that its binder of class `cls` (the last one) is `inst`; binders
after it remain universally quantified (rule variables). -/
def instantiateConstAtSubject (c : Name) (cls : Name) (inst : Expr) : MetaM Expr := do
  let e ← mkConstWithFreshMVarLevels c
  let ty ← inferType e
  let k? ← forallTelescope ty fun ys _ => do
    let mut k := none
    for i in [:ys.size] do
      if (← inferType ys[i]!).getAppFn.constName? == some cls then k := some i
    return k
  let some k := k? | throwError "diagram_law: `{c}` has no hypothesis of class `{cls}`"
  let (ms, bis, _) ← forallMetaBoundedTelescope ty (k + 1)
  let what := m!"instantiating `{c}` at{indentExpr inst}\n"
  unless ← isDefEq (← inferType ms[k]!) (← inferType inst) do
    throwError "diagram_law: {what}the class arguments do not agree"
  unless ← isDefEq ms[k]! inst do throwError "diagram_law: {what}subject mismatch"
  let _ ← finishInstantiation what ms bis
  let r ← instantiateMVars (mkAppN e ms)
  if r.hasMVar then throwError "diagram_law: {what}could not determine all parameters"
  return r

/-! ## Assembling templates -/

/-- Accumulates generators and laws while compiling. -/
structure Builder where
  /-- Qualified template name. -/
  name : Name
  /-- Universe parameters. -/
  lvls : List Name
  /-- The telescope fvars. -/
  xs : Array Expr
  /-- Generators. -/
  gens : Array Generator := #[]
  /-- Laws. -/
  laws : Array Law := #[]
  /-- Parents. -/
  parents : Array Parent := #[]

/-- Generator heads known so far (registry plus this builder). -/
def Builder.heads (b : Builder) : MetaM NameSet := do
  let hs := generatorHeads (← getEnv)
  return b.gens.foldl (init := hs) fun s g => match g.head with | some h => s.insert h | none => s

/-- Add a generator. -/
def Builder.addGen (b : Builder) (g : Generator) : MetaM Builder := do
  if b.gens.any (·.name == g.name) then
    throwError "diagram_template: duplicate generator `{g.name}` in `{b.name}`"
  return { b with gens := b.gens.push g }

/-- Add a law from a proof term in the telescope. -/
def Builder.addLaw (b : Builder) (name : Name) (proof : Expr) (source : Name) (origin : Provenance)
    (opts : LawOpts := {}) : MetaM Builder := do
  if b.laws.any (·.name == name) then
    throwError "diagram_template: duplicate law `{name}` in `{b.name}`"
  let l ← mkLaw b.name b.lvls b.xs (← b.heads) name proof source origin opts
  return { b with laws := b.laws.push l }

/-- Inherit everything from a parent instantiated as `(levels, args)`.  Own declarations win on
name clashes; diamonds are deduplicated by original source. -/
def Builder.inherit (b : Builder) (P : Template) (levels : List Level) (args : Array Expr) :
    MetaM Builder := do
  let mut b := b
  for g in P.generators do
    if b.gens.any (fun h => h.name == g.name) then continue
    let t := (g.term.instantiateLevelParams P.levelParams levels).beta args
    let g' ← mkGenerator b.xs g.name t g.head (.inherited P.name)
    b := { b with gens := b.gens.push { g' with glyph := g.glyph, doc := g.doc } }
  for l in P.laws do
    if b.laws.any (fun m => m.name == l.name || (m.source == l.source && m.source != .anonymous))
    then continue
    let pf := mkAppN (mkConst l.decl levels) args
    b ← b.addLaw l.name pf l.source (.inherited P.name)
      { direction := l.direction, policy := l.policy, doc := l.doc }
  let pargs ← args.mapM fun a => do instantiateMVars (← mkLambdaFVars b.xs a)
  return { b with parents := b.parents.push { name := P.name, levels, args := pargs } }

/-- Find parent templates of a class instance `inst : cls …` through structure parents,
recursing through parent classes that have no template. -/
partial def classParents (inst : Expr) (cls : Name) : MetaM (Array (Template × Expr)) := do
  let env ← getEnv
  let some info := getStructureInfo? env cls | return #[]
  let mut out := #[]
  for f in info.fieldNames do
    let some parent := isSubobjectField? env cls f | continue
    let p ← mkProjection inst f
    match templateForClass? env parent with
    | some P => out := out.push (P, p)
    | none => out := out ++ (← classParents p parent)
  return out

/-- Register a compiled template. -/
def registerTemplate (t : Template) : CoreM Unit := do
  if (findTemplate? (← getEnv) t.name).isSome then
    throwError "diagram_template: template `{t.name}` is already registered"
  templateExt.add (.template t)

/-- Templates bound to the classes of the (non-subject) instance parameters. -/
def usesOf (xs : Array Expr) (subject : Option Nat) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for i in [:xs.size] do
    if some i == subject then continue
    if !(← xs[i]!.fvarId!.getDecl).binderInfo.isInstImplicit then continue
    let some c := (← inferType xs[i]!).getAppFn.constName? | continue
    if let some t := templateForClass? env c then
      unless out.contains t.name do out := out.push t.name
  return out

/-- Generators for the morphism parameters of the telescope. -/
def Builder.addParamGens (b : Builder) (params : Array Param) : MetaM Builder := do
  let mut b := b
  for i in [:params.size] do
    if params[i]!.kind == .morphism then
      b ← b.addGen (← mkGenerator b.xs params[i]!.name b.xs[i]! none (.param i))
  return b

end Diagram.Tactic.Template
