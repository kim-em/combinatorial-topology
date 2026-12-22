module

public meta import Diagram.Internal.Cell
public import Diagram.Internal.Cell
public meta import Diagram.Internal.Spec
public import Diagram.Internal.Spec
public meta import Diagram.Internal.Moves
public import Diagram.Internal.Moves
public meta import Diagram.Internal.NormalizeEncode
public import Diagram.Internal.NormalizeEncode
public meta import Diagram.Tactic.Profile
public import Diagram.Tactic.Profile
public meta import Diagram.Tactic.Template.Compile
public import Diagram.Tactic.Template.Compile
public meta import Diagram.Theory.Template.Free
public import Diagram.Theory.Template.Free
public meta import Mathlib.Tactic.ToExpr
public import Mathlib.Tactic.ToExpr

/-!
# Internal mode: `diagram_signature` and `diagram internal using` (PLAN §8.1–8.2, K1)

```
diagram_signature Walk where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

example : Cell Walk 2 Walk.f Walk.g := by
  diagram internal using Walk
    start Walk.f
    attach alpha at target
    finish Walk.g
```

`diagram_signature P where …` declares a finite presentation stratified by dimension:
`object`s (0-cells), `arrow`s `s -> t` between objects, `cell`s `s => t` between parallel
diagrams of any dimension (the dimension is one more than that of the boundary terms), and
`relation`s `s = t` (equations of the truncated presentation; checked parallel, not usable in
diagrams).  A cell is directed unless marked *invertible* (decision 13), either with the prefix
`invertible cell α : s => t` or by a later line `invertible α`; the flag is copied into the
signature entry (`GenEntry.invertible`).  Boundary terms: generator names, `id t`, `t ; u` (composite along the top
boundary), `t ⊗ u` or juxtaposition `t u` (composite along the 0-boundary: words of arrows,
horizontal composite of 2-diagrams).  Lower-dimensional operands are lifted by identities.

It elaborates to ordinary declarations, all literal codes:

* `P.pres : Presentation`, `P.sig : Signature` (ports and label rows **computed** from the
  boundaries), `P.cones` (the atomic double cones),
* `P.valid` — `P.pres.compile` produces exactly `P.sig` and `P.cones`, proved by kernel
  evaluation (`decide +kernel`, no `native_decide`),
* `P : CheckedPres`, and one constant `P.g : Diag n` per cell (its atomic double cone) and
  `P.r : BdryPair` per relation,

and registers a template of mode `internal` named `P` in **the** template registry of T0
(`Diagram.Tactic.Template.templateExt`), with one generator per cell (`dim` set) and one law
of kind `relation` per relation.  There is no second registry.

`diagram internal using P` (the internal mode of the `diagram` block, `docs/Syntax.md`) builds
a `Cell P k s t`: `start t` (identity on `t`), `attach g at b` (attach generator `g` at
boundary `b`; `#k` selects the `k`-th embedding, 1-based, when there are several — an
ambiguous attachment without `#k` is an error, never a silent choice; `target.target` /
`source.source` whisker a 2-cell by an arrow), `finish t` (the target must be `t`
structurally), and the homotopy moves on the target (`Diagram.Internal.Moves`):
`contract at target sI len [in path]` (K4) and
`expand at target h₀ h₁ forward|backward [in path] [#k]` (K5), each gated by its checker,
`Diag.check` and the typing gate `checkLocalF` (`= checkLocal`).  The resulting term is a literal code whose
validity and boundaries the kernel rechecks.

`normalize internal` replaces the current cell by its normal form in the profile `internal`
(`Diagram.Internal.Normalize`: N3's normaliser over the label level, which is N4's), and adds a
kernel-checked certificate `CodeEquiv P k c c' ∧ CodeNormal P k c'` as an auxiliary theorem.  A
block whose goal is `[¬] CodeEquiv P k d e` or `[¬] CodeNormal P k d` is the single step `decide`,
which closes it by kernel evaluation of the normal forms.
-/

public meta section

namespace Diagram.Tactic.Internal

open Lean Elab Command Term Meta
open Lean.Elab.Tactic (TacticM getMainGoal replaceMainGoal withMainContext)
open Diagram.Core Diagram.Internal

/-! ## Reflection of codes -/

deriving instance ToExpr for Height
deriving instance ToExpr for Boundary
deriving instance ToExpr for BoundaryPath
deriving instance ToExpr for Orientation
deriving instance ToExpr for Gen
deriving instance ToExpr for Cell0
deriving instance ToExpr for FrameLabel
deriving instance ToExpr for Rew0
deriving instance ToExpr for Cospan
deriving instance ToExpr for ConeBody
deriving instance ToExpr for Cone
deriving instance ToExpr for DiagN
deriving instance ToExpr for GenEntry
deriving instance ToExpr for LabelRule
deriving instance ToExpr for Signature
deriving instance ToExpr for GenKind

/-- `ToExpr` for `Rew n`, by recursion on `n`. -/
@[reducible] def toExprRew : (n : Nat) → ToExpr (Rew n)
  | 0 => ⟨fun r => toExpr (show Rew0 from r), mkApp (mkConst ``Rew) (toExpr (0 : Nat))⟩
  | n + 1 =>
    letI := toExprRew n
    ⟨fun r => toExpr (show List (Cone (Rew n)) from r), mkApp (mkConst ``Rew) (toExpr (n + 1))⟩

instance (n : Nat) : ToExpr (Rew n) := toExprRew n

/-- `ToExpr` for `Diag n`, by recursion on `n`. -/
@[reducible] def toExprDiag : (n : Nat) → ToExpr (Diag n)
  | 0 => ⟨fun d => toExpr (show Cell0 from d), mkApp (mkConst ``Diag) (toExpr (0 : Nat))⟩
  | n + 1 =>
    letI := toExprDiag n
    ⟨fun d => toExpr (show DiagN (Diag n) (Rew n) from d), mkApp (mkConst ``Diag) (toExpr (n + 1))⟩

instance (n : Nat) : ToExpr (Diag n) := toExprDiag n

instance : ToExpr (Σ n, Diag n) where
  toExpr d := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Diag)
    (toExpr d.1) (toExpr d.2)
  toTypeExpr := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Diag)

instance : ToExpr BdryPair where
  toExpr b := mkApp3 (mkConst ``BdryPair.mk) (toExpr b.n) (toExpr b.src) (toExpr b.tgt)
  toTypeExpr := mkConst ``BdryPair

deriving instance ToExpr for GenDecl
deriving instance ToExpr for Presentation

/-! ## Rendering codes for messages -/

/-- Names of the singular points of a 1-diagram (a word), for messages. -/
def wordOf (names : Nat → String) (d : Diag 1) : String :=
  let d' : DiagN (Diag 0) (Rew 0) := d
  let pts := d'.cospans.map fun c => match (show Rew0 from c.fwd) with
    | .step _ b _ => names b.gen.id
    | .id => "1"
  if pts.isEmpty then s!"id {names (show Cell0 from d'.source).gen.id}" else " ".intercalate pts

/-- A short description of a code. -/
def describe (names : Nat → String) : (n : Nat) → Diag n → String
  | 0, d => names (show Cell0 from d).gen.id
  | 1, d => wordOf names d
  | n + 2, d => s!"a {n + 2}-diagram of height {(show DiagN (Diag (n + 1)) (Rew (n + 1)) from d).cospans.length}"

/-- Names of a presentation's generators. -/
def namesOf (P : Presentation) (i : Nat) : String :=
  match P.gens[i]? with
  | some d => d.name
  | none => s!"#{i}"

/-- `source` / `target`. -/
def bname : Boundary → String
  | .source => "source"
  | .target => "target"

/-! ## Boundary term syntax -/

/-- Boundary terms of `diagram_signature`. -/
declare_syntax_cat dterm (behavior := both)

/-- A generator name. -/
syntax (name := dtermIdent) ident : dterm
/-- Parentheses. -/
syntax (name := dtermParen) "(" dterm ")" : dterm
/-- Composite along the 0-boundary. -/
syntax:70 (name := dtermTensor) dterm:70 " ⊗ " dterm:71 : dterm
/-- Composite along the top boundary. -/
syntax:60 (name := dtermComp) dterm:60 " ; " dterm:61 : dterm
/-- Juxtaposition: composite along the 0-boundary. -/
syntax:80 (name := dtermJux) dterm:80 colGt dterm:81 : dterm

/-- Translate a boundary term. -/
partial def toITerm (stx : Syntax) : CommandElabM ITerm := do
  match stx.getKind with
  | ``dtermIdent => pure (.gen stx[0].getId.toString)
  | ``dtermParen => toITerm stx[1]
  | ``dtermTensor => .tensor <$> toITerm stx[0] <*> toITerm stx[2]
  | ``dtermComp => .comp <$> toITerm stx[0] <*> toITerm stx[2]
  | ``dtermJux =>
    -- `id t` is the identity on `t` (`id` is not a keyword, so it parses as juxtaposition)
    if stx[0].getKind == ``dtermIdent && stx[0][0].getId == `id then .id <$> toITerm stx[1]
    else .tensor <$> toITerm stx[0] <*> toITerm stx[1]
  | _ => throwErrorAt stx "diagram [decode/version]: unsupported boundary term"

/-! ## `diagram_signature` -/

/-- Items of a `diagram_signature`. -/
declare_syntax_cat diagramSigItem (behavior := symbol)

/-- `object A B …`: 0-cells. -/
syntax (name := sigObject) &"object" (ppSpace colGt ident)+ : diagramSigItem
/-- `arrow f g … : s -> t`: 1-cells between objects. -/
syntax (name := sigArrow) &"arrow" (ppSpace colGt ident)+ " : " dterm (" -> " <|> " → ") dterm :
  diagramSigItem
/-- `cell α β … : s => t`: cells between parallel diagrams. -/
syntax (name := sigCell) &"cell" (ppSpace colGt ident)+ " : " dterm (" => " <|> " ⇒ ") dterm :
  diagramSigItem
/-- `invertible cell α β … : s => t`: invertible cells (decision 13).  Their inverses and
cancellation bubbles are admitted besides the cells themselves. -/
syntax (name := sigInvCell) &"invertible" &"cell" (ppSpace colGt ident)+ " : " dterm
  (" => " <|> " ⇒ ") dterm : diagramSigItem
/-- `invertible α β …`: mark cells declared above as invertible (decision 13). -/
syntax (name := sigInvertible) &"invertible" (ppSpace colGt ident)+ : diagramSigItem
/-- `relation r : s = t`: an equation of the truncated presentation. -/
syntax (name := sigRelation) &"relation" (ppSpace colGt ident)+ " : " dterm " = " dterm :
  diagramSigItem

/-- Declare an internal presentation. -/
syntax (name := diagramSignature) (docComment)? "diagram_signature " ident " where"
  ppIndent(many1Indent(ppLine diagramSigItem)) : command

/-- Names generated by `diagram_signature` in the presentation's namespace. -/
def reservedNames : List String := ["pres", "sig", "cones", "valid", "id"]

/-- The error code of a spec error. -/
def SpecError.code : SpecError → String
  | .term _ _ (.unknown _) => "select/no-match"
  | .term _ _ (.relation _) => "rule/unlicensed"
  | .term _ _ (.core _) => "shape/commute"
  | .term _ _ (.mismatch _) => "type/parallel"
  | .term _ _ (.unsupported _) => "unsupported/term"
  | .dims _ _ _ => "type/dimension"
  | .pres e => e.kind.code

/-- The message of a spec error. -/
def SpecError.message : SpecError → String
  | .term n b (.unknown s) => s!"unknown generator `{s}` in the {bname b} of `{n}`"
  | .term n b (.relation s) => s!"`{s}` is a relation and cannot be used in the {bname b} of `{n}`"
  | .term n b (.core e) => s!"the {bname b} of `{n}` is ill formed: {repr e}"
  | .term n b (.mismatch w) => s!"the {bname b} of `{n}` does not compose: {w}"
  | .term n b (.unsupported w) => s!"the {bname b} of `{n}`: {w}"
  | .dims n s t => s!"`{n}` has dimension {t}, expected {s}"
  | .pres e => match e.kind with
    | .duplicateName => s!"`{e.name}` is declared twice"
    | .boundaryGenerator g => s!"the boundary of `{e.name}` uses generator #{g.id} of dimension {g.dim}, which is not a lower cell"
    | .boundary b ce => s!"the {bname b} of `{e.name}` is ill formed: {repr ce}"
    | .nonGlobular b => s!"the boundaries of `{e.name}` are not parallel: their {bname b}s differ"
    | .labelConflict r₁ r₂ => s!"the frame labels of `{e.name}` are ambiguous (unsupported boundary): {repr r₁} vs {repr r₂}"
    | .portConflict l g₁ g₂ => s!"the port {repr l} of `{e.name}` carries two generators, #{g₁.id} and #{g₂.id}"
    | .cone ce => s!"the atomic double cone of `{e.name}` does not check: {repr ce}"
    | .coneBoundary b => s!"the atomic double cone of `{e.name}` has the wrong {bname b}"
    | .center => s!"the distinguished point of `{e.name}` is not the generator"
    | .internal ce => s!"internal error while compiling `{e.name}`: {repr ce}"

/-- Add a literal definition. -/
def addLit (n : Name) (ty val : Expr) : CommandElabM Unit := liftCoreM do
  addAndCompile <| .defnDecl {
    name := n, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

/-- Ports of a cell for the template record: the arrows of a 1-dimensional boundary word. -/
def portsOf (ns : Name) (P : Presentation) (b : Option (Σ n, Diag n)) : Array Theory.Template.Port :=
  match b with
  | some ⟨1, d⟩ =>
    let d' : DiagN (Diag 0) (Rew 0) := d
    (d'.cospans.filterMap fun c => match (show Rew0 from c.fwd) with
      | .step _ g _ => some { obj := mkConst (ns ++ Name.mkSimple (namesOf P g.gen.id)),
                              sort := .internal, label := namesOf P g.gen.id }
      | .id => none).toArray
  | _ => #[]

/-- The generators of dimension `k` occurring in a boundary term, left to right (with
repetition).  These are the ports of a cell of dimension `k + 2 ≥ 3` in the template record:
the `k`-cells its source consumes and its target produces (a cusp `(eta f) ; (f eps) ⇛ id f`
has ports `[eta, eps] → []`).  Lower cells keep `portsOf`. -/
def cellPortsOf (ns : Name) (P : Presentation) (k : Nat) : ITerm → Array Theory.Template.Port
  | .gen s =>
    match P.find? s with
    | some (_, d) =>
      if d.kind == .cell && d.dim == k then
        #[{ obj := mkConst (ns ++ Name.mkSimple s), sort := .internal, label := s }]
      else #[]
    | none => #[]
  | .id t => cellPortsOf ns P k t
  | .comp t u | .tensor t u => cellPortsOf ns P k t ++ cellPortsOf ns P k u

/-- Elaborate a spec into declarations under `ns` and register its template.  `refs` maps
declaration names to syntax for error locations. -/
def declareSpec (ns : Name) (specs : List SpecDecl) (refs : List (String × Syntax)) (doc : String)
    (ref : Syntax) (uses : Array Name := #[]) : CommandElabM Unit := do
  for (s, stx) in refs do
    if reservedNames.contains s then
      throwErrorAt stx "diagram [decode/duplicate-name]: `{s}` is reserved in a diagram_signature"
  let (P, C) ← match elabSpec specs with
    | .ok r => pure r
    | .error e =>
      let name := match e with | .term n _ _ => n | .dims n _ _ => n | .pres e => e.name
      let at_ := (refs.find? (·.1 == name)).map (·.2) |>.getD ref
      throwErrorAt at_ "diagram [{SpecError.code e}]: {SpecError.message e}"
  -- invertible generators: cells of dimension ≥ 2 only, for now (decision 13)
  for d in P.gens do
    if d.invertible && d.dim < 2 then
      let at_ := (refs.find? (·.1 == d.name)).map (·.2) |>.getD ref
      throwErrorAt at_ "diagram [unsupported/invertible]: `{d.name}` has dimension {d.dim}; invertible generators of dimension below 2 are not supported yet"
  let presN := ns ++ `pres
  let sigN := ns ++ `sig
  let conesN := ns ++ `cones
  addLit presN (mkConst ``Presentation) (toExpr P)
  addLit sigN (mkConst ``Signature) (toExpr C.sig)
  addLit conesN (toTypeExpr (List (Option (Σ n, Diag n)))) (toExpr C.diags)
  -- `ns` is already absolute: declare under `_root_` so the current namespace is not added twice
  let validId := mkIdent (`_root_ ++ ns ++ `valid)
  let presId := mkIdent presN
  let sigId := mkIdent sigN
  let conesId := mkIdent conesN
  elabCommand (← `(
    /-- The compiled signature and atomic cones are those computed by `Presentation.compile`
    (checked by kernel evaluation). -/
    theorem $validId : (Presentation.compile $presId).map (fun c => (c.sig, c.diags)) =
        .ok ($sigId, $conesId) := by decide +kernel))
  let nsId := mkIdent (`_root_ ++ ns)
  elabCommand (← `(
    /-- The checked presentation. -/
    def $nsId : Diagram.Internal.CheckedPres := ⟨$presId, $sigId, $conesId, $validId⟩))
  -- one constant per generator
  let mut gens : Array Theory.Template.Generator := #[]
  let mut laws : Array Theory.Template.Law := #[]
  for (d, i) in P.gens.zipIdx do
    let n := ns ++ Name.mkSimple d.name
    match d.kind, C.diags[i]? with
    | .cell, some (some ⟨k, c⟩) =>
      addLit n (toTypeExpr (Diag k)) (toExpr c)
      let bd : Option (Σ n, Diag n) × Option (Σ n, Diag n) := match d.bdry with
        | some ⟨m, s, t⟩ => (some ⟨m, s⟩, some ⟨m, t⟩)
        | none => (none, none)
      let spec := specs.find? (·.name == d.name)
      let (src, tgt) := match spec.bind (·.bdry), k with
        | some (s, t), k' + 3 => (cellPortsOf ns P (k' + 2) s, cellPortsOf ns P (k' + 2) t)
        | _, _ => (portsOf ns P bd.1, portsOf ns P bd.2)
      gens := gens.push {
        name := Name.mkSimple d.name, head := some n, term := mkConst n, familyArity := 0,
        src, tgt, dim := k, origin := .internal }
    | .relation, _ =>
      match d.bdry with
      | some b =>
        addLit n (mkConst ``BdryPair) (toExpr b)
        laws := laws.push {
          name := Name.mkSimple d.name, decl := n, source := n, kind := .relation,
          origin := .internal }
      | none => pure ()
    | _, _ => pure ()
  liftCoreM <| Diagram.Tactic.Template.registerTemplate
    { name := ns, mode := .internal, telescope := mkConst ``True, params := #[],
      generators := gens, laws := laws, uses := uses, doc := doc }

/-- Mark the declaration `n` (declared by an earlier item of `out`) invertible, for the line
`invertible n`.  Only cells of dimension at least 2 can be marked, and only once. -/
def markInvertible (out : Array SpecDecl) (n : Syntax) : CommandElabM (Array SpecDecl) := do
  let s := n.getId.toString
  let some i := out.findIdx? (·.name == s)
    | throwErrorAt n "diagram [select/no-match]: `invertible {s}`: no generator `{s}` is declared above"
  let d := out[i]!
  if d.invertible then
    throwErrorAt n "diagram [decode/duplicate-name]: `{s}` is already declared invertible"
  if d.kind == .relation then
    throwErrorAt n "diagram [type/dimension]: `{s}` is a relation; only cells can be invertible"
  if d.bdry.isNone then
    throwErrorAt n "diagram [type/dimension]: `{s}` is an object; only cells can be invertible"
  return out.set! i { d with invertible := true }

/-- Parse the items of a `diagram_signature`. -/
def parseItems (items : Array Syntax) : CommandElabM (List SpecDecl × List (String × Syntax)) := do
  let mut out : Array SpecDecl := #[]
  let mut refs : Array (String × Syntax) := #[]
  for it in items do
    let kindOf := it.getKind
    if kindOf == ``sigInvertible then
      for n in it[1].getArgs do
        out ← markInvertible out n
      continue
    -- `invertible cell …` is `cell …` shifted by one atom
    let invertible := kindOf == ``sigInvCell
    let it := if invertible then mkNullNode (it.getArgs.extract 1 it.getNumArgs) else it
    let names := it[1].getArgs
    let bdry ← if kindOf == ``sigObject then pure none else do
      let s ← toITerm it[3]
      let t ← toITerm it[5]
      pure (some (s, t))
    let kind := if kindOf == ``sigRelation then GenKind.relation else .cell
    let dim? := if kindOf == ``sigArrow then some 1 else none
    for n in names do
      out := out.push { name := n.getId.toString, kind, bdry, dim?, invertible }
      refs := refs.push (n.getId.toString, n)
  return (out.toList, refs.toList)

elab_rules : command
  | `(command| $[$doc?:docComment]? diagram_signature $n:ident where $items*) => do
    let ns := (← getCurrNamespace) ++ n.getId
    let (specs, refs) ← parseItems (items.map (·.raw))
    let doc := match doc? with | some d => d.getDocString | none => ""
    declareSpec ns specs refs doc n

/-! ## Presentations from T0 internal templates -/

/-- `diagram_signature P from T`: the K1 presentation of a T0 internal template `T`
(`diagram_template T internal where …`, a one-level free monoidal signature): one object
`star`, one arrow per generating object of `T`, one 2-cell per generator of `T` with its
ordered ports, and one relation (an equation between parallel 2-diagrams) per relation of
`T`.  Registered in the same registry as `P`, recording `T` in `uses`. -/
syntax (name := diagramSignatureFrom) (docComment)? "diagram_signature " ident " from " ident : command

/-- A word of generating objects as a 1-dimensional boundary term. -/
def wordTerm (objs : List String) : ITerm :=
  match objs with
  | [] => .id (.gen "star")
  | o :: os => os.foldl (fun t o => .tensor t (.gen o)) (.gen o)

/-- The generating object named by a constant `T.Obj.a`. -/
def objName (e : Expr) : MetaM String := do
  let e ← whnfR e
  match e.constName? with
  | some n => pure n.getString!
  | none => throwError "diagram [goal/unsupported]: not a generating object:{indentExpr e}"

/-- Read a list literal of generating objects. -/
def wordOf? (e : Expr) : MetaM (List String) := do
  let e ← instantiateMVars e
  match e.listLit? with
  | some (_, es) => es.mapM objName
  | none => throwError "diagram [goal/unsupported]: not a word literal:{indentExpr e}"

/-- Translate a free term `Free.Hom S xs ys` of a T0 internal template to a boundary term. -/
partial def homToITerm (e : Expr) : MetaM ITerm := do
  let e ← whnfR (← instantiateMVars e)
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Diagram.Theory.Template.Free.Hom.id => pure (.id (wordTerm (← wordOf? args[1]!)))
  | some ``Diagram.Theory.Template.Free.Hom.gen =>
    pure (.gen (← whnfR args[1]!).constName!.getString!)
  | some ``Diagram.Theory.Template.Free.Hom.comp =>
    pure (.comp (← homToITerm args[4]!) (← homToITerm args[5]!))
  | some ``Diagram.Theory.Template.Free.Hom.tensor =>
    pure (.tensor (← homToITerm args[5]!) (← homToITerm args[6]!))
  | _ => throwError "diagram [goal/unsupported]: not a free term:{indentExpr e}"

/-- The two sides of a T0 relation constant. -/
def relSides (n : Name) : MetaM (ITerm × ITerm) := do
  let some v := (← getEnv).find? n |>.bind (·.value?)
    | throwError "diagram [goal/unsupported]: `{n}` has no value"
  let v ← instantiateMVars v
  let args := v.getAppArgs
  match v.getAppFn.constName? with
  | some ``Diagram.Theory.Template.Free.Rel.of =>
    pure (← homToITerm args[5]!, ← homToITerm args[6]!)
  | some ``Diagram.Theory.Template.Free.Rel.mk =>
    pure (← homToITerm args[3]!, ← homToITerm args[4]!)
  | _ => throwError "diagram [goal/unsupported]: `{n}` is not a relation of free terms"

elab_rules : command
  | `(command| $[$doc?:docComment]? diagram_signature $n:ident from $t:ident) => do
    let ns := (← getCurrNamespace) ++ n.getId
    let env ← getEnv
    let some T := Diagram.Tactic.Template.resolveTemplate? env (← getCurrNamespace)
        (← getOpenDecls) t.getId
      | throwErrorAt t "diagram [select/no-match]: `{t.getId}` is not a registered template"
    unless T.mode == .internal do
      throwErrorAt t "diagram [unsupported/conventional]: `{T.name}` is not an internal template"
    let some (.inductInfo oi) := env.find? (T.name ++ `Obj)
      | throwErrorAt t "diagram [goal/unsupported]: `{T.name}.Obj` is not an inductive type"
    let objs := oi.ctors.map (·.getString!)
    if objs.contains "star" then
      throwErrorAt t "diagram [decode/duplicate-name]: `star` is reserved for the object of `{n.getId}`"
    let specs ← liftTermElabM do
      let mut out : Array SpecDecl := #[{ name := "star" }]
      for o in objs do
        out := out.push { name := o, bdry := some (.gen "star", .gen "star"), dim? := some 1 }
      for g in T.generators do
        let src ← g.src.toList.mapM (objName ·.obj)
        let tgt ← g.tgt.toList.mapM (objName ·.obj)
        out := out.push { name := g.name.toString, bdry := some (wordTerm src, wordTerm tgt) }
      for l in T.laws do
        if l.kind == .relation then
          let (a, b) ← relSides l.decl
          out := out.push { name := l.name.toString, kind := .relation, bdry := some (a, b) }
      pure out.toList
    let doc := match doc? with
      | some d => d.getDocString
      | none => s!"The K1 presentation of the internal template {T.name}."
    declareSpec ns specs (specs.map (·.name, n.raw)) doc n #[T.name]

/-! ## `diagram internal using P` -/

/-- Boundary selectors `source`, `target.target`, … -/
declare_syntax_cat diagBoundarySel
/-- A boundary selector. -/
syntax (name := diagBoundarySelector) ident : diagBoundarySel

/-- Steps of an internal `diagram` block. -/
declare_syntax_cat diagramInternalStep (behavior := symbol)
/-- `start t`: the identity cell on `t`. -/
syntax (name := internalStart) &"start " term : diagramInternalStep
/-- `attach g at b [#k]`: attach generator `g` at boundary `b` (the `k`-th embedding).  For an
invertible generator, `attach g⁻¹ at b` attaches its inverse and `attach bubble g at b` its
cancellation bubble `id ⇛ g ; g⁻¹` (decision 13). -/
syntax (name := internalAttach) &"attach " (&"bubble ")? ident ("⁻¹")? " at " ident (" #" num)? :
  diagramInternalStep
/-- `finish t`: close the goal; the current target must be `t`. -/
syntax (name := internalFinish) &"finish " term : diagramInternalStep
/-- `contract at target|source sI len [bias higher|lower|same] [smooth] [in h …]`: contract cospans
`I … I+len-1` of the target or the source (or of its slice at the path, outermost height
first) to one height (K4; internal only).  A bias (two cospans only) orders the components of
`s_I` above (`higher`), below (`lower`) or level with (`same`) those of `s_{I+1}` where the
singular heights leave them unordered.  With `smooth` the contracted boundary is also smoothed
(homotopy-rs: redundant cospans and redundant cone pairs are removed; top level only). -/
syntax (name := internalContract) &"contract " " at " ident ident num
  (ppSpace &"bias" ppSpace (&"higher" <|> &"lower" <|> &"same"))? (ppSpace &"smooth")? (" in " (colGt ident)+)? :
  diagramInternalStep
/-- `expand at target|source h₀ h₁ forward|backward [smooth] [in h …] [#k]`: expand the target or
the source at `(h₀, h₁)`
(split a singular height, or remove a matching pair; K5; internal only).  With `smooth` (a path
only) a redundant cospan created by the propagation is removed (homotopy-rs `normalize`).  `#k`
picks the `k`-th checked candidate, 1-based. -/
syntax (name := internalExpand) &"expand " " at " ident ident ident (&"forward" <|> &"backward")
  (ppSpace &"smooth")? (" in " (colGt ident)+)? (" #" num)? : diagramInternalStep

/-- `normalize internal`: replace the current cell by its normal form in the profile `internal`
(N3/N4 over the label level).  The step certifies, by kernel evaluation, that the new code is
`Normal internal` and `Equiv internal` to the old one (`Diagram.Internal.CodeEquiv`). -/
syntax (name := internalNormalize) &"normalize " diagProfile : diagramInternalStep
/-- `decide`: close a goal `CodeEquiv P k d e`, `CodeNormal P k d` or its negation, by the
certified decision procedure of N4 (kernel evaluation). -/
syntax (name := internalDecide) &"decide" : diagramInternalStep

/-- Internal mode of the `diagram` block. -/
syntax (name := diagramInternal) "diagram " &"internal" " using " ident
  ppIndent(many1Indent(ppLine diagramInternalStep)) : tactic

/-- Evaluate a closed term of type `CheckedPres`. -/
unsafe def evalCheckedPresImpl (e : Expr) : MetaM CheckedPres :=
  Meta.evalExpr CheckedPres (mkConst ``CheckedPres) e

/-- Evaluate a closed term of type `CheckedPres` (compiled code of the declarations). -/
@[implemented_by evalCheckedPresImpl]
opaque evalCheckedPres (e : Expr) : MetaM CheckedPres

/-- Evaluate a closed sigma-diagram. -/
unsafe def evalSigmaImpl (e : Expr) : MetaM (Σ n, Diag n) :=
  Meta.evalExpr (Σ n, Diag n) (toTypeExpr (Σ n, Diag n)) e

/-- Evaluate a closed sigma-diagram. -/
@[implemented_by evalSigmaImpl]
opaque evalSigma (e : Expr) : MetaM (Σ n, Diag n)

/-- Evaluate a closed `n`-diagram term. -/
def evalDiag (n : Nat) (e : Expr) : MetaM (Diag n) := do
  let s ← evalSigma (mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) (mkConst ``Nat)
    (mkConst ``Diag) (toExpr n) e)
  match asDim n s with
  | some d => pure d
  | none => throwError "diagram [type/dimension]: expected a {n}-diagram"

/-- Whisker a 2-cell by an arrow (a 1-diagram) along the 0-boundary. -/
def whisker2 : {n : Nat} → Diag (n + 1) → (Σ m, Diag m) → Boundary → Option (Diag (n + 1))
  | 1, c, ⟨1, w⟩, .target => some (Diag.whiskerRight0 w 1 c)
  | 1, c, ⟨1, w⟩, .source => some (Diag.whiskerLeft0 w 1 c)
  | _, _, _, _ => none

/-- The term environment of a checked presentation. -/
def _root_.Diagram.Internal.CheckedPres.env (P : CheckedPres) : String → Except TermError (Σ n, Diag n) :=
  specEnv (P.pres.gens.map (·.name)) (P.pres.gens.map (·.kind)) P.cones

/-- `diagram% P (t)`: the code of a boundary term over the checked presentation `P`, as a
literal `Diag n` (evaluated at elaboration time; its validity is not asserted). -/
syntax (name := diagramTerm) "diagram% " ident " (" dterm ")" : term

/-- Translate a boundary term (term elaboration). -/
partial def toITermT (stx : Syntax) : TermElabM ITerm := do
  match stx.getKind with
  | ``dtermIdent => pure (.gen stx[0].getId.toString)
  | ``dtermParen => toITermT stx[1]
  | ``dtermTensor => .tensor <$> toITermT stx[0] <*> toITermT stx[2]
  | ``dtermComp => .comp <$> toITermT stx[0] <*> toITermT stx[2]
  | ``dtermJux =>
    -- `id t` is the identity on `t` (`id` is not a keyword, so it parses as juxtaposition)
    if stx[0].getKind == ``dtermIdent && stx[0][0].getId == `id then .id <$> toITermT stx[1]
    else .tensor <$> toITermT stx[0] <*> toITermT stx[1]
  | _ => throwErrorAt stx "diagram [decode/version]: unsupported boundary term"

elab_rules : term
  | `(diagram% $p:ident ($t)) => do
    let Pe ← elabTerm p (some (mkConst ``CheckedPres))
    let Pe ← instantiateMVars Pe
    let P ← evalCheckedPres Pe
    let it ← toITermT t
    match it.eval P.sig P.env with
    | .ok d => mkExpectedTypeHint (toExpr d.2) (toTypeExpr (Diag d.1))
    | .error e => throwErrorAt t "diagram [{SpecError.code (.term "diagram%" .source e)}]: {SpecError.message (.term "diagram%" .source e)}"

/-- Parse a boundary selector `source`, `target`, `target.target`, `source.source`. -/
def parseSel (stx : Syntax) : TacticM (List Boundary) := do
  let parts := stx.getId.components.map (·.toString)
  parts.mapM fun
    | "source" => pure Boundary.source
    | "target" => pure Boundary.target
    | p => throwErrorAt stx "diagram [decode/version]: `{p}` is not a boundary selector (source/target)"

/-- A height `sN` / `rN`. -/
def parseHeightStx (stx : Syntax) : TacticM Height := do
  match Moves.parseHeight stx.getId.toString with
  | some h => pure h
  | none => throwErrorAt stx "diagram [decode/version]: `{stx.getId}` is not a height (`sN` singular, `rN` regular, 0-based)"

/-- The optional path ` in h₁ h₂ …`. -/
def parsePathStx (stx : Syntax) : TacticM (List Height) :=
  if stx.getNumArgs == 2 then stx[1].getArgs.toList.mapM parseHeightStx else pure []

/-- The boundary of a move: `source` or `target` (not an iterated boundary). -/
def parseMoveBoundary (stx : Syntax) : TacticM Boundary := do
  match ← parseSel stx with
  | [b] => pure b
  | _ => throwErrorAt stx "diagram [unsupported/boundary]: contraction and expansion act `at source` or `at target` of the cell"

/-- The text of an atom (or of the first atom of a choice node). -/
partial def atomText : Syntax → String
  | .atom _ v => v.trimAscii.toString
  | .node _ _ args => match args[0]? with
    | some a => atomText a
    | none => ""
  | _ => ""

/-! ## `normalize` and `decide` (profile `internal`) -/

/-- Check the profile of a `normalize` step of an internal block. -/
def internalProfile (stx : Syntax) : TacticM Unit := do
  match Diagram.Tactic.Profile.parse ⟨stx⟩ with
  | .ok .internal => pure ()
  | .ok p => throwErrorAt stx "diagram [unsupported/profile]: `{p.name}` is a conventional \
      profile; an internal block normalizes with `normalize internal`"
  | .error q => throwErrorAt stx (Diagram.Tactic.Profile.unknownMsg "internal" q)

/-- `Eq.refl true`, a proof of `b = true` that the kernel checks by evaluating `b`. -/
def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Refuse a presentation whose label table is not lawful: N4 needs it. -/
def requireLawful (stx : Syntax) (P : CheckedPres) (Pname : Name) : TacticM Unit := do
  unless Diagram.Typing.labelLawful? P.sig do
    throwErrorAt stx "diagram [unsupported/normalize]: the label table of `{Pname}` is not \
      lawful (`labelLawful?` fails), so the internal normal form is not certified for it"

/-- The step `normalize internal` on the current `(n + 1)`-cell `c`: its encoded normal form,
with a kernel-checked certificate `CodeEquiv P (n + 1) c c' ∧ CodeNormal P (n + 1) c'` added
as an auxiliary theorem.  The certificate is `of_nfCode?`: the kernel decodes and normalises
`c` once. -/
def normalizeCell (stx : Syntax) (P : CheckedPres) (Pe : Expr) (Pname : Name) (n : Nat)
    (c : Diag (n + 1)) : TacticM (Diag (n + 1)) := do
  requireLawful stx P Pname
  let some c' := nfCode? P.sig (n + 1) c
    | throwErrorAt stx "diagram [shape/commute]: the current cell does not decode to a dense diagram"
  unless validCodeB P.sig n c do
    throwErrorAt stx "diagram [shape/commute]: the current cell does not decode to a valid dense \
      diagram"
  unless isOk (c'.check P.sig) do
    throwErrorAt stx "diagram [shape/commute]: the encoded normal form does not check: \
      {repr (c'.check P.sig)} (an encoder bug; please report)"
  let same := c' == c
  let k := toExpr (n + 1)
  let ce := toExpr c
  let ce' := toExpr c'
  let eqv := mkApp4 (mkConst ``CodeEquiv) Pe k ce ce'
  let norm := mkApp3 (mkConst ``CodeNormal) Pe k ce'
  let someE := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``Diag) k) ce'
  let pf := mkAppN (mkConst ``of_nfCode?) #[Pe, rflTrue, toExpr n, ce, ce', rflTrue,
    ← mkEqRefl someE]
  let (ty, pf) := if same then (norm, mkApp3 (mkConst ``And.right) eqv norm pf) else
    (mkApp2 (mkConst ``And) eqv norm, pf)
  try discard <| mkAuxTheorem ty pf
  catch ex => throwErrorAt stx "diagram [shape/commute]: the kernel rejects the certificate of \
      `normalize internal`: {ex.toMessageData}"
  return c'

/-- A goal that `decide` closes: `[¬] CodeEquiv P k d e` or `[¬] CodeNormal P k d`. -/
def decGoal? (ty : Expr) : Option (Bool × Expr × Expr × Expr × Option Expr) :=
  let (neg, b) := if ty.isAppOfArity ``Not 1 then (true, ty.appArg!) else (false, ty)
  match b.getAppFnArgs with
  | (``CodeEquiv, #[Pe, ke, de, ee]) => some (neg, Pe, ke, de, some ee)
  | (``CodeNormal, #[Pe, ke, de]) => some (neg, Pe, ke, de, none)
  | _ => none

/-- Close a `decide` goal of the template `tmpl` by the certified decision procedure. -/
def runDecide (tmpl : Ident) (steps : Array (TSyntax `diagramInternalStep))
    (neg : Bool) (Pe ke de : Expr) (ee? : Option Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let what := if ee?.isSome then "CodeEquiv" else "CodeNormal"
  match steps.toList with
  | [st] =>
    unless st.raw.getKind == ``internalDecide do
      throwErrorAt st "diagram [unsupported/step]: a `{what}` goal is closed by `decide` alone"
  | _ => throwError "diagram [unsupported/step]: a `{what}` goal is closed by the single step `decide`"
  let st := steps[0]!
  if ty.hasMVar then
    throwError "diagram [goal/mvars]: the goal contains unassigned metavariables"
  let env ← getEnv
  let some T := Diagram.Tactic.Template.resolveTemplate? env (← getCurrNamespace)
      (← getOpenDecls) tmpl.getId
    | throwErrorAt tmpl "diagram [select/no-match]: `{tmpl.getId}` is not a registered template"
  unless T.mode == .internal do
    throwErrorAt tmpl "diagram [unsupported/conventional]: `{T.name}` is not an internal template"
  unless Pe.isConstOf T.name do
    throwErrorAt tmpl "diagram [select/no-match]: the goal is about{indentExpr Pe}\nnot `{T.name}`"
  let P ← evalCheckedPres Pe
  let names := namesOf P.pres
  let some k := (← whnf ke).rawNatLit? <|> (← instantiateMVars ke).nat?
    | throwError "diagram [goal/unsupported]: the dimension{indentExpr ke}\nis not a numeral"
  let n ← match k with
    | 0 => throwErrorAt st "diagram [unsupported/dimension]: points are equivalent exactly when \
        they are equal; use `rfl` or `decide`"
    | n + 1 => pure n
  requireLawful st P T.name
  let d ← evalDiag (n + 1) de
  let ok (b : Bool) (code msg : MessageData) : TacticM Unit := do
    unless b do throwErrorAt st m!"diagram [{code}]: {msg}"
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let nE := toExpr n
  let pf ← match ee? with
    | some ee =>
      let e ← evalDiag (n + 1) ee
      let both := (Diagram.Typing.decV? P.sig n d).isSome &&
        (Diagram.Typing.decV? P.sig n e).isSome
      ok both "shape/commute" m!"both sides must decode to valid dense diagrams"
      if neg then
        ok (inequivB P.sig n d e) "decide/refuted" m!"the two diagrams are equivalent: they have \
          the same normal form{indentD (describe names (n + 1) (nfCode? P.sig (n + 1) d |>.getD d))}"
        pure (mkAppN (mkConst ``CodeEquiv.not_of_check) #[Pe, nE, de, ee, refl, refl])
      else
        ok (equivB P.sig n d e) "decide/refuted" m!"the two diagrams are not equivalent: their \
          normal forms are{indentD (describe names (n + 1) (nfCode? P.sig (n + 1) d |>.getD d))}\
          \nand{indentD (describe names (n + 1) (nfCode? P.sig (n + 1) e |>.getD e))}"
        pure (mkAppN (mkConst ``CodeEquiv.of_check) #[Pe, nE, de, ee, refl, refl])
    | none =>
      ok (Diagram.Typing.decV? P.sig n d).isSome "shape/commute"
        m!"the diagram must decode to a valid dense diagram"
      if neg then
        ok (notNormalB P.sig n d) "decide/refuted" m!"the diagram is normal"
        pure (mkAppN (mkConst ``CodeNormal.not_of_check) #[Pe, nE, de, refl, refl])
      else
        ok (normalB P.sig n d) "decide/refuted" m!"the diagram is not normal; its normal form is\
          {indentD (describe names (n + 1) (nfCode? P.sig (n + 1) d |>.getD d))}"
        pure (mkAppN (mkConst ``CodeNormal.of_check) #[Pe, nE, de, refl, refl])
  goal.assign (← mkExpectedTypeHint pf ty)
  replaceMainGoal []

/-- The state of an internal block after its steps: the presentation, the cell dimension
`n + 1`, the goal's boundaries `s`, `t`, the current code, and whether `finish` closed the goal. -/
structure InternalState where
  P : CheckedPres
  Pe : Expr
  n : Nat
  s : Diag n
  t : Diag n
  cur : Option (Diag (n + 1))
  closed : Bool

/-- Run the steps of an internal block on the main goal.  With `requireFinish` (the
`diagram internal` tactic) a block that does not end with `finish` is an error and the goal
is closed; without it (the editor marker `diagram? internal`), the state after the steps is
returned and an unfinished goal is left open. -/
def runInternalBlock (tmpl : Ident) (steps : Array (TSyntax `diagramInternalStep))
    (requireFinish : Bool := true) :
    TacticM InternalState := withMainContext do
    let goal ← getMainGoal
    let ty₀ ← instantiateMVars (← goal.getType)
    if let some (neg, Pe, ke, de, ee?) := decGoal? ty₀ then
      runDecide tmpl steps neg Pe ke de ee?
      let P ← evalCheckedPres Pe
      return { P, Pe, n := 0, s := default, t := default, cur := none, closed := true }
    let ty ← whnfR ty₀
    let_expr Diagram.Internal.Cell Pe ke se te := ty
      | throwError "diagram [goal/unsupported]: the goal is not a `Cell P k s t`:{indentExpr ty}"
    if ke.hasMVar || se.hasMVar || te.hasMVar || Pe.hasMVar then
      throwError "diagram [goal/mvars]: the goal contains unassigned metavariables"
    -- the template must be registered, internal, and the goal's presentation
    let env ← getEnv
    let some T := Diagram.Tactic.Template.resolveTemplate? env (← getCurrNamespace)
        (← getOpenDecls) tmpl.getId
      | throwErrorAt tmpl "diagram [select/no-match]: `{tmpl.getId}` is not a registered template"
    unless T.mode == .internal do
      throwErrorAt tmpl "diagram [unsupported/conventional]: `{T.name}` is not an internal template"
    unless Pe.isConstOf T.name do
      throwErrorAt tmpl "diagram [select/no-match]: the goal is a cell of{indentExpr Pe}\nnot of `{T.name}`"
    let P ← evalCheckedPres Pe
    let names := namesOf P.pres
    let some k := (← whnf ke).rawNatLit? <|> (← instantiateMVars ke).nat?
      | throwError "diagram [goal/unsupported]: the cell dimension{indentExpr ke}\nis not a numeral"
    let n ← match k with
      | 0 => throwError "diagram [unsupported/dimension]: 0-cells are points; use `Cell.mk` directly"
      | n + 1 => pure n
    let s ← evalDiag n se
    let t ← evalDiag n te
    let mut cur : Option (Diag (n + 1)) := none
    let mut closed := false
    for step in steps do
      if closed then throwErrorAt step "diagram [edit/out-of-range]: steps after `finish`"
      match step.raw.getKind with
      | ``internalStart =>
        if cur.isSome then throwErrorAt step "diagram [decode/version]: `start` must be the first step"
        let e ← Term.elabTermEnsuringType step.raw[1] (toTypeExpr (Diag n))
        let d ← evalDiag n (← instantiateMVars e)
        unless isOk (d.check P.sig) do
          throwErrorAt step "diagram [shape/commute]: the start diagram is not well formed: {repr (d.check P.sig)}"
        cur := some (Diag.identity d)
      | ``internalAttach =>
        let some c := cur | throwErrorAt step "diagram [decode/version]: `attach` before `start`"
        let gname := step.raw[2].getId.toString
        let some (gi, decl) := P.pres.find? gname
          | throwErrorAt step.raw[2] "diagram [select/no-match]: `{gname}` is not a generator of `{T.name}`"
        if decl.kind == .relation then
          throwErrorAt step.raw[2] "diagram [rule/unlicensed]: `{gname}` is a relation, not a cell"
        let some (some gd₀) := P.cones[gi]?
          | throwErrorAt step.raw[2] "diagram [select/no-match]: `{gname}` has no cone"
        let form : Moves.GenForm :=
          if !step.raw[1].isNone then .bubble else if !step.raw[3].isNone then .inv else .gen
        if form != .gen && !decl.invertible then
          throwErrorAt step.raw[2] "diagram [rule/unlicensed]: `{form.text gname}` needs `{gname}` to be declared invertible"
        let gd ← match Moves.formDiag P.sig form gd₀ with
          | .ok d => pure d
          | .error e => throwErrorAt step "diagram [shape/commute]: `{form.text gname}`: {repr e}"
        let gname := form.text gname
        let sel ← parseSel step.raw[5]
        let pick : Option Nat := if step.raw[6].getNumArgs == 2 then step.raw[6][1].isNatLit? else none
        let next : Diag (n + 1) ← match sel, asDim (n + 1) gd with
          | [b], some g => do
            let embs ← match attachEmbeddings P.sig c g b with
              | .ok es => pure es
              | .error e => throwErrorAt step "diagram [shape/commute]: {repr e}"
            let emb ← match embs, pick with
              | [], _ =>
                let bd := match b with | .source => (pure c.src : Except CoreError _) | .target => c.tgt P.sig
                let actual := match bd with | .ok x => describe names n x | .error _ => "?"
                throwErrorAt step "diagram [type/parallel]: the {bname (match b with | .target => .source | .source => .target)} of `{gname}` does not occur in boundary {bname b}, which is {actual}"
              | [e], none => pure e
              | es, none => throwErrorAt step "diagram [select/ambiguous]: `{gname}` attaches at {es.length} positions {es}; add #k to choose"
              | es, some i => match es[i - 1]? with
                | some e => if i == 0 then throwErrorAt step "diagram [select/out-of-range]: #k is 1-based" else pure e
                | none => throwErrorAt step "diagram [select/out-of-range]: #{i}, but `{gname}` attaches at only {es.length} positions"
            match attach P.sig c g b emb with
            | .ok d => pure d
            | .error e => throwErrorAt step "diagram [shape/commute]: {repr e}"
          | [b₁, b₂], _ =>
            -- whiskering a 2-cell by an arrow along the 0-boundary
            if b₁ != b₂ then
              throwErrorAt step.raw[5] "diagram [unsupported/selector]: use `source.source` or `target.target`"
            match whisker2 c gd b₂ with
            | some d => pure d
            | none => throwErrorAt step "diagram [unsupported/whisker]: depth-2 attachment is supported for an arrow on a 2-cell"
          | _, _ =>
            throwErrorAt step "diagram [type/dimension]: `{gname}` has dimension {gd.1}, expected {n + 1}"
        match Diag.check P.sig next with
        | .ok () => cur := some next
        | .error e => throwErrorAt step "diagram [shape/commute]: the attachment does not check: {repr e}"
      | ``internalFinish =>
        let some c := cur | throwErrorAt step "diagram [decode/version]: `finish` before `start`"
        let e ← Term.elabTermEnsuringType step.raw[1] (toTypeExpr (Diag n))
        let want ← evalDiag n (← instantiateMVars e)
        let tc ← match c.tgt P.sig with
          | .ok x => pure x
          | .error e => throwErrorAt step "diagram [shape/commute]: {repr e}"
        unless tc = want do
          throwErrorAt step "diagram [type/parallel]: boundary target is {describe names n tc}, expected {describe names n want}"
        unless tc = t do
          throwErrorAt step "diagram [type/parallel]: boundary target is {describe names n tc}, but the goal's target is {describe names n t}"
        unless c.src = s do
          throwErrorAt step "diagram [type/parallel]: boundary source is {describe names n c.src}, but the goal's source is {describe names n s}"
        let rflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
        let term := mkAppN (mkConst ``Diagram.Internal.Cell.mk) #[Pe, ke, se, te, toExpr c, rflB, rflB]
        goal.assign term
        closed := true
      | ``internalContract =>
        let some c := cur | throwErrorAt step "diagram [decode/version]: `contract` before `start`"
        let b ← parseMoveBoundary step.raw[2]
        let i ← match ← parseHeightStx step.raw[3] with
          | .singular i => pure i
          | .regular _ => throwErrorAt step.raw[3] "diagram [select/no-match]: `contract` starts at the singular height of its first cospan (`sN`)"
        let len := step.raw[4].isNatLit?.getD 0
        let bias : Option Diagram.Theory.Contract.Bias :=
          if step.raw[5].getNumArgs == 2 then
            match atomText step.raw[5][1] with
            | "higher" => some .higher
            | "lower" => some .lower
            | _ => some .same
          else none
        let smooth := step.raw[6].getNumArgs > 0
        let path ← parsePathStx step.raw[7]
        match Moves.contractStep P c path i len b bias smooth with
        | .ok d => cur := some d
        | .error e => throwErrorAt step "diagram [{e.code}]: {e.msg}"
      | ``internalExpand =>
        let some c := cur | throwErrorAt step "diagram [decode/version]: `expand` before `start`"
        let b ← parseMoveBoundary step.raw[2]
        let h₀ ← parseHeightStx step.raw[3]
        let h₁ ← parseHeightStx step.raw[4]
        let forward := atomText step.raw[5] == "forward"
        let smooth := step.raw[6].getNumArgs > 0
        let path ← parsePathStx step.raw[7]
        let pick : Option Nat := if step.raw[8].getNumArgs == 2 then step.raw[8][1].isNatLit? else none
        match Moves.expandStep P c path (h₀, h₁) forward pick b smooth with
        | .ok d => cur := some d
        | .error e => throwErrorAt step "diagram [{e.code}]: {e.msg}"
      | ``internalNormalize =>
        let some c := cur | throwErrorAt step "diagram [decode/version]: `normalize` before `start`"
        internalProfile step.raw[1]
        cur := some (← normalizeCell step P Pe T.name n c)
      | ``internalDecide =>
        throwErrorAt step "diagram [unsupported/decide]: `decide` closes a goal `CodeEquiv P k d e` \
          or `CodeNormal P k d`; to build a cell up to normal form use `normalize internal` and \
          `finish t`"
      | _ => throwErrorAt step "diagram [decode/version]: unknown step"
    if requireFinish then
      unless closed do throwError "diagram [decode/version]: the block must end with `finish`"
    if closed then replaceMainGoal []
    return { P, Pe, n, s, t, cur, closed }

elab_rules : tactic
  | `(tactic| diagram internal using $tmpl:ident $steps*) => do
    discard <| runInternalBlock tmpl steps

end Diagram.Tactic.Internal
