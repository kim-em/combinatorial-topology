module

public meta import Diagram.Tactic.MathlibCompat
public import Diagram.Tactic.MathlibCompat

/-!
# `#diagram_export`: a diagram proof as an ordinary Mathlib proof (PLAN §8.2, §10.2 M4)

`#diagram_export thm` turns a theorem proved with the diagram tactics into the text of an
ordinary Lean theorem.  The statement is printed with explicit, named binders.  The proof is a
`calc` through the displayed intermediate goals, and each step is proved by a Mathlib-only
tactic:

* a structural step by `monoidal` (or `bicategory`);
* a rule step by `rw [rule]`, where the rule is the instantiated lemma the diagram step used;
  rule lemmas declared under `Diagram` (template laws) are unfolded to their Mathlib bodies;
* otherwise by `exact` of the step's own proof, printed explicitly, if that proof mentions no
  `Diagram` constant.

The command then elaborates the generated text in the current file (without keeping it) and
checks two things: that it proves the same statement, and that the transitive dependencies of
its proof contain no `Diagram` constant that the statement does not already mention.  Only then
is the text printed.  `#diagram_export thm as name` renames the exported theorem.

How the steps are found: the diagram tactics build the proof as a chain of `Eq.trans`, so the
chain is flattened.  `Eq.symm` and `congrArg` are pushed inside, and the chain's points are the
intermediate morphisms.  Consecutive structural steps are merged, so the `calc` shows one line
per rule application, with one coherence line between rule applications where one is needed.
-/

public meta section

namespace Diagram.Tactic.Export

open Lean Meta Elab Command Term

/-- One step `lhs = rhs` of a flattened equality chain. -/
structure Step where
  /-- Its proof. -/
  pf : Expr
  /-- Left end. -/
  lhs : Expr
  /-- Right end. -/
  rhs : Expr

/-- The two ends of an equality proof. -/
def ends (p : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType p))
  let some (_, a, b) := ty.eq? | throwError "#diagram_export: not an equality proof{indentExpr p}"
  return (a, b)

/-- Is `n` a declaration of this project (namespace `Diagram`, or an auxiliary lemma of a
diagram proof)? -/
def isProjectConst (env : Environment) (n : Name) : Bool :=
  (`Diagram).isPrefixOf n ||
    match env.getModuleIdxFor? n with
    | none => true  -- declared in the current file (e.g. an auxiliary lemma of the proof)
    | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Diagram ||
        (env.header.moduleNames[i.toNat]!).getRoot == `Tests

/-- Is `n` an auxiliary lemma (a coherence step proved once and shared)? -/
def isAuxLemma (n : Name) : Bool :=
  n.components.any fun c => (c.toString.startsWith "_proof") || c.toString.startsWith "_aux"

/-- Is `e` a proof of an equation (not of a proposition about types)? -/
def isEqProof (e : Expr) : MetaM Bool := do
  try
    let ty ← whnfR (← instantiateMVars (← inferType e))
    return ty.isEq && (← isProof e)
  catch _ => return false

/-- Is `e` syntactically a reflexivity proof? -/
def isRefl (e : Expr) : Bool := e.consumeMData.isAppOf ``Eq.refl || e.consumeMData.isAppOf ``rfl

mutual

/-- Flatten a proof of an equation into its chain of steps, pushing `Eq.symm`, `congrArg` and
the project's congruence lemmas (`chain_congr_*`, `split_*`, …: project theorems with equation
arguments) inside `Eq.trans`. -/
partial def flatten (p : Expr) : MetaM (Array Step) := do
  let p := p.consumeMData.headBeta
  match p.getAppFnArgs with
  | (``Eq.trans, #[_, _, _, _, h₁, h₂]) => return (← flatten h₁) ++ (← flatten h₂)
  | (``Eq.symm, #[_, _, _, h]) =>
    (← flatten h).reverse.mapM fun s => do
      return { pf := ← mkEqSymm s.pf, lhs := s.rhs, rhs := s.lhs }
  | (``Eq.refl, _) => return #[]
  | (``id, #[_, h]) => flatten h
  | (``congrArg, #[_, _, _, _, f, h]) =>
    (← flatten h).mapM fun s => do
      return { pf := ← mkCongrArg f s.pf, lhs := (mkApp f s.lhs).headBeta,
               rhs := (mkApp f s.rhs).headBeta }
  | _ =>
    if let some ss ← flattenCongr? p then return ss
    let (a, b) ← ends p
    return #[{ pf := p, lhs := a, rhs := b }]

/-- A project congruence lemma applied to equation proofs `h₁ … hₙ`: the steps of each `hₖ` in
turn, the earlier ones at their right ends and the later ones at their left ends. -/
partial def flattenCongr? (p : Expr) : MetaM (Option (Array Step)) := do
  let env ← getEnv
  let .const n _ := p.getAppFn | return none
  unless isProjectConst env n && !isAuxLemma n do return none
  let args := p.getAppArgs
  let eqIdx ← (List.range args.size).filterM fun i => isEqProof args[i]!
  if eqIdx.isEmpty then return none
  let endsOf ← eqIdx.mapM fun i => ends args[i]!
  let mut out := #[]
  for (k, (a, b)) in eqIdx.zip endsOf do
    for s in ← flatten args[k]! do
      let mut args' := args
      for j in [0:args.size] do
        if j == k then args' := args'.set! j s.pf; continue
        if let some m := eqIdx.idxOf? j then
          let (am, bm) := endsOf[m]!
          args' := args'.set! j (← mkEqRefl (if j < k then bm else am))
          continue
        let x := args[j]!
        if x == a then args' := args'.set! j s.lhs
        else if x == b then args' := args'.set! j s.rhs
        else
          for (m, (am, bm)) in eqIdx.zip endsOf do
            if m == k then continue
            if x == am || x == bm then args' := args'.set! j (if m < k then bm else am)
      let pf := mkAppN p.getAppFn args'
      try
        Meta.check pf
        let (l, r) ← ends pf
        out := out.push { pf, lhs := l, rhs := r }
      catch _ => return none
  return some out

end

/-- The rule at the core of a step: strip `congrArg`, `Eq.symm` and project congruence lemmas
(whose other equation arguments are reflexivity); `(rule, reversed)`. -/
partial def coreRule (env : Environment) (p : Expr) (rev : Bool := false) : Expr × Bool :=
  let p := p.consumeMData.headBeta
  match p.getAppFnArgs with
  | (``congrArg, #[_, _, _, _, _, h]) => coreRule env h rev
  | (``Eq.symm, #[_, _, _, h]) => coreRule env h (!rev)
  | (``id, #[_, h]) => coreRule env h rev
  | (n, args) =>
    if isProjectConst env n && !isAuxLemma n then
      -- the last argument that is an application but not a reflexivity proof
      match (args.filter fun x => x.isApp && !isRefl x && (x.getAppFn.isConst &&
          (x.getAppFn.constName!.getRoot != `CategoryTheory))).back? with
      | some h => if h.isAppOf ``Eq.trans then (p, rev) else coreRule env h rev
      | none => (p, rev)
    else (p, rev)

/-- Insert a step wherever consecutive steps do not meet syntactically (a project lemma whose
ends differ by structure, e.g. `split_tensorHom`); these are proved structurally. -/
def bridge (l r : Expr) (ss : Array Step) : MetaM (Array Step) := do
  let mut out := #[]
  let mut cur := l
  for s in ss do
    unless cur == s.lhs do
      out := out.push { pf := ← mkEqRefl cur, lhs := cur, rhs := s.lhs }
    out := out.push s
    cur := s.rhs
  unless cur == r do out := out.push { pf := ← mkEqRefl cur, lhs := cur, rhs := r }
  return out

/-- Unfold project theorems (template laws are theorems whose bodies are Mathlib terms) until
none is left at the head of a subterm; fails if one cannot be unfolded. -/
partial def unfoldProject (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let env ← getEnv
  let e ← Core.transform e (pre := fun t => do
    let .const n us := t.getAppFn | return .continue
    unless isProjectConst env n do return .continue
    let some ci := env.find? n | return .continue
    let some v := ci.value? (allowOpaque := true) | return .continue
    return .visit ((v.instantiateLevelParams ci.levelParams us).beta t.getAppArgs))
  if fuel == 0 then return e
  if (e.getUsedConstants.any (isProjectConst env)) then unfoldProject e (fuel - 1) else return e

/-- Pretty-print on one line. -/
def ppLine (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty 100000

/-- Pretty-print explicitly, on one line. -/
def ppExplicit (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.explicit true |>.setBool `pp.universes true
      |>.setBool `pp.proofs true |>.setBool `pp.funBinderTypes true) do
    return (← ppExpr e).pretty 100000

/-- Does the tactic text prove `lhs = rhs` in the current context? -/
def tacticProves (lhs rhs : Expr) (tac : String) : TermElabM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | return false
  withoutModifyingState <| withEnableInfoTree false do
    try
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
      let gs ← Term.withoutErrToSorry <| Tactic.run m.mvarId! (Tactic.evalTactic stx)
      unless gs.isEmpty do return false
      Term.synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars m
      return !v.hasExprMVar && !v.hasSyntheticSorry
    catch _ => return false

/-- The Mathlib-only closers for structural steps (`⊗ₘ` is an atom for `monoidal`, so it is
split by `tensorHom_def` first). -/
def structuralTacs (lhs : Expr) : MetaM (List String) := do
  if ← MathlibCompat.isBicategoryCell lhs then return ["bicategory"]
  return ["monoidal", "simp only [CategoryTheory.MonoidalCategory.tensorHom_def]",
    "(simp only [CategoryTheory.MonoidalCategory.tensorHom_def]; monoidal)"]

/-- The first structural closer proving `lhs = rhs`. -/
def structuralProof? (lhs rhs : Expr) : TermElabM (Option String) := do
  for t in ← structuralTacs lhs do
    if ← tacticProves lhs rhs t then return some t
  return none

/-- A Mathlib-only tactic proving one step, if one is found, and whether the step is
structural. -/
def stepTactic (s : Step) : TermElabM (Option (String × Bool)) := do
  if let some t ← structuralProof? s.lhs s.rhs then return some (t, true)
  let (h, rev) := coreRule (← getEnv) s.pf
  let (h, rev) := coreRule (← getEnv) (← unfoldProject h) rev
  let env ← getEnv
  let st := (← structuralTacs s.lhs).head!
  unless h.getUsedConstants.any (isProjectConst env) do
    let ht ← ppLine h
    for t in [s!"rw [{if rev then "← " else ""}{ht}]",
        s!"(rw [{if rev then "← " else ""}{ht}]; {st})"] do
      if ← tacticProves s.lhs s.rhs t then return some (t, false)
  let p ← unfoldProject s.pf
  unless p.getUsedConstants.any (isProjectConst env) do
    let t := s!"exact {← ppExplicit p}"
    if ← tacticProves s.lhs s.rhs t then return some (t, false)
  return none

/-- Merge consecutive structural steps (their composite is structural), and drop structural
steps between syntactically equal ends. -/
def mergeSteps (ss : Array (Step × String × Bool)) : TermElabM (Array (Step × String)) := do
  let mut out : Array (Step × String × Bool) := #[]
  for (s, t, str) in ss do
    if str then
      if let some (s', _, true) := out.back? then
        let merged : Step := { pf := s'.pf, lhs := s'.lhs, rhs := s.rhs }
        if merged.lhs == merged.rhs then
          out := out.pop
          continue
        if let some t' ← structuralProof? merged.lhs merged.rhs then
          out := out.pop.push (merged, t', true)
          continue
    out := out.push (s, t, str)
  return (out.filter fun (s, _, str) => !(str && s.lhs == s.rhs)).map fun (s, t, _) => (s, t)

/-- A binder of the exported statement. -/
def binderText (bi : BinderInfo) (n : String) (ty : String) : String :=
  match bi with
  | .implicit => s!"\{{n} : {ty}}"
  | .strictImplicit => s!"⦃{n} : {ty}⦄"
  | .instImplicit => s!"[{n} : {ty}]"
  | .default => s!"({n} : {ty})"

/-- Telescope the statement with printable binder names; run `k` with the binders' texts, the
fvars and the body. -/
partial def withNamedBinders {α} (ty : Expr) (univ : Bool)
    (k : Array String → Array Expr → Expr → TermElabM α) : TermElabM α :=
  go ty #[] #[] 1 []
where
  go (ty : Expr) (bs : Array String) (xs : Array Expr) (i : Nat) (shown : List Name) :
      TermElabM α := do
    match ty with
    | .forallE n d b bi =>
      let d := d.instantiateRev xs
      let used := (← getLCtx).findFromUserName? n |>.isSome
      let n' := if n.hasMacroScopes || n.isInaccessibleUserName || n.isAnonymous || used
        then Name.mkSimple s!"{if bi.isInstImplicit then "inst" else "x"}_{i}" else n
      let mut dt ← ppLine d
      -- a universe that would occur only implicitly is printed (`Bicategory.{w, v} B`)
      let lps := (collectLevelParams {} d).params.toList
      let hidden := lps.filter fun u => !shown.contains u && !(dt.splitOn u.toString).length > 1
      if univ || !hidden.isEmpty then
        dt ← withOptions (fun o => o.setBool `pp.universes true) (ppLine d)
      let shown := shown ++ lps
      withLocalDecl n' bi d fun x => do
        -- the name as the printer escapes it (e.g. `«η»` where `η` is a token)
        let nt ← ppLine x
        go b (bs.push (binderText bi nt dt)) (xs.push x) (i + 1) shown
    | _ => k bs xs (ty.instantiateRev xs)

/-- The transitive constant dependencies of `n` (theorem and definition bodies and types). -/
partial def closure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        let cs := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map
          (·.getUsedConstants) |>.getD #[])
        todo := cs.toList ++ todo
  return seen

/-- Export `thm` as the text of an ordinary theorem named `name`; with `univ`, the binder types
are printed with explicit universe levels (needed when a universe occurs only implicitly, as in
`[Bicategory.{w, v} B]`). -/
def exportText (thm name : Name) (univ : Bool := false) : TermElabM String := do
  let env ← getEnv
  let some ci := env.find? thm | throwError "#diagram_export: unknown constant `{thm}`"
  let some v := ci.value? (allowOpaque := true)
    | throwError "#diagram_export: `{thm}` has no proof term"
  let lvls := if ci.levelParams.isEmpty then "" else
    ".{" ++ ", ".intercalate (ci.levelParams.map toString) ++ "}"
  withNamedBinders ci.type univ fun bs xs body => do
    let some (_, l, r') := (← whnfR body).eq?
      | throwError "#diagram_export: the statement of `{thm}` is not an equation"
    let pf := v.beta xs
    let steps ← bridge l r' (← flatten pf)
    let st := (← structuralTacs l).head!
    let mut tacs : Array (Step × String × Bool) := #[]
    for (s, i) in steps.zipIdx do
      match ← stepTactic s with
      | some t => tacs := tacs.push (s, t)
      | none => throwError "#diagram_export: no Mathlib-only proof found for step {i + 1}:\
          {indentExpr (← mkEq s.lhs s.rhs)}"
    let merged ← mergeSteps tacs
    let head := s!"theorem {name}{lvls} {" ".intercalate bs.toList} :\n    {← ppLine body} := by"
    if merged.isEmpty then return head ++ s!"\n  {st}"
    let mut lines := #[s!"  calc {← ppLine l}"]
    for (s, t) in merged do
      lines := lines.push s!"      _ = {← ppLine s.rhs} := by {t}"
    return head ++ "\n" ++ "\n".intercalate lines.toList

/-- `#diagram_export thm` / `#diagram_export thm as name`. -/
syntax (name := diagramExport) "#diagram_export " ident (" as " ident)? : command

/-- Elaborate the exported text of `thm` (under a scratch name, without keeping it) and check
that it proves the statement of `thm` with no project constants in its proof. -/
def checkExport (thm name : Name) (text : String) : CommandElabM (Except String Unit) := do
  let check := `_diagram_export_check
  -- universe names declared in this scope are not rebound
  let some ci := (← getEnv).find? thm | unreachable!
  let scopeLv := (← getScope).levelNames
  let lv (ls : List Name) : String :=
    if ls.isEmpty then "" else ".{" ++ ", ".intercalate (ls.map toString) ++ "}"
  let checkText := text.replace s!"theorem {name}{lv ci.levelParams} "
    s!"theorem {check}{lv (ci.levelParams.filter (!scopeLv.contains ·))} "
  let env ← getEnv
  let msgs := (← get).messages
  let ok ← try
      match Parser.runParserCategory env `command checkText with
      | .error e => throwError "parse error: {e}"
      | .ok stx =>
        modify fun s => { s with messages := {} }
        elabCommand stx
        if (← get).messages.hasErrors then
          let es ← (← get).messages.toList.mapM (·.toString)
          throwError "{"\n".intercalate es}"
        let env' ← getEnv
        let some c := env'.find? ((← getCurrNamespace) ++ check) <|> env'.find? check
          | throwError "the exported theorem was not added"
        unless ← liftTermElabM (isDefEq c.type ci.type) do
          throwError "the exported statement differs from the original"
        let stmt := closure env' ci.type.getUsedConstants
        let bad := (closure env' #[c.name]).toList.filter fun m =>
          m != c.name && isProjectConst env' m && !stmt.contains m
        unless bad.isEmpty do
          throwError "the exported proof depends on project constants {bad}"
        pure (Except.ok ())
    catch ex => pure (Except.error (← ex.toMessageData.toString))
  setEnv env
  modify fun s => { s with messages := msgs }
  return ok

elab_rules : command
  | `(#diagram_export $t:ident $[as $n?]?) => do
    let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
    let name := match n? with
      | some n => n.getId
      | none => Name.mkSimple (thm.lastComponentAsString)
    let text ← liftTermElabM <| exportText thm name
    match ← checkExport thm name text with
    | .ok () => logInfo m!"{text}"
    | .error e =>
      let text' ← liftTermElabM <| exportText thm name (univ := true)
      match ← checkExport thm name text' with
      | .ok () => logInfo m!"{text'}"
      | .error _ => throwError "#diagram_export: the generated proof does not check:\n{e}\n\
          generated text:\n{text}"

end Diagram.Tactic.Export
