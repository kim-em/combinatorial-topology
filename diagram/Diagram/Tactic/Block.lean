module

public meta import Diagram.Tactic.Select
public import Diagram.Tactic.Select
public meta import Diagram.Tactic.Template.Registry
public import Diagram.Tactic.Template.Registry

/-!
# The conventional `diagram` block (`docs/Syntax.md`, PLAN §8.2 C3)

```
example (F : C ⥤ D) [F.LaxMonoidal] (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) := by
  diagram conventional using LaxTensor F
    lhs slide f g at (mu F X' Y')
    close
```

`diagram conventional using T a₁ … aₙ` names a registered conventional template `T` and
values `aᵢ` for its explicit parameters, in order (on the same line as `using`).  The steps are:

| Step | Lowered to |
|---|---|
| `side? select s` | records the layer range of `s`; the goal is unchanged |
| `side? apply ←? r at s` | `rewriteBlock` on the range of `s` (as `diagram_rw side [←? r] at i j`) |
| `side? apply ←? r` | the selection if there is one on that side, otherwise the pattern-directed rewrite of `diagram_rw side [←? r]` |
| `side? apply ←? r #k` | the pattern-directed rewrite at the `k`-th exposable occurrence (as `diagram_rw side [←? r] occ k`) |
| `side? exchange at s` | `exchangeLayers` (as `diagram_exchange side at i`); `s` is `i..i+1`, or `i` |
| `side? slide f… at s` | the pattern-directed rewrite by a naturality law of `T` for the atom selected by `s`, whose instance mentions `f…`, at an occurrence that includes the atom |
| `close` | `proveCoherentModExchange` (as `diagram_close`) |

So every step is C2's step: a coherence factorisation, `congrArg` on an explicit one-hole
whiskering context, the rule, and a redisplay by `monoidal` (or `bicategory`).  No new proof
machinery is involved; the proof term is the one the layer tactics produce.

A rule `r` is an identifier or a parenthesised term.  An identifier that names a law of `T`
denotes that law at the block's arguments (`slide` is `T.slide a₁ … aₙ`); anything else is
elaborated as an ordinary term, as in `diagram_rw`.  In a pattern selector `(t) #k`, an
identifier that names a generator of `T` (and is not a local variable) stands for the
generator's head constant: in `(mu F X' Y')`, `mu` is `Functor.LaxMonoidal.μ`.  The pattern is
matched against consecutive layers of the side, and `#k` picks the `k`-th match (1-based,
ordered by first layer).

Errors use the codes of `docs/Syntax.md` §4 and are located at the offending step.
-/

public meta section

namespace Diagram.Tactic.Block

open Lean Meta Elab Tactic
open Diagram.Conventional Diagram.Theory.Template Diagram.Tactic.Template

/-! ## Syntax -/

/-- A layer selector of a conventional block: `i`, `i..j` or `(pattern) #k`. -/
declare_syntax_cat diagConvSel
/-- A single layer (1-based). -/
syntax (name := convSelLayer) num : diagConvSel
/-- A layer range `i..j` (1-based, inclusive). -/
syntax (name := convSelRange) num ".." num : diagConvSel
/-- A named pattern, optionally its `k`-th match. -/
syntax (name := convSelPattern) "(" term ")" (" #" num)? : diagConvSel

/-- A rule of a conventional block: an identifier or a parenthesised term. -/
declare_syntax_cat diagConvRule
/-- A rule name: a law of the template, or any constant or hypothesis. -/
syntax (name := convRuleIdent) ident : diagConvRule
/-- A rule term. -/
syntax (name := convRuleTerm) "(" term ")" : diagConvRule

/-- Steps of a conventional `diagram` block. -/
declare_syntax_cat diagramConvStep (behavior := symbol)
/-- `side? select s`: set the selection. -/
syntax (name := convSelect) (diagSide)? &"select " diagConvSel : diagramConvStep
/-- `side? apply ←? r (#k)? (at s)?`: rewrite by `r`; `#k` picks the `k`-th occurrence of a
pattern-directed rewrite. -/
syntax (name := convApply) (diagSide)? "apply " ("← ")? diagConvRule (" #" num)?
  (" at " diagConvSel)? : diagramConvStep
/-- `side? exchange (at s)?`: exchange two adjacent independent layers. -/
syntax (name := convExchange) (diagSide)? &"exchange" (" at " diagConvSel)? : diagramConvStep
/-- `side? slide f… at s`: slide the named morphisms through the selected atom. -/
syntax (name := convSlide) (diagSide)? &"slide " (colGt ident)+ " at " diagConvSel :
  diagramConvStep
/-- `close`: the two sides agree up to coherence. -/
syntax (name := convClose) &"close" : diagramConvStep

/-- Conventional mode of the `diagram` block.  The template arguments must be on the line of
`using`. -/
syntax (name := diagramConventional)
  withPosition("diagram " &"conventional" " using " ident (ppSpace lineEq term:max)*)
  ppIndent(many1Indent(ppLine diagramConvStep)) : tactic

/-! ## Elaboration -/

/-- Throw `diagram [code]: msg`. -/
def fail {α} (code : String) (msg : MessageData) : TacticM α :=
  throwError m!"diagram [{code}]: {msg}"

/-- The block's template and its arguments. -/
structure Ctx where
  /-- The template. -/
  T : Template
  /-- The arguments for its explicit parameters, in order. -/
  args : Array Term

/-- `c` (a closed term over the template telescope: a law, or a generator's `fun telescope …`)
applied to the telescope, the explicit parameters being the block's arguments, the others
metavariables (instances are synthesised when their type is known). -/
def applyTele (cx : Ctx) (c : Expr) : TacticM Expr := do
  let n := cx.T.params.size
  let (xs, _, _) ← forallMetaTelescopeReducing (← inferType c) (some n)
  unless xs.size == n do
    fail "goal/unsupported" m!"`{c}` is not stated over the telescope of `{cx.T.name}`"
  let explicit := (List.range n).filter fun i => cx.T.params[i]!.binderInfo == .default
  if cx.args.size > explicit.length then
    fail "unsupported/arguments" m!"`{cx.T.name}` has {explicit.length} explicit parameters, \
      but the block gives {cx.args.size} arguments"
  for (i, a) in explicit.zip cx.args.toList do
    let v ← Term.elabTermEnsuringType a (← inferType xs[i]!)
    Term.synthesizeSyntheticMVarsNoPostponing
    unless ← isDefEq xs[i]! v do
      throwErrorAt a "diagram [type/port]: argument {v} does not fit parameter `{cx.T.params[i]!.name}` \
        of `{cx.T.name}`"
  for x in xs do
    let m := x.mvarId!
    if ← m.isAssigned then continue
    let ty ← instantiateMVars (← m.getType)
    if ty.hasExprMVar || (← isClass? ty).isNone then continue
    if let some inst ← synthInstance? ty then
      discard <| isDefEq x inst
  return (mkAppN c xs).headBeta

/-- The law of the template named `n`, if any. -/
def Ctx.law? (cx : Ctx) (n : Name) : Option Law :=
  cx.T.laws.find? fun l => l.name == n && l.kind == .equation

/-- A law of the template as a rule: the declaration at the block's arguments, its own binders
instantiated by metavariables, reversed with `←`. -/
def lawRule (cx : Ctx) (l : Law) (symm : Bool) : TacticM Expr := do
  let h ← applyTele cx (← mkConstWithFreshMVarLevels l.decl)
  let (ys, _, _) ← forallMetaTelescopeReducing (← inferType h)
  let h := mkAppN h ys
  if symm then mkEqSymm h else return h

/-- Elaborate a rule of the block. -/
def elabBlockRule (cx : Ctx) (r : TSyntax `diagConvRule) (symm : Bool) : TacticM Expr := do
  let h ← match r with
    | `(diagConvRule| $id:ident) =>
      match cx.law? id.getId with
      | some l => if (← getLCtx).findFromUserName? id.getId |>.isSome then
          elabRule id symm else lawRule cx l symm
      | none => elabRule id symm
    | `(diagConvRule| ($t)) => elabRule t symm
    | _ => throwUnsupportedSyntax
  let ty ← whnfR (← instantiateMVars (← inferType h))
  unless ty.isEq do fail "goal/not-equation" m!"{r} is not an equation"
  return h

/-- Replace identifiers naming generators of the template (and no local variable) by the
generators' head constants. -/
def substGenerators (cx : Ctx) (t : Term) : TacticM Term := do
  let lctx ← getLCtx
  let t ← t.raw.replaceM fun s => do
    unless s.isIdent do return none
    if (lctx.findFromUserName? s.getId).isSome then return none
    match cx.T.generators.find? (·.name == s.getId) with
    | some { head := some h, .. } => return some (mkIdentFrom s h)
    | _ => return none
  return ⟨t⟩

/-- The side of the main goal to edit. -/
def sideExpr (rhs : Bool) : TacticM Expr := do
  let (l, r) ← goalSides (← getMainGoal)
  return if rhs then r else l

/-- Name of a side. -/
def sideName (rhs : Bool) : String := if rhs then "rhs" else "lhs"

/-- Resolve a selector to a layer range `(i, j)` (1-based, inclusive) on a side. -/
def resolveSel (cx : Ctx) (rhs : Bool) (s : TSyntax `diagConvSel) : TacticM (Nat × Nat) :=
    withRef s do
  let D ← reify (← sideExpr rhs)
  let n := D.layers.size
  let range (i j : Nat) : TacticM (Nat × Nat) := do
    unless 1 ≤ i ∧ i ≤ j ∧ j ≤ n do
      fail "select/out-of-range" m!"layer range {i}..{j} out of bounds ({n} layers on \
        {sideName rhs})"
    return (i, j)
  match s with
  | `(diagConvSel| $i:num) => range i.getNat i.getNat
  | `(diagConvSel| $i:num .. $j:num) => range i.getNat j.getNat
  | `(diagConvSel| ($t) $[#$k]?) =>
    let t' ← substGenerators cx t
    let p ← elabTerm t' none (mayPostpone := true)
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let p ← instantiateMVars p
    let P ← reifyPattern p
    if P.isEmpty then
      fail "select/no-match" m!"pattern {t} has no non-structural layers"
    let cands ← matchAtoms D.layers (P.toList.map (·.atom)) p
    -- consecutive layers only, ordered by first layer
    let starts := (cands.filterMap fun (sel, _) =>
      match sel with
      | a :: _ => if sel == List.range' a sel.length then some a else none
      | [] => none).toList.eraseDups
    let ranges := starts.map fun a => (a + 1, a + P.size)
    let show_ := ranges.map fun (a, b) => if a == b then s!"{a}" else s!"{a}..{b}"
    match k, ranges with
    | none, [r] => return r
    | none, [] => fail "select/no-match" m!"pattern {t} does not occur on {sideName rhs}"
    | none, rs => fail "select/ambiguous" m!"pattern {t} matches {rs.length} times (layers \
        {", ".intercalate show_}); add #k to choose"
    | some k, rs =>
      match rs[k.getNat - 1]? with
      | some r => if k.getNat ≥ 1 then return r else
          fail "select/out-of-range" m!"pattern {t} has no match #{k.getNat}"
      | none => fail "select/out-of-range" m!"pattern {t} has no match #{k.getNat} \
          ({rs.length} matches on {sideName rhs})"
  | _ => throwUnsupportedSyntax

/-- Run `k`, re-throwing a failure of the underlying layer tactic with a code. -/
def withCode {α} (code : String) (what : MessageData) (k : TacticM α) : TacticM α := do
  try k catch ex =>
    let m := ex.toMessageData
    if (← m.toString).startsWith "diagram [" then throw ex
    fail code m!"{what}\n{m}"

/-- The selection: a side and a layer range. -/
abbrev Selection := Option (Bool × Nat × Nat)

/-- Display an occurrence (0-based selected layers) as `i..j` when consecutive, else `{i, j, …}`. -/
def showOcc (sel : List Nat) : String :=
  let ls := sel.map (· + 1)
  match ls.head?, ls.getLast? with
  | some a, some b =>
    if ls == List.range' a ls.length then (if a == b then s!"{a}" else s!"{a}..{b}")
    else "{" ++ ", ".intercalate (ls.map toString) ++ "}"
  | _, _ => "{}"

/-- `apply`. -/
def runApply (cx : Ctx) (sel : Selection) (rhs symm : Bool) (r : TSyntax `diagConvRule)
    (k? : Option (TSyntax `num)) (s? : Option (TSyntax `diagConvSel)) : TacticM Unit :=
    withMainContext do
  let range? ← match s? with
    | some s => some <$> resolveSel cx rhs s
    | none => pure <| match sel with
      | some (side, i, j) => if side == rhs then some (i, j) else none
      | none => none
  if let (some k, some _) := (k?, range?) then
    throwErrorAt k "diagram [unsupported/occurrence]: `apply r #k` with a selection is not \
      supported in conventional mode yet; the selection already fixes the occurrence"
  let h ← elabBlockRule cx r symm
  Term.synthesizeSyntheticMVars (postpone := .yes)
  let e ← sideExpr rhs
  let what := if symm then "target" else "source"
  let (new, pf) ← match range? with
    | some (i, j) =>
      withCode "select/no-match" m!"layers {i}..{j} do not match the {what} of {r}"
        (rewriteBlock e i j h)
    | none =>
      -- Count the occurrences first (state restored), so that ambiguity and `#k` get their codes.
      let occs ← do
        let st ← saveState
        try
          let (_, os) ← findOccurrences e h
          st.restore; pure (some (os.map (·.sel)))
        catch _ => st.restore; pure none
      let l ← do
        let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq? | pure e
        pure l
      let occ? ← match occs, k? with
        | some os, none =>
          if os.size > 1 then
            fail "select/ambiguous" m!"pattern {l} matches {os.size} times (layers \
              {", ".intercalate (os.toList.map showOcc)}); add #k to choose"
          pure none
        | some os, some k =>
          unless 1 ≤ k.getNat ∧ k.getNat ≤ os.size do
            throwErrorAt k "diagram [select/out-of-range]: {r} has no occurrence #{k.getNat} \
              ({os.size} occurrences on {sideName rhs})"
          pure (some k.getNat)
        | none, k => pure (k.map (·.getNat))
      withCode "select/no-match" m!"no occurrence of the {what} of {r} on {sideName rhs}" do
        let (new, pf, _) ← rewriteAuto e h occ?
        pure (new, pf)
  Term.synthesizeSyntheticMVarsNoPostponing
  replaceSide rhs new pf

/-- `exchange`. -/
def runExchange (cx : Ctx) (sel : Selection) (rhs : Bool) (s? : Option (TSyntax `diagConvSel)) :
    TacticM Unit := withMainContext do
  let (i, j) ← match s?, sel with
    | some s, _ =>
      let (i, j) ← resolveSel cx rhs s
      -- a single layer `i` exchanges `i` and `i + 1`
      if i == j then
        let n := (← reify (← sideExpr rhs)).layers.size
        unless i + 1 ≤ n do
          fail "select/out-of-range" m!"layer range {i}..{i+1} out of bounds ({n} layers on \
            {sideName rhs})"
        pure (i, i + 1)
      else pure (i, j)
    | none, some (side, i, j) =>
      if side == rhs then pure (i, j) else
        fail "select/no-match" m!"`exchange` needs a selection on {sideName rhs}"
    | none, none => fail "select/no-match" m!"`exchange` needs two adjacent layers: \
        `exchange at i..i+1`, or a selection"
  unless j == i + 1 do
    fail "select/no-match" m!"`exchange` needs two adjacent layers, not {i}..{j}"
  let (new, pf) ← withCode "select/no-match" m!"layers {i}..{j} are not independent"
    (exchangeLayers (← sideExpr rhs) i)
  replaceSide rhs new pf

/-- `slide f… at s`. -/
def runSlide (cx : Ctx) (rhs : Bool) (fs : Array Ident) (s : TSyntax `diagConvSel) :
    TacticM Unit := withMainContext do
  let (i, j) ← resolveSel cx rhs s
  unless i == j do
    throwErrorAt s "diagram [select/no-match]: `slide` selects one atom, not layers {i}..{j}"
  let D ← reify (← sideExpr rhs)
  let ℓ := D.layers[i - 1]!
  let some hd := ℓ.atom.getAppFn.constName?
    | fail "rule/unlicensed" m!"sliding through {ℓ.atom} requires a naturality law, which \
        `{cx.T.name}` does not provide (the atom is not a generator)"
  let laws := cx.T.laws.filter fun l =>
    l.kind == .equation && l.lhsKeys.contains hd && l.rhsKeys.contains hd
  if laws.isEmpty then
    fail "rule/unlicensed" m!"sliding through {ℓ.atom} requires a naturality law for `{hd}`, \
      which `{cx.T.name}` does not provide"
  let ms ← fs.mapM fun f => do
    let e ← elabTerm f none
    instantiateMVars e
  let layer ← ℓ.toExpr
  let mut tried : Array MessageData := #[]
  for l in laws do
    for symm in [false, true] do
      if symm && l.direction == .forward then continue
      if !symm && l.direction == .backward then continue
      let st ← saveState
      try
        let h ← lawRule cx l symm
        let (new, pf, _) ← rewriteAuto (← sideExpr rhs) h none [layer]
        let ty ← instantiateMVars (← inferType h)
        for (f, m) in fs.zip ms do
          unless (ty.find? (· == m)).isSome do
            throwError "`{l.name}` does not move `{f.getId}`"
        Term.synthesizeSyntheticMVarsNoPostponing
        replaceSide rhs new pf
        return
      catch ex =>
        st.restore
        tried := tried.push m!"{if symm then "← " else ""}{l.name}: {ex.toMessageData}"
  fail "select/no-match" m!"no naturality law of `{cx.T.name}` slides \
    {" ".intercalate (fs.toList.map (·.getId.toString))} through layer {i}{indentExpr ℓ.atom}\
    {MessageData.joinSep (tried.toList.map (m!"\n  " ++ ·)) m!""}"

/-- `close`. -/
def runClose : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  let pf ← withCode "coherence/failed" m!"the two sides are not equal up to coherence"
    (proveCoherentModExchange l r)
  g.assign pf
  replaceMainGoal []

/-- Is a side syntax `rhs`? -/
def sideOf (s : Option (TSyntax ``diagSide)) : Bool := isRhs s

/-- Elaborate a conventional block. -/
@[tactic diagramConventional] def evalDiagramConventional : Tactic := fun stx => withMainContext do
    let t : Ident := ⟨stx[3]⟩
    let args : Array Term := stx[4].getArgs.map (⟨·⟩)
    let steps : Array (TSyntax `diagramConvStep) := stx[5].getArgs.map (⟨·⟩)
    let env ← getEnv
    let some T := resolveTemplate? env (← getCurrNamespace) (← getOpenDecls) t.getId
      | throwErrorAt t "diagram [select/no-match]: `{t.getId}` is not a registered template"
    unless T.mode == .conventional do
      throwErrorAt t "diagram [unsupported/internal]: `{T.name}` is an internal template; use \
        `diagram internal using`"
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let isHomEq ← do
      match (← whnfR ty).eq? with
      | some (α, _, _) => pure ((← whnfR α).isAppOf ``Quiver.Hom)
      | none => pure false
    unless isHomEq do
      throwError "diagram [goal/not-equation]: the goal is not an equation of morphisms: {ty}"
    if ty.hasExprMVar then
      let ms ← getMVars ty
      throwError "diagram [goal/mvars]: the goal contains unassigned metavariables: \
        {ms.map Expr.mvar}"
    let cx : Ctx := { T, args }
    let some last := steps.back? | throwUnsupportedSyntax
    unless last.raw.getKind == ``convClose do
      throwErrorAt last "diagram [unsupported/open-block]: a conventional block ends with `close`"
    let mut sel : Selection := none
    for st in steps do
      sel ← withRef st do
        match st with
        | `(diagramConvStep| $[$side]? select $s) =>
          let rhs := sideOf side
          let (i, j) ← withMainContext (resolveSel cx rhs s)
          pure (some (rhs, i, j))
        | `(diagramConvStep| $[$side]? apply $[←%$rev]? $r $[#$k]? $[at $s]?) =>
          runApply cx sel (sideOf side) rev.isSome r k s
          pure none
        | `(diagramConvStep| $[$side]? exchange $[at $s]?) =>
          runExchange cx sel (sideOf side) s
          pure none
        | `(diagramConvStep| $[$side]? slide $fs* at $s) =>
          runSlide cx (sideOf side) fs s
          pure none
        | `(diagramConvStep| close) =>
          unless st == last do
            throwError "diagram [unsupported/open-block]: `close` must be the last step"
          runClose
          pure none
        | _ => throwUnsupportedSyntax

end Diagram.Tactic.Block
