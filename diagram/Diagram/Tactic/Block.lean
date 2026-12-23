module

public meta import Diagram.Tactic.Select
public import Diagram.Tactic.Select
public meta import Diagram.Tactic.Template.Registry
public import Diagram.Tactic.Template.Registry
public meta import Diagram.Tactic.Action
public import Diagram.Tactic.Action
public meta import Diagram.Tactic.Profile
public import Diagram.Tactic.Profile
public meta import Diagram.Conventional.CouponDecide
public import Diagram.Conventional.CouponDecide
public meta import Diagram.Tactic.Template.Palette
public import Diagram.Tactic.Template.Palette
public meta import Diagram.Conventional.Convolution
public import Diagram.Conventional.Convolution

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
| `normalize p` (last) | the closer of profile `p` (`Diagram.Tactic.Profile`): `proveCoherent` (`monoidal`, `bicategory`), `proveCoherentModExchange` then `decideLayered` (`planar`), then also `provePermBraid` and the braided `decideLayered` (`braided`), `action_close` (`action`) |
| `side normalize p` | the side's layered display (`monoidal`, `bicategory`), or the least diagram of its class, `planarNormalize` (`planar`, `braided`) |
| `decide p?` (last) | `decideLayered` in profile `p` (`planar`, the default, or `braided`): closes the goal, or fails with `decide/refuted` when the sides differ in the free fragment |
| `side? via (t)` | `replaceSide` by `t`, with the side condition `side = t` closed by `decideBraided` (as `decide braided`) |
| `side? insert ←? r above (t)` / `below (t)` | `insertNear` (as `diagram_insert side [←? r] above t`), after checking that the source of `r` has no layers |
| `side? insert_unit above (t) #k?` / `below (t) #k?` | the unique (or `k`-th) unit law of `T` from `insertionsAt` that fits on the wires of the layer `t`, by `insertAt` |
| `side? fold ←? r …` | `apply` with the direction reversed |
| `side? reassociate` | `side normalize monoidal` (or `bicategory`; in action mode `action`) |
| `whisker` | the goal `l₀ = r₀` of the sides without the strands passing beside every layer, by coherence and `congrArg` |
| `side? focus s => steps` / `side? slice s => steps` | the nested steps on `w = ?w'` for the layers of `s` (`slice`: without their outer strands), then `rewriteBlock` by `w = w'` |
| `convolution inverses around t` `case left => …` `case right => …` | `refine conv_eq_of_inverses t ?left ?right` (as `diagram_convolution around t`), each case a block |

A rule stated with the operations of the self-action of the goal's category (`selfLeftAction`)
is restated with `⊗` in a monoidal block (`selfActionRule`), so that `apply (ModObj.one_smul X)`
works on a module over `C` itself written with `▷`.

**Action mode** (interface request D1-1).  When the goal contains a `MonoidalLeftAction`
operation, the layers are those of `Diagram.Tactic.Action.reifyA` and the steps lower to the
action tactics:

| Step | Lowered to |
|---|---|
| `side? apply ←? r (at s)?` | `rwA` on the range of `s` (or the selection), else on the unique occurrence of the rule that `exchangeA` steps can expose (`exposeA`), after those steps |
| `side? exchange at s` | `exchangeA` (as `action_exchange side at i`) |
| `side? exchange f… past s` | `exchangeA` at the layer of `s` and its unique neighbouring scalar `φ ⊵ₗ d` mentioning `f…` |
| `side? collect scalars (at s)?` | `collectA` on the range of `s`, else on the unique maximal collectable range |
| `side? apply ←? r under action (at s)?` | `scalarEditA` with the pattern-directed rewrite of `φ`, in the unique scalar where `r` applies (or the scalar layer `s`); if there is none, `collectA` first on the least range whose collected scalar contains the source (or the range `s`) |
| `side? exchange under action (at s)?` | `scalarEditA` with `exchangeLayers` at the unique exchangeable pair inside `φ` (or in the scalar layer `s`) |
| `side? collect scalars f… (at s)?` | as above; with names, the maximal range whose scalars carry `f…` |
| `close` | `action_close`; scalars that differ only by interchange are first made equal (`scalarEditA`, `proveCoherentModExchange`) |

`exchange … past`, `collect scalars` and `… under action` are rejected in a monoidal block
(`unsupported/action`), and `slide` in an action block (`unsupported/slide`).

**Extension steps.**  A step of another syntax kind of `diagramConvStep` that has a tactic
elaborator is run as that tactic on the block's current goal, which it must leave unchanged
(checked).  The diagram editor's marker `diagram? [rules]` inside a block is one
(`Diagram.Widget.diagramBlockMarker`).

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
/-- `side? exchange f… past s`: exchange the scalar mentioning `f…` with the layer `s` (action
mode). -/
syntax (name := convExchangePast) (diagSide)? &"exchange " (colGt ident)+ diagConvSel :
  diagramConvStep
-- (`past` is the last identifier: a non-reserved keyword after `ident+` would be read as one
-- more identifier.)
/-- `side? collect scalars f… (at s)?`: merge a range of scalar layers into one (action mode); the
named morphisms pick the range whose scalars carry them. -/
syntax (name := convCollect) (diagSide)? &"collect" &" scalars" (ppSpace colGt ident)*
  (" at " diagConvSel)? : diagramConvStep
/-- `side? apply ←? r under action (at s)?`: rewrite inside a scalar `φ ⊵ₗ d` (action mode). -/
syntax (name := convApplyUnder) (diagSide)? "apply " ("← ")? diagConvRule &" under" &" action"
  (" at " diagConvSel)? : diagramConvStep
/-- `side? exchange under action (at s)?`: exchange two layers inside a scalar (action mode). -/
syntax (name := convExchangeUnder) (diagSide)? &"exchange" &" under" &" action"
  (" at " diagConvSel)? : diagramConvStep
/-- `close`: the two sides agree up to coherence. -/
syntax (name := convClose) &"close" : diagramConvStep
/-- `side? normalize p`: with a side, rewrite that side to its normal form in the profile `p`;
without one (as the last step), close the goal when the two sides have the same normal form in
`p`. -/
syntax (name := convNormalize) (diagSide)? &"normalize " diagProfile : diagramConvStep
/-- `decide p?` (last): decide equality in the free fragment of profile `p` (`planar`, the
default, or `braided`), closing the goal or refuting it there (`decide/refuted`). -/
syntax (name := convDecide) &"decide" (ppSpace colGt diagProfile)? : diagramConvStep

/-- `side? via (t)`: replace the side by the term `t`, proving `side = t` by `decide braided`. -/
syntax (name := convVia) (diagSide)? &"via " "(" term ")" : diagramConvStep

/-- `side? insert ←? r (above | below) (t)`: insert the other side of `r`, whose source (target
with `←`) has no layers, directly above (on the inputs of) or below (on the outputs of) the unique
layer `t`. -/
syntax (name := convInsert) (diagSide)? &"insert " ("← ")? diagConvRule (&" above" <|> &" below")
  " (" term ")" : diagramConvStep
/-- `side? insert_unit (above | below) (t) (#k)?`: insert a unit (a law of the template with an
empty side, read from that side) above or below the layer `t`; `#k` picks the `k`-th candidate. -/
syntax (name := convInsertUnit) (diagSide)? &"insert_unit" (&" above" <|> &" below")
  " (" term ")" (" #" num)? : diagramConvStep
/-- `side? fold ←? r (#k)? (at s)?`: rewrite by `r` from right to left (`apply ← r`): the target
of `r` is folded into its source. -/
syntax (name := convFold) (diagSide)? &"fold " ("← ")? diagConvRule (" #" num)?
  (" at " diagConvSel)? : diagramConvStep
/-- `side? reassociate action?`: redisplay the side canonically (its layered display). -/
syntax (name := convReassociate) (diagSide)? &"reassociate" (ppSpace colGt &"action")? :
  diagramConvStep
/-- `whisker`: remove the strands that pass on the left or right of every layer of both sides,
leaving the equation between the whiskered morphisms. -/
syntax (name := convWhisker) &"whisker" : diagramConvStep
/-- `side? focus s => steps`: edit the layers `s` (with their whiskering) by the nested steps,
then put the result back. -/
syntax (name := convFocus) (diagSide)? &"focus " diagConvSel " =>"
  ppIndent(many1Indent(ppLine diagramConvStep)) : diagramConvStep
/-- `side? slice s => steps`: edit the layers `s` without the strands they share on the left and
right by the nested steps, then whisker the result back. -/
syntax (name := convSlice) (diagSide)? &"slice " diagConvSel " =>"
  ppIndent(many1Indent(ppLine diagramConvStep)) : diagramConvStep
/-- A branch `case left => steps` / `case right => steps` of `convolution inverses`. -/
syntax convCase := "case " ident " =>" ppIndent(many1Indent(ppLine diagramConvStep))
/-- `convolution inverses around t` followed by `case left => …` and `case right => …`: prove
`l = r` (of morphisms `M ⟶ N`, `M` a comonoid, `N` a monoid) as two convolution inverses of `t`. -/
syntax (name := convConvolution) &"convolution " &"inverses " &"around " term:max
  (ppLine colGe convCase)+ : diagramConvStep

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

/-- Is `e` an operation of a monoidal left action (`⊙ₗ`, `⊵ₗ`, `⊴ₗ`, `⊙ₗₘ`, `αₗ`, `λₗ`)? -/
def isActionOp (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => n.getPrefix == ``CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct
  | _ => false

/-- A rule of a monoidal block stated with the operations of the self-action of the goal's
category (`MonoidalLeftAction.selfLeftAction`, under which `c ⊙ₗ d` is `c ⊗ d`), restated with
`⊗`, `▷`, `◁`, `⊗ₘ`, `α_`, `λ_`: definitionally the same statement (a type ascription, checked).
When the rule leaves the acting category open, as `ModObj.one_smul X` does for `X : C`, it is
taken to be the category of `X` acting on itself.  A rule over any other action is refused with
`unsupported/action`: a monoidal block cannot read `⊙ₗ`. -/
def selfActionRule (r : TSyntax `diagConvRule) (h : Expr) : TacticM Expr := do
  let ty ← instantiateMVars (← inferType h)
  unless (ty.find? isActionOp).isSome do return h
  -- an open acting category: the category of the module object, acting on itself
  for m in (← getMVars ty) do
    if ← m.isAssigned then continue
    let mty ← instantiateMVars (← m.getType)
    unless mty.isAppOfArity ``CategoryTheory.MonoidalCategory.MonoidalLeftAction 5 do continue
    -- `@MonoidalLeftAction C D [Category C] [Category D] [MonoidalCategory C]`
    let D := mty.getArg! 1
    if D.hasExprMVar then continue
    let st ← saveState
    try
      let self ← mkAppOptM ``CategoryTheory.MonoidalCategory.MonoidalLeftAction #[D, D, none, none, none]
      unless ← isDefEq mty self do throwError "no self-action"
      let inst ← synthInstance (← instantiateMVars self)
      -- a pending instance argument is a synthetic metavariable, which `isDefEq` leaves alone
      m.assign inst
    catch _ => st.restore
  let ty ← instantiateMVars ty
  let isSelf (op : Expr) : Bool :=
    op.getAppArgs.any fun a => (a.find? (·.isConstOf ``CategoryTheory.MonoidalCategory.selfLeftAction)).isSome
  let ty' ← Meta.transform ty (post := fun e => do
    if isActionOp e && isSelf e then
      if let some e' ← unfoldProjInst? e then return .visit e'.headBeta
    return .continue)
  if (ty'.find? isActionOp).isSome then
    fail "unsupported/action" m!"{r} is stated with the operations of a monoidal action \
      (`⊙ₗ`, `⊵ₗ`, `⊴ₗ`, `αₗ`, `λₗ`) that are not the self-action of the goal's category; a \
      monoidal block reads `⊗` only. Over an action, restate the goal with `⊵ₗ`, `⊴ₗ`, `αₗ` (by \
      `show`) to edit it in action mode{indentExpr ty'}"
  unless ← isDefEq ty ty' do
    fail "unsupported/action" m!"{r}: the self-action form of the rule is not definitionally its \
      tensor form{indentExpr ty'}"
  mkExpectedTypeHint h ty'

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
  let h ← selfActionRule r h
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

/-! ## `normalize <profile>` -/

open Diagram.Tactic.Profile (Profile) in
/-- The profile of a conventional `normalize` step (`unsupported/profile` for `internal` or an
unknown name). -/
def convProfile (stx : Syntax) : TacticM Profile := do
  match Diagram.Tactic.Profile.parse ⟨stx⟩ with
  | .ok .internal => throwErrorAt stx "diagram [unsupported/profile]: `internal` is the profile \
      of internal blocks (`diagram internal using P`); a conventional goal is an equation in a \
      Lean category, normalised with one of: \
      {", ".intercalate (Diagram.Tactic.Profile.conventionalProfiles.map (·.name))}"
  | .ok p => pure p
  | .error q => throwErrorAt stx (Diagram.Tactic.Profile.unknownMsg "conventional" q)

open Diagram.Tactic.Profile (Profile) in
/-- Refuse a profile that does not fit the goal: `bicategory` needs 2-cells of a bicategory,
`monoidal` morphisms of a monoidal category, `action` an action goal, and an action goal needs
`action`. -/
def checkProfileFits (stx : Syntax) (p : Profile) (action : Bool) : TacticM Unit := do
  let (l, _) ← goalSides (← getMainGoal)
  let two ← isTwoCell l
  let bad (what : String) : TacticM Unit := throwErrorAt stx
    m!"diagram [unsupported/profile]: `normalize {p.name}` does not apply: {what}"
  if action then
    unless p == .action do bad "the goal is over a monoidal action; use `normalize action`"
  else match p with
    | .action => bad "the goal has no monoidal action"
    | .bicategory => unless two do bad "the goal is not an equation of 2-cells of a bicategory; \
        use `normalize monoidal`"
    | .monoidal => if two then bad "the goal is an equation of 2-cells of a bicategory; use \
        `normalize bicategory`"
    | _ => pure ()

open Diagram.Tactic.Profile (Profile) in
/-- Close the goal by the normal forms of profile `p`. -/
def runNormalizeClose (stx : Syntax) (p : Profile) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  let failed (rel : String) (ex : MessageData) : TacticM Expr := throwErrorAt stx
    m!"diagram [coherence/failed]: the two sides do not have the same normal form in the \
      profile `{p.name}` ({rel})\n{ex}"
  if p == .action then
    try evalTactic (← `(tactic| action_close))
    catch ex => discard <| failed "action coherence" ex.toMessageData
    return
  let pf ← match p with
    | .monoidal | .bicategory => do
      try proveCoherent l r
      catch ex => do
        let planar ← try discard <| proveCoherentModExchange l r; pure true
          catch _ => pure false
        let hint := if planar then m!"They are equal up to interchange of independent layers: \
          use `normalize planar`.\n" else m!""
        failed "equal up to structural isomorphisms" (hint ++ ex.toMessageData)
    | .planar => do
      try proveCoherentModExchange l r
      catch _ =>
        match ← decideLayered l r with
        | .equal pf => pure pf
        | .refuted why | .inconclusive why =>
          failed "structural isomorphisms and interchange of independent layers" why
    | _ => do
      try proveCoherentModExchange l r
      catch ex₀ => do
        try provePermBraid l r
        catch _ =>
          match ← decideBraided l r with
          | .equal pf => pure pf
          | .refuted why | .inconclusive why =>
            match ← decideLayered l r with
            | .refuted _ | .inconclusive _ =>
              failed "planar, or positive braids under far commutation and Yang–Baxter"
                (why ++ m!"\n" ++ ex₀.toMessageData)
            | .equal pf => pure pf
  g.assign pf
  replaceMainGoal []

open Diagram.Tactic.Profile (Profile) in
/-- Rewrite one side to its normal form in profile `p`: the canonical layered display
(`monoidal`, `bicategory`), or the exchange normal form, in which a lower layer never lies
strictly left of the layer above it (`planar`). -/
def runNormalizeSide (stx : Syntax) (p : Profile) (rhs : Bool) : TacticM Unit := withMainContext do
  let e ← sideExpr rhs
  let (new, pf) ← match p with
    | .monoidal | .bicategory =>
      let D ← reify e
      let disp ← glue D.src D.tgt (← D.layers.toList.mapM (·.toExpr))
      pure (disp, ← proveCoherent e disp)
    | .planar => planarNormalize e
    | .braided => braidedNormalize e
    | _ => throwErrorAt stx m!"diagram [unsupported/profile]: `{sideName rhs} normalize \
        {p.name}` is not supported: a side is normalised in the profiles `monoidal`, \
        `bicategory`, `planar` and `braided`; `normalize {p.name}` without a side closes the goal"
  replaceSide rhs new pf

open Diagram.Tactic.Profile (Profile) in
/-- `decide p?`: decide the goal in the free fragment of `planar` (default) or `braided`. -/
def runConvDecide (pstx : Syntax) (action : Bool) : TacticM Unit := withMainContext do
  let p ← if pstx.getNumArgs == 0 then pure Profile.planar else convProfile pstx[0]
  let ref ← if pstx.getNumArgs == 0 then getRef else pure pstx
  let fail' (code : String) (msg : MessageData) : TacticM Unit :=
    throwErrorAt ref m!"diagram [{code}]: {msg}"
  if action then
    return ← fail' "unsupported/decide" m!"`decide` is not available in action mode: equality \
      up to action coherence is not decided; use `normalize action`"
  unless p == .planar || p == .braided do
    return ← fail' "unsupported/decide" m!"`decide {p.name}` is not a decision: `decide` decides \
      the free fragments of `planar` and `braided`; use `normalize {p.name}`"
  let g ← getMainGoal
  let (l, r) ← goalSides g
  let d ← if p == .braided then decideBraided l r else decideLayered l r
  match d with
  | .equal pf => g.assign pf; replaceMainGoal []
  | .refuted why => fail' "decide/refuted" why
  | .inconclusive why => fail' "unsupported/decide" m!"no decision in `{p.name}`: {why}"

/-- `side via (t)`: replace the side by the user-written term `t`.  The side condition
`side = t` is closed by `decide braided` (`decideBraided`); a refutation fails with
`decide/refuted`, an inconclusive answer with `unsupported/decide`, as for `decide braided`. -/
def runVia (rhs : Bool) (t : Term) (action : Bool) : TacticM Unit := withMainContext do
  let e ← sideExpr rhs
  let step := m!"`{sideName rhs} via`"
  if action then
    throwErrorAt t m!"diagram [unsupported/decide]: {step} closes its side condition by \
      `decide braided`, which is not available in action mode"
  let new ← Term.elabTermEnsuringType t (← inferType e)
  Term.synthesizeSyntheticMVarsNoPostponing
  let new ← instantiateMVars new
  if new.hasExprMVar then
    throwErrorAt t m!"diagram [goal/mvars]: the term of {step} contains unassigned \
      metavariables; write the whole picture"
  match ← decideBraided e new with
  | .equal pf => replaceSide rhs new pf
  | .refuted why => throwErrorAt t m!"diagram [decide/refuted]: {step}: the {sideName rhs} is \
      not equal to the term: {why}"
  | .inconclusive why => throwErrorAt t m!"diagram [unsupported/decide]: {step}: no decision \
      in `braided` that the {sideName rhs} equals the term: {why}"

/-- `side normalize action`: rewrite the side to its layered display in action mode (the
display of `action_show`), proved by the reification `Term.denote_toPath`. -/
def runNormalizeSideA (C : Expr) (rhs : Bool) : TacticM Unit := withMainContext do
  let e ← sideExpr rhs
  let R ← Diagram.Tactic.Action.reifyA C e
  let disp ← Diagram.Tactic.Action.mkDisplay R.src R.layers
  let pf ← mkExpectedTypeHint (← R.pathProof e) (← mkEq e disp)
  replaceSide rhs disp pf

/-- Is a side syntax `rhs`? -/
def sideOf (s : Option (TSyntax ``diagSide)) : Bool := isRhs s

/-! ## Action mode -/

section ActionMode

open Diagram.Tactic.Action (ALayer reifyA rwA exchangeA collectA scalarEditA findActingCat?)

/-- The acting category, if the main goal is over a `MonoidalLeftAction`. -/
def actingCat? : TacticM (Option Expr) := do
  return findActingCat? (← instantiateMVars (← (← getMainGoal).getType))

/-- The action layers of a side. -/
def sideLayersA (C : Expr) (rhs : Bool) : TacticM (List ALayer) := do
  return (← reifyA C (← sideExpr rhs)).layers

/-- The `≫`-factors of a pattern. -/
partial def compFactors (e : Expr) : List Expr :=
  if e.isAppOfArity ``CategoryTheory.CategoryStruct.comp 7 then
    compFactors e.appFn!.appArg! ++ compFactors e.appArg!
  else [e]

/-- Resolve a selector against the action layers of a side.  A pattern `(t) #k` matches
consecutive layers factor by factor (`isDefEq`, so `_` is a wildcard). -/
def resolveSelA (cx : Ctx) (C : Expr) (rhs : Bool) (s : TSyntax `diagConvSel) :
    TacticM (Nat × Nat) := withRef s do
  let ls := (← sideLayersA C rhs).toArray
  let n := ls.size
  let range (i j : Nat) : TacticM (Nat × Nat) := do
    unless 1 ≤ i ∧ i ≤ j ∧ j ≤ n do
      fail "select/out-of-range" m!"layer range {i}..{j} out of bounds ({n} layers on \
        {sideName rhs})"
    return (i, j)
  match s with
  | `(diagConvSel| $i:num) => range i.getNat i.getNat
  | `(diagConvSel| $i:num .. $j:num) => range i.getNat j.getNat
  | `(diagConvSel| ($t) $[#$k]?) =>
    let p ← elabTerm (← substGenerators cx t) none (mayPostpone := true)
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let ps := compFactors (← instantiateMVars p)
    let mut ranges : Array (Nat × Nat) := #[]
    for a in [0:n] do
      if a + ps.length > n then break
      let st ← saveState
      let ok ← (ps.zip (List.range ps.length)).allM fun (q, d) => do
        match ls[a + d]? with
        | some ℓ => try isDefEq (← ℓ.toExpr) q catch _ => pure false
        | none => pure false
      st.restore
      if ok then ranges := ranges.push (a + 1, a + ps.length)
    let show_ := ranges.toList.map fun (a, b) => if a == b then s!"{a}" else s!"{a}..{b}"
    let r ← match k, ranges.toList with
      | none, [r] => pure r
      | none, [] => fail "select/no-match" m!"pattern {t} does not occur on {sideName rhs}"
      | none, rs => fail "select/ambiguous" m!"pattern {t} matches {rs.length} times (layers \
          {", ".intercalate show_}); add #k to choose"
      | some k, rs =>
        match rs[k.getNat - 1]? with
        | some r => if k.getNat ≥ 1 then pure r else
            fail "select/out-of-range" m!"pattern {t} has no match #{k.getNat}"
        | none => fail "select/out-of-range" m!"pattern {t} has no match #{k.getNat} \
            ({rs.length} matches on {sideName rhs})"
    -- the chosen match fixes the pattern's metavariables (so `(A ⊴ₗ γ)` leaves no instance of
    -- `γ` pending)
    for (q, d) in ps.zip (List.range ps.length) do
      if let some ℓ := ls[r.1 - 1 + d]? then
        discard <| try isDefEq (← ℓ.toExpr) q catch _ => pure false
    return r
  | _ => throwUnsupportedSyntax

/-- Run the move `move` (on the side expression) and replace the side. -/
def runMoveA (C : Expr) (rhs : Bool) (move : Expr → Expr → TermElabM (Expr × Expr)) :
    TacticM Unit := withMainContext do
  let (new, pf) ← move C (← sideExpr rhs)
  replaceSide rhs new pf

/-- The candidates among `cs` on which `move` succeeds (state restored after each). -/
def succeedingA {α} (C : Expr) (rhs : Bool) (cs : List α)
    (move : α → Expr → Expr → TermElabM (Expr × Expr)) : TacticM (List α) := withMainContext do
  let e ← sideExpr rhs
  cs.filterM fun c => do
    let st ← saveState
    let ok ← try discard <| move c C e; pure true catch _ => pure false
    st.restore
    pure ok

/-- Show ranges `i..j`. -/
def showRanges (rs : List (Nat × Nat)) : String :=
  ", ".intercalate (rs.map fun (a, b) => if a == b then s!"{a}" else s!"{a}..{b}")

/-- Bound on the arrangements of a side that `apply` in action mode visits while exposing an
occurrence by exchanges. -/
def exposeCap : Nat := 512

/-- An occurrence of a rule on an action side that exchanges can expose: the layers it consists
of (0-based, numbered as on the side before the step, sorted), the exchanges `i` (1-based, layers
`i`, `i+1`) that bring it together, in order, and its window `i..j` after them. -/
structure ExposedA where
  /-- The layers of the occurrence, as on the side before the step. -/
  occ : List Nat
  /-- The exchanges exposing it. -/
  path : List Nat
  /-- Its window after the exchanges. -/
  window : Nat × Nat

/-- The occurrences of the rule `h` on a side, in the order in which a breadth-first search over
the exchanges of `action_exchange` exposes them (at most `exposeCap` arrangements). Two windows
are the same occurrence when they consist of the same layers; the first (fewest exchanges) is
kept. -/
def exposeA (C : Expr) (rhs : Bool) (h : Expr) : TacticM (Array ExposedA) := withMainContext do
  let e₀ ← sideExpr rhs
  let n := (← reifyA C e₀).layers.length
  -- Windows have the length of the rule's source when it reifies (`rwA` matches the display of
  -- the window against it), otherwise every length is tried.
  let len? ← do
    let st ← saveState
    let r ← try
        let some (_, l, _) := (← instantiateMVars (← inferType h)).eq? | pure none
        pure (some (← reifyA C (← instantiateMVars l)).layers.length)
      catch _ => pure none
    st.restore
    pure (r.filter (· ≥ 1))
  let swap (ids : List Nat) (i : Nat) : List Nat :=
    (ids.set (i - 1) ids[i]!).set i ids[i - 1]!
  let mut seen : Std.HashSet (List Nat) := {List.range n}
  let mut queue : Array (Expr × List Nat × List Nat) := #[(e₀, List.range n, [])]
  let mut found : Array ExposedA := #[]
  let mut occs : Std.HashSet (List Nat) := {}
  let mut q := 0
  while q < queue.size do
    let (e, ids, path) := queue[q]!
    q := q + 1
    for a in [0:n] do
      for b in [a:n] do
        if let some m := len? then
          if b + 1 - a != m then continue
        let st ← saveState
        let ok ← try discard <| rwA C e (a + 1) (b + 1) h; pure true catch _ => pure false
        st.restore
        if ok then
          let occ := ((ids.drop a).take (b + 1 - a)).mergeSort
          unless occs.contains occ do
            occs := occs.insert occ
            found := found.push { occ, path, window := (a + 1, b + 1) }
    for i in [1:n] do
      let ids' := swap ids i
      if seen.contains ids' || seen.size ≥ exposeCap then continue
      let st ← saveState
      match ← (try some <$> exchangeA C e i catch _ => pure none) with
      | some (e', _) =>
        if (← try pure (← reifyA C e').layers.length catch _ => pure 0) == n then
          seen := seen.insert ids'
          queue := queue.push (e', ids', path ++ [i])
        else st.restore
      | none => st.restore
  return found

/-- `apply` in action mode. -/
def runApplyA (cx : Ctx) (C : Expr) (sel : Selection) (rhs symm : Bool)
    (r : TSyntax `diagConvRule) (s? : Option (TSyntax `diagConvSel)) : TacticM Unit :=
    withMainContext do
  let range? ← match s? with
    | some s => some <$> resolveSelA cx C rhs s
    | none => pure <| match sel with
      | some (side, i, j) => if side == rhs then some (i, j) else none
      | none => none
  let h ← elabBlockRule cx r symm
  Term.synthesizeSyntheticMVars (postpone := .yes)
  let what := if symm then "target" else "source"
  let (i, j) ← match range? with
    | some r => pure r
    | none =>
      -- Without a selector: the unique occurrence that exchanges of independent layers can
      -- expose, brought together by those exchanges first (as monoidal `apply`).
      match (← exposeA C rhs h).toList with
      | [o] =>
        for i in o.path do
          withCode "select/no-match" m!"layers {i}..{i+1} are not independent" <|
            runMoveA C rhs fun C e => exchangeA C e i
        pure o.window
      | [] => fail "select/no-match" m!"no layers of {sideName rhs} match the {what} of {r}"
      | os => fail "select/ambiguous" m!"the {what} of {r} matches {os.length} times (layers \
          {", ".intercalate (os.map (showOcc ·.occ))}); add `at s` to choose"
  withCode "select/no-match" m!"layers {i}..{j} do not match the {what} of {r}" <|
    runMoveA C rhs fun C e => rwA C e i j h

/-- `exchange at s` in action mode. -/
def runExchangeA (cx : Ctx) (C : Expr) (sel : Selection) (rhs : Bool)
    (s? : Option (TSyntax `diagConvSel)) : TacticM Unit := withMainContext do
  let n := (← sideLayersA C rhs).length
  let (i, j) ← match s?, sel with
    | some s, _ =>
      let (i, j) ← resolveSelA cx C rhs s
      if i == j then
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
  withCode "select/no-match" m!"layers {i}..{j} are not independent" <|
    runMoveA C rhs fun C e => exchangeA C e i

/-- `exchange f… past s`. -/
def runExchangePast (cx : Ctx) (C : Expr) (rhs : Bool) (fs : Array Ident)
    (s : TSyntax `diagConvSel) : TacticM Unit := withMainContext do
  let (k, k') ← resolveSelA cx C rhs s
  unless k == k' do
    throwErrorAt s "diagram [select/no-match]: `exchange … past` selects one layer, not \
      layers {k}..{k'}"
  let ls := (← sideLayersA C rhs).toArray
  let ms ← fs.mapM fun f => do instantiateMVars (← elabTerm f none)
  let mentions (q : Nat) : Bool :=
    match ls[q - 1]?.map (·.core) with
    | some (Diagram.Tactic.Action.Core.scalar φ _) => ms.all fun m => (φ.find? (· == m)).isSome
    | _ => false
  let nbrs := ([k - 1, k + 1].filter fun q => 1 ≤ q ∧ q ≤ ls.size ∧ q != k).filter mentions
  let names := " ".intercalate (fs.toList.map (·.getId.toString))
  -- keep the neighbours that can actually be exchanged with layer `k`
  let nbrs' ← succeedingA C rhs nbrs fun q C e => exchangeA C e (min k q)
  let nbrs := if nbrs'.isEmpty then nbrs else nbrs'
  let q ← match nbrs with
    | [q] => pure q
    | [] => fail "select/no-match" m!"no scalar layer next to layer {k} mentions {names}"
    | _ => fail "select/ambiguous" m!"both neighbours of layer {k} are scalars mentioning \
        {names}; use `exchange at i..i+1`"
  let i := min k q
  withCode "select/no-match" m!"layers {i}..{i+1} are not independent" <|
    runMoveA C rhs fun C e => exchangeA C e i

/-- The number of occurrences of `m` in `e`. -/
partial def countOcc (m e : Expr) : Nat :=
  if e == m then 1 else match e with
    | .app f a => countOcc m f + countOcc m a
    | .lam _ t b _ | .forallE _ t b _ => countOcc m t + countOcc m b
    | .letE _ t v b _ => countOcc m t + countOcc m v + countOcc m b
    | .mdata _ b | .proj _ _ b => countOcc m b
    | _ => 0

/-- `collect scalars f… (at s)?`: the unique maximal collectable range, among those whose
scalars contain the named morphisms (each as often as it is named), if any are named. -/
def runCollect (cx : Ctx) (C : Expr) (rhs : Bool) (fs : Array Ident)
    (s? : Option (TSyntax `diagConvSel)) : TacticM Unit := withMainContext do
  let (i, j) ← match s? with
    | some s => resolveSelA cx C rhs s
    | none =>
      let ls := (← sideLayersA C rhs).toArray
      let n := ls.size
      let ws := (List.range n).flatMap fun a =>
        (List.range (n - a)).filterMap fun d => if d ≥ 1 then some (a + 1, a + 1 + d) else none
      let ms ← fs.mapM fun f => do instantiateMVars (← elabTerm f none)
      -- the named morphisms, with multiplicity, in the scalars of `i..j`
      let carries (w : Nat × Nat) : Bool :=
        let φs := ((List.range n).filter fun q => w.1 ≤ q + 1 ∧ q + 1 ≤ w.2).filterMap fun q =>
          match ls[q]?.map (·.core) with
          | some (Diagram.Tactic.Action.Core.scalar φ _) => some φ
          | _ => none
        ms.all fun m => φs.foldl (· + countOcc m ·) 0 ≥ ms.toList.count m
      let ws := if fs.isEmpty then ws else ws.filter carries
      let ok ← succeedingA C rhs ws (fun (i, j) C e => collectA C e i j)
      let chosen :=
        ok.filter fun (i, j) => !ok.any fun (i', j') => i' ≤ i ∧ j ≤ j' ∧ (i', j') != (i, j)
      let names := " ".intercalate (fs.toList.map (·.getId.toString))
      match chosen with
      | [w] => pure w
      | [] =>
        if fs.isEmpty then
          fail "select/no-match" m!"no two adjacent layers of {sideName rhs} are collectable \
            scalars"
        else
          fail "select/no-match" m!"no collectable range of scalars of {sideName rhs} carries \
            {names}"
      | ws => fail "select/ambiguous" m!"{ws.length} ranges of scalars can be collected \
          (layers {showRanges ws}); add `at s` to choose"
  withCode "select/no-match" m!"layers {i}..{j} cannot be collected into one scalar" <|
    runMoveA C rhs fun C e => collectA C e i j

/-- The scalar layers of a side (1-based), or the one selected by `s`. -/
def scalarLayers (cx : Ctx) (C : Expr) (rhs : Bool) (s? : Option (TSyntax `diagConvSel)) :
    TacticM (List Nat) := do
  let ls := (← sideLayersA C rhs).toArray
  let cands := (List.range ls.size).filterMap fun q =>
    match ls[q]?.map (·.core) with | some (Diagram.Tactic.Action.Core.scalar ..) => some (q + 1) | _ => none
  match s? with
  | none => return cands
  | some s =>
    let (k, k') ← resolveSelA cx C rhs s
    unless k == k' ∧ cands.contains k do
      throwErrorAt s "diagram [select/no-match]: layer {k} is not a scalar `φ ⊵ₗ d`"
    return [k]

/-- `apply r under action`.  Without a selector, when no single scalar contains the source of
`r` (target with `←`), the scalars it spans are collected first: the least range of layers
whose `collect scalars` gives a scalar that contains it.  With `at i..j` (`i < j`), that range
is collected. -/
def runApplyUnder (cx : Ctx) (C : Expr) (rhs symm : Bool) (r : TSyntax `diagConvRule)
    (s? : Option (TSyntax `diagConvSel)) : TacticM Unit := withMainContext do
  let h ← elabBlockRule cx r symm
  Term.synthesizeSyntheticMVars (postpone := .yes)
  let edit (k : Nat) (C e : Expr) : TermElabM (Expr × Expr) :=
    scalarEditA C e k fun φ => do
      let (φ', pf, _) ← rewriteAuto φ h
      pure (φ', pf)
  -- collect `i..j`, then edit the collected scalar (layer `i`)
  let collectEdit (w : Nat × Nat) (C e : Expr) : TermElabM (Expr × Expr) := do
    let (e₁, p₁) ← collectA C e w.1 w.2
    let (e₂, p₂) ← edit w.1 C e₁
    return (e₂, ← mkEqTrans p₁ p₂)
  let what := if symm then "target" else "source"
  let range? ← match s? with
    | some s => do
      let (i, j) ← resolveSelA cx C rhs s
      pure (if i < j then some (i, j) else none)
    | none => pure none
  if let some w := range? then
    withCode "select/no-match" m!"layers {w.1}..{w.2} cannot be collected into one scalar \
        containing the {what} of {r}" <|
      runMoveA C rhs (collectEdit w)
    Term.synthesizeSyntheticMVarsNoPostponing
    return
  let ks ← scalarLayers cx C rhs s?
  match ← succeedingA C rhs ks edit with
  | [k] => runMoveA C rhs (edit k)
  | [] =>
    if s?.isSome then
      fail "select/no-match" m!"no scalar of {sideName rhs} contains the {what} of {r}"
    -- the least ranges whose collected scalar contains the source
    let n := (← sideLayersA C rhs).length
    let ws := (List.range n).flatMap fun a =>
      (List.range (n - a)).filterMap fun d => if d ≥ 1 then some (a + 1, a + 1 + d) else none
    let ok ← succeedingA C rhs ws collectEdit
    let least := ok.filter fun (i, j) =>
      !ok.any fun (i', j') => i ≤ i' ∧ j' ≤ j ∧ (i', j') != (i, j)
    match least with
    | [w] => runMoveA C rhs (collectEdit w)
    | [] => fail "select/no-match" m!"no scalar of {sideName rhs} contains the {what} of {r}"
    | ws => fail "select/ambiguous" m!"the {what} of {r} occurs in {ws.length} ranges of \
        scalars (layers {showRanges ws}); add `at s` to choose"
  | ks => fail "select/ambiguous" m!"the {what} of {r} occurs in {ks.length} scalars \
      (layers {showRanges (ks.map fun k => (k, k))}); add `at s` to choose"
  Term.synthesizeSyntheticMVarsNoPostponing

/-- `exchange under action`. -/
def runExchangeUnder (cx : Ctx) (C : Expr) (rhs : Bool) (s? : Option (TSyntax `diagConvSel)) :
    TacticM Unit := withMainContext do
  let ks ← scalarLayers cx C rhs s?
  let ls := (← sideLayersA C rhs).toArray
  let mut cands : List (Nat × Nat) := []
  for k in ks do
    if let some (Diagram.Tactic.Action.Core.scalar φ _) := ls[k - 1]?.map (·.core) then
      let n ← try pure (← reify φ).layers.size catch _ => pure 0
      cands := cands ++ (List.range (n - 1)).map fun i => (k, i + 1)
  let edit (c : Nat × Nat) (C e : Expr) : TermElabM (Expr × Expr) :=
    scalarEditA C e c.1 fun φ => exchangeLayers φ c.2
  match ← succeedingA C rhs cands edit with
  | [c] => runMoveA C rhs (edit c)
  | [] => fail "select/no-match" m!"no two adjacent layers inside a scalar of {sideName rhs} are \
      independent"
  | cs => fail "select/ambiguous" m!"{cs.length} exchanges inside scalars of {sideName rhs} \
      (scalar layer, inner layer: {cs}); add `at s` to choose the scalar"

/-- `close` in action mode. -/
def runCloseA : TacticM Unit := withMainContext do
  let st ← saveState
  try evalTactic (← `(tactic| action_close)) catch ex => do
    st.restore
    -- Scalars that differ only by interchange inside them: make the left one the right one
    -- (`scalarEditA` with `proveCoherentModExchange`), then close again.
    let some C ← actingCat? | throw ex
    let attempt : TacticM Bool := do
      let (l, r) ← goalSides (← getMainGoal)
      let RL ← Diagram.Tactic.Action.reifyA C l
      let RR ← Diagram.Tactic.Action.reifyA C r
      unless RL.layers.length == RR.layers.length do return false
      let mut changed := false
      for (q, (a, b)) in (List.range RL.layers.length).zip (RL.layers.zip RR.layers) do
        if let (.scalar φ _, .scalar ψ _) := (a.core, b.core) then
          if ← withReducible <| isDefEq φ ψ then continue
          runMoveA C false fun C e =>
            Diagram.Tactic.Action.scalarEditA C e (q + 1) fun φ' => do
              pure (ψ, ← proveCoherentModExchange φ' ψ)
          changed := true
      if !changed then return false
      evalTactic (← `(tactic| action_close))
      return true
    let ok ← try attempt catch _ => pure false
    unless ok do
      st.restore
      withCode "coherence/failed" m!"the two sides are not equal up to coherence of the action"
        (throw ex)

/-- Reject an action-only command in a monoidal block. -/
def actionOnly {α} (what : String) : TacticM α :=
  fail "unsupported/action" m!"`{what}` is not supported in monoidal mode yet"

end ActionMode

/-! ## Insertions, `reassociate`, `whisker` -/

/-- Elaborate a layer pattern `t` of a step (generators of the template named by their names). -/
def elabLayerPattern (cx : Ctx) (t : Term) : TacticM Expr := do
  let p ← elabTerm (← substGenerators cx t) none (mayPostpone := true)
  Term.synthesizeSyntheticMVars (postpone := .yes)
  instantiateMVars p

/-- The unique layer of a side whose atom or displayed factor is `t` (as `insertNear` finds it):
the side's diagram, the layer (0-based) and the elaborated `t`. -/
def namedLayer (cx : Ctx) (rhs : Bool) (t : Term) : TacticM (LDiagram × Nat × Expr) :=
    withRef t do
  let D ← reify (← sideExpr rhs)
  let p ← elabLayerPattern cx t
  let mut hits : Array Nat := #[]
  for k in [0:D.layers.size] do
    let ℓ := D.layers[k]!
    let ok ← withReducible <| withNewMCtxDepth do
      pure ((← isDefEq ℓ.atom p) || (← isDefEq (← ℓ.toExpr) p))
    if ok then hits := hits.push k
  match hits.toList with
  | [k] => return (D, k, p)
  | [] => fail "select/no-match" m!"pattern {t} does not occur on {sideName rhs}"
  | ks => fail "select/ambiguous" m!"pattern {t} matches {ks.length} times (layers \
      {", ".intercalate (ks.map (toString <| · + 1))}); name the layer with its whiskering"

/-- `insert ←? r above/below (t)`: `insertNear`, after checking that the source of `r` (target
with `←`) has no layers. -/
def runInsert (cx : Ctx) (rhs symm below : Bool) (r : TSyntax `diagConvRule) (t : Term) :
    TacticM Unit := withMainContext do
  let (D, k, p) ← namedLayer cx rhs t
  let h ← elabBlockRule cx r symm
  Term.synthesizeSyntheticMVars (postpone := .yes)
  let h ← selfActionRule r h
  let what := if symm then "target" else "source"
  if let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq? then
    let n ← try pure (← reifyPattern l).size catch _ => pure 0
    if n > 0 then
      fail "select/no-match" m!"the {what} of {r} has {n} layers; `insert` inserts a rule whose \
        {what} is structural (use `apply` to rewrite layers){indentExpr l}"
  let where_ := if below then "below" else "above"
  let (new, pf) ← withCode "select/no-match"
      m!"the {if symm then "source" else "target"} of {r} does not fit {where_} layer {k + 1}\
        {indentExpr D.layers[k]!.atom}"
    (insertNear (← sideExpr rhs) p h below)
  Term.synthesizeSyntheticMVarsNoPostponing
  replaceSide rhs new pf

/-- `insert_unit above/below (t) #k?`: the insertion rules of the template's laws with an empty
side (`Diagram.Tactic.Template.insertionsAt`) that fit on the inputs (outputs) of the layer `t`,
in the registry's order; the unique one, or the `k`-th. -/
def runInsertUnit (cx : Ctx) (rhs below : Bool) (t : Term) (k? : Option (TSyntax `num)) :
    TacticM Unit := withMainContext do
  let (D, k, _) ← namedLayer cx rhs t
  let ℓ := D.layers[k]!
  let cut := if below then k + 1 else k
  let span := if below then ℓ.tgt.length else ℓ.src.length
  let e ← sideExpr rhs
  let rs ← Diagram.Tactic.Template.insertionsAt e cut
  -- a law is the template's own or inherited one when it has the same original declaration
  let key (l : Law) : Name := if l.source.isAnonymous then l.decl else l.source
  let keys := cx.T.laws.map key
  let allLaws := (allTemplates (← getEnv)).flatMap (·.laws)
  let cands := rs.toList.filter fun r =>
    r.kind == "law" && (allLaws.any fun l => l.decl == r.decl && keys.contains (key l)) &&
      ℓ.pos ≤ r.left && r.left + r.width ≤ ℓ.pos + span
  let where_ := if below then "below" else "above"
  let line (r : Diagram.Tactic.Template.InsertionRule) : String :=
    s!"{sideName rhs} insert {if r.symm then "← " else ""}({r.text}) {where_} ({(t.raw.reprint.getD "t").trimAscii.toString})  -- inserts {r.display}"
  let r ← match cands, k? with
    | [r], none => pure r
    | [], _ => fail "select/no-match" m!"`{cx.T.name}` has no unit law that fits {where_} layer \
        {k + 1}{indentExpr ℓ.atom}"
    | rs, none => fail "select/ambiguous" m!"{rs.length} unit laws fit {where_} layer {k + 1}; \
        add #k to choose:{indentD (MessageData.joinSep ((rs.zip (List.range rs.length)).map
          fun (r, i) => m!"#{i + 1}: {line r}") Format.line)}"
    | rs, some n =>
      match rs[n.getNat - 1]? with
      | some r => if n.getNat ≥ 1 then pure r else
          throwErrorAt n "diagram [select/out-of-range]: no unit law #{n.getNat}"
      | none => throwErrorAt n "diagram [select/out-of-range]: no unit law #{n.getNat} \
          ({rs.length} fit {where_} layer {k + 1})"
  let stx ← match Parser.runParserCategory (← getEnv) `term r.text with
    | .ok s => pure s
    | .error err => fail "unsupported/syntax" m!"cannot read the unit law {r.text}: {err}"
  let h ← elabRule ⟨stx⟩ r.symm
  let (new, pf) ← withCode "select/no-match" m!"the unit law {r.text} does not fit {where_} \
      layer {k + 1}" (insertAt e cut h (some r.left))
  Term.synthesizeSyntheticMVarsNoPostponing
  replaceSide rhs new pf

/-- `reassociate`: the side's canonical layered display. -/
def runReassociate (stx : Syntax) (C? : Option Expr) (rhs action : Bool) : TacticM Unit := do
  match C? with
  | some C => runNormalizeSideA C rhs
  | none =>
    if action then
      fail "unsupported/action" m!"`reassociate action` is not supported in monoidal mode yet"
    let two ← isTwoCell (← withMainContext (sideExpr rhs))
    runNormalizeSide stx (if two then .bicategory else .monoidal) rhs

/-- The object `X₁ ⊗ (X₂ ⊗ ⋯)` of a list of wires of the category of `like` (`𝟙_` if empty). -/
def tensorOfWires (like : Expr) : List Expr → MetaM Expr
  | [] => do
    let C ← inferType like
    mkAppOptM ``CategoryTheory.MonoidalCategoryStruct.tensorUnit #[C, none, none]
  | [w] => pure w
  | w :: ws => do
    let rest ← tensorOfWires like ws
    mkAppM ``CategoryTheory.MonoidalCategoryStruct.tensorObj #[w, rest]

/-- `whisker`: the strands `L` on the left and `R` on the right of every layer of both sides are
removed.  With `l = glue (L ◁ l₀ ▷ R)` and `r = glue (L ◁ r₀ ▷ R)` (by coherence), the goal
becomes `l₀ = r₀`, and `l = r` follows by congruence. -/
def runWhisker : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  if ← isTwoCell l then
    fail "unsupported/whisker" m!"`whisker` is not supported for 2-cells of a bicategory yet"
  let Dl ← reify l
  let Dr ← reify r
  let ls := Dl.layers.toList ++ Dr.layers.toList
  if ls.isEmpty then
    fail "select/no-match" m!"both sides are structural; there is nothing to whisker (use `close`)"
  let srcW ← wiresOf Dl.src
  let tgtW ← wiresOf Dl.tgt
  let s := ((ls.map (·.left.length)).min?.getD srcW.length)
  let t := ((ls.map (·.right.length)).min?.getD 0)
  let t := min t (srcW.length - s)
  if s == 0 && t == 0 then
    fail "select/no-match" m!"no strand passes on the left or on the right of every layer of \
      both sides"
  let L := srcW.take s
  let R := srcW.drop (srcW.length - t)
  unless tgtW.length ≥ s + t do
    fail "select/no-match" m!"the outer strands do not reach the target"
  let inner (D : LDiagram) : MetaM (List Expr) := D.layers.toList.mapM fun ℓ =>
    wrap (ℓ.left.drop s) ℓ.atom (ℓ.right.take (ℓ.right.length - t))
  let X ← tensorOfWires Dl.src ((srcW.drop s).take (srcW.length - s - t))
  let Y ← tensorOfWires Dl.src ((tgtW.drop s).take (tgtW.length - s - t))
  let l₀ ← glue X Y (← inner Dl)
  let r₀ ← glue X Y (← inner Dr)
  let F ← withLocalDeclD `x (← inferType l₀) fun x => do
    mkLambdaFVars #[x] (← glue Dl.src Dl.tgt [← wrap L x R])
  let lW := F.beta #[l₀]
  let rW := F.beta #[r₀]
  let p₁ ← withCode "coherence/failed" m!"the left side is not its outer strands whiskering the \
    rest" (proveCoherent l lW)
  let p₂ ← withCode "coherence/failed" m!"the right side is not its outer strands whiskering the \
    rest" (proveCoherent r rW)
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq l₀ r₀) (← g.getTag)
  let mid ← mkCongrArg F m
  g.assign (← mkEqTrans p₁ (← mkEqTrans mid (← mkEqSymm p₂)))
  replaceMainGoal [m.mvarId!]

/-- The step kinds elaborated by the block itself; any other kind is an extension step. -/
def builtinSteps : List SyntaxNodeKind :=
  [``convSelect, ``convApply, ``convExchange, ``convSlide, ``convExchangePast, ``convCollect,
   ``convApplyUnder, ``convExchangeUnder, ``convClose, ``convNormalize, ``convDecide, ``convVia,
   ``convInsert, ``convInsertUnit, ``convFold, ``convReassociate, ``convWhisker, ``convFocus,
   ``convSlice, ``convConvolution]

/-- Is `s` the keyword `w` (an atom, or the node of a non-reserved keyword)? -/
def isWord (s : Syntax) (w : String) : Bool :=
  s.getAtomVal == w || (s.getNumArgs == 1 && s[0].getAtomVal == w)

/-- The steps that close the goal (and so end a block). -/
def isTerminal (st : TSyntax `diagramConvStep) : Bool :=
  let k := st.raw.getKind
  k == ``convClose || k == ``convDecide || k == ``convConvolution ||
    (k == ``convNormalize && st.raw[0].getNumArgs == 0)

/-- The step kinds whose first argument is an optional side. -/
def sidedSteps : List SyntaxNodeKind :=
  [``convSelect, ``convApply, ``convExchange, ``convSlide, ``convExchangePast, ``convCollect,
   ``convApplyUnder, ``convExchangeUnder, ``convNormalize, ``convVia, ``convInsert,
   ``convInsertUnit, ``convFold, ``convReassociate, ``convFocus, ``convSlice]

/-- The template and context of a block header `diagram conventional using t args…`. -/
def blockCtx (t : Ident) (args : Array Term) : TacticM Ctx := do
  let env ← getEnv
  let some T := resolveTemplate? env (← getCurrNamespace) (← getOpenDecls) t.getId
    | throwErrorAt t "diagram [select/no-match]: `{t.getId}` is not a registered template"
  unless T.mode == .conventional do
    throwErrorAt t "diagram [unsupported/internal]: `{T.name}` is an internal template; use \
      `diagram internal using`"
  return { T, args }

mutual

/-- Run the steps of a block (or of a `case` of `convolution inverses`) on the main goal, from
the empty selection.  The last step must be a terminal. -/
partial def runBlockSteps (cx : Ctx) (steps : Array (TSyntax `diagramConvStep)) :
    TacticM Unit := do
  let some last := steps.back? | throwUnsupportedSyntax
  unless isTerminal last do
    throwErrorAt last "diagram [unsupported/open-block]: a conventional block ends with `close`, \
      `normalize <profile>`, `decide` or `convolution inverses`"
  let mut sel : Selection := none
  let C? ← actingCat?
  for st in steps do
    sel ← evalStep cx C? sel st (st == last)

/-- `side focus s => steps` (`slice := false`) and `side slice s => steps`: the layers `i..j` of
`s`, with their whiskering (`focus`) or without the strands they share on the left and right
(`slice`), as a morphism `w`; the nested steps edit `w` to `w'` on the auxiliary goal
`w = ?w'`, and `w = w'` rewrites the layers (`rewriteBlock`, as `diagram_rw side [h] at i j`). -/
partial def runFocus (cx : Ctx) (sel : Selection) (rhs slice : Bool) (s : TSyntax `diagConvSel)
    (steps : Array (TSyntax `diagramConvStep)) : TacticM Unit := withMainContext do
  let what := if slice then "slice" else "focus"
  let _ := sel
  let (i, j) ← resolveSel cx rhs s
  for st in steps do
    if isTerminal st || st.raw.getKind == ``convWhisker then
      throwErrorAt st "diagram [unsupported/open-block]: the steps of `{what}` edit the selected \
        layers and end with the last one; `close`, `normalize p`, `decide`, `whisker` and \
        `convolution inverses` act on the whole goal"
    if sidedSteps.contains st.raw.getKind && st.raw[0].getNumArgs != 0 && isRhs (some ⟨st.raw[0][0]⟩) then
      throwErrorAt st "diagram [unsupported/{what}]: the steps of `{what}` edit the selected \
        layers; write them without a side (or with `lhs`)"
  let e ← sideExpr rhs
  let D ← reify e
  let (_, block, _) ← splitBlock D i j
  let (sL, sR) := if slice then
      ((block.map (·.left.length)).min?.getD 0, (block.map (·.right.length)).min?.getD 0)
    else (0, 0)
  let inner ← block.mapM fun ℓ =>
    wrap (ℓ.left.drop sL) ℓ.atom (ℓ.right.take (ℓ.right.length - sR))
  let (X, _) ← homEnds inner.head!
  let (_, Y) ← homEnds inner.getLast!
  let w ← glue X Y inner
  let w' ← mkFreshExprMVar (← inferType w)
  let a ← mkFreshExprSyntheticOpaqueMVar (← mkEq w w')
  let saved ← getGoals
  setGoals [a.mvarId!]
  let mut sel' : Selection := none
  for st in steps do
    sel' ← evalStep cx none sel' st false
  let [m] ← getGoals | throwError "diagram [unsupported/{what}]: the steps of `{what}` must \
    leave one goal"
  let (wn, _) ← goalSides m
  unless ← isDefEq w' wn do throwError "diagram [unsupported/{what}]: the focused goal changed"
  m.assign (← mkEqRefl wn)
  setGoals saved
  let h ← instantiateMVars a
  let (new, pf) ← withCode "select/no-match" m!"the edited layers {i}..{j} do not fit back"
    (rewriteBlock e i j h)
  replaceSide rhs new pf

/-- `convolution inverses around t` with its cases: `refine conv_eq_of_inverses t ?left ?right`
(as `diagram_convolution around t`), then each case's steps as a block on its goal. -/
partial def runConvolution (cx : Ctx) (t : Term) (cases : Array Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let rest ← getGoals
  let gs ← withCode "unsupported/convolution" m!"`convolution inverses around {t}` needs an \
      equation `l = r` of morphisms `M ⟶ N` with `[ComonObj M]` and `[MonObj N]`, and \
      `{t} : M ⟶ N`" do
    setGoals [g]
    evalTactic (← `(tactic| refine Diagram.Conventional.conv_eq_of_inverses $t ?left ?right))
    getGoals
  -- the holes, in order (their tags carry the quotation's macro scopes)
  let [gl, gr] := gs | throwError "diagram [unsupported/convolution]: `convolution inverses` \
    expects the two goals `left` and `right`"
  gl.setTag `left
  gr.setTag `right
  let todo : List (Name × MVarId) := [(`left, gl), (`right, gr)]
  let mut seen : NameSet := {}
  for c in cases do
    -- the case node, possibly inside the group of `(ppLine colGe convCase)+`
    let c := if c.getNumArgs == 4 then c else c[0]
    let n : Ident := ⟨c[1]⟩
    let steps : Array (TSyntax `diagramConvStep) := c[3].getArgs.map (⟨·⟩)
    unless n.getId == `left || n.getId == `right do
      throwErrorAt n "diagram [select/no-match]: `convolution inverses` has the cases `left` and \
        `right`, not `{n.getId}`"
    if seen.contains n.getId then
      throwErrorAt n "diagram [decode/duplicate-name]: case `{n.getId}` is given twice"
    seen := seen.insert n.getId
    let some (_, m) := todo.find? (·.1 == n.getId) | throwErrorAt n "diagram [select/no-match]: \
      no goal `{n.getId}`"
    setGoals [m]
    withRef c <| runBlockSteps cx steps
    unless (← getGoals).isEmpty do
      throwErrorAt c "diagram [unsupported/open-block]: case `{n.getId}` leaves goals"
  for n in [`left, `right] do
    unless seen.contains n do
      throwError "diagram [unsupported/open-block]: case `{n}` of `convolution inverses` is missing"
  setGoals (rest.filter (· != g))

/-- Elaborate one step `st` of a block on the main goal, given the selection so far; returns the
selection after it.  `isLast` says whether `st` is the block's last step (`close`, `decide` and
`normalize p` without a side must be).  The diagram editor runs a single candidate step through
this function to check it (`Diagram.Widget`, the marker inside a block).  `C?` is the acting
category of an action block (`actingCat?` on the block's goal). -/
partial def evalStep (cx : Ctx) (C? : Option Expr) (sel : Selection)
    (st : TSyntax `diagramConvStep) (isLast : Bool) : TacticM Selection := withRef st do
  let k := st.raw.getKind
  unless builtinSteps.contains k do
    if (tacticElabAttribute.getEntries (← getEnv) k).isEmpty then throwUnsupportedSyntax
    let gs ← getGoals
    evalTactic st
    unless (← getGoals) == gs do
      throwError "diagram [unsupported/syntax]: an extension step must leave the goal unchanged"
    return sel
  let side? : Option (TSyntax ``diagSide) :=
    if st.raw[0].getNumArgs == 0 then none else some ⟨st.raw[0][0]⟩
  let optSel (n : Syntax) : Option (TSyntax `diagConvSel) :=
    if n.getNumArgs == 0 then none else some ⟨n[1]⟩
  let rhs := sideOf side?
  if k == ``convDecide then
    unless isLast do
      throwError "diagram [unsupported/open-block]: `decide` closes the goal, so it must be \
        the last step"
    runConvDecide st.raw[1] C?.isSome
    return none
  if k == ``convVia then
    runVia rhs ⟨st.raw[3]⟩ C?.isSome
    return none
  if k == ``convNormalize then
    let p ← convProfile st.raw[2]
    checkProfileFits st.raw[2] p C?.isSome
    if side?.isNone then
      unless isLast do
        throwError "diagram [unsupported/open-block]: `normalize {p.name}` without a side \
          closes the goal, so it must be the last step"
      runNormalizeClose st.raw[2] p
    else
      if let some C := C? then runNormalizeSideA C rhs
      else runNormalizeSide st.raw[2] p rhs
    return none
  if k == ``convConvolution then
    unless isLast do
      throwError "diagram [unsupported/open-block]: `convolution inverses` closes the goal by its \
        cases, so it must be the last step"
    runConvolution cx ⟨st.raw[3]⟩ st.raw[4].getArgs
    return none
  if k == ``convFold then
    -- `fold r` is `apply ← r`, `fold ← r` is `apply r`
    let symm := st.raw[2].getNumArgs == 0
    let r : TSyntax `diagConvRule := ⟨st.raw[3]⟩
    let k? : Option (TSyntax `num) := if st.raw[4].getNumArgs == 0 then none else some ⟨st.raw[4][1]⟩
    match C? with
    | some C =>
      if let some k := k? then
        throwErrorAt k "diagram [unsupported/occurrence]: `#k` is not supported in action mode; \
          use a pattern selector `at (t) #k`"
      runApplyA cx C sel rhs symm r (optSel st.raw[5])
    | none => runApply cx sel rhs symm r k? (optSel st.raw[5])
    return none
  if k == ``convReassociate then
    runReassociate st C? rhs (st.raw[2].getNumArgs != 0)
    return none
  if k == ``convInsert || k == ``convInsertUnit || k == ``convWhisker || k == ``convFocus ||
      k == ``convSlice then
    if C?.isSome then
      let what := if k == ``convInsert then "insert" else if k == ``convInsertUnit then
        "insert_unit" else if k == ``convWhisker then "whisker" else if k == ``convFocus then
        "focus" else "slice"
      fail s!"unsupported/{what}" m!"`{what}` is not supported in action mode yet"
    if k == ``convInsert then
      let below := isWord st.raw[4] "below"
      runInsert cx rhs (st.raw[2].getNumArgs != 0) below ⟨st.raw[3]⟩ ⟨st.raw[6]⟩
    else if k == ``convInsertUnit then
      let below := isWord st.raw[2] "below"
      let k? : Option (TSyntax `num) :=
        if st.raw[6].getNumArgs == 0 then none else some ⟨st.raw[6][1]⟩
      runInsertUnit cx rhs below ⟨st.raw[4]⟩ k?
    else if k == ``convWhisker then
      runWhisker
    else
      runFocus cx sel rhs (k == ``convSlice) ⟨st.raw[2]⟩ (st.raw[4].getArgs.map (⟨·⟩))
    return none
  if k == ``convApplyUnder || k == ``convExchangeUnder || k == ``convExchangePast ||
      k == ``convCollect then
    let some C := C? | actionOnly <|
      if k == ``convApplyUnder then "apply … under action"
      else if k == ``convExchangeUnder then "exchange under action"
      else if k == ``convExchangePast then "exchange … past" else "collect scalars"
    if k == ``convApplyUnder then
      runApplyUnder cx C rhs (st.raw[2].getNumArgs != 0) ⟨st.raw[3]⟩ (optSel st.raw[6])
    else if k == ``convExchangeUnder then
      runExchangeUnder cx C rhs (optSel st.raw[4])
    else if k == ``convExchangePast then
      let ids : Array Ident := st.raw[2].getArgs.map (⟨·⟩)
      unless ids.size ≥ 2 && ids.back!.getId == `past do
        throwErrorAt st "diagram [unsupported/syntax]: expected `exchange f… past s`"
      runExchangePast cx C rhs ids.pop ⟨st.raw[3]⟩
    else
      runCollect cx C rhs (st.raw[3].getArgs.map (⟨·⟩)) (optSel st.raw[4])
    return none
  match C? with
  | some C =>
    match st with
    | `(diagramConvStep| $[$side]? select $s) =>
      let rhs := sideOf side
      let (i, j) ← withMainContext (resolveSelA cx C rhs s)
      pure (some (rhs, i, j))
    | `(diagramConvStep| $[$side]? apply $[←%$rev]? $r $[#$k]? $[at $s]?) =>
      if let some k := k then
        throwErrorAt k "diagram [unsupported/occurrence]: `#k` is not supported in action mode; use a pattern selector `at (t) #k`"
      runApplyA cx C sel (sideOf side) rev.isSome r s
      pure none
    | `(diagramConvStep| $[$side]? exchange $[at $s]?) =>
      runExchangeA cx C sel (sideOf side) s
      pure none
    | `(diagramConvStep| $[$_side]? slide $_fs* at $_s) =>
      fail "unsupported/slide" m!"`slide` is not supported in action mode yet"
    | `(diagramConvStep| close) =>
      unless isLast do
        throwError "diagram [unsupported/open-block]: `close` must be the last step"
      runCloseA
      pure none
    | _ => throwUnsupportedSyntax
  | none =>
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
      unless isLast do
        throwError "diagram [unsupported/open-block]: `close` must be the last step"
      runClose
      pure none
    | _ => throwUnsupportedSyntax

end

/-- Elaborate a conventional block. -/
@[tactic diagramConventional] def evalDiagramConventional : Tactic := fun stx => withMainContext do
    let t : Ident := ⟨stx[3]⟩
    let args : Array Term := stx[4].getArgs.map (⟨·⟩)
    let steps : Array (TSyntax `diagramConvStep) := stx[5].getArgs.map (⟨·⟩)
    let cx ← blockCtx t args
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
    runBlockSteps cx steps

end Diagram.Tactic.Block
