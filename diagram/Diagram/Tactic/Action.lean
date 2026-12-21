module

public meta import Diagram.Conventional.Action
public import Diagram.Conventional.Action
public meta import Diagram.Tactic.Conventional
public import Diagram.Tactic.Conventional
public meta import Diagram.Tactic.ActionCoherence
public import Diagram.Tactic.ActionCoherence

/-!
# Tactics for diagrams over a left action (`MonoidalLeftAction C D`)

The reifier reads a morphism `e` of `D` as `t : Term C d d'` with `t.denote ≡ e` (checked by
`isDefEq`, proof `rfl`), and the layers of `t.toPath`.  Each move builds a new path and a proof
from the object-level theorems in `Diagram.Conventional.Action`:

* `action_show` — layer tables of both sides;
* `action_exchange (lhs|rhs) at i` — interchange layers `i` and `i+1` when one is a scalar
  `φ ⊵ₗ d` and the other acts on the `D`-strand under `c ⊴ₗ -`, inside any common stack of
  `c₀ ⊴ₗ -` (exchange *under an action*);
* `action_rw (lhs|rhs) [rule] at i j` — rewrite layers `i..j` with an equation in `D`;
* `action_collect (lhs|rhs) at i j` — merge layers `i..j` (scalars, `c ⊴ₗ` scalars, `αₗ`) into a
  single scalar `Φ ⊵ₗ d`, with `Φ` a morphism of `C`;
* `action_scalar_rw (lhs|rhs) [rule] at k i j` / `action_scalar_exchange (lhs|rhs) at k i` —
  edit the `C`-morphism inside the scalar layer `k` with the monoidal layered tactics
  (rewrite *under an action*);
* `action_close` — close when both sides agree.
-/

public meta section

namespace Diagram.Tactic.Action

open Lean Meta Elab Tactic
open CategoryTheory MonoidalCategory
open Diagram.Conventional
open Diagram.Conventional.Action (Layer Path Term)
open Diagram.Tactic (isRhs goalSides replaceSide elabRule)

/-- Apply a constant to arguments given by binder name; instance arguments are synthesised and
the rest determined by unification. -/
def mkAppNamed (n : Name) (named : List (Name × Expr)) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels n
  let ty ← inferType c
  let names ← forallTelescopeReducing ty fun ys _ => ys.mapM fun y => y.fvarId!.getUserName
  let (xs, bis, _) ← forallMetaTelescopeReducing ty
  for (nm, v) in named do
    let some i := names.findIdx? (· == nm) | throwError "mkAppNamed: no binder {nm} in {n}"
    unless ← isDefEq xs[i]! v do
      throwError "mkAppNamed: cannot use{indentExpr v}\nfor `{nm}` in `{n}`"
  for i in [:xs.size] do
    if bis[i]! == .instImplicit then
      let x := xs[i]!
      unless ← x.mvarId!.isAssigned do
        let inst ← synthInstance (← instantiateMVars (← inferType x))
        unless ← isDefEq x inst do throwError "mkAppNamed: instance mismatch in `{n}`"
  let e ← instantiateMVars (mkAppN c xs)
  if e.hasExprMVar then throwError "mkAppNamed: could not determine all arguments of `{n}`"
  return e

/-- The core of a layer. -/
inductive Core where
  | atom (g : Expr)
  | scalar (φ d : Expr)

/-- A layer `c₁ ⊴ₗ … ⊴ₗ core` (outermost first). -/
structure ALayer where
  pfx : List Expr
  core : Core

/-- The acting category `C`, read off any action operation in `e`. -/
def findActingCat? (e : Expr) : Option Expr :=
  (e.find? fun x => match x.getAppFn with
    | .const n _ => n.getPrefix == ``MonoidalCategory.MonoidalLeftActionStruct &&
        x.getAppNumArgs ≥ 1
    | _ => false).map fun x => x.getAppArgs[0]!

/-- The object-level `Layer` term. -/
def ALayer.toTerm (C : Expr) (ℓ : ALayer) : MetaM Expr := do
  let core ← match ℓ.core with
    | .atom g => mkAppNamed ``Layer.atom [(`C, C), (`g, g)]
    | .scalar φ d => mkAppNamed ``Layer.scalar [(`C, C), (`φ, φ), (`d, d)]
  ℓ.pfx.foldrM (fun c acc => mkAppNamed ``Layer.under [(`C, C), (`c, c), (`ℓ, acc)]) core

/-- The displayed expression of a layer (definitionally its denotation). -/
def ALayer.toExpr (ℓ : ALayer) : MetaM Expr := do
  let core ← match ℓ.core with
    | .atom g => pure g
    | .scalar φ d => mkAppM ``MonoidalLeftActionStruct.actionHomLeft #[φ, d]
  ℓ.pfx.foldrM (fun c acc => mkAppM ``MonoidalLeftActionStruct.actionHomRight #[c, acc]) core

/-- Source and target objects of a morphism. -/
def ends (e : Expr) : MetaM (Expr × Expr) := homEnds e

/-- The object-level `Path` term for a list of layers ending at `d`. -/
def mkPath (C d : Expr) (ls : List ALayer) : MetaM Expr := do
  let nil ← mkAppNamed ``Path.nil [(`C, C), (`d, d)]
  ls.foldrM (fun ℓ acc => do
    mkAppNamed ``Path.cons [(`C, C), (`ℓ, ← ℓ.toTerm C), (`p, acc)]) nil

/-- The displayed composite of layers from `d` (definitionally the path's denotation). -/
def mkDisplay (d : Expr) (ls : List ALayer) : MetaM Expr := do
  match ls with
  | [] => mkAppM ``CategoryStruct.id #[d]
  | _ =>
    let es ← ls.mapM ALayer.toExpr
    es.dropLast.foldrM (fun f acc => mkAppM ``CategoryStruct.comp #[f, acc]) es.getLast!

/-- A class projection applied to a concrete instance (one that reduces to a structure literal at
instance transparency, e.g. a `letI := Mod.scalarRestriction f M` pending during the construction
of a structure) is unfolded to the field, so that `γ[A,M]` is read as `f ⊵ₗ M ≫ γ[B,M]`.
Projections of instance *variables* are left alone. -/
def unfoldPendingInstance? (e : Expr) : MetaM (Option Expr) := do
  let some e' ← withReducibleAndInstances (unfoldProjInst? (← zetaReduce e)) | return none
  if e'.getAppFn == e.getAppFn then return none
  return some e'

/-- Reify a morphism of `D` into a `Term` and the list of layers of its path. -/
partial def reifyTerm (C e : Expr) : MetaM (Expr × List ALayer) := do
  let e ← instantiateMVars e
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const ``CategoryStruct.comp _ =>
    if args.size == 7 then
      let (s, ls) ← reifyTerm C args[5]!
      let (t, lt) ← reifyTerm C args[6]!
      return (← mkAppNamed ``Term.comp [(`C, C), (`s, s), (`t, t)], ls ++ lt)
  | .const ``CategoryStruct.id _ =>
    if args.size == 3 then
      return (← mkAppNamed ``Term.id [(`C, C), (`d, args[2]!)], [])
  | .const ``MonoidalLeftActionStruct.actionHomRight _ =>
    if args.size ≥ 4 then
      let c := args[args.size - 4]!
      let (t, lt) ← reifyTerm C args.back!
      return (← mkAppNamed ``Term.under [(`C, C), (`c, c), (`t, t)],
        lt.map fun ℓ => { ℓ with pfx := c :: ℓ.pfx })
  | .const ``MonoidalLeftActionStruct.actionHomLeft _ =>
    if args.size ≥ 2 then
      let ℓ : ALayer := ⟨[], .scalar args[args.size - 2]! args.back!⟩
      return (← mkAppNamed ``Term.layer [(`C, C), (`ℓ, ← ℓ.toTerm C)], [ℓ])
  | _ => pure ()
  if let some e' ← unfoldPendingInstance? e then
    return ← reifyTerm C e'
  let ℓ : ALayer := ⟨[], .atom e⟩
  return (← mkAppNamed ``Term.layer [(`C, C), (`ℓ, ← ℓ.toTerm C)], [ℓ])

/-- A reified morphism of `D`. -/
structure AReified where
  C : Expr
  src : Expr
  tgt : Expr
  term : Expr
  layers : List ALayer

/-- Reify `e`, checking that the denotation of the term is `e` (definitionally). -/
def reifyA (C e : Expr) : MetaM AReified := do
  let (t, ls) ← reifyTerm C e
  let den ← mkAppM ``Term.denote #[t]
  unless ← isDefEq den e do
    throwError "action reifier: denotation{indentExpr den}\nis not definitionally{indentExpr e}"
  let (X, Y) ← ends e
  return ⟨C, X, Y, t, ls⟩

/-- `e = path.denote` for the reified path, from `Term.denote_toPath`. -/
def AReified.pathProof (R : AReified) (e : Expr) : MetaM Expr := do
  let p ← mkEqSymm (← mkAppM ``Term.denote_toPath #[R.term])
  let path ← mkPath R.C R.tgt R.layers
  mkExpectedTypeHint p (← mkEq e (← mkAppM ``Path.denote #[path]))

/-- Split the layers into before / block `i..j` / after (1-based, inclusive). -/
def splitA (ls : List ALayer) (i j : Nat) : MetaM (List ALayer × List ALayer × List ALayer) := do
  unless 1 ≤ i ∧ i ≤ j ∧ j ≤ ls.length do
    throwError "action: layer range {i}..{j} out of bounds ({ls.length} layers)"
  return (ls.take (i - 1), (ls.drop (i - 1)).take (j - i + 1), ls.drop j)

/-- The object between the layers `before` and the rest. -/
def midObj (R : AReified) (before : List ALayer) : MetaM Expr := do
  match before.getLast? with
  | none => return R.src
  | some ℓ => return (← ends (← ℓ.toExpr)).2

/-- Given `q : qOld.denote = qNew.denote` for the block, produce the new side and the proof
`e = display` via `Path.denote_congr_mid`. -/
def finish (R : AReified) (e : Expr) (before after newBlock : List ALayer) (blockOld : List ALayer)
    (q : Expr) : MetaM (Expr × Expr) := do
  let C := R.C
  let m₁ ← midObj R before
  let m₂ ← midObj R (before ++ blockOld)
  let pBefore ← mkPath C m₁ before
  let pAfter ← mkPath C R.tgt after
  let p₀ ← R.pathProof e
  let q ← mkAppM ``Path.denote_congr_mid #[pBefore, pAfter, q]
  let _ := m₂
  let new := before ++ newBlock ++ after
  let disp ← mkDisplay R.src new
  let pf ← mkEqTrans p₀ q
  let pf ← mkExpectedTypeHint pf (← mkEq e disp)
  unless ← isDefEq (← inferType pf) (← mkEq e disp) do
    throwError "action: internal error, proof does not have the expected type"
  return (disp, pf)

/-- Lift a proof about two-layer paths under a prefix of `c ⊴ₗ -`. -/
def liftUnder (pfx : List Expr) (q : Expr) : MetaM Expr :=
  pfx.foldrM (fun c acc => mkAppM ``Path.under_congr #[c, acc]) q

/-- Common prefix length of two lists of objects. -/
def commonPrefix : List Expr → List Expr → MetaM Nat
  | a :: as, b :: bs => do
    if ← withReducible (isDefEq a b) then return (← commonPrefix as bs) + 1 else return 0
  | _, _ => return 0

/-- Interchange layers `i`, `i+1` of `e`. -/
def exchangeA (C e : Expr) (i : Nat) : MetaM (Expr × Expr) := do
  let R ← reifyA C e
  let (before, block, after) ← splitA R.layers i (i + 1)
  let [a, b] := block | unreachable!
  let k ← commonPrefix a.pfx b.pfx
  let P := a.pfx.take k
  let rest (ℓ : ALayer) : ALayer := { ℓ with pfx := ℓ.pfx.drop (k + 1) }
  let (q, newInner) ← match a.core, b.core with
    | _, .scalar φ _ =>
      unless a.pfx.length > k && b.pfx.length == k do
        throwError "action: layers {i} and {i+1}: the scalar `φ ⊵ₗ d` must sit directly under \
          the common stack of {k} action(s), and the other layer strictly inside it"
      -- `c ⊴ₗ ℓ ≫ φ ⊵ₗ d'`  ↦  `φ ⊵ₗ d ≫ c' ⊴ₗ ℓ`
      let ℓ := rest a
      let q ← mkAppM ``Layer.exchange #[← ℓ.toTerm C, φ]
      let (_, c') ← ends φ
      let (src, _) ← ends (← ALayer.toExpr ℓ)
      pure (q, [ALayer.mk [] (.scalar φ src), { ℓ with pfx := c' :: ℓ.pfx }])
    | .scalar φ _, _ =>
      unless b.pfx.length > k && a.pfx.length == k do
        throwError "action: layers {i} and {i+1}: the scalar `φ ⊵ₗ d` must sit directly under \
          the common stack of {k} action(s), and the other layer strictly inside it"
      -- `φ ⊵ₗ d ≫ c' ⊴ₗ ℓ`  ↦  `c ⊴ₗ ℓ ≫ φ ⊵ₗ d'`
      let ℓ := rest b
      let q ← mkAppM ``Layer.exchange' #[← ℓ.toTerm C, φ]
      let (c, _) ← ends φ
      let (_, tgt) ← ends (← ALayer.toExpr ℓ)
      pure (q, [{ ℓ with pfx := c :: ℓ.pfx }, ALayer.mk [] (.scalar φ tgt)])
    | _, _ =>
      throwError "action: layers {i} and {i+1} are not a scalar `φ ⊵ₗ d` next to a layer \
        under `c ⊴ₗ -`"
  let q ← liftUnder P q
  let newBlock := newInner.map fun ℓ => { ℓ with pfx := P ++ ℓ.pfx }
  finish R e before after newBlock block q

/-- Rewrite layers `i..j` of `e` with an equation `h : l = r` in `D`. -/
def rwA (C e : Expr) (i j : Nat) (h : Expr) : MetaM (Expr × Expr) := do
  let R ← reifyA C e
  let (before, block, after) ← splitA R.layers i j
  let some (_, l, r) := (← instantiateMVars (← inferType h)).eq?
    | throwError "action: rule is not an equation"
  let blockE ← mkDisplay (← midObj R before) block
  unless ← isDefEq l blockE do
    throwError "action: layers {i}..{j}{indentExpr blockE}\ndo not match{indentExpr l}"
  synthRemainingInstances h
  let h ← instantiateMVars h
  if h.hasExprMVar then
    throwError "action: rule has uninstantiated metavariables{indentExpr (← inferType h)}"
  let l ← instantiateMVars l
  let r ← instantiateMVars r
  let Rl ← reifyA C l
  let Rr ← reifyA C r
  let hp ← Rl.pathProof l
  let hq ← Rr.pathProof r
  let q ← mkAppM ``Path.congr_of_eq #[← mkEqSymm hp, ← mkEqSymm hq, h]
  finish R e before after Rr.layers block q

/-! ### Collecting scalars -/

/-- `c ⊙ₗ d ↦ some (c, d)`. -/
def actionObj? (x : Expr) : Option (Expr × Expr) :=
  if x.isAppOf ``MonoidalLeftActionStruct.actionObj && x.getAppNumArgs ≥ 2 then
    some (x.getAppArgs[x.getAppNumArgs - 2]!, x.appArg!)
  else none

/-- The `C`-part of an object `c₁ ⊙ₗ (c₂ ⊙ₗ … base)`, relative to `base`. -/
partial def cpart (base x : Expr) : MetaM (Option Expr) := do
  if ← withReducible (isDefEq x base) then return none
  match actionObj? x with
  | some (c, d) =>
    match ← cpart base d with
    | none => return some c
    | some X => return some (← mkAppM ``MonoidalCategoryStruct.tensorObj #[c, X])
  | none => throwError "action: object{indentExpr x}\nis not of the form `c ⊙ₗ …` over{indentExpr base}"

/-- Is `g` a structural isomorphism of the action (`αₗ`, `λₗ`, either direction)? -/
def isStructural (g : Expr) : Bool :=
  let inner := if g.isAppOf ``Iso.hom || g.isAppOf ``Iso.inv then some g.appArg! else
    match g with | .proj ``Iso _ x => some x | _ => none
  match inner with
  | some x => x.isAppOf ``MonoidalLeftActionStruct.actionAssocIso
  | none => false

/-- The morphism of `C` represented by a layer in the scalar region over `base`. -/
def scalarOf (base : Expr) (k : Nat) (ℓ : ALayer) : MetaM (Option Expr) := do
  match ℓ.core with
  | .atom g =>
    if isStructural g then return none
    throwError "action: layer {k}{indentExpr g}\nis not a scalar"
  | .scalar φ d =>
    let ψ ← match ← cpart base d with
      | none => pure φ
      | some X => mkAppM ``MonoidalCategoryStruct.whiskerRight #[φ, X]
    return some (← ℓ.pfx.foldrM
      (fun c acc => mkAppM ``MonoidalCategoryStruct.whiskerLeft #[c, acc]) ψ)

/-- Merge layers `i..j` into one scalar layer `Φ ⊵ₗ base`; the equation is closed by `simp` with
the action coherence lemmas. -/
def collectA (C e : Expr) (i j : Nat) : TermElabM (Expr × Expr) := do
  let R ← reifyA C e
  let (before, block, after) ← splitA R.layers i j
  let s ← midObj R before
  let t ← midObj R (before ++ block)
  let some (X, base) := actionObj? s
    | throwError "action: the selection must start at an object `c ⊙ₗ d`"
  let some (Y, base') := actionObj? t
    | throwError "action: the selection must end at an object `c ⊙ₗ d`"
  unless ← withReducible (isDefEq base base') do
    throwError "action: the selection starts over{indentExpr base}\nbut ends over{indentExpr base'}"
  let mut ψs : List Expr := []
  let mut k := i
  for ℓ in block do
    if let some ψ ← scalarOf base k ℓ then ψs := ψs ++ [ψ]
    k := k + 1
  let Φ ← glue X Y ψs
  let newBlock := [ALayer.mk [] (.scalar Φ base)]
  let blockE ← mkDisplay s block
  let newE ← mkDisplay s newBlock
  -- The equation is closed by coherence in the collage bicategory; the `simp` set with the
  -- action lemmas (the C0 closer) remains as a fallback.
  let qm ← try ActionCoherence.proveActionCoherent C blockE newE catch _ => do
    let m ← mkFreshExprMVar (← mkEq blockE newE)
    let gs ← Tactic.run m.mvarId! do
      evalTactic (← `(tactic| simp only [Category.assoc, MonoidalLeftAction.comp_actionHomLeft,
        MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.whiskerLeft_actionHomLeft,
        MonoidalLeftAction.whiskerLeft_actionHomLeft_assoc,
        MonoidalLeftAction.actionHomLeft_action, MonoidalLeftAction.actionHomLeft_action_assoc,
        MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp_assoc,
        MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
        Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Category.comp_id, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.comp_whiskerRight]))
    unless gs.isEmpty do
      throwError "action: could not prove the collected form{indentExpr newE}\nequal to\
        {indentExpr blockE}\nby coherence of the action"
    instantiateMVars m
  -- `q : blockPath.denote = newPath.denote`
  let blockPath ← mkPath C t block
  let newPath ← mkPath C t newBlock
  let q ← mkExpectedTypeHint qm (← mkEq (← mkAppM ``Path.denote #[blockPath])
    (← mkAppM ``Path.denote #[newPath]))
  finish R e before after newBlock block q

/-- Edit the `C`-morphism inside the scalar layer `k` with `edit : φ ↦ (φ', φ = φ')`. -/
def scalarEditA (C e : Expr) (k : Nat) (edit : Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  let R ← reifyA C e
  let (before, block, after) ← splitA R.layers k k
  let [ℓ] := block | unreachable!
  let .scalar φ d := ℓ.core | throwError "action: layer {k} is not a scalar `φ ⊵ₗ d`"
  let (φ', pf) ← edit φ
  let q ← mkAppM ``Layer.scalar_congr #[d, pf]
  let q ← liftUnder ℓ.pfx q
  finish R e before after [{ ℓ with core := .scalar φ' d }] block q

/-! ### Tactic syntax -/

open Diagram.Tactic in
/-- Run an action move on one side of the goal. -/
def runSide (side : Option (TSyntax ``diagSide))
    (move : Expr → Expr → TermElabM (Expr × Expr)) : TacticM Unit := withMainContext do
  let rhs := isRhs side
  let g ← getMainGoal
  let (l, r) ← goalSides g
  let some C := findActingCat? (← instantiateMVars (← g.getType))
    | throwError "action: no `MonoidalLeftAction` operation found in the goal"
  let (new, pf) ← move C (if rhs then r else l)
  replaceSide rhs new pf

/-- Log the layers of both sides. -/
syntax (name := actionShow) "action_show" : tactic

allow_unused_tactic Diagram.Tactic.Action.actionShow

elab_rules : tactic | `(tactic| action_show) => withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  let some C := findActingCat? (← instantiateMVars (← g.getType))
    | throwError "action: no `MonoidalLeftAction` operation found in the goal"
  let fmt (e : Expr) : MetaM MessageData := do
    let R ← reifyA C e
    let mut lines : Array MessageData := #[]
    let mut k : Nat := 1
    for ℓ in R.layers do
      lines := lines.push m!"{k}: {← ℓ.toExpr}"
      k := k + 1
    return m!"{R.src} ⟶ {R.tgt}{indentD (MessageData.joinSep lines.toList Format.line)}"
  logInfo m!"lhs : {← fmt l}\nrhs : {← fmt r}"

syntax (name := actionExchange) "action_exchange " (Diagram.Tactic.diagSide)? " at " num : tactic
elab_rules : tactic
  | `(tactic| action_exchange $[$side]? at $i) =>
    runSide side fun C e => exchangeA C e i.getNat

syntax (name := actionRw) "action_rw " (Diagram.Tactic.diagSide)? " [" ("← ")? term "]"
  " at " num num : tactic
elab_rules : tactic
  | `(tactic| action_rw $[$side]? [$[←%$rev]? $rule] at $i $j) => do
    let h ← withMainContext <| elabRule rule rev.isSome
    runSide side fun C e => rwA C e i.getNat j.getNat h

syntax (name := actionCollect) "action_collect " (Diagram.Tactic.diagSide)? " at " num num : tactic
elab_rules : tactic
  | `(tactic| action_collect $[$side]? at $i $j) =>
    runSide side fun C e => collectA C e i.getNat j.getNat

syntax (name := actionScalarRw) "action_scalar_rw " (Diagram.Tactic.diagSide)? " [" ("← ")?
  term "]" " at " num num num : tactic
elab_rules : tactic
  | `(tactic| action_scalar_rw $[$side]? [$[←%$rev]? $rule] at $k $i $j) => do
    let h ← withMainContext <| elabRule rule rev.isSome
    runSide side fun C e => scalarEditA C e k.getNat fun φ => rewriteBlock φ i.getNat j.getNat h

syntax (name := actionScalarExchange) "action_scalar_exchange " (Diagram.Tactic.diagSide)?
  " at " num num : tactic
elab_rules : tactic
  | `(tactic| action_scalar_exchange $[$side]? at $k $i) =>
    runSide side fun C e => scalarEditA C e k.getNat fun φ => exchangeLayers φ i.getNat

/-- Close a goal whose two sides have the same layers (up to reassociation of `≫`, `𝟙` and
distribution of `c ⊴ₗ -` over composites), or failing that, the same string diagram in the collage
bicategory (coherence of the action: `αₗ`, `λₗ`, `α_`, `λ_`, `ρ_`, functoriality of `⊵ₗ`, `⊴ₗ`,
`◁`, `▷`; no interchange). -/
elab "action_close" : tactic => withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  if ← withReducible (isDefEq l r) then
    g.assign (← mkEqRefl l)
    replaceMainGoal []
    return
  let some C := findActingCat? (← instantiateMVars (← g.getType))
    | throwError "action_close: the two sides differ{indentExpr l}\n{indentExpr r}"
  let RL ← reifyA C l
  let RR ← reifyA C r
  let dl ← mkDisplay RL.src RL.layers
  let dr ← mkDisplay RR.src RR.layers
  unless ← withReducible (isDefEq dl dr) do
    -- Coherence of the action, on the reified (unfolded) displays.
    let pf ← try ActionCoherence.proveActionCoherent C dl dr catch ex =>
      throwError "action_close: the two sides have different layers{indentExpr dl}\n\
        {indentExpr dr}\n{ex.toMessageData}"
    -- `RL.pathProof l : l = path.denote`, and `path.denote ≡ dl`.
    let pf ← mkEqTrans (← RL.pathProof l) (← mkEqTrans pf (← mkEqSymm (← RR.pathProof r)))
    g.assign (← mkExpectedTypeHint pf (← mkEq l r))
    replaceMainGoal []
    return
  let pf ← mkEqTrans (← RL.pathProof l) (← mkEqSymm (← RR.pathProof r))
  g.assign (← mkExpectedTypeHint pf (← mkEq l r))
  replaceMainGoal []

/-- `action_coherence` closes an equation of morphisms of `D` whose two sides have the same string
diagram in the collage bicategory of the action, using Mathlib's `bicategory`. -/
elab "action_coherence" : tactic => withMainContext do
  let g ← getMainGoal
  let (l, r) ← goalSides g
  let some C := findActingCat? (← instantiateMVars (← g.getType))
    | throwError "action_coherence: no `MonoidalLeftAction` operation found in the goal"
  g.assign (← ActionCoherence.proveActionCoherent C l r)
  replaceMainGoal []

end Diagram.Tactic.Action
