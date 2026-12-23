module

public meta import Diagram.Tactic.Template.Command
public import Diagram.Tactic.Template.Command
public meta import Diagram.Tactic.Conventional
public import Diagram.Tactic.Conventional
public meta import Diagram.Tactic.Action
public import Diagram.Tactic.Action

/-!
# Palette queries (PLAN §8.1, T0 → U0)

Given a side of an equation goal and a selection (layers `i..j`, in the canonical layer numbering
of `Diagram.Conventional`), the palette lists

* the **laws** of registered templates that apply to the selection, in each allowed direction,
  each *checked* by actually performing the proof-producing rewrite (`rewriteBlock`) in a
  discarded state, together with the resulting side and the tactic line that replays it;
* the **generators** that can be inserted at the cut below layer `j`, instantiated in the local
  context (instances synthesised, ports unified with the boundary wires).

Everything is read from the single template registry; nothing is stored here.  The result is
JSON-serialisable (`Palette`), for the editor (U0): call `paletteAt goal rhs i j` from an RPC
method.  `diagram_palette lhs at i j` logs it.

On a morphism over a monoidal left action the layers are those of the action reifier
(`Diagram.Tactic.Action.reifyA`) and each law is checked by the action rewrite `rwA`, replayed as
`action_rw`; no generators are offered there.

Prefiltering is by index keys (generator heads of the rule side must occur in the selection) and,
for monoidal sides, by layer count, so only plausible rules are tried.  Laws inherited along several paths are tried
once (by original source) and their other names are reported as `aliases`.
-/

public meta section

namespace Diagram.Tactic.Template

open Lean Meta Elab Tactic
open Diagram.Theory.Template
open Diagram.Conventional

/-- One palette entry. -/
structure PaletteEntry where
  /-- `"law"` or `"generator"`. -/
  kind : String
  /-- The template providing it. -/
  template : Name
  /-- Short name inside the template. -/
  name : Name
  /-- The law declaration (for laws) or the generator head (for generators). -/
  decl : Name := .anonymous
  /-- `"→"` or `"←"` (laws). -/
  direction : String := ""
  /-- Renderer shape (generators). -/
  shape : String := ""
  /-- Instantiated input ports. -/
  srcPorts : Array String := #[]
  /-- Instantiated output ports. -/
  tgtPorts : Array String := #[]
  /-- The instantiated rule or generator term. -/
  display : String
  /-- A tactic line replaying the move (laws). -/
  script : String := ""
  /-- The new side after the move (laws). -/
  result : String := ""
  /-- Other declarations of the same law (inherited copies). -/
  aliases : Array Name := #[]
  deriving Inhabited, Repr, ToJson, FromJson

/-- A palette for a selection. -/
structure Palette where
  /-- Schema version of the palette record. -/
  version : Nat := 1
  /-- `"lhs"` or `"rhs"`. -/
  side : String
  /-- First selected layer (1-based). -/
  first : Nat
  /-- Last selected layer. -/
  last : Nat
  /-- Number of layers of the side. -/
  layers : Nat
  /-- Entries: laws first, then generators. -/
  entries : Array PaletteEntry
  deriving Inhabited, Repr, ToJson, FromJson

/-- Instantiate a law declaration with metavariables, optionally reversed. -/
def mkLawProof (decl : Name) (symm : Bool) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels decl
  let (ms, _, _) ← forallMetaTelescopeReducing (← inferType c)
  let h := mkAppN c ms
  if symm then mkEqSymm h else return h

/-- Constants occurring in the atoms of some layers. -/
def layerConsts (ls : List Layer) : NameSet :=
  ls.foldl (init := {}) fun s ℓ => ℓ.atom.getUsedConstants.foldl (init := s) (·.insert ·)

/-- Constants occurring in some action layers: their cores (an atom, or the `C`-morphism of a
scalar) and their `c ⊴ₗ -` prefixes. -/
def actionLayerConsts (ls : List Diagram.Tactic.Action.ALayer) : NameSet :=
  ls.foldl (init := {}) fun s ℓ =>
    let es := ℓ.pfx ++ (match ℓ.core with | .atom g => [g] | .scalar φ d => [φ, d])
    es.foldl (init := s) fun s e => e.getUsedConstants.foldl (init := s) (·.insert ·)

/-- The laws applicable to layers `i..j` of `e`.  When `e` is a morphism over a monoidal left
action (`Diagram.Tactic.Action.findActingCat?`), the layers are those of the action reifier
(`reifyA`) and each law is checked by the action rewrite `rwA` (as `action_rw side [r] at i j`);
otherwise by the monoidal `rewriteBlock` (as `diagram_rw side [r] at i j`). -/
def lawsAt (e : Expr) (i j : Nat) (side : String := "lhs") : MetaM (Array PaletteEntry) := do
  let C? := Diagram.Tactic.Action.findActingCat? (← instantiateMVars e)
  let (consts, n) ← match C? with
    | some C =>
      let R ← Diagram.Tactic.Action.reifyA C e
      let (_, block, _) ← Diagram.Tactic.Action.splitA R.layers i j
      pure (actionLayerConsts block, block.length)
    | none =>
      let D ← reify e
      let (_, block, _) ← splitBlock D i j
      pure (layerConsts block, j - i + 1)
  let pre := if C?.isSome then "action_rw" else "diagram_rw"
  let rewrite (h : Expr) : MetaM Expr := do
    match C? with
    | some C => return (← (Diagram.Tactic.Action.rwA C e i j h)).1
    | none => return (← rewriteBlock e i j h).1
  let mut out : Array PaletteEntry := #[]
  let mut tried : NameMap (Array Nat) := {}
  for t in allTemplates (← getEnv) do
    if t.mode != .conventional then continue
    for l in t.laws do
      if l.kind != .equation then continue
      let key := if l.source.isAnonymous then l.decl else l.source
      if let some idxs := tried.find? key then
        for k in idxs do out := out.modify k fun en => { en with aliases := en.aliases.push l.decl }
        continue
      let mut idxs := #[]
      let dirs : List Bool := match l.direction with
        | .forward => [false] | .backward => [true] | .both => [false, true]
      for back in dirs do
        let (keys, layers) := if back then (l.rhsKeys, l.rhsLayers) else (l.lhsKeys, l.lhsLayers)
        -- layer counts are those of the monoidal reading of the law, so they are no filter for
        -- action sides
        if C?.isNone then if let some m := layers then if m != n then continue
        unless keys.all consts.contains do continue
        let r? ← withoutModifyingState do
          try
            let h ← mkLawProof l.decl back
            let new ← rewrite h
            let ty ← instantiateMVars (← inferType h)
            if ty.hasMVar then return none
            let nm ← unresolveNameGlobal l.decl
            let arrow := if back then "← " else ""
            return some { kind := "law", template := t.name, name := l.name, decl := l.decl,
                          direction := if back then "←" else "→",
                          display := toString (← ppExpr ty),
                          script := s!"{pre} {side} [{arrow}{nm}] at {i} {j}",
                          result := toString (← ppExpr new) : PaletteEntry }
          catch _ => return none
        if let some en := r? then
          idxs := idxs.push out.size
          out := out.push en
      tried := tried.insert key idxs
  return out

/-- Try to instantiate generator `g` of template `t` with its input ports on `window` (or, for a
nullary generator, its first output on `anchor`). -/
def instantiateGenerator (t : Template) (g : Generator) (window : List Expr)
    (anchor : Option Expr) : MetaM (Option (Expr × Array String × Array String)) :=
  withoutModifyingState do
    try
      let lv ← t.levelParams.mapM fun _ => mkFreshLevelMVar
      let inst (x : Expr) := x.instantiateLevelParams t.levelParams lv
      let (ms, bis, _) ← forallMetaTelescope (inst t.telescope)
      let body := (inst g.term).beta ms
      let (fs, _, _) ← lambdaMetaTelescope body (some g.familyArity)
      let all := ms ++ fs
      let ports (ps : Array Port) := ps.map fun p => (inst p.obj).beta all
      let src := ports g.src
      let tgt := ports g.tgt
      if src.size > 0 then
        unless src.size == window.length do return none
        for (p, w) in src.toList.zip window do
          unless ← isDefEq p w do return none
      else
        let some a := anchor | return none
        let some p := tgt[0]? | return none
        unless ← isDefEq p a do return none
      let _ ← finishInstantiation m!"palette" ms bis
      let box ← instantiateMVars (body.beta fs)
      if box.hasMVar then return none
      let pp (es : Array Expr) := es.mapM fun e => do return toString (← ppExpr (← instantiateMVars e))
      return some (box, ← pp src, ← pp tgt)
    catch _ => return none

/-- Generators insertable at the cut below layer `cut` of `e`. -/
def generatorsAt (e : Expr) (cut : Nat) : MetaM (Array PaletteEntry) := do
  let D ← reify e
  let wires ← D.boundaryWires cut
  let mut anchors : Array Expr := #[]
  for w in wires do
    unless ← anchors.anyM (fun a => withReducible (isDefEq a w)) do anchors := anchors.push w
  let mut out : Array PaletteEntry := #[]
  let mut seen : Array String := #[]
  for t in allTemplates (← getEnv) do
    if t.mode != .conventional then continue
    for g in t.generators do
      if let .param _ := g.origin then continue
      unless g.src.all (·.sort == .strand) && g.tgt.all (·.sort == .strand) do continue
      let attempts : List (List Expr × Option Expr) :=
        if g.src.size == 0 then anchors.toList.map fun a => ([], some a)
        else (List.range (wires.length + 1 - g.src.size)).filterMap fun k =>
          if k + g.src.size ≤ wires.length then some ((wires.drop k).take g.src.size, none)
          else none
      for (window, anchor) in attempts do
        let some (box, sp, tp) ← instantiateGenerator t g window anchor | continue
        let disp := toString (← ppExpr box)
        if seen.contains disp then continue
        seen := seen.push disp
        out := out.push { kind := "generator", template := t.name, name := g.name,
                          decl := g.head.getD .anonymous, shape := g.defaultShape,
                          srcPorts := sp, tgtPorts := tp, display := disp }
  return out

/-! ## Insertion rules (U4)

An **insertion rule** is a registered equation read with its *empty* side (no non-structural
layers) as source, so that applying it inserts the other side on some wires of a cut
(`diagram_insert … at k wire n`).  Two sources, both read from the registry:

* **laws with an empty side**, in each allowed direction whose source is the empty side: unit
  insertions such as `MonoidObject.one_mul` read right to left (`(λ_ M).hom` becomes
  `η ▷ M ≫ μ`, PLAN §8.2 `insert_unit`), the snakes, the cancellations `μ_δ`, `δ_μ` of a strong
  monoidal functor, `pivot_hom_inv`;
* **inverse pairs** of an invertible generator family (declared as `X ≅ Y`, such as the
  braiding): `← Iso.hom_inv_id e` inserts `e.hom ≫ e.inv` on the source of `e`, and
  `← Iso.inv_hom_id e` inserts `e.inv ≫ e.hom` on its target.

The guards are the instances: every telescope is instantiated in the local context, its instance
arguments synthesised (or taken from a local instance), and an insertion whose template has no
instance is not proposed.  So a merely lax `μ` has no inverse (no `[F.Monoidal]`, and `μ` is not
an isomorphism family), and a rigid-only goal gets no pivotal move.  No inverse is ever inferred.

The ports of the empty side are unified with a window of the cut's wires; a port may also be the
unit `𝟙_ C`, which the canonical view does not draw (so `β_ X (𝟙_ C)` fits on the single wire
`X`).  The entries are instantiated, not checked: the editor (`Diagram.Widget.Edit`) elaborates
each one as a `diagram_insert` step before offering it. -/

/-- One insertion rule, instantiated at a window of a cut. -/
structure InsertionRule where
  /-- The template providing it. -/
  template : Name
  /-- The law, or the invertible generator, inside the template. -/
  name : Name
  /-- `"law"` (a law with an empty side) or `"inverse"` (an inverse pair). -/
  kind : String
  /-- The law declaration, or `Iso.hom_inv_id`/`Iso.inv_hom_id`. -/
  decl : Name
  /-- The rule as a term, without the arrow (fully instantiated, so its parameters do not depend
  on the placement). -/
  text : String
  /-- Is the rule used right to left (`← text`)? -/
  symm : Bool
  /-- The inserted material. -/
  display : String
  /-- Number of wires of the cut to the left of the window. -/
  left : Nat
  /-- Number of wires of the window. -/
  width : Nat
  deriving Inhabited, Repr, ToJson, FromJson, BEq

/-- The ways to spread `p` ports over a window of `m` wires, in order: each list has length `p`,
with `some k` for wire `k` of the window and `none` for a unit port. -/
def unitPaddings (p m : Nat) (k : Nat := 0) : List (List (Option Nat)) :=
  match p with
  | 0 => if m == 0 then [[]] else []
  | p + 1 =>
    (if m > 0 then (unitPaddings p (m - 1) (k + 1)).map (some k :: ·) else []) ++
    (if p + 1 > m then (unitPaddings p m k).map (none :: ·) else [])

/-- Assign the still unassigned instance arguments: by synthesis, or else from the first local
instance of the right type (so that, e.g., `[ExactPairing X Y]` in the context fixes `X`). -/
def assignInstances (ms : Array Expr) (bis : Array BinderInfo) : MetaM Unit := do
  for i in [:ms.size] do
    unless bis[i]!.isInstImplicit do continue
    if ← ms[i]!.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType ms[i]!)
    if !ty.hasMVar then
      if let some inst ← (try synthInstance? ty catch _ => pure none) then
        if ← isDefEq ms[i]! inst then continue
    for li in ← getLocalInstances do
      let s ← saveState
      if (← isDefEq (← inferType li.fvar) ty) && (← isDefEq ms[i]! li.fvar) then break
      s.restore

/-- The dual partners that may complete a pairing `ExactPairing X ?Y` or `ExactPairing ?X Y` whose
other side is known, as `(unknown side, candidate)`: for `X ⊣ ?Y`, the right dual `Xᘁ` (if
`[HasRightDual X]`, e.g. from `[RigidCategory C]`) and `Z` if `X` is `ᘁZ`; for `?X ⊣ Y`, the left
dual `ᘁY` and `Z` if `Y` is `Zᘁ`.  The candidates are not checked: the pairing instance is
synthesised afterwards. -/
def dualPartners (ty : Expr) : MetaM (Array (Expr × Expr)) := do
  -- by name: Mathlib's rigid categories are not imported here
  let ty := (← instantiateMVars ty).cleanupAnnotations
  unless ty.isAppOfArity `CategoryTheory.ExactPairing 5 do return #[]
  let as := ty.getAppArgs
  let (C, cat, mon) := (as[0]!, as[1]!, as[2]!)
  let X ← instantiateMVars as[3]!
  let Y ← instantiateMVars as[4]!
  let dual (cls : Name) (Z : Expr) : MetaM (Option Expr) :=
    try some <$> mkAppOptM cls #[C, cat, mon, Z, none] catch _ => pure none
  let arg? (fn : Name) (Z : Expr) : Option Expr :=
    if Z.isAppOfArity fn 5 then some Z.getAppArgs[3]! else none
  let mut out := #[]
  if Y.isMVar && !X.hasMVar then
    if let some d ← dual `CategoryTheory.HasRightDual.rightDual X then out := out.push (Y, d)
    if let some Z := arg? `CategoryTheory.HasLeftDual.leftDual X then out := out.push (Y, Z)
  else if X.isMVar && !Y.hasMVar then
    if let some d ← dual `CategoryTheory.HasLeftDual.leftDual Y then out := out.push (X, d)
    if let some Z := arg? `CategoryTheory.HasRightDual.rightDual Y then out := out.push (X, Z)
  return out

/-- Run `k` once for every way of assigning the still unassigned instance arguments among `ms`
(from position `i` on), collecting its results; the state is restored after each.  An argument is
assigned by synthesis if its type is known; otherwise from each local instance of the right type
(so that `[ExactPairing X Y]` in the context fixes `Y`), and, for a pairing with one unknown side,
from each dual partner (`dualPartners`, so that in a rigid category the strand `X` pairs with `Xᘁ`
and with `ᘁX`).  An argument with no assignment is left alone (so `k` sees a metavariable). -/
partial def eachInstanceChoice {α : Type} (ms : Array Expr) (bis : Array BinderInfo)
    (k : MetaM (Option α)) (i : Nat := 0) : MetaM (Array α) := do
  let next := eachInstanceChoice ms bis k (i + 1)
  let some m := ms[i]? | return (match ← (try k catch _ => pure none) with
    | some a => #[a] | none => #[])
  unless bis[i]!.isInstImplicit do return ← next
  if ← m.mvarId!.isAssigned then return ← next
  let ty ← instantiateMVars (← inferType m)
  if !ty.hasMVar then
    if let some inst ← (try synthInstance? ty catch _ => pure none) then
      let s ← saveState
      if ← isDefEq m inst then
        let r ← next
        s.restore
        return r
      s.restore
  let mut out := #[]
  let mut found := false
  for li in ← getLocalInstances do
    let s ← saveState
    if (← isDefEq (← inferType li.fvar) ty) && (← isDefEq m li.fvar) then
      found := true
      out := out ++ (← next)
    s.restore
  for (x, v) in ← dualPartners ty do
    let s ← saveState
    try
      if ← isDefEq x v then
        let ty' ← instantiateMVars ty
        if !ty'.hasMVar then
          if let some inst ← synthInstance? ty' then
            if ← isDefEq m inst then
              found := true
              out := out ++ (← next)
    catch _ => pure ()
    s.restore
  if found then return out
  next

/-- The rule text `@decl a₁ … aₙ` of a fully instantiated law: instance arguments as `_`, every
other argument pretty-printed on one line. -/
def lawText (decl : Name) (args : Array Expr) (bis : Array BinderInfo) : MetaM String := do
  let nm ← unresolveNameGlobal decl
  let mut parts := #[s!"@{nm}"]
  for (a, bi) in args.zip bis do
    if bi.isInstImplicit then parts := parts.push "_"
    else
      let t := ((← ppExpr a).pretty 100000).trimAscii.toString
      let atomic := !t.isEmpty && t.all fun c => c.isAlphanum || c == '.' || c == '_' ||
        c == '\'' || (c.val ≥ 0x80 && c != '⟶' && c != '←' && c != 'ᘁ')
      parts := parts.push (if atomic then t else s!"({t})")
  return " ".intercalate parts.toList

/-- Unify the ports `ports` with `window` spread by `pad` (`none`: the unit `unit?`; without a
unit, as for 1-cells of a bicategory, no port may be a unit). -/
def fitPorts (ports : List Expr) (window : List Expr) (pad : List (Option Nat))
    (unit? : Option Expr) : MetaM Bool := do
  unless ports.length == pad.length do return false
  for (p, slot) in ports.zip pad do
    let some w := (match slot with | some k => window[k]? | none => unit?) | return false
    unless ← isDefEq p w do return false
  return true

/-- The windows of a cut with `w` wires for `p` ports: `(left, width)`, narrow windows last. -/
def insertionWindows (w p : Nat) : List (Nat × Nat) :=
  (List.range (min p w)).reverse.flatMap fun m' =>
    let m := m' + 1
    (List.range (w + 1 - m)).map (·, m)

/-- At most this many ports on the empty side of an insertion rule (bounds the unit paddings). -/
def maxInsertionPorts : Nat := 4

/-- The insertion rules that fit on the cut below layer `cut` of `e` (`0`: the top), in registry
order: laws with an empty side first, then inverse pairs; within each, wider windows first. -/
def insertionsAt (e : Expr) (cut : Nat) : MetaM (Array InsertionRule) := do
  let D ← reify e
  let wires ← D.boundaryWires cut
  let some w₀ := wires.head? | return #[]
  let unit? ← try
      some <$> mkAppOptM ``CategoryTheory.MonoidalCategoryStruct.tensorUnit
        #[← inferType w₀, none, none]
    catch _ => pure none
  let mut out : Array InsertionRule := #[]
  let mut tried : NameSet := {}
  -- laws with an empty side
  for t in allTemplates (← getEnv) do
    if t.mode != .conventional then continue
    for l in t.laws do
      if l.kind != .equation then continue
      let key := if l.source.isAnonymous then l.decl else l.source
      if tried.contains key then continue
      tried := tried.insert key
      let dirs : List Bool := match l.direction with
        | .forward => [false] | .backward => [true] | .both => [false, true]
      for back in dirs do
        unless (if back then l.rhsLayers else l.lhsLayers) == some 0 do continue
        -- instantiate afresh for every placement
        let inst : MetaM (Option (Array Expr × Array BinderInfo × Expr × Expr × List Expr)) :=
          try
            let c ← mkConstWithFreshMVarLevels l.decl
            let (ms, bis, ty) ← forallMetaTelescopeReducing (← inferType c)
            let some (_, a, b) := (← whnfR ty).eq? | return none
            let (src, other) := if back then (b, a) else (a, b)
            let (A, _) ← homEnds src
            return some (ms, bis, src, other, ← patternWires A)
          catch _ => return none
        let some (_, _, _, _, ports₀) ← withoutModifyingState inst | continue
        let p := ports₀.length
        if p == 0 || p > maxInsertionPorts then continue
        for (s, m) in insertionWindows wires.length p do
          let window := (wires.drop s).take m
          for pad in unitPaddings p m do
            -- one rule per assignment of the instances (a strand may have several dual partners)
            let rs ← withoutModifyingState do
              let some (ms, bis, _, other, ports) ← inst | return #[]
              unless ← fitPorts ports window pad unit? do return #[]
              eachInstanceChoice ms bis do
                let args ← ms.mapM instantiateMVars
                if args.any (·.hasMVar) then return none
                let other ← instantiateMVars other
                if other.hasMVar then return none
                return some { template := t.name, name := l.name, kind := "law", decl := l.decl,
                              text := ← lawText l.decl args bis, symm := back,
                              display := ((← ppExpr other).pretty 100000).trimAscii.toString,
                              left := s, width := m : InsertionRule }
            for r in rs do
              unless out.any (fun o => o.text == r.text && o.symm == r.symm && o.left == r.left) do
                out := out.push r
  -- inverse pairs of invertible generator families
  for t in allTemplates (← getEnv) do
    if t.mode != .conventional then continue
    for g in t.generators do
      unless g.invertible do continue
      if let .param _ := g.origin then continue
      for (onTgt, decl) in
          [(false, ``CategoryTheory.Iso.hom_inv_id), (true, ``CategoryTheory.Iso.inv_hom_id)] do
        let ps := if onTgt then g.tgt else g.src
        unless ps.all (·.sort == .strand) do continue
        let p := ps.size
        if p == 0 || p > maxInsertionPorts then continue
        for (s, m) in insertionWindows wires.length p do
          let window := (wires.drop s).take m
          for pad in unitPaddings p m do
            let r? ← withoutModifyingState do
              try
                let lv ← t.levelParams.mapM fun _ => mkFreshLevelMVar
                let instL (x : Expr) := x.instantiateLevelParams t.levelParams lv
                let (ms, bis, _) ← forallMetaTelescope (instL t.telescope)
                let body := (instL g.term).beta ms
                let (fs, _, _) ← lambdaMetaTelescope body (some g.familyArity)
                let all := ms ++ fs
                let ports := (if onTgt then g.tgt else g.src).toList.map fun q =>
                  (instL q.obj).beta all
                unless ← fitPorts ports window pad unit? do return none
                assignInstances ms bis
                let iso ← instantiateMVars (body.beta fs)
                if iso.hasMVar then return none
                unless (← whnfR (← inferType iso)).isAppOf ``CategoryTheory.Iso do return none
                let isoS := ((← ppExpr iso).pretty 100000).trimAscii.toString
                let disp := if onTgt then s!"({isoS}).inv ≫ ({isoS}).hom"
                  else s!"({isoS}).hom ≫ ({isoS}).inv"
                let nm ← unresolveNameGlobal decl
                return some { template := t.name, name := g.name, kind := "inverse", decl,
                              text := s!"{nm} ({isoS})", symm := true, display := disp,
                              left := s, width := m : InsertionRule }
              catch _ => return none
            if let some r := r? then
              unless out.any (fun o => o.text == r.text && o.symm == r.symm && o.left == r.left) do
                out := out.push r
  return out

/-- `diagram_insertions lhs at k` logs the insertion rules that fit on the cut below layer `k`
(`Diagram.Tactic.Template.insertionsAt`). -/
syntax (name := diagramInsertions) "diagram_insertions " (Diagram.Tactic.diagSide)? " at " num :
  tactic

allow_unused_tactic Diagram.Tactic.Template.diagramInsertions

elab_rules : tactic
  | `(tactic| diagram_insertions $[$side]? at $k) => withMainContext do
    let rhs := Diagram.Tactic.isRhs side
    let (l, r) ← Diagram.Tactic.goalSides (← getMainGoal)
    let rs ← insertionsAt (if rhs then r else l) k.getNat
    let side := if rhs then "rhs" else "lhs"
    let lines := rs.toList.map fun r =>
      m!"{r.kind} {r.template}.{r.name}: diagram_insert {side} [{if r.symm then "← " else ""}\
        {r.text}] at {k.getNat} wire {r.left}\n    inserts {r.display}"
    logInfo m!"insertions at cut {k.getNat} of the {side}:\
      {indentD (MessageData.joinSep lines Format.line)}"

/-- The palette for layers `i..j` of one side of the goal `g`. -/
def paletteAt (g : MVarId) (rhs : Bool) (i j : Nat) : MetaM Palette := g.withContext do
  let (l, r) ← Diagram.Tactic.goalSides g
  let e := if rhs then r else l
  let side := if rhs then "rhs" else "lhs"
  let laws ← lawsAt e i j side
  -- over an action: no generator insertion (`diagram_insert` is monoidal), action layers
  if let some C := Diagram.Tactic.Action.findActingCat? (← instantiateMVars e) then
    let R ← Diagram.Tactic.Action.reifyA C e
    return { side, first := i, last := j, layers := R.layers.length, entries := laws }
  let D ← reify e
  let gens ← generatorsAt e j
  return { side, first := i, last := j, layers := D.layers.size, entries := laws ++ gens }

/-- Rule texts for the editor's existing `EditAction` vocabulary (U0, `Diagram.Widget.Edit`):
each checked template law at layers `i..j` as `(text, symm)`, where `text` is the law's name as
it resolves in the current scope and `symm` says whether it is used right to left.  The editor can
offer these alongside (or instead of) the rules written in a `diagram?` marker. -/
def paletteRuleTexts (g : MVarId) (rhs : Bool) (i j : Nat) : MetaM (Array (String × Bool)) := do
  let p ← paletteAt g rhs i j
  p.entries.filterMapM fun en => do
    if en.kind != "law" then return none
    return some (toString (← unresolveNameGlobal en.decl), en.direction == "←")

/-- `diagram_palette lhs at i j` logs the template laws applicable to layers `i..j` and the
generators insertable below layer `j`. -/
syntax (name := diagramPalette) "diagram_palette " (Diagram.Tactic.diagSide)? " at " num num :
  tactic

allow_unused_tactic Diagram.Tactic.Template.diagramPalette

elab_rules : tactic
  | `(tactic| diagram_palette $[$side]? at $i $j) => withMainContext do
    let p ← paletteAt (← getMainGoal) (Diagram.Tactic.isRhs side) i.getNat j.getNat
    let lines := p.entries.toList.map fun en =>
      if en.kind == "law" then
        let al := if en.aliases.isEmpty then m!"" else m!"\n    also: {en.aliases.toList}"
        m!"law {en.template}.{en.name} {en.direction}: {en.script}\n    ⟹ {en.result}{al}"
      else m!"generator {en.template}.{en.name} : {en.srcPorts.toList} → {en.tgtPorts.toList} \
        [{en.shape}]: {en.display}"
    logInfo m!"palette for {p.side} layers {p.first}..{p.last} (of {p.layers}):\
      {indentD (MessageData.joinSep lines Format.line)}"

end Diagram.Tactic.Template
