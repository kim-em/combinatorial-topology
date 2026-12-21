module

public meta import Diagram.Tactic.Template.Command
public import Diagram.Tactic.Template.Command
public meta import Diagram.Tactic.Conventional
public import Diagram.Tactic.Conventional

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

Prefiltering is by index keys (generator heads of the rule side must occur in the selection) and
by layer count, so only plausible rules are tried.  Laws inherited along several paths are tried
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

/-- The laws applicable to layers `i..j` of `e`. -/
def lawsAt (e : Expr) (i j : Nat) (side : String := "lhs") : MetaM (Array PaletteEntry) := do
  let D ← reify e
  let (_, block, _) ← splitBlock D i j
  let consts := layerConsts block
  let n := j - i + 1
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
        if let some m := layers then if m != n then continue
        unless keys.all consts.contains do continue
        let r? ← withoutModifyingState do
          try
            let h ← mkLawProof l.decl back
            let (new, _) ← rewriteBlock e i j h
            let ty ← instantiateMVars (← inferType h)
            if ty.hasMVar then return none
            let nm ← unresolveNameGlobal l.decl
            let arrow := if back then "← " else ""
            return some { kind := "law", template := t.name, name := l.name, decl := l.decl,
                          direction := if back then "←" else "→",
                          display := toString (← ppExpr ty),
                          script := s!"diagram_rw {side} [{arrow}{nm}] at {i} {j}",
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

/-- The palette for layers `i..j` of one side of the goal `g`. -/
def paletteAt (g : MVarId) (rhs : Bool) (i j : Nat) : MetaM Palette := g.withContext do
  let (l, r) ← Diagram.Tactic.goalSides g
  let e := if rhs then r else l
  let side := if rhs then "rhs" else "lhs"
  let D ← reify e
  let laws ← lawsAt e i j side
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
