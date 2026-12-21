import Diagram.Conventional.Layered

/-!
# Pattern selection, automatic exposure and insertion for layered diagrams

`Diagram.Conventional.rewriteBlock` rewrites a *contiguous* range of layers given by number.  This
file adds the two things a reader actually wants to say:

* **"rewrite with this rule, wherever it applies"** (`rewriteAuto`).  The left-hand side `l` of
  the rule is read as a layered pattern.  We look for subsequences of layers of the goal whose
  atoms unify, in order, with the atoms of the pattern; for each such subsequence we *plan* a
  sequence of interchanges that moves the interleaved, independent layers out of the way (upwards
  if possible, otherwise downwards), simulate it on the layer table, and check that the selected
  layers then sit at the same relative wire offsets as in the pattern.  This is "selection under
  whiskering": the selection may sit under any whiskers and be interleaved with unrelated events.
  A selection that would require exchanging dependent layers is refused.  If more than one
  occurrence survives, the move fails and lists them; `occ n` picks one explicitly.
* **"insert this structural identity here"** (`insertAt`): rewriting an empty selection at a
  boundary, with a rule whose left-hand side is a structural isomorphism (e.g.
  `← ComonObj.comul_counit A`, read as `(ρ_ A).inv = Δ ≫ A ◁ ε`).

Every move is proved as in `Layered.lean`: the planned exchanges are performed one at a time by
`exchangeLayers`, and the final rewrite by `rewriteBlock`, so no new trusted code is involved.
-/

namespace Diagram.Conventional

open Lean Meta
open CategoryTheory MonoidalCategory
open Diagram.Tactic.MathlibCompat

/-! ## Simulating interchanges on the layer table -/

deriving instance Inhabited for RawLayer

/-- The layers `(lower', upper')` obtained by exchanging an upper layer `a` with the layer `b`
directly below it, exactly as `exchangeLayers` displays them; `none` if they are dependent. -/
def simSwap (a b : Layer) : Option (Layer × Layer) :=
  let p := a.pos
  let q := b.pos
  if p + a.tgt.length ≤ q then
    let mid := b.left.drop (p + a.tgt.length)
    some ({ b with left := a.left ++ a.src ++ mid }, { a with right := mid ++ b.tgt ++ b.right })
  else if q + b.src.length ≤ p then
    let mid := a.left.drop (q + b.src.length)
    some ({ b with right := mid ++ a.src ++ a.right }, { a with left := b.left ++ b.tgt ++ mid })
  else none

/-- Exchange positions `i` and `i+1` (0-based) of a layer list, if possible. -/
def simSwapAt (ls : Array Layer) (i : Nat) : Option (Array Layer) := do
  guard (i + 1 < ls.size)
  let (lb, la) ← simSwap ls[i]! ls[i+1]!
  return (ls.set! i lb).set! (i + 1) la

/-- A plan: the exchanges to perform (0-based upper index of each swap, in order), the final
layer table and the 0-based start of the selected (now contiguous) block. -/
structure ExposePlan where
  swaps : Array Nat
  layers : Array Layer
  start : Nat
deriving Inhabited

/-- Plan the exchanges that make the selected layers `sel` (0-based, increasing) contiguous.
Interleaved layers are moved up past the block when possible, otherwise down past it. -/
def planExpose (ls : Array Layer) (sel : List Nat) : Option ExposePlan := Id.run do
  let some first := sel.head? | return none
  -- `tag[i] = true` iff the layer currently at position `i` is selected.
  let mut cur := ls
  let mut tag : Array Bool := (List.range ls.size).toArray.map (sel.contains ·)
  let mut swaps : Array Nat := #[]
  let mut downs : Array Nat := #[]   -- indices (current) of layers that must go down
  -- Phase 1: move each interleaved layer up, top to bottom.
  let mut i := first + 1
  let mut top := first               -- current position of the first selected layer
  let last := sel.getLast!
  let mut lastPos := last
  while i < lastPos do
    if tag[i]! then i := i + 1; continue
    -- try to bubble layer `i` up to position `top`
    let mut trial := cur
    let mut trialSwaps : Array Nat := #[]
    let mut ok := true
    let mut j := i
    while j > top do
      match simSwapAt trial (j - 1) with
      | some t => trial := t; trialSwaps := trialSwaps.push (j - 1); j := j - 1
      | none => ok := false; break
    if ok then
      cur := trial
      swaps := swaps ++ trialSwaps
      -- the moved layer is now at `top`; everything in `top..i-1` shifted down by one
      let t := tag[i]!
      let mut tag' := tag
      let mut k := i
      while k > top do
        tag' := tag'.set! k tag'[k-1]!
        k := k - 1
      tag := tag'.set! top t
      -- shift pending down-movers
      downs := downs.map (fun d => if top ≤ d ∧ d < i then d + 1 else d)
      top := top + 1
      i := i + 1
    else
      downs := downs.push i
      i := i + 1
  -- Phase 2: move the remaining interleaved layers down, bottom to top.
  for d in downs.reverse do
    let mut j := d
    -- find the current last selected position
    let mut lp := 0
    for k in [0:tag.size] do
      if tag[k]! then lp := k
    while j < lp do
      match simSwapAt cur j with
      | some t =>
        cur := t
        swaps := swaps.push j
        let tj := tag[j]!
        tag := (tag.set! j tag[j+1]!).set! (j + 1) tj
        j := j + 1
      | none => return none
  -- The selected layers must now be contiguous.
  let idx := (List.range tag.size).filter (tag[·]!)
  let some s := idx.head? | return none
  unless idx == List.range' s idx.length do return none
  return some { swaps, layers := cur, start := s }

/-! ## Matching a rule against the goal -/

/-- A candidate occurrence of a rule. -/
structure Occurrence where
  /-- The selected layers of the goal, 0-based. -/
  sel : List Nat
  /-- The rule, with its metavariables instantiated for this occurrence. -/
  rule : Expr
  plan : ExposePlan
deriving Inhabited

/-- All increasing index sequences of `ls` whose atoms unify in order with `pat`.  For each, the
rule `h` is instantiated and returned (the metavariable context is restored afterwards). -/
partial def matchAtoms (ls : Array Layer) (pat : List Expr) (h : Expr) :
    MetaM (Array (List Nat × Expr)) := do
  let rec go (j : Nat) (from_ : Nat) (pat : List Expr) (acc : List Nat) :
      MetaM (Array (List Nat × Expr)) := do
    match pat with
    | [] => return #[(acc.reverse, ← instantiateMVars h)]
    | p :: ps =>
      let mut out := #[]
      for i in [from_:ls.size] do
        let s ← saveState
        try
          if ← isDefEq ls[i]!.atom p then
            out := out ++ (← go (j + 1) (i + 1) ps (i :: acc))
        catch _ => pure ()
        s.restore
      return out
  go 0 0 pat []

/-- Run `k` on `e` with its expression metavariables replaced by local hypotheses (in dependency
order), and translate the atoms of the result back.  Mathlib's reifier cannot read a pattern with
metavariables (it gets stuck on their instances), but reads the same pattern over free variables. -/
partial def withMVarsAsFVars {α : Type} (e : Expr) (k : Expr → (Expr → Expr) → MetaM α) :
    MetaM α := do
  let e ← instantiateMVars e
  -- close the set of metavariables under types
  let mut ms : Array MVarId := (← getMVars e)
  let mut i := 0
  while i < ms.size do
    for m' in ← getMVars (← instantiateMVars (← ms[i]!.getType)) do
      unless ms.contains m' do ms := ms.push m'
    i := i + 1
  let rec go (pending : List MVarId) (sub : Array (MVarId × Expr)) : MetaM α := do
    let substE (x : Expr) : Expr := x.replace fun
      | .mvar m => (sub.find? (·.1 == m)).map (·.2)
      | _ => none
    match pending with
    | [] =>
      let back (x : Expr) : Expr := x.replace fun
        | .fvar f => (sub.find? (·.2 == .fvar f)).map (.mvar ·.1)
        | _ => none
      k (substE e) back
    | _ =>
      -- pick a metavariable whose type mentions no pending metavariable
      let mut pick : Option (MVarId × Expr) := none
      for m in pending do
        let ty := substE (← instantiateMVars (← m.getType))
        if (← getMVars ty).all (!pending.contains ·) then pick := some (m, ty); break
      let some (m, ty) := pick | throwError "diagram: cyclic metavariable types in a rule"
      withLocalDeclD `x ty fun x => go (pending.filter (· != m)) (sub.push (m, x))
  go ms.toList #[]

/-- The layers of the left-hand side of a rule, which may contain metavariables. -/
def reifyPattern (l : Expr) : MetaM (Array Layer) := do
  if !(← instantiateMVars l).hasExprMVar then return (← reify l).layers
  withMVarsAsFVars l fun l' back => do
    let P ← reify l'
    return P.layers.map fun ℓ => { ℓ with atom := back ℓ.atom }

/-- Do the selected (contiguous) layers `block` sit at the relative wire offsets of the rule
layers `rule`? -/
def offsetsMatch (block rule : List Layer) : Bool :=
  block.length == rule.length && Id.run do
    let some b₀ := block.head? | return false
    let some r₀ := rule.head? | return false
    if b₀.left.length < r₀.left.length then return false
    let dl := b₀.left.length - r₀.left.length
    if b₀.right.length < r₀.right.length then return false
    let dr := b₀.right.length - r₀.right.length
    (block.zip rule).all fun (b, r) =>
      b.left.length == r.left.length + dl && b.right.length == r.right.length + dr &&
      b.src.length == r.src.length && b.tgt.length == r.tgt.length

/-- Find the occurrences of the left-hand side of `h : l = r` in `e`. -/
def findOccurrences (e h : Expr) : MetaM (LDiagram × Array Occurrence) := do
  let D ← reify e
  let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq?
    | throwError "diagram: rule is not an equation: {← inferType h}"
  let P ← reifyPattern l
  if P.isEmpty then
    throwError "diagram: the left-hand side of the rule{indentExpr l}\nhas no non-structural \
      layers; use `diagram_insert` to insert a structural identity"
  let cands ← matchAtoms D.layers (P.toList.map (·.atom)) h
  let mut out := #[]
  for (sel, hInst) in cands do
    let some (_, lInst, _) := (← whnfR (← inferType hInst)).eq? | continue
    if lInst.hasExprMVar then continue
    let R ← reify lInst
    let some plan := planExpose D.layers sel | continue
    let block := (plan.layers.toList.drop plan.start).take R.layers.size
    if offsetsMatch block R.layers.toList then
      out := out.push { sel, rule := hInst, plan }
  return (D, out)

/-- Rewrite with `h : l = r` at the (unique, or `occ`-th) occurrence of `l` in `e`, exposing the
occurrence by proved interchanges first.  Returns `(e', proof of e = e', message)`. -/
def rewriteAuto (e h : Expr) (occ : Option Nat := none) : MetaM (Expr × Expr × MessageData) := do
  let (_, occs) ← findOccurrences e h
  let some (_, l, _) := (← whnfR (← instantiateMVars (← inferType h))).eq? | unreachable!
  let o ← match occ, occs.toList with
    | none, [o] => pure o
    | none, [] => throwError "diagram: no occurrence of{indentExpr l}\nthat can be exposed by \
        exchanges of independent layers"
    | none, os => throwError "diagram: {os.length} occurrences of{indentExpr l}\nat layers \
        {os.map (·.sel.map (· + 1))}; choose one with `occ n`"
    | some n, os =>
      if 1 ≤ n ∧ n ≤ os.length then pure os[n - 1]!
      else throwError "diagram: occurrence {n} requested but there are {os.length} occurrences \
        of{indentExpr l}\nat layers {os.map (·.sel.map (· + 1))}"
  -- Commit the metavariable assignments of the chosen occurrence (so that pending instance
  -- problems of the elaborated rule are solved).
  unless ← isDefEq h o.rule do
    throwError "diagram: internal error: could not commit the chosen occurrence"
  -- Perform the planned exchanges.
  let mut cur := e
  let mut pf ← mkEqRefl e
  for i in o.plan.swaps do
    let (e', p) ← exchangeLayers cur (i + 1)
    pf ← mkEqTrans pf p
    cur := e'
  let k := (← reify (← instantiateMVars (← whnfR (← inferType o.rule)).eq?.get!.2.1)).layers.size
  let (e', p) ← rewriteBlock cur (o.plan.start + 1) (o.plan.start + k) o.rule
  let msg := m!"layers {o.sel.map (· + 1)} via {o.plan.swaps.size} exchange(s), then rewrite \
    at {o.plan.start + 1}..{o.plan.start + k}"
  return (e', ← mkEqTrans pf p, msg)

/-! ## Insertion of a structural identity -/

/-- The wires of boundary `k` (0 = source) of a diagram. -/
def LDiagram.boundaryWires (D : LDiagram) (k : Nat) : MetaM (List Expr) := do
  if k == 0 then
    match D.layers[0]? with
    | some ℓ => return ℓ.srcWires
    | none => objWires D.src
  else
    match D.layers[k - 1]? with
    | some ℓ => return ℓ.tgtWires
    | none => throwError "diagram: boundary {k} is out of range \
        (the diagram has {D.layers.size} layers)"

/-- Insert the right-hand side of `h : l = r`, where `l` is structural, at boundary `k`
(0 = top) of `e`, on the wires starting at position `w` (0-based). -/
def insertAt (e : Expr) (k w : Nat) (h : Expr) : MetaM (Expr × Expr) := do
  let D ← reify e
  let some (_, l, r) := (← whnfR (← instantiateMVars (← inferType h))).eq?
    | throwError "diagram: rule is not an equation: {← inferType h}"
  let wires ← D.boundaryWires k
  let (lX, _) ← homEnds l
  let ruleW ← objWires (← instantiateMVars lX)
  unless w + ruleW.length ≤ wires.length do
    throwError "diagram: boundary {k} has {wires.length} wire(s); cannot place {ruleW.length} \
      at position {w}"
  let window := (wires.drop w).take ruleW.length
  for (a, b) in window.zip ruleW do
    unless ← isDefEq a b do
      throwError "diagram: wire {a} at boundary {k} does not match the rule's input {b}"
  let l ← instantiateMVars l
  let r ← instantiateMVars r
  let h ← instantiateMVars h
  if h.hasExprMVar then
    throwError "diagram: rule has uninstantiated metavariables{indentExpr (← inferType h)}"
  unless (← reify l).layers.isEmpty do
    throwError "diagram: `diagram_insert` needs a rule whose left-hand side is structural{indentExpr l}"
  let Lt := wires.take w
  let Rt := wires.drop (w + ruleW.length)
  let pre ← (D.layers.toList.take k).mapM Layer.toExpr
  let post ← (D.layers.toList.drop k).mapM Layer.toExpr
  let mkSide (x : Expr) : MetaM Expr := do glue D.src D.tgt (pre ++ [← wrap Lt x Rt] ++ post)
  let eBefore ← mkSide l
  let p₁ ← proveCoherent e eBefore
  let lam ← withLocalDeclD `x (← inferType l) fun x => do mkLambdaFVars #[x] (← mkSide x)
  let eAfter ← mkSide r
  let p₂ ← mkExpectedTypeHint (← mkCongrArg lam h) (← mkEq eBefore eAfter)
  let (eCanon, p₃) ← canonicalize eAfter
  return (eCanon, ← mkEqTrans (← mkEqTrans p₁ p₂) p₃)

/-! ## Closing up to interchange -/

/-- Same layer (atom and position)? -/
def Layer.sameAs (a b : Layer) : MetaM Bool := do
  if a.left.length != b.left.length || a.right.length != b.right.length then return false
  if a.src.length != b.src.length || a.tgt.length != b.tgt.length then return false
  withReducible <| isDefEq a.atom b.atom

/-- Search (breadth first, at most `maxDepth` exchanges) for a sequence of interchanges turning the
layer table `src` into `tgt`.  Returns the 0-based upper index of each swap. -/
def findExchanges (src tgt : Array Layer) (maxDepth : Nat := 6) : MetaM (Option (Array Nat)) := do
  if src.size != tgt.size then return none
  let done (ls : Array Layer) : MetaM Bool := do
    for (a, b) in ls.zip tgt do
      unless ← a.sameAs b do return false
    return true
  let key (ls : Array (Nat × Layer)) : List (Nat × Nat) := ls.toList.map fun (i, ℓ) => (i, ℓ.pos)
  let start := (List.range src.size).toArray.zip src
  let mut frontier : Array (Array (Nat × Layer) × Array Nat) := #[(start, #[])]
  let mut seen : Array (List (Nat × Nat)) := #[key start]
  for _ in [0:maxDepth + 1] do
    let mut next := #[]
    for (ls, path) in frontier do
      if ← done (ls.map (·.2)) then return some path
      for i in [0:ls.size - 1] do
        let some (lb, la) := simSwap ls[i]!.2 ls[i+1]!.2 | continue
        let ls' := (ls.set! i (ls[i+1]!.1, lb)).set! (i + 1) (ls[i]!.1, la)
        let k := key ls'
        if seen.contains k then continue
        seen := seen.push k
        next := next.push (ls', path.push i)
    frontier := next
  return none

/-- Prove `lhs = rhs` when the two sides have the same layers up to interchanges of independent
layers (found by `findExchanges`) and coherence. -/
def proveUpToExchange (lhs rhs : Expr) : MetaM Expr := do
  let D ← reify lhs
  let E ← reify rhs
  let some swaps ← findExchanges D.layers E.layers
    | throwError "diagram: the two sides do not have the same layers up to interchange \
        (searched up to 6 exchanges)"
  let mut cur := lhs
  let mut pf ← mkEqRefl lhs
  for i in swaps do
    let (e', p) ← exchangeLayers cur (i + 1)
    pf ← mkEqTrans pf p
    cur := e'
  mkEqTrans pf (← proveCoherent cur rhs)

end Diagram.Conventional
