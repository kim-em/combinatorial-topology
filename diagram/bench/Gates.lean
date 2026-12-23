import Diagram.Widget
import Tests.Bench.Coupons

/-!
# Timing harness for the provisional performance gates (PLAN §11.2)

Not part of any library and not run in CI: `scripts/bench-gates.sh` runs it with
`lake env lean bench/Gates.lean` (after `lake build DiagramWidget Tests.Bench.Coupons`) and
prints one line per measurement.  Everything runs in one `lean` process after the imports are
loaded, on the statements of `Tests.Bench.Coupons` and on `ladder100` below, with the hypotheses
as local variables:

* `scene`: `sceneOfGoal`, what `rpcScene` computes for the panel (server side; the browser's
  layout and paint are not included);
* `select`: `suggestAll` for a selection of one layer, what `rpcSuggest` computes for the
  selection and its previews (each candidate is checked and its after-scene built), without and
  with the per-document cache of `rpcSuggest`;
* `close`: `proveCoherentModExchange`, the closer of `diagram_close` and `normalize planar`
  (structural isomorphisms and the exchange normal form), which the selection checks;
* `decide`: `decideLayered`, the closer of `decide` in the profile `planar`.

Each is run once (`first`, which fills the caches of the process) and then 30 times (`warm`,
p50 and p95 by nearest rank; `select` cycles through the 30 single-layer selections of the left
side).  The state is restored after every run.  `proof` reports the size of the stored proofs
of the fixtures: the number of distinct subterms of the proof term and of the auxiliary lemmas
it uses.
-/

open Lean Meta Elab Term Diagram.Widget CategoryTheory MonoidalCategory

namespace Diagram.Bench

def ladder100 : Prop :=
  ∀ {C : Type} [Category.{0} C] [MonoidalCategory C] {A B : C}
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
    f25 f26 f27 f28 f29 f30 f31 f32 f33 f34 f35 f36 f37 f38 f39 f40 f41 f42 f43 f44 f45 f46 f47
    f48 f49 : A ⟶ A)
    (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24
    g25 g26 g27 g28 g29 g30 g31 g32 g33 g34 g35 g36 g37 g38 g39 g40 g41 g42 g43 g44 g45 g46 g47
    g48 g49 : B ⟶ B),
      f0 ▷ B ≫ A ◁ g0 ≫ f1 ▷ B ≫ A ◁ g1 ≫ f2 ▷ B ≫ A ◁ g2 ≫ f3 ▷ B ≫ A ◁ g3 ≫ f4 ▷ B ≫ A ◁ g4
      ≫ f5 ▷ B ≫ A ◁ g5 ≫ f6 ▷ B ≫ A ◁ g6 ≫ f7 ▷ B ≫ A ◁ g7 ≫ f8 ▷ B ≫ A ◁ g8 ≫ f9 ▷ B ≫ A ◁ g9
      ≫ f10 ▷ B ≫ A ◁ g10 ≫ f11 ▷ B ≫ A ◁ g11 ≫ f12 ▷ B ≫ A ◁ g12 ≫ f13 ▷ B ≫ A ◁ g13 ≫ f14 ▷ B
      ≫ A ◁ g14 ≫ f15 ▷ B ≫ A ◁ g15 ≫ f16 ▷ B ≫ A ◁ g16 ≫ f17 ▷ B ≫ A ◁ g17 ≫ f18 ▷ B ≫ A ◁ g18
      ≫ f19 ▷ B ≫ A ◁ g19 ≫ f20 ▷ B ≫ A ◁ g20 ≫ f21 ▷ B ≫ A ◁ g21 ≫ f22 ▷ B ≫ A ◁ g22 ≫ f23 ▷ B
      ≫ A ◁ g23 ≫ f24 ▷ B ≫ A ◁ g24 ≫ f25 ▷ B ≫ A ◁ g25 ≫ f26 ▷ B ≫ A ◁ g26 ≫ f27 ▷ B ≫ A ◁ g27
      ≫ f28 ▷ B ≫ A ◁ g28 ≫ f29 ▷ B ≫ A ◁ g29 ≫ f30 ▷ B ≫ A ◁ g30 ≫ f31 ▷ B ≫ A ◁ g31 ≫ f32 ▷ B
      ≫ A ◁ g32 ≫ f33 ▷ B ≫ A ◁ g33 ≫ f34 ▷ B ≫ A ◁ g34 ≫ f35 ▷ B ≫ A ◁ g35 ≫ f36 ▷ B ≫ A ◁ g36
      ≫ f37 ▷ B ≫ A ◁ g37 ≫ f38 ▷ B ≫ A ◁ g38 ≫ f39 ▷ B ≫ A ◁ g39 ≫ f40 ▷ B ≫ A ◁ g40 ≫ f41 ▷ B
      ≫ A ◁ g41 ≫ f42 ▷ B ≫ A ◁ g42 ≫ f43 ▷ B ≫ A ◁ g43 ≫ f44 ▷ B ≫ A ◁ g44 ≫ f45 ▷ B ≫ A ◁ g45
      ≫ f46 ▷ B ≫ A ◁ g46 ≫ f47 ▷ B ≫ A ◁ g47 ≫ f48 ▷ B ≫ A ◁ g48 ≫ f49 ▷ B ≫ A ◁ g49 =
      f0 ▷ B ≫ f1 ▷ B ≫ f2 ▷ B ≫ f3 ▷ B ≫ f4 ▷ B ≫ f5 ▷ B ≫ f6 ▷ B ≫ f7 ▷ B ≫ f8 ▷ B ≫ f9 ▷ B
      ≫ f10 ▷ B ≫ f11 ▷ B ≫ f12 ▷ B ≫ f13 ▷ B ≫ f14 ▷ B ≫ f15 ▷ B ≫ f16 ▷ B ≫ f17 ▷ B ≫ f18 ▷ B
      ≫ f19 ▷ B ≫ f20 ▷ B ≫ f21 ▷ B ≫ f22 ▷ B ≫ f23 ▷ B ≫ f24 ▷ B ≫ f25 ▷ B ≫ f26 ▷ B ≫ f27 ▷ B
      ≫ f28 ▷ B ≫ f29 ▷ B ≫ f30 ▷ B ≫ f31 ▷ B ≫ f32 ▷ B ≫ f33 ▷ B ≫ f34 ▷ B ≫ f35 ▷ B ≫ f36 ▷ B
      ≫ f37 ▷ B ≫ f38 ▷ B ≫ f39 ▷ B ≫ f40 ▷ B ≫ f41 ▷ B ≫ f42 ▷ B ≫ f43 ▷ B ≫ f44 ▷ B ≫ f45 ▷ B
      ≫ f46 ▷ B ≫ f47 ▷ B ≫ f48 ▷ B ≫ f49 ▷ B ≫ A ◁ g0 ≫ A ◁ g1 ≫ A ◁ g2 ≫ A ◁ g3 ≫ A ◁ g4
      ≫ A ◁ g5 ≫ A ◁ g6 ≫ A ◁ g7 ≫ A ◁ g8 ≫ A ◁ g9 ≫ A ◁ g10 ≫ A ◁ g11 ≫ A ◁ g12 ≫ A ◁ g13
      ≫ A ◁ g14 ≫ A ◁ g15 ≫ A ◁ g16 ≫ A ◁ g17 ≫ A ◁ g18 ≫ A ◁ g19 ≫ A ◁ g20 ≫ A ◁ g21 ≫ A ◁ g22
      ≫ A ◁ g23 ≫ A ◁ g24 ≫ A ◁ g25 ≫ A ◁ g26 ≫ A ◁ g27 ≫ A ◁ g28 ≫ A ◁ g29 ≫ A ◁ g30 ≫ A ◁ g31
      ≫ A ◁ g32 ≫ A ◁ g33 ≫ A ◁ g34 ≫ A ◁ g35 ≫ A ◁ g36 ≫ A ◁ g37 ≫ A ◁ g38 ≫ A ◁ g39 ≫ A ◁ g40
      ≫ A ◁ g41 ≫ A ◁ g42 ≫ A ◁ g43 ≫ A ◁ g44 ≫ A ◁ g45 ≫ A ◁ g46 ≫ A ◁ g47 ≫ A ◁ g48 ≫ A ◁ g49

/-- Milliseconds since an arbitrary origin. -/
def nowMs : IO Float := return (← IO.monoNanosNow).toFloat / 1.0e6

/-- The `q`-quantile by nearest rank. -/
def quantile (xs : Array Float) (q : Float) : Float :=
  let s := xs.qsort (· < ·)
  let k := (q * s.size.toFloat).ceil.toUInt64.toNat
  s[k - 1]?.getD 0

def fmt (x : Float) : String :=
  let t := (x * 10).round.toUInt64.toNat
  s!"{t / 10}.{t % 10}"

/-- Run `act 0` once and then `act 1 … act n`, restoring the state after each run; print the times. -/
def measure (label : String) (n : Nat) (act : Nat → TermElabM Unit) : TermElabM Unit := do
  let once (i : Nat) : TermElabM Float := do
    let s ← saveState
    let t0 ← nowMs
    act i
    let t1 ← nowMs
    s.restore
    return t1 - t0
  let first ← once 0
  let mut warm := #[]
  for i in [0:n] do
    warm := warm.push (← once (i + 1))
  IO.println s!"{label}: first {fmt first} ms, warm p50 {fmt (quantile warm 0.5)} ms, \
    p95 {fmt (quantile warm 0.95)} ms, max {fmt (quantile warm 1.0)} ms ({n} runs)"

/-- The statement of a theorem, or the value of a definition of a proposition. -/
def stmtOf (c : Name) : MetaM Expr := do
  let info ← getConstInfo c
  let e := match info with
    | .defnInfo d => d.value
    | i => i.type
  return e.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => Level.zero)

/-- Run `k` on a goal for the statement of `c`, with its hypotheses as local variables. -/
def onGoal (c : Name) (k : MVarId → TermElabM Unit) : TermElabM Unit := do
  forallTelescope (← stmtOf c) fun _ body => do
    let g ← mkFreshExprMVar body
    k g.mvarId!

/-- The number of layers of the left side. -/
def lhsLayers (g : MVarId) : MetaM Nat := g.withContext do
  let (l, _) ← Diagram.Tactic.goalSides g
  return (← Diagram.Conventional.reify l).layers.size

def benchScene (c : Name) : TermElabM Unit := onGoal c fun g => do
  let n ← lhsLayers g
  measure s!"scene  {c} ({n} layers)" 30 fun _ => discard <| sceneOfGoal 0 g

/-- Selections: the first run selects layers `1, 2`, the warm runs each single layer in turn.
With `cached`, the per-document cache of `rpcSuggest` is used (one key per goal), as in the
editor: checks of a tactic line that does not depend on the selection (`diagram_close`) are
then made once per goal. -/
def benchSelect (c : Name) (cached : Bool) : TermElabM Unit := onGoal c fun g => do
  let n ← lhsLayers g
  let t ← g.withContext (ruleTable #[])
  let key := if cached then some s!"bench:{c}" else none
  measure s!"select {c} ({n} layers{if cached then ", editor cache" else ""})" 30 fun i =>
    let layers := if i = 0 then #[0, 1] else #[(i - 1) % n]
    discard <| suggestAll g t 0 { side := "lhs", layers } (cacheKey? := key)

def benchDecide (c : Name) : TermElabM Unit := onGoal c fun g => do
  let n ← lhsLayers g
  measure s!"decide {c} ({n} layers)" 30 fun _ => g.withContext do
    let (l, r) ← Diagram.Tactic.goalSides g
    match ← Diagram.Conventional.decideLayered l r with
    | .equal _ => pure ()
    | _ => throwError "not decided"

def benchClose (c : Name) : TermElabM Unit := onGoal c fun g => do
  let n ← lhsLayers g
  measure s!"close  {c} ({n} layers)" 30 fun _ => g.withContext do
    let (l, r) ← Diagram.Tactic.goalSides g
    discard <| Diagram.Conventional.proveCoherentModExchange l r

/-- Distinct subterms of `e`. -/
partial def subterms (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .app f a => subterms f; subterms a
  | .lam _ t b _ | .forallE _ t b _ => subterms t; subterms b
  | .letE _ t v b _ => subterms t; subterms v; subterms b
  | .mdata _ b | .proj _ _ b => subterms b
  | _ => pure ()

/-- The auxiliary lemmas (constants named under `c`) used by `c`, transitively. -/
partial def auxOf (env : Environment) (c : Name) (acc : Array Name) : Array Name := Id.run do
  let some (.thmInfo t) := env.find? c | return acc
  let mut acc := acc
  for d in t.value.getUsedConstants do
    if c.isPrefixOf d && d != c && !acc.contains d then
      acc := auxOf env d (acc.push d)
  return acc

def proofSize (c : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? c | throwError "no theorem {c}"
  let aux := auxOf env c #[]
  let mut total := ((subterms t.value).run {}).2.size
  for a in aux do
    if let some (.thmInfo ta) := env.find? a then
      total := total + ((subterms ta.value).run {}).2.size
  IO.println s!"proof  {c}: {((subterms t.value).run {}).2.size} distinct subterms in the term, \
    {aux.size} auxiliary lemmas, {total} distinct subterms in all"

set_option maxHeartbeats 0 in
#eval show TermElabM Unit from do
  benchScene ``Tests.Bench.ladder30
  benchScene ``Tests.Bench.mixed30
  benchScene ``ladder100
  benchSelect ``Tests.Bench.ladder30 false
  benchSelect ``Tests.Bench.mixed30 false
  benchSelect ``Tests.Bench.ladder30 true
  benchSelect ``Tests.Bench.mixed30 true
  benchClose ``Tests.Bench.ladder30
  benchClose ``Tests.Bench.mixed30
  benchDecide ``Tests.Bench.ladder30
  benchDecide ``Tests.Bench.mixed30
  proofSize ``Tests.Bench.ladder30
  proofSize ``Tests.Bench.mixed30
  let st ← IO.FS.readFile "/proc/self/status"
  for l in st.splitOn "\n" do
    if l.startsWith "VmHWM" then IO.println s!"memory {l.replace "\t" " "}"

end Diagram.Bench
