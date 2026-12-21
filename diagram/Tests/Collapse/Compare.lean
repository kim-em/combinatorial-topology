import Diagram.Collapse.Check
import Diagram.Tactic.Internal

/-! # K3 gate (ii): H's comparison does not entail `LocalTyped`

H's typechecker (`hcCheck`, collapsed chains compared as sets) against K2's reference predicate
`LocalTyped`, by `decide +kernel` on K1's monoid.

* It accepts the generators and composites K2 accepts.
* **Counterexample** `eff`: the counit-like `e : id x ⇒ f` with *two* outputs `f f`.  The code
  passes K0's check and decodes; H accepts it; `LocalTyped` fails.  The two `f`s carry the same
  port label of `e`, and all `x`s carry `e`'s single `x` port, so every labelled collapsed
  chain of `eff` already occurs for `e`: set deduplication forgets the multiplicity.
  homotopy-rs itself rejects `eff`, because its labels keep `e`'s two target `x`s apart; our port
  with H's labels rejects it too (`sigH`, below).  The counterexample is about H's comparison
  over K1's label model.
* Orientation and port order are not lost: wrong orientations (central or not), a mislabelled
  port and swapped input ports of `m` are rejected by H as by K2.
* Coverage: H never compares the regular points of singular slices, nor singular points that are
  not targets.  On these examples every such point is typed (`pointOK`).

So gate (ii) fails, and `hcCheck` is only a proposal filter: `filteredCheck` also requires the
reference witness `checkLocal` (`filteredCheck_sound`). -/

open Diagram.Internal Diagram.Typing Diagram.Core Diagram.Collapse

namespace K3CompareTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

set_option maxRecDepth 100000

/-! ## H accepts what K2 accepts -/

example : hcCheck Mon 0 Mon.x = true := by decide +kernel
example : hcCheck Mon 1 Mon.f = true := by decide +kernel
example : hcCheck Mon 2 Mon.m = true := by decide +kernel
example : hcCheck Mon 2 Mon.e = true := by decide +kernel
example : hcCheck Mon 2 (diagram% Mon ((m f) ; m)) = true := by decide +kernel
example : hcCheck Mon 2 (diagram% Mon (f m)) = true := by decide +kernel

/-! ## The center and the collapsed chains, checked independently -/

/-- The exploded graph of a code. -/
def G (n : Nat) (d : Diag n) : Graph Height LMor :=
  match decD Mon.sig n d with
  | some X => graphOf Mon.sig n X
  | none => ⟨[], []⟩

/-- `m`'s center is node 6, every node has an edge into it, and the collapsed chains are chains
of H's quotient. -/
example : center (G 2 Mon.m) 2 = some 6 ∧ centerOK (G 2 Mon.m) 2 6 = true ∧
    chainsOK (G 2 Mon.m) (hcRun labOps (G 2 Mon.m)).1.π 2 = true := by decide +kernel

/-- `m` has 13 distinct labelled collapsed chains. -/
example : ((chainSet labOps (G 2 Mon.m) 2).map List.length) = some 13 := by decide +kernel

/-! ## The counterexample -/

def gx : Cell0 := ⟨⟨0, 0⟩, .pos⟩
def gf : Cell0 := ⟨⟨1, 1⟩, .pos⟩
def ge : Cell0 := ⟨⟨3, 2⟩, .pos⟩
/-- `x → e` at `e`'s only `x` port. -/
def xe : Rew0 := .step gx ge (some ⟨⟨.source, 1⟩, [[]]⟩)
/-- `f → e` at `e`'s only `f` port. -/
def fe : Rew0 := .step gf ge (some ⟨⟨.target, 0⟩, [[.singular 0]]⟩)
def xfS : Rew0 := .step gx gf (some ⟨⟨.source, 0⟩, [[]]⟩)
def xfT : Rew0 := .step gx gf (some ⟨⟨.target, 0⟩, [[]]⟩)
def fcs : Cospan (Rew 0) := ⟨(xfS : Rew 0), (xfT : Rew 0)⟩

/-- `e` with two outputs: `x ⇒ f f`, both `f`s sent to the one `e`. -/
def eff : Diag 2 :=
  (⟨(⟨(gx : Diag 0), []⟩ : DiagN (Diag 0) (Rew 0)),
    [⟨([⟨0, ⟨[], ⟨(xe : Rew 0), (xe : Rew 0)⟩, [(xe : Rew 0)], []⟩⟩] : List (Cone (Rew 0))),
      ([⟨0, ⟨[fcs, fcs], ⟨(xe : Rew 0), (xe : Rew 0)⟩, [(xe : Rew 0), (xe : Rew 0), (xe : Rew 0)],
        [(fe : Rew 0), (fe : Rew 0)]⟩⟩] : List (Cone (Rew 0)))⟩]⟩ : DiagN (Diag 1) (Rew 1))

/-- It is a well-formed code (K0) and decodes. -/
example : isOk (eff.check Mon.sig) = true := by decide +kernel
example : (decD Mon.sig 2 eff).isSome = true := by decide +kernel

/-- **H accepts it.** -/
example : hcCheck Mon 2 eff = true := by decide +kernel

/-- **K2 rejects it**: the neighbourhood of `e` is not `e`'s cone. -/
example : ¬ LocalTyped Mon 2 eff := by decide +kernel

/-- The failing point is `e` itself, the one H compares. -/
example : pointOK Mon 2 eff [.singular 0, .singular 0] = false := by decide +kernel
example : (decD Mon.sig 2 eff).map (hcTopPoints Mon.sig 1) =
    some [([.singular 0, .singular 0], ge)] := by decide +kernel

/-- So gate (ii) fails: H's acceptance does not entail the reference condition. -/
theorem gate_ii_fails : ¬ ∀ d : Diag 2, hcCheck Mon 2 d = true → LocalTyped Mon 2 d :=
  fun h => (by decide +kernel : ¬ LocalTyped Mon 2 eff) (h eff (by decide +kernel))

/-- Its chain set is `e`'s, although its center has two `f`s below it. -/
example : sameChains (chainSet labOps (G 2 eff) 2) (chainSet labOps (G 2 Mon.e) 2) = true ∧
    center (G 2 eff) 2 = some 2 ∧ centerOK (G 2 eff) 2 2 = true := by decide +kernel

/-- The filter with reference witness rejects it. -/
example : filteredCheck Mon 2 eff = false := by decide +kernel

/-! ## Against homotopy-rs itself: the counterexample needs K1's labels

Built in homotopy-core at `c51f0cd7` from `e`'s own cone, H's `eff` passes `check(true)` and
is **rejected** by `typecheck` (`IllTyped`), with either labelling of the middle `x`.  H labels
the two target `x`s of `e` differently, `(Target, 0, {[r₀]})` and `(Target, 0, {[r₁]})`, while K1
identifies them into the one port `(source, 1, [[]])` of `e`.  With H's labels our port rejects
`eff` too and still accepts `e`: the divergence is in the label model, not in `hcCheck`. -/

def lS1 : FrameLabel := ⟨⟨.source, 1⟩, [[]]⟩
def lT1 : FrameLabel := ⟨⟨.target, 1⟩, [[]]⟩
def lR0 : FrameLabel := ⟨⟨.target, 0⟩, [[.regular 0]]⟩
def lR1 : FrameLabel := ⟨⟨.target, 0⟩, [[.regular 1]]⟩
def lF : FrameLabel := ⟨⟨.target, 0⟩, [[.singular 0]]⟩
def xeH (l : FrameLabel) : Rew 0 := (Rew0.step gx ge (some l) : Rew0)
def feH : Rew 0 := (Rew0.step gf ge (some lF) : Rew0)

/-- `e` with `k` outputs, with H's labels (the regular slices of the backward cone are `regs`). -/
def eH (regs : List FrameLabel) (k : Nat) : Diag 2 :=
  (⟨(⟨(gx : Diag 0), []⟩ : DiagN (Diag 0) (Rew 0)),
    [⟨([⟨0, ⟨[], ⟨xeH lS1, xeH lT1⟩, [xeH lS1], []⟩⟩] : List (Cone (Rew 0))),
      ([⟨0, ⟨List.replicate k fcs, ⟨xeH lS1, xeH lT1⟩, regs.map xeH, List.replicate k feH⟩⟩] :
        List (Cone (Rew 0)))⟩]⟩ : DiagN (Diag 1) (Rew 1))

/-- `Mon`'s signature with H's ports for `e` and the two composites `x → f → e`. -/
def sigH : Signature :=
  { gens := Mon.sig.gens.map fun g => if g.gen.id = 3 then
      ⟨⟨3, 2⟩, true, [(lS1, ⟨0, 0⟩), (lT1, ⟨0, 0⟩), (lR0, ⟨0, 0⟩), (lR1, ⟨0, 0⟩), (lF, ⟨1, 1⟩)], false⟩ else g
    rules := [⟨some ⟨⟨.source, 0⟩, [[]]⟩, ⟨1, 1⟩, some lF, ⟨3, 2⟩, some lR0⟩,
              ⟨some ⟨⟨.target, 0⟩, [[]]⟩, ⟨1, 1⟩, some lF, ⟨3, 2⟩, some lR1⟩] ++ Mon.sig.rules }

def conesH : List (Option (Σ n, Diag n)) := Mon.cones.set 3 (some ⟨2, eH [lR0, lR1] 1⟩)

/-- With H's labels: `e` is accepted, both labellings of `eff` are rejected, as in homotopy-rs. -/
example : hcCheckW sigH conesH 2 (eH [lR0, lR1] 1) = true ∧
    hcCheckW sigH conesH 2 (eH [lR0, lR1, lR1] 2) = false ∧
    hcCheckW sigH conesH 2 (eH [lR0, lR0, lR1] 2) = false := by decide +kernel

/-! ## Orientation and port order are not lost -/

/-- Relabel the 0-cells and frame labels of a rewrite. -/
def mapR (φ : Cell0 → Cell0) (ψ : Option FrameLabel → Option FrameLabel) :
    (n : Nat) → Rew n → Rew n
  | 0, r => match (r : Rew0) with
    | Rew0.id => (Rew0.id : Rew0)
    | Rew0.step a b l => (Rew0.step (φ a) (φ b) (ψ l) : Rew0)
  | n + 1, r => ((show List (Cone (Rew n)) from r).map fun c =>
      { c with body :=
        { source := c.body.source.map (fun s => ⟨mapR φ ψ n s.fwd, mapR φ ψ n s.bwd⟩),
          target := ⟨mapR φ ψ n c.body.target.fwd, mapR φ ψ n c.body.target.bwd⟩,
          reg := c.body.reg.map (mapR φ ψ n),
          sing := c.body.sing.map (mapR φ ψ n) } } : List (Cone (Rew n)))

/-- Relabel the 0-cells and frame labels of a diagram. -/
def mapD (φ : Cell0 → Cell0) (ψ : Option FrameLabel → Option FrameLabel) :
    (n : Nat) → Diag n → Diag n
  | 0, d => φ (show Cell0 from d)
  | n + 1, d =>
    let d' := (show DiagN (Diag n) (Rew n) from d)
    (⟨mapD φ ψ n d'.source,
      d'.cospans.map (fun s => ⟨mapR φ ψ n s.fwd, mapR φ ψ n s.bwd⟩)⟩ : DiagN (Diag n) (Rew n))

/-- Negative orientation on the central `m`, on the `f`s, on the `x`s. -/
def negM : Diag 2 := mapD (fun c => if c.gen.id = 2 then { c with ori := .neg } else c) id 2 Mon.m
def negF : Diag 2 := mapD (fun c => if c.gen.id = 1 then { c with ori := .neg } else c) id 2 Mon.m
def negX : Diag 2 := mapD (fun c => if c.gen.id = 0 then { c with ori := .neg } else c) id 2 Mon.m

/-- `m`'s two inputs with their port labels swapped. -/
def swapIn : Diag 2 :=
  mapD id (fun l => match l with
    | some ⟨⟨.source, 0⟩, [[.singular 0]]⟩ => some ⟨⟨.source, 0⟩, [[.singular 1]]⟩
    | some ⟨⟨.source, 0⟩, [[.singular 1]]⟩ => some ⟨⟨.source, 0⟩, [[.singular 0]]⟩
    | l => l) 2 Mon.m

example : hcCheck Mon 2 negM = false ∧ hcCheck Mon 2 negF = false ∧ hcCheck Mon 2 negX = false ∧
    hcCheck Mon 2 swapIn = false := by decide +kernel
example : ¬ LocalTyped Mon 2 negM ∧ ¬ LocalTyped Mon 2 negF ∧ ¬ LocalTyped Mon 2 negX ∧
    ¬ LocalTyped Mon 2 swapIn := by decide +kernel

/-! ## Coverage: the points H does not compare -/

/-- The points of a code that H never compares, with K2's verdict on each. -/
def uncovered (m : Nat) (d : Diag m) : List (List Height × Bool) :=
  match decD Mon.sig m d with
  | some X => ((Diagram.Typing.points Mon.sig m d).filter fun p => p ∉ hcCovered Mon.sig m X).map
      fun p => (p, pointOK Mon m d p)
  | none => []

/-- In `m`, the two `x`s of the singular slice. -/
example : uncovered 2 Mon.m = [([.singular 0, .regular 0], true), ([.singular 0, .regular 1], true)] := by
  decide +kernel

/-- In `(m f) ; m`, also the `f` that passes the first `m` (a singular point, not a target). -/
example : uncovered 2 (diagram% Mon ((m f) ; m)) =
    [([.singular 0, .regular 0], true), ([.singular 0, .regular 1], true),
     ([.singular 0, .singular 1], true), ([.singular 0, .regular 2], true),
     ([.singular 1, .regular 0], true), ([.singular 1, .regular 1], true)] := by
  decide +kernel

/-- info: 'Diagram.Collapse.filteredCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms filteredCheck_sound
/-- info: 'K3CompareTest.gate_ii_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gate_ii_fails

end K3CompareTest
