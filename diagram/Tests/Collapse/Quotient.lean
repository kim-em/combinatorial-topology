import Diagram.Collapse.Explode
import Diagram.Tactic.Internal

/-! # K3 gate (i): the collapse quotient, kernel-checked

On the fully exploded graphs of K1's monoid (`Mon`): the certificates the implementation
emits check (`checkCert`), with the stars, incidences and induced labels they list; wrong
certificates are rejected; and two facts about the step relation:

* H's batches are **not** sequences of single collapses: in `e`'s graph the four snapshot merges
  of the last batch are each collapsible against the snapshot, but not one after the other.
* The single-step relation is **not confluent**: two orders of single collapses on `e`'s graph
  stop at different terminal quotients.  Only the batch (snapshot) semantics is order
  independent (`join_perm`).

The result does not depend on the keep rule or on the order of sibling subproblems on any of
these graphs (`keepIndep`, `schedIndep`). -/

open Diagram.Internal Diagram.Typing Diagram.Core Diagram.Collapse

namespace K3QuotientTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

set_option maxRecDepth 100000

/-- The fully exploded graph of a code of `Mon`. -/
def G (n : Nat) (d : Diag n) : Graph Height LMor :=
  match decD Mon.sig n d with
  | some X => graphOf Mon.sig n X
  | none => ⟨[], []⟩

def Gm : Graph Height LMor := G 2 Mon.m
def Ge : Graph Height LMor := G 2 Mon.e
def Gmfm : Graph Height LMor := G 2 (diagram% Mon ((m f) ; m))
def Gfm : Graph Height LMor := G 2 (diagram% Mon (f m))

/-! ## `m`: certificate and its contents -/

example : Gm.WF := by decide +kernel
example : Gm.size = 11 ∧ Gm.edges.length = 20 := by decide +kernel

/-- The certificate of `m`'s collapse. -/
def certM : Cert Height (Option FrameLabel) := hcCert labOps Gm

example : checkCert labOps Gm certM = true := by decide +kernel

/-- Its stars: the left `x`s `{0, 5, 8}` and the right `x`s `{4, 7, 10}` collapse; the middle
`x` (node 2, its own port of `m`) and the three `f`s and `m` stay. -/
example : certM.stars =
    [(0, [0, 5, 8]), (1, [1]), (2, [2]), (3, [3]), (4, [4, 7, 10]), (6, [6]), (9, [9])] := by
  decide +kernel

/-- Its batches: nothing collapses in the three slices; at the root the four sparse identities. -/
example : certM.batches.map (·.merges) = [[], [], [], [(0, 5), (4, 7), (8, 5), (10, 7)]] := by
  decide +kernel

/-- A wrong certificate: merging the middle `x` into the left ones. -/
def badM : Cert Height (Option FrameLabel) :=
  { certM with batches := certM.batches ++ [⟨[], [(0, 2)]⟩] }

example : checkCert labOps Gm badM = false := by decide +kernel

/-- Wrong stars are rejected. -/
example : checkCert labOps Gm { certM with stars := (0, [0, 5, 8, 2]) :: certM.stars.tail } = false := by
  decide +kernel

/-- A dropped induced edge is rejected. -/
example : checkCert labOps Gm { certM with qedges := certM.qedges.tail } = false := by
  decide +kernel

/-! ## Batches are not sequential, and single steps are not confluent (`e`) -/

example : Ge.WF := by decide +kernel

/-- The last batch of `e`'s collapse merges all four `x` pairs against one snapshot. -/
example : (hcRun labOps Ge).2.map (·.merges) = [[], [], [], [(0, 1), (0, 3), (4, 1), (6, 3)]] := by
  decide +kernel

/-- Each of them is collapsible in the snapshot (the discrete partition) … -/
example : batchOK labOps Ge (Part.discrete 7) ⟨[], [(0, 1), (0, 3), (4, 1), (6, 3)]⟩ = true := by
  decide +kernel

/-- … but not in sequence: after `4` has joined the `x` class, `6 → 3` is no longer collapsible,
since `4 → 5` and `6 → 5` are the source and the target port of `f`. -/
example : seqOK labOps Ge [] (Part.discrete 7) [(0, 1), (0, 3), (4, 1), (6, 3)] = false := by
  decide +kernel

/-- Two orders of single steps, both valid. -/
example : seqOK labOps Ge [] (Part.discrete 7) [(0, 1), (0, 3), (4, 1)] = true := by decide +kernel
example : seqOK labOps Ge [] (Part.discrete 7) [(0, 1), (0, 3), (6, 3)] = true := by decide +kernel

/-- A partition is terminal when no class edge is collapsible. -/
def terminal (g : Graph Height LMor) (π : Part) : Bool :=
  !(g.edges.any fun e => collapsible labOps g π (rp π e.1) (rp π e.2.1))

/-- They stop at different terminal quotients: single steps are not confluent. -/
example :
    let π₁ := join (Part.discrete 7) [(0, 1), (0, 3), (4, 1)]
    let π₂ := join (Part.discrete 7) [(0, 1), (0, 3), (6, 3)]
    terminal Ge π₁ = true ∧ terminal Ge π₂ = true ∧ π₁ ≠ π₂ := by
  decide +kernel

/-- H's batch result merges all five `x`s, which no sequence of single steps reaches. -/
example : starsOf 7 (hcRun labOps Ge).1.π = [(0, [0, 1, 3, 4, 6]), (2, [2]), (5, [5])] := by
  decide +kernel

/-! ## Independence of the keep rule and the sibling order -/

/-- Sibling subproblems in the reverse order. -/
def revSched (g : Graph Height LMor) : List (List Height) :=
  let d := (g.keys.map List.length).foldl max 0
  ((List.range d).reverse.map fun l => ((g.keys.map fun k => k.take l).dedup).reverse).flatten

def keepIndep (g : Graph Height LMor) : Bool :=
  let s := hcSchedule g
  (hcRun labOps g .rank s).1.π == (hcRun labOps g .src s).1.π &&
  (hcRun labOps g .rank s).1.π == (hcRun labOps g .tgt s).1.π

def schedIndep (g : Graph Height LMor) : Bool :=
  (hcRun labOps g .rank (hcSchedule g)).1.π == (hcRun labOps g .rank (revSched g)).1.π

example : keepIndep Gm ∧ keepIndep Ge ∧ keepIndep Gfm := by decide +kernel
example : schedIndep Gm ∧ schedIndep Ge ∧ schedIndep Gfm := by decide +kernel

/-! ## Larger certificates -/

example : checkCert labOps Gmfm (hcCert labOps Gmfm) = true := by decide +kernel
example : checkCert labOps Gfm (hcCert labOps Gfm) = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Diagram.Collapse.hcCert_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hcCert_ok
/-- info: 'Diagram.Collapse.checkCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkCert_sound
/-- info: 'Diagram.Collapse.join_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join_perm

end K3QuotientTest
