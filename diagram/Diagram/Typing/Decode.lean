module

public import Diagram.Typing.Label
public import Diagram.Theory.Shape.DenseSparse

/-!
# Diagram.Typing.Decode — sparse codes as dense diagrams over the label level

`dec sig pg n` decodes an `n`-diagram code into an object of `Zⁿ(labLevel sig pg)` and an
`n`-rewrite (out of a given domain code) into a dense zigzag map, so that N3's relative
normaliser and the dense constructions of K2 apply to codes.

* Level zero: a point is itself; `Rew0.id` is the identity and `Rew0.step a b l` is the
  typed incidence `(a, l, b)`.
* An `(n+1)`-diagram decodes to the zigzag of its decoded slices, with the decoded cospan
  legs.
* A sparse `(n+1)`-rewrite decodes through its dense bodies (`sparseToDense`, K0): the
  singular map is `denseMap` of the bodies, the regular map its Wraith dual, the singular
  components are the decoded singular witnesses, and the regular components are identities
  (sparse rewrites are globular: regular slices are preserved).

Decoding is partial (`Option`): it fails exactly when slices or splices fail or the
lengths do not line up, which a checked code never does.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape

variable (sig : Signature) (pg : Gen → FrameLabel → Option Gen)

/-- The labels of a code: `Zⁿ` of the label level. -/
abbrev LL (n : Nat) : Level := (labLevel sig pg).iter n

/-- Even-indexed (regular) and odd-indexed (singular) slices. -/
def evens {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

def odds {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: odds rest

/-- Decoders for diagrams and rewrites in dimension `n`. -/
def dec : (n : Nat) →
    (Diag n → Option (LL sig pg n).Obj) × (Diag n → Rew n → Option (LL sig pg n).Mor)
  | 0 =>
    (fun c => some (show Cell0 from c),
     fun c r => match (show Rew0 from r) with
      | .id => some (show LMor from ((show Cell0 from c), none, (show Cell0 from c)))
      | .step a b l => some (show LMor from (a, l, b)))
  | n + 1 =>
    let dD := (dec n).1
    let dR := (dec n).2
    let decZ : Diag (n + 1) → Option (Zigzag (LL sig pg n)) := fun d =>
      let d' : DiagN (Diag n) (Rew n) := d
      match slicesAux (ops sig n) d'.source d'.cospans with
      | .error _ => none
      | .ok sl => do
        let regs ← (evens sl).mapM dD
        let sings ← (odds sl).mapM dD
        let fwds ← ((evens sl).zip d'.cospans).mapM fun (r, c) => dR r c.fwd
        let bwds ← (((evens sl).drop 1).zip d'.cospans).mapM fun (r, c) => dR r c.bwd
        if h : regs.length = d'.cospans.length + 1 ∧ sings.length = d'.cospans.length ∧
            fwds.length = d'.cospans.length ∧ bwds.length = d'.cospans.length then
          some { len := d'.cospans.length
                 reg := fun i => regs.get (Fin.cast h.1.symm i)
                 sing := fun j => sings.get (Fin.cast h.2.1.symm j)
                 fwd := fun j => fwds.get (Fin.cast h.2.2.1.symm j)
                 bwd := fun j => bwds.get (Fin.cast h.2.2.2.symm j) }
        else none
    (fun d => (decZ d).map fun X => show (LL sig pg (n + 1)).Obj from X,
     fun d r =>
      let d' : DiagN (Diag n) (Rew n) := d
      let cones : List (Cone (Rew n)) := r
      match decZ d, spliceFwd (ops sig n) 0 cones d'.cospans,
          slicesAux (ops sig n) d'.source d'.cospans,
          sparseToDense (ops sig n).idR d'.cospans cones with
      | some X, .ok cs', .ok sl, some bs =>
        match decZ (Diag.mk d'.source cs') with
        | some Y => do
          let comps ← ((odds sl).zip (bs.flatMap ConeBody.sing)).mapM fun (s, w) => dR s w
          if h : (bs.flatMap ConeBody.source).length = X.len ∧ bs.length = Y.len ∧
              comps.length = X.len then
            let sm : Fin X.len → Fin Y.len := fun j =>
              Fin.cast h.2.1 (denseMap bs (Fin.cast h.1.symm j))
            some (show (LL sig pg (n + 1)).Mor from
              ({ dom := X, cod := Y, sing := sm, reg := regDual sm
                 singC := fun j => comps.get (Fin.cast h.2.2.symm j)
                 regC := fun i => (LL sig pg n).id (X.reg (regDual sm i)) } : ZMap (LL sig pg n)))
          else none
        | none => none
      | _, _, _, _ => none)

/-- Decode a diagram. -/
def decD (n : Nat) (d : Diag n) : Option (LL sig pg n).Obj := (dec sig pg n).1 d

/-- Decode a rewrite out of a given domain. -/
def decR (n : Nat) (d : Diag n) (r : Rew n) : Option (LL sig pg n).Mor := (dec sig pg n).2 d r

end Diagram.Typing
