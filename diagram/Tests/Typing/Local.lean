import Diagram.Typing.Typed
import Diagram.Tactic.Internal

/-! # K2 reference typing: kernel-checked examples

`LocalTyped` is decided by the kernel (`decide`, no `native_decide`) on K1's monoid: the
generators' atomic cones, a composite, and the associator 3-cell are typed; three mutants of
`m`'s cone (wrong generator, wrong orientation, wrong frame label) are not. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2LocalTest

diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m

set_option maxRecDepth 100000

/-- The label level of `Mon` with typed ports is lawful (associative, closed under composition). -/
example : labelLawful? Mon.sig Mon.pg = true := by decide +kernel

example : LocalTyped Mon 0 Mon.x := by decide
example : LocalTyped Mon 1 Mon.f := by decide
example : LocalTyped Mon 2 Mon.m := by decide
example : LocalTyped Mon 2 Mon.e := by decide
example : LocalTyped Mon 2 (diagram% Mon ((m f) ; m)) := by decide
example : LocalTyped Mon 2 (diagram% Mon (f m)) := by decide
example : LocalTyped Mon 3 Mon.assoc := by decide

/-! ## Mutants: relabel every 0-cell or frame label of a code. -/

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

/-- `m`'s cone with its central label replaced by `e` (same dimension, wrong type). -/
def wrongGen : Diag 2 :=
  mapD (fun c => if c.gen.id = 2 then { c with gen := ⟨3, 2⟩ } else c) id 2 Mon.m

/-- `m`'s cone with `m` inverted: outside the directed fragment. -/
def wrongOri : Diag 2 :=
  mapD (fun c => if c.gen.id = 2 then { c with ori := .neg } else c) id 2 Mon.m

/-- `m`'s cone with its depth-0 source ports relabelled as target ports. -/
def wrongPort : Diag 2 :=
  mapD id (fun l => match l with
    | some ⟨⟨.source, 0⟩, cs⟩ => some ⟨⟨.target, 0⟩, cs⟩
    | l => l) 2 Mon.m

example : mapD id id 2 Mon.m = Mon.m := by decide
example : ¬ LocalTyped Mon 2 wrongGen := by decide
example : ¬ LocalTyped Mon 2 wrongOri := by decide
example : ¬ LocalTyped Mon 2 wrongPort := by decide

end K2LocalTest
