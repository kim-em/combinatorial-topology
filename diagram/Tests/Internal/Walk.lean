import Diagram.Tactic.Internal

open Diagram.Internal

diagram_signature Walk where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

example : Cell Walk 2 Walk.f Walk.g := by
  diagram internal using Walk
    start Walk.f
    attach alpha at target
    finish Walk.g

#print axioms Walk.valid
