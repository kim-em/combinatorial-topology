import Diagram.Internal.Eval.Resolve4
import Diagram.Tactic.Internal

/-!
# Reading 4-diagrams as 4-events (K1-eval, `n = 4`)

Every atomic 4-cone of a presentation with a 4-generator `inv : assoc ; assoc' ⇛ id` reads as
its own generator (`tagged4B`). `inv` as a checked 4-cell resolves (`Cell.resolve4?`): its
source 2-diagram into the events `m` at `0`, then `m` at `0`, its source 3-diagram into the
3-events `assoc`, then `assoc'`, and the cell into the single 4-event `(0, 0, 0, inv)`. Its cone,
shifted by one letter, reads as the 4-event at letter offset `1` on `f f f f` (`resolve4`), and
unshifted it does not apply there. The resolved cell has a value in every `Gens4`, and the value
does not depend on the resolution (`evalCell4_unique`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory

namespace K1EvalResolve4Test

diagram_signature M4 where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell assoc : (m f) ; m => (f m) ; m
  cell assoc' : (f m) ; m => (m f) ; m
  cell inv : assoc ; assoc' => id ((m f) ; m)

example : taggedB M4 = true := by decide +kernel
example : tagged3B M4 = true := by decide +kernel
example : tagged4B M4 = true := by decide +kernel

/-- `inv` as a checked 4-cell. -/
def invCell : Cell M4 4 (diagram% M4 (assoc ; assoc')) (diagram% M4 (id ((m f) ; m))) := by
  diagram internal using M4
    start diagram% M4 (assoc ; assoc')
    attach inv at target
    finish diagram% M4 (id ((m f) ; m))

/-- The cell reads as one 4-event on the 3-events `assoc`, `assoc'` on the events `m`, `m`. -/
example : (Cell.resolve4? invCell).map (fun r => flat r.hs) = some [(0, 2), (0, 2)] := by
  decide +kernel
example : (Cell.resolve4? invCell).map (fun r => r.L) = some [(0, 0, 3), (0, 0, 4)] := by
  decide +kernel
example : (Cell.resolve4? invCell).map (fun r => r.M) = some [(0, 0, 0, 5)] := by
  decide +kernel

/-- The cone of `inv`, shifted by one letter. -/
def shifted : List (Cospan (Rew 3)) :=
  ((atom4 M4 5).map (Cospan.shift 3 [0, 0, 1])).toList

/-- On `f f f f`, with `(f m f) ; (f m) ; m` and `assoc ; assoc'` at letter offset `1`, it reads
as `inv` at letter offset `1`. -/
example : resolve4 M4 0 0 (diagram% M4 (f f f f)).cospans [(1, 2), (1, 2), (0, 2)]
    [(0, 1, 3), (0, 1, 4)] shifted = some [(0, 0, 1, 5)] := by decide +kernel

/-- Unshifted, it does not apply there. -/
example : resolve4 M4 0 0 (diagram% M4 (f f f f)).cospans [(1, 2), (1, 2), (0, 2)]
    [(0, 1, 3), (0, 1, 4)] (atom4 M4 5).toList = none := by decide +kernel

/-- An identity cospan is not a 4-event. -/
example : resolve4 M4 0 0 (diagram% M4 (f f)).cospans [(0, 2)] [] [⟨[], []⟩] = none := by
  decide +kernel

/-- The value of the cell in any `Gens4`. -/
example {B : Type*} [Category B] [GraySesqui B] (G : Gens4 M4 B) (r : Resolution4 invCell) :=
  evalCell4 G r

/-- It does not depend on the resolution. -/
example {B : Type*} [Category B] [GraySesqui B] (G : Gens4 M4 B) (r r' : Resolution4 invCell) :
    HEq (evalCell4 G r) (evalCell4 G r') :=
  evalCell4_unique G (tagged_of_taggedB M4 (by decide +kernel))
    (tagged3_of_tagged3B M4 (by decide +kernel)) (tagged4_of_tagged4B M4 (by decide +kernel)) r r'

/-- `resolve4?` finds every resolution. -/
example (r : Resolution4 invCell) : Cell.resolve4? invCell = some r :=
  Cell.resolve4?_eq (tagged_of_taggedB M4 (by decide +kernel))
    (tagged3_of_tagged3B M4 (by decide +kernel)) (tagged4_of_tagged4B M4 (by decide +kernel)) r

end K1EvalResolve4Test
