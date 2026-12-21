import Tests.Normalize.Relative
import Diagram.Theory.Normalize.Relative.Memo

/-!
# N3 benchmark: memoised versus specification normaliser

Compares `relNormFast` (memoised, `Relative/Memo.lean`) with `relNorm` on B0's
fixtures and on scaled versions of them.  `relNormFast_eq` proves that the two are
equal; the `#guard`s below also compare full output summaries when run.  The `#eval`s
print wall-clock times; nothing asserts a time.

Measured on the development machine (interpreter, `lake build`):

| input | dim | `relNorm` | `relNormFast` |
|---|---|---|---|
| `W` (B0 two-stage sink) | 2 | 5 ms | 1 ms |
| `Wm 8` (8 cospans) | 2 | 95 ms | < 1 ms |
| `Id3 W 1` (identity cospan on `W`) | 3 | ≈ 3000 ms | 1 ms |
| `Id3 W 3` | 3 | ≈ 8900 ms (earlier run, `.dom.len` only) | 1 ms |
| `Id3 (Wm 4) 4` | 3 | not run | 5 ms |

Without memoisation the recursive normalisations sit in closures that are evaluated
again on every access, so the cost grows exponentially with the dimension.
-/

open Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Tests.Normalize.Relative

namespace Tests.Normalize.RelativeBench

abbrev L2 := L1.zz

/-- `m` cospans alternating `T → M ← B → M ← T …` (B0's legs `q`, `p`). -/
def Wm (m : ℕ) : Zigzag L1 where
  len := m
  reg i := if i.val % 2 = 0 then T else B
  sing _ := M
  fwd i := if i.val % 2 = 0 then q else p
  bwd i := if (i.val + 1) % 2 = 0 then q else p

/-- `k` identity cospans on a 2-diagram. -/
def Id3 (X : Zigzag L1) (k : ℕ) : Zigzag L2 where
  len := k
  reg _ := X
  sing _ := X
  fwd _ := ZMap.id X
  bwd _ := ZMap.id X

/-- Summary of a 3-diagram. -/
def sum3 (X : Zigzag L2) : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :=
  (List.finRange (X.len + 1)).map (fun i => sum2 (X.reg i)) ++
    (List.finRange X.len).map (fun j => sum2 (X.sing j))

#guard sum2 (relNormFast ℕ 2 W []).dom = sum2 (relNorm ℕ 2 W []).dom
#guard sum2 (relNormFast ℕ 2 (Wm 6) []).dom = sum2 (relNorm ℕ 2 (Wm 6) []).dom
#guard sum2 (relNormFast ℕ 2 (Wm 6) []).dom = sum2 (Wm 6)
#guard sum1 (relNormFast ℕ 1 M [q, p]).dom = ([1, 1], [1])
#guard sum1 (relNormFast ℕ 1 M []).dom = ([1], [])
#guard sum3 (relNormFast ℕ 3 (Id3 W 1) []).dom = sum3 (relNorm ℕ 3 (Id3 W 1) []).dom
#guard sum3 (relNormFast ℕ 3 (Id3 (Wm 4) 4) []).dom = [sum2 (Wm 4)]

def timeIt (name : String) (f : Unit → List String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{name}: {r.length} slices in {(← IO.monoMsNow) - t0} ms"

#eval timeIt "relNorm     W" fun _ => [toString (sum2 (relNorm ℕ 2 W []).dom)]
#eval timeIt "relNormFast W" fun _ => [toString (sum2 (relNormFast ℕ 2 W []).dom)]
#eval timeIt "relNorm     Wm 8" fun _ => [toString (sum2 (relNorm ℕ 2 (Wm 8) []).dom)]
#eval timeIt "relNormFast Wm 8" fun _ => [toString (sum2 (relNormFast ℕ 2 (Wm 8) []).dom)]
#eval timeIt "relNorm     Id3 W 1" fun _ => (sum3 (relNorm ℕ 3 (Id3 W 1) []).dom).map toString
#eval timeIt "relNormFast Id3 W 1" fun _ => (sum3 (relNormFast ℕ 3 (Id3 W 1) []).dom).map toString
#eval timeIt "relNormFast Id3 W 3" fun _ => (sum3 (relNormFast ℕ 3 (Id3 W 3) []).dom).map toString
#eval timeIt "relNormFast Id3 (Wm 4) 4" fun _ =>
  (sum3 (relNormFast ℕ 3 (Id3 (Wm 4) 4) []).dom).map toString

end Tests.Normalize.RelativeBench
