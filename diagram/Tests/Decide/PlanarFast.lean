import Diagram.Theory.Decide.PlanarFast
import Std.Data.HashMap

/-!
# The polynomial planar decision against the class search, on every bounded diagram (N5)

`Diagram.Decide.Planar.fastDec` (equal bubble forms, or different symmetric readings) is compared
with the exhaustive oracle, the least diagram of the class found by the closed class search
(`Planar.nf`, with `nf_eq_iff`).  The corpus is every well-typed layered diagram with at most `L`
layers on `w` input wires over a signature of atoms

| atom | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| inputs → outputs | 1 → 1 | 1 → 1 | 2 → 1 | 1 → 2 | 1 → 0 | 0 → 1 | 0 → 0 |

and the pairs compared are all ordered pairs of diagrams with the same atoms and the same output
width (the pairs the decision can be asked about).  Both answers of `fastDec` are proved
(`fastDec_spec`), so it is never wrong; what is measured is how often it is inconclusive.  The
`#guard`s check the counts by evaluation; the same counts were computed by an independent
implementation of the class search when this file was written.

* Without atoms of no inputs, or without atoms of no outputs, `fastDec` decides every pair.
* With both, it is inconclusive on some pairs (both kinds of failure occur: equivalent pairs with
  different bubble forms, and inequivalent pairs with the same symmetric reading), and these
  pairs always have an atom of no inputs and one of no outputs (`mixedOnly`).
-/

namespace Diagram.Tests.PlanarFast

open Diagram.Decide Diagram.Decide.Planar

/-- The arities of the signature. -/
def arS : Nat → Nat × Nat
  | 0 => (1, 1) | 1 => (1, 1) | 2 => (2, 1) | 3 => (1, 2) | 4 => (1, 0) | 5 => (0, 1)
  | _ => (0, 0)

/-- Every diagram with at most `L` layers from `atoms` on `width` wires, with its output width. -/
def diags (atoms : List Nat) : Nat → Nat → List (List Layer × Nat)
  | width, 0 => [([], width)]
  | width, L + 1 =>
    ([], width) :: atoms.flatMap fun a =>
      if (arS a).1 ≤ width then
        (List.range (width - (arS a).1 + 1)).flatMap fun p =>
          (diags atoms (width - (arS a).1 + (arS a).2) L).map fun (D, wo) => ((p, a) :: D, wo)
      else []

/-- The symmetric reading on the first `N` strands, with the log sorted. -/
def symKey (N : Nat) (D : List Layer) : List (List Nat) × List (List Nat) :=
  ((List.range N).map (Coupon.evalF (word arS D) Coupon.init),
    (Coupon.evalL (word arS D) Coupon.init).mergeSort fun a b => decide (a ≤ b))

/-- The sum of the squares of the bucket sizes: the number of ordered pairs in one bucket. -/
def pairs {κ : Type} [BEq κ] [Hashable κ] (ks : List κ) : Nat :=
  (ks.foldl (fun (m : Std.HashMap κ Nat) k => m.insert k (m.getD k 0 + 1)) {}).fold
    (fun acc _ v => acc + v * v) 0

/-- Counts over the corpus: diagrams, pairs, equivalent pairs (oracle), pairs that `fastDec`
proves equal, refutes, and leaves open, the equivalent pairs it leaves open, and two consistency
checks (`0` expected): equivalent pairs it would refute, and pairs with equal bubble forms in
different classes. -/
structure Stats where
  diagrams : Nat
  pairs : Nat
  equiv : Nat
  fastEq : Nat
  fastNe : Nat
  open_ : Nat
  openEquiv : Nat
  bad : Nat
  deriving Repr, DecidableEq

/-- The statistics of the corpus, or `none` if the class search did not close for some diagram. -/
def stats (atoms : List Nat) (w L : Nat) (fuel : Nat := 20) : Option Stats := do
  let ds := diags atoms w L
  let rows ← ds.mapM fun (D, wo) => do
    let ms := (D.map (·.2)).mergeSort fun a b => decide (a ≤ b)
    let o ← nf arS fuel D
    let b := bubble arS (D.length * D.length + 1) D
    return ((ms, wo), o, b, symKey wo D)
  let total := pairs (rows.map (·.1))
  let equiv := pairs (rows.map fun r => (r.1, r.2.1))
  let fastEq := pairs (rows.filterMap fun r => r.2.2.1.map fun b => (r.1, b))
  let sameSym := pairs (rows.map fun r => (r.1, r.2.2.2))
  let symClass := pairs (rows.map fun r => (r.1, r.2.2.2, r.2.1))
  let bubClass := pairs (rows.filterMap fun r => r.2.2.1.map fun b => (r.1, b, r.2.1))
  let open_ := sameSym - fastEq
  return { diagrams := ds.length, pairs := total, equiv, fastEq, fastNe := total - sameSym, open_,
           openEquiv := equiv - fastEq, bad := (equiv - symClass) + (fastEq - bubClass) }

/-- Open pairs whose atoms do not include both an atom of no inputs and an atom of no outputs. -/
def mixedOnly (atoms : List Nat) (w L : Nat) : Nat := Id.run do
  let rows := (diags atoms w L).filter fun r : List Layer × Nat => let D := r.1
    !(D.any (fun x : Layer => (arS x.2).1 == 0) && D.any (fun x : Layer => (arS x.2).2 == 0))
  let ks := rows.map fun (D, wo) => ((D.map (fun x : Layer => x.2)).mergeSort fun a b => decide (a ≤ b), wo)
  let sameSym := pairs ((rows.zip ks).map fun ((D, wo), k) => (k, symKey wo D))
  let fastEq := pairs ((rows.zip ks).filterMap fun ((D, _), k) =>
    (bubble arS (D.length * D.length + 1) D).map fun b => (k, b))
  return sameSym - fastEq

/-! ### No atoms of no inputs, or no atoms of no outputs: always decided -/

#guard stats [0, 1, 2, 3] 2 3 =
  some ⟨536, 20022, 1088, 1088, 18934, 0, 0, 0⟩
#guard stats [0, 1, 2, 3] 3 4 =
  some ⟨22889, 24746929, 132919, 132919, 24614010, 0, 0, 0⟩
-- with counits
#guard stats [0, 1, 2, 3, 4] 2 3 =
  some ⟨813, 29021, 1759, 1759, 27262, 0, 0, 0⟩
-- with units
#guard stats [0, 1, 2, 3, 5] 2 3 =
  some ⟨1901, 157307, 6219, 6219, 151088, 0, 0, 0⟩

/-! ### Units, counits and scalars together -/

#guard stats [0, 1, 2, 3, 4, 5, 6] 2 3 =
  some ⟨4655, 413289, 20891, 17073, 363964, 32252, 3818, 0⟩
-- closed diagrams (no wires at the boundary)
#guard stats [0, 1, 2, 3, 4, 5, 6] 0 4 =
  some ⟨1234, 37430, 18894, 8176, 17514, 11740, 10718, 0⟩
#guard mixedOnly [0, 1, 2, 3, 4, 5, 6] 2 3 = 0
#guard mixedOnly [0, 1, 2, 3, 4, 5, 6] 0 4 = 0

/-! ### Axioms of the decision theorems -/

/-- info: 'Diagram.Decide.Planar.decFast_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decFast_spec

/-- info: 'Diagram.Decide.Planar.fastDec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fastDec_spec

end Diagram.Tests.PlanarFast
