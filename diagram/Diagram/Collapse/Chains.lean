module

public import Diagram.Collapse.Explode

/-!
# Diagram.Collapse.Chains — labelled collapsed chains (H's local comparison)

H compares a neighbourhood with a generator by the **set** of labelled collapsed chains of the
central point (`collapse_simplicies`, `typecheck.rs:441–520`):

1. explode fully and collapse (`hcRun`, Graph.lean);
2. the *center* is the unique node all of whose coordinates are singular (`center`);
3. a chain is a path `n₀ → n₁ → ⋯ → center` in the exploded graph (H's `neighbourhoods`);
4. a chain is *collapsed* by deleting each node equivalent to the node kept before it (Rust's
   `dedup_by`, which keeps the first of every run);
5. its labels are the edge labels of the original graph between every pair of kept nodes,
   ordered by gap `k = 1, 2, …` and then by position (`LabelledSimplex`);
6. the result is the set of these label vectors.

`chainLabels` computes 5 for one chain (`none` when an edge is missing, where H panics);
`chainSet` the list of all label vectors, and `sameChains` compares two such lists **as sets**.
The center, the chains and the collapsed chains are also exposed separately so that the
certificate of `Graph.lean` can be re-expanded and checked against them (`centerOK`,
`chainsOK`).
-/

@[expose] public section

namespace Diagram.Collapse

open Diagram.Core

variable {E Λ : Type} [DecidableEq Λ] (o : EOps E Λ) (G : Graph Height E)

/-- The stratum of a key: its number of singular heights. -/
def stratum (c : List Height) : Nat := (c.filter fun h => match h with
  | .singular _ => true | .regular _ => false).length

/-- The nodes of stratum `d` (all coordinates singular, for keys of length `d`). -/
def topNodes (d : Nat) : List Nat := (List.range G.size).filter fun i => stratum (G.key i) == d

/-- The center: the unique node of top stratum. -/
def center (d : Nat) : Option Nat :=
  match topNodes G d with
  | [c] => some c
  | _ => none

/-- The center is maximal: every other node has an edge into it. -/
def centerOK (d c : Nat) : Bool :=
  stratum (G.key c) == d && (List.range G.size).all fun i => i == c || G.edges.any fun e => e.1 == i && e.2.1 == c

/-- All paths ending at `v`, with at most `fuel` edges (sources first). -/
def chainsTo : (fuel : Nat) → Nat → List (List Nat)
  | 0, v => [[v]]
  | fuel + 1, v => [v] :: (G.edges.filter fun e => e.2.1 == v).flatMap fun e =>
      (chainsTo fuel e.1).map (· ++ [v])

/-- The first edge `a → b` of the graph, if any. -/
def edgeLab (a b : Nat) : Option Λ :=
  (G.edges.find? fun e => e.1 == a && e.2.1 == b).map fun e => o.lab e.2.2

/-- Collapse a chain: drop each node equivalent to the last kept one (`dedup_by`). -/
def collapseChain (eqv : Nat → Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => x :: go x xs
where
  go (last : Nat) : List Nat → List Nat
    | [] => []
    | y :: ys => if eqv y last then go last ys else y :: go y ys

/-- The label vector of a collapsed chain: `label(sᵢ, sᵢ₊ₖ)` for `k = 1, …` and then `i`. -/
def chainLabels (s : List Nat) : Option (List Λ) :=
  ((List.range s.length).tail.flatMap fun k =>
    (List.range (s.length - k)).map fun i => edgeLab o G (s.getD i 0) (s.getD (i + k) 0)).mapM id

/-- The labelled collapsed chains of the center of a fully exploded `d`-dimensional graph,
under the partition `π`.  `none` if there is no unique center or an edge is missing. -/
def chainSetWith (π : Part) (d : Nat) : Option (List (List Λ)) := do
  let c ← center G d
  let chains := chainsTo G d c
  let vs ← chains.mapM fun ch => chainLabels o G (collapseChain (fun a b => rp π a == rp π b) ch)
  pure vs.dedup

/-- H's comparison data of a graph: collapse it (rank rule, H's schedule), then
`chainSetWith`. -/
def chainSet (d : Nat) : Option (List (List Λ)) :=
  chainSetWith o G (hcRun o G).1.π d

/-- Equality of two chain sets **as sets** (what H's `FastHashSet` equality compares). -/
def sameChains (A B : Option (List (List Λ))) : Bool :=
  match A, B with
  | some a, some b => a.all (· ∈ b) && b.all (· ∈ a)
  | _, _ => false

/-- The collapsed chains are chains of the quotient: consecutive kept nodes lie in distinct
classes and are joined by an edge of the original graph. -/
def chainsOK (π : Part) (d : Nat) : Bool :=
  match center G d with
  | none => false
  | some c => (chainsTo G d c).all fun ch =>
      let s := collapseChain (fun a b => rp π a == rp π b) ch
      (s.zip s.tail).all fun (a, b) => rp π a != rp π b && G.edges.any fun e => e.1 == a && e.2.1 == b

end Diagram.Collapse
