module

public import Diagram.Theory.Decide.Closure

/-!
# Diagram.Theory.Decide.Planar — planar diagrams modulo interchange (PLAN §7.2 N5)

The fragment: layered string diagrams over a signature of opaque atoms, in a strict monoidal
category.  A diagram is its list of layers, top (applied first) to bottom; a layer `(p, a)` is
atom `a` with `p` wires to its left.  Atom `a` has `ar a = (m, n)`: `m` input and `n` output wires.
This is the representation `Diagram.Conventional.reify` produces: associators and unitors are
forgotten, which is Mathlib's monoidal coherence.

**Generators.** The interchange of two adjacent layers whose atoms are independent.  With
`(p, a)` above `(q, b)`, where `a : m → n` and `b : m' → n'`:

* `b` right of `a` (`p + n ≤ q`): `(p, a) (q, b) ~ (q - n + m, b) (p, a)`;
* `b` left of `a` (`q + m' ≤ p`): `(p, a) (q, b) ~ (q, b) (p - m' + n', a)`.

Both apply when `n = m' = 0` and `p = q` (for example a counit above a unit, or two scalars),
and then the two results differ: a component with no wires between them can pass on either side.
This is exactly the interchange law `(f ⊗ 1) ≫ (1 ⊗ g) = (1 ⊗ g) ≫ (f ⊗ 1)` in context, so
`Equiv ar` is equality in the free strict monoidal category on the atoms (Joyal–Street), and,
by coherence, equality up to structural isomorphisms and interchange in every monoidal
category in which the atoms are opaque.  Equality of Lean morphisms in general is **not** decided:
relations between atoms are outside the fragment.

**Decision.** `swapAt_symm` shows that every move can be undone, so the generic closure of
`Diagram.Decide.Closure` applies.  The class of a diagram is finite (moves permute the layers),
and

* `decEquiv_spec`: a conclusive `decEquiv` decides `Equiv`;
* `nf`: the least diagram of the class, with `equiv_nf`, `nf_eq_iff` and `nf_nf`.

The proof-producing tactic (`Diagram.Conventional.decideLayered`) replays a path of moves as
`exchangeLayers` steps (`moves` labels each move with its layer and case; `moves_map`).  The
bubble normal form `exchangeNormalize` is the fast path; it is sound but not complete when two
zero-width components meet, which is where the class search is needed.
-/

@[expose] public section

namespace Diagram.Decide.Planar

open Diagram.Decide.Closure

/-- A layer: the number of wires to the left, and the atom. -/
abbrev Layer := Nat × Nat

/-- The interchanges of an adjacent pair, upper layer first: the new pair and whether `b`
(the lower atom) went left (`true`) or right (`false`) of `a`. -/
def swapAt (ar : Nat → Nat × Nat) (x y : Layer) : List (Bool × Layer × Layer) :=
  (if x.1 + (ar x.2).2 ≤ y.1 then [(false, (y.1 - (ar x.2).2 + (ar x.2).1, y.2), x)] else []) ++
  (if y.1 + (ar y.2).1 ≤ x.1 then [(true, y, (x.1 - (ar y.2).1 + (ar y.2).2, x.2))] else [])

/-- Every interchange is undone by an interchange. -/
theorem swapAt_symm (ar : Nat → Nat × Nat) {x y : Layer} {c : Bool} {u v : Layer}
    (h : (c, u, v) ∈ swapAt ar x y) : ∃ c', (c', x, y) ∈ swapAt ar u v := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  simp only [swapAt, List.mem_append] at h ⊢
  rcases h with h | h
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have c : p + (ar a).1 ≤ q - (ar a).2 + (ar a).1 := by omega
      exact ⟨true, by simp [c]; omega⟩
    · simp at h
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have c : q + (ar b).2 ≤ p - (ar b).1 + (ar b).2 := by omega
      exact ⟨false, by simp [c]; omega⟩
    · simp at h

/-- The moves of a diagram, labelled by the (1-based) index of the upper layer and the case. -/
def moves (ar : Nat → Nat × Nat) : Nat → List Layer → List (Nat × Bool × List Layer)
  | i, x :: y :: rest =>
    (swapAt ar x y).map (fun (c, u, v) => (i, c, u :: v :: rest)) ++
      (moves ar (i + 1) (y :: rest)).map (fun (j, c, z) => (j, c, x :: z))
  | _, _ => []

/-- The diagrams one interchange away. -/
def nbrs (ar : Nat → Nat × Nat) : List Layer → List (List Layer)
  | x :: y :: rest =>
    (swapAt ar x y).map (fun (_, u, v) => u :: v :: rest) ++ (nbrs ar (y :: rest)).map (x :: ·)
  | _ => []

theorem moves_map (ar : Nat → Nat × Nat) : ∀ (i : Nat) (l : List Layer),
    (moves ar i l).map (·.2.2) = nbrs ar l
  | i, x :: y :: rest => by
    simp only [moves, nbrs, List.map_append, List.map_map]
    rw [← moves_map ar (i + 1) (y :: rest), List.map_map]
    rfl
  | _, [] => rfl
  | _, [_] => rfl

theorem length_of_mem_nbrs (ar : Nat → Nat × Nat) : ∀ {l z : List Layer}, z ∈ nbrs ar l →
    2 ≤ z.length
  | x :: y :: rest, z, h => by
    simp only [nbrs, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, _, rfl⟩ | ⟨w, hw, rfl⟩
    · simp
    · have := length_of_mem_nbrs ar hw
      simp only [List.length_cons]; omega
  | [], _, h => by simp [nbrs] at h
  | [_], _, h => by simp [nbrs] at h

/-- **Every move can be undone.** -/
theorem nbrs_symm (ar : Nat → Nat × Nat) : Symm (nbrs ar) := by
  intro l
  induction l with
  | nil => intro z h; simp [nbrs] at h
  | cons x t ih =>
    intro z h
    match t, ih, h with
    | [], _, h => simp [nbrs] at h
    | y :: rest, ih, h =>
      simp only [nbrs, List.mem_append, List.mem_map] at h
      rcases h with ⟨⟨c, u, v⟩, hm, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain ⟨c', hc'⟩ := swapAt_symm ar hm
        simp only [nbrs, List.mem_append, List.mem_map]
        exact Or.inl ⟨(c', x, y), hc', rfl⟩
      · have hl := length_of_mem_nbrs ar hw
        match w, hl, ih w hw with
        | w₀ :: w₁ :: ws, _, hb =>
          rw [nbrs, List.mem_append, List.mem_map, List.mem_map]
          exact Or.inr ⟨y :: rest, hb, rfl⟩

/-- Planar equivalence: equality in the free strict monoidal category on the atoms. -/
abbrev Equiv (ar : Nat → Nat × Nat) : List Layer → List Layer → Prop := Reach (nbrs ar)

theorem equivalence (ar : Nat → Nat × Nat) : Equivalence (Equiv ar) :=
  reach_equivalence (nbrs_symm ar)

/-- Decide `Equiv` within `fuel` rounds of exploration (`none`: inconclusive). -/
def decEquiv (ar : Nat → Nat × Nat) (fuel : Nat) (D E : List Layer) : Option Bool :=
  Closure.decEquiv (nbrs ar) fuel D E

/-- **Decision.** -/
theorem decEquiv_spec {ar : Nat → Nat × Nat} {fuel : Nat} {D E : List Layer} {b : Bool}
    (h : decEquiv ar fuel D E = some b) : (b = true ↔ Equiv ar D E) :=
  Closure.decEquiv_spec h

/-- A refutation certificate: a closed list of diagrams containing `D` but not `E`. -/
def refutes (ar : Nat → Nat × Nat) (S : List (List Layer)) (D E : List Layer) : Bool :=
  Closure.refutes (nbrs ar) S D E

/-- **Refutation**: a certificate shows that `D` and `E` are not equivalent. -/
theorem not_equiv_of_refutes {ar : Nat → Nat × Nat} {S : List (List Layer)} {D E : List Layer}
    (h : refutes ar S D E = true) : ¬ Equiv ar D E :=
  Closure.not_reach_of_refutes h

/-- The ordering key: layers flattened. -/
def key (l : List Layer) : List Nat := l.flatMap fun x => [x.1, x.2]

theorem key_injective : Function.Injective key := by
  intro l
  induction l with
  | nil => intro l' h; cases l' with
    | nil => rfl
    | cons _ _ => simp [key] at h
  | cons x t ih =>
    intro l' h
    cases l' with
    | nil => simp [key] at h
    | cons y t' =>
      simp only [key, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [Prod.ext h1 h2, ih h3]

/-- The normal form: the least diagram of the class (`none`: inconclusive). -/
def nf (ar : Nat → Nat × Nat) (fuel : Nat) (D : List Layer) : Option (List Layer) :=
  Closure.nf (nbrs ar) key fuel D

/-- Soundness: a diagram is equivalent to its normal form. -/
theorem equiv_nf {ar : Nat → Nat × Nat} {fuel : Nat} {D N : List Layer}
    (h : nf ar fuel D = some N) : Equiv ar D N :=
  reach_nf h

/-- **Completeness**: conclusive normal forms are equal exactly for equivalent diagrams. -/
theorem nf_eq_iff {ar : Nat → Nat × Nat} {fuel fuel' : Nat} {D E N M : List Layer}
    (hD : nf ar fuel D = some N) (hE : nf ar fuel' E = some M) : N = M ↔ Equiv ar D E :=
  Closure.nf_eq_iff (nbrs_symm ar) key_injective hD hE

/-- Idempotence. -/
theorem nf_nf {ar : Nat → Nat × Nat} {fuel fuel' : Nat} {D N M : List Layer}
    (hD : nf ar fuel D = some N) (hN : nf ar fuel' N = some M) : M = N :=
  Closure.nf_nf (nbrs_symm ar) key_injective hD hN

/-! ## Checks -/

/-- Two scalars commute: `φ ≫ ψ = ψ ≫ φ`. -/
example : decEquiv (fun _ => (0, 0)) 10 [(0, 0), (0, 1)] [(0, 1), (0, 0)] = some true := by
  decide

/-- A counit above a unit (`ε ≫ η`) equals the unit beside the counit on either side. -/
example : decEquiv (fun a => if a = 0 then (1, 0) else (0, 1)) 10 [(0, 0), (0, 1)]
    [(1, 1), (0, 0)] = some true ∧
    decEquiv (fun a => if a = 0 then (1, 0) else (0, 1)) 10 [(0, 0), (0, 1)]
    [(0, 1), (1, 0)] = some true := by
  decide

/-- An atom `f : 2 → 1` with a scalar between its inputs is not interchangeable with it. -/
example : decEquiv (fun a => if a = 0 then (0, 0) else (2, 1)) 10 [(1, 0), (0, 1)]
    [(0, 1), (0, 0)] = some false := by
  decide

end Diagram.Decide.Planar
