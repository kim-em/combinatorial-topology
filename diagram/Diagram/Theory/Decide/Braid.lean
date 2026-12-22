module

public import Diagram.Theory.Decide.Planar

/-!
# Diagram.Theory.Decide.Braid — positive braids modulo the braid relations (PLAN §7.2 N5)

The fragment: planar layered diagrams (`Diagram.Decide.Planar`) in which one atom `X` is the
crossing of two single strands, all of one sign (`(β_ A B).hom` throughout, or `.inv`
throughout).  The crossing's strands are read off the boundary, so the one atom `X` stands for
every crossing: two diagrams with the same source boundary and the same layers have the same
crossings.

**Generators.** The planar interchanges, which for two crossings are the far commutations
`σᵢσⱼ = σⱼσᵢ` (`|i - j| ≥ 2`), and the Yang–Baxter move on three consecutive crossing layers,
`(p, X) (p+1, X) (p, X) ~ (p+1, X) (p, X) (p+1, X)`.

When every layer is a crossing, `Equiv` is equality in the positive braid monoid `B⁺`, which is a
monoid presentation: the decision is complete for it.  Equality in the braid group is the same
relation on positive words by Garside's embedding theorem, which is not formalised here, so a
refutation in this profile is stated for `B⁺`.  With other atoms present, naturality of the
crossing and the hexagons are missing from the generators: the decision is sound but a negative
answer is inconclusive.  So are mixed signs here (cancellation `σσ⁻¹ = 1` makes classes
infinite); braid words of both signs are `Diagram.Decide.BraidGroup`.
A permutation does not determine a braid: `σ₁σ₁` and the empty word are different here.
-/

@[expose] public section

namespace Diagram.Decide.Braid

open Diagram.Decide.Closure Diagram.Decide.Planar

/-- The Yang–Baxter moves at the head of a diagram, then further down. -/
def yb (X : Nat) : List Layer → List (List Layer)
  | x :: y :: z :: rest =>
    let here :=
      if x.2 = X ∧ y.2 = X ∧ z.2 = X ∧ z.1 = x.1 then
        (if y.1 = x.1 + 1 then [(y.1, X) :: (x.1, X) :: (y.1, X) :: rest] else []) ++
        (if x.1 = y.1 + 1 then [(y.1, X) :: (x.1, X) :: (y.1, X) :: rest] else [])
      else []
    here ++ (yb X (y :: z :: rest)).map (x :: ·)
  | _ => []

theorem length_of_mem_yb (X : Nat) : ∀ {l z : List Layer}, z ∈ yb X l → 3 ≤ z.length
  | x :: y :: z :: rest, w, h => by
    simp only [yb, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨v, hv, rfl⟩
    · split at h
      · simp only [List.mem_append] at h
        rcases h with h | h <;> (split at h <;> simp_all)
      · simp at h
    · have := length_of_mem_yb X hv
      simp only [List.length_cons]; omega
  | [], _, h | [_], _, h | [_, _], _, h => by simp [yb] at h

theorem yb_head (X p q : Nat) (rest : List Layer) (h : q = p + 1 ∨ p = q + 1) :
    (p, X) :: (q, X) :: (p, X) :: rest ∈ yb X ((q, X) :: (p, X) :: (q, X) :: rest) := by
  rcases h with rfl | rfl <;> simp [yb]

theorem yb_symm (X : Nat) : Symm (yb X) := by
  intro l
  induction l with
  | nil => intro z h; simp [yb] at h
  | cons x t ih =>
    intro w h
    match t, ih, h with
    | [], _, h => simp [yb] at h
    | [_], _, h => simp [yb] at h
    | y :: z :: rest, ih, h =>
      simp only [yb, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨v, hv, rfl⟩
      · obtain ⟨p, a⟩ := x
        obtain ⟨q, b⟩ := y
        obtain ⟨r, c⟩ := z
        simp only at h
        split at h
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
          clear ih
          simp only [List.mem_append] at h
          rcases h with h | h <;> split at h <;>
            simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h <;>
            exact yb_head _ _ _ _ (by omega)
        · simp at h
      · have hl := length_of_mem_yb X hv
        match v, hl, ih v hv with
        | v₀ :: v₁ :: v₂ :: vs, _, hb =>
          rw [yb, List.mem_append, List.mem_map]
          exact Or.inr ⟨y :: z :: rest, hb, rfl⟩

/-- Planar interchanges and Yang–Baxter moves. -/
def nbrs (ar : Nat → Nat × Nat) (X : Nat) (l : List Layer) : List (List Layer) :=
  Planar.nbrs ar l ++ yb X l

theorem nbrs_symm (ar : Nat → Nat × Nat) (X : Nat) : Symm (nbrs ar X) := by
  intro l z h
  simp only [nbrs, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Planar.nbrs_symm ar _ _ h)
  · exact Or.inr (yb_symm X _ _ h)

/-- Braided equivalence of positive crossings: `B⁺` on pure braids. -/
abbrev Equiv (ar : Nat → Nat × Nat) (X : Nat) : List Layer → List Layer → Prop :=
  Reach (nbrs ar X)

/-- Planar equivalence implies braided equivalence. -/
theorem Equiv.of_planar {ar : Nat → Nat × Nat} {X : Nat} {D E : List Layer}
    (h : Planar.Equiv ar D E) : Equiv ar X D E :=
  by
  induction h with
  | refl => exact .refl
  | tail _ m ih => exact ih.tail (List.mem_append_left _ m)

/-- Decide `Equiv` within `fuel` rounds (`none`: inconclusive). -/
def decEquiv (ar : Nat → Nat × Nat) (X fuel : Nat) (D E : List Layer) : Option Bool :=
  Closure.decEquiv (nbrs ar X) fuel D E

/-- **Decision.** -/
theorem decEquiv_spec {ar : Nat → Nat × Nat} {X fuel : Nat} {D E : List Layer} {b : Bool}
    (h : decEquiv ar X fuel D E = some b) : (b = true ↔ Equiv ar X D E) :=
  Closure.decEquiv_spec h

/-- A refutation certificate: a closed list of diagrams containing `D` but not `E`. -/
def refutes (ar : Nat → Nat × Nat) (X : Nat) (S : List (List Layer)) (D E : List Layer) : Bool :=
  Closure.refutes (nbrs ar X) S D E

/-- **Refutation**: a certificate shows that `D` and `E` are not equivalent. -/
theorem not_equiv_of_refutes {ar : Nat → Nat × Nat} {X : Nat} {S : List (List Layer)}
    {D E : List Layer}
    (h : refutes ar X S D E = true) : ¬ Equiv ar X D E :=
  Closure.not_reach_of_refutes h

/-- The normal form: the least diagram of the class. -/
def nf (ar : Nat → Nat × Nat) (X fuel : Nat) (D : List Layer) : Option (List Layer) :=
  Closure.nf (nbrs ar X) key fuel D

theorem equiv_nf {ar : Nat → Nat × Nat} {X fuel : Nat} {D N : List Layer}
    (h : nf ar X fuel D = some N) : Equiv ar X D N :=
  reach_nf h

/-- **Completeness** of the normal form. -/
theorem nf_eq_iff {ar : Nat → Nat × Nat} {X fuel fuel' : Nat} {D E N M : List Layer}
    (hD : nf ar X fuel D = some N) (hE : nf ar X fuel' E = some M) : N = M ↔ Equiv ar X D E :=
  Closure.nf_eq_iff (nbrs_symm ar X) key_injective hD hE

theorem nf_nf {ar : Nat → Nat × Nat} {X fuel fuel' : Nat} {D N M : List Layer}
    (hD : nf ar X fuel D = some N) (hN : nf ar X fuel' N = some M) : M = N :=
  Closure.nf_nf (nbrs_symm ar X) key_injective hD hN

/-! ## Checks (`X = 0`, a crossing `2 → 2`) -/

/-- Yang–Baxter: `σ₁σ₂σ₁ = σ₂σ₁σ₂`. -/
example : decEquiv (fun _ => (2, 2)) 0 10 [(0, 0), (1, 0), (0, 0)] [(1, 0), (0, 0), (1, 0)] =
    some true := by
  decide

/-- `σ₁σ₂σ₁σ₁ = σ₂σ₁σ₂σ₁`, which is not a permutation braid. -/
example : decEquiv (fun _ => (2, 2)) 0 10 [(0, 0), (1, 0), (0, 0), (0, 0)]
    [(1, 0), (0, 0), (1, 0), (0, 0)] = some true := by
  decide

/-- `σ₁σ₂ ≠ σ₂σ₁`: the same multiset, a different braid. -/
example : decEquiv (fun _ => (2, 2)) 0 10 [(0, 0), (1, 0)] [(1, 0), (0, 0)] = some false := by
  decide

end Diagram.Decide.Braid
