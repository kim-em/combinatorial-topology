module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Kernel-friendly enumeration of finite functions

Bench infrastructure for packet B0 (PLAN §10.1). Every exhaustive check in
`Diagram.Theory.Comparison` is a `Bool` computation over these structurally recursive
enumerators, evaluated by the kernel (`decide +kernel`), and transferred to a `Prop` statement by
the reflection lemmas below. No `native_decide`.

* `allFin p` decides `∀ i : Fin n, p i`, `anyFin p` decides `∃ i, p i`, `countFin p` counts.
* `allFuns n m` lists every function `Fin n → Fin m` (`mem_allFuns`).
* `monoB f` decides `Monotone f` (`monoB_iff`).
-/

@[expose] public section

namespace Diagram.Theory.Comparison

/-- `allFin p = true` iff `p i = true` for every `i : Fin n`. Structural recursion on `n`. -/
def allFin : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => p 0 && allFin fun i => p i.succ

theorem allFin_iff : {n : ℕ} → (p : Fin n → Bool) → (allFin p = true ↔ ∀ i, p i = true)
  | 0, p => by simp [allFin]
  | n + 1, p => by
    rw [allFin, Bool.and_eq_true, allFin_iff (n := n), Fin.forall_fin_succ]

/-- `anyFin p = true` iff `p i = true` for some `i : Fin n`. -/
def anyFin : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, p => p 0 || anyFin fun i => p i.succ

theorem anyFin_iff : {n : ℕ} → (p : Fin n → Bool) → (anyFin p = true ↔ ∃ i, p i = true)
  | 0, p => by simp [anyFin]
  | n + 1, p => by
    rw [anyFin, Bool.or_eq_true, anyFin_iff (n := n), Fin.exists_fin_succ]

/-- Number of `i : Fin n` with `p i = true`. -/
def countFin : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, p => (if p 0 then 1 else 0) + countFin fun i => p i.succ

theorem countFin_le : {n : ℕ} → (p : Fin n → Bool) → countFin p ≤ n
  | 0, _ => le_rfl
  | n + 1, p => by
    have := countFin_le (n := n) fun i => p i.succ
    simp only [countFin]
    split <;> omega

/-- The first `i : Fin n` with `p i = true`, if any. -/
def firstFin : {n : ℕ} → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | _ + 1, p => if p 0 then some 0 else (firstFin fun i => p i.succ).map Fin.succ

/-- The elements of `Fin m`, in order. -/
def finList : (m : ℕ) → List (Fin m)
  | 0 => []
  | m + 1 => 0 :: (finList m).map Fin.succ

theorem mem_finList : {m : ℕ} → (a : Fin m) → a ∈ finList m
  | 0, a => a.elim0
  | m + 1, a => by
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [finList]
    · simp only [finList, List.mem_cons, List.mem_map]
      exact Or.inr ⟨b, mem_finList b, rfl⟩

/-- Every function `Fin n → Fin m`, built by `Fin.cons`. -/
def allFuns : (n m : ℕ) → List (Fin n → Fin m)
  | 0, _ => [Fin.elim0]
  | n + 1, m => (allFuns n m).flatMap fun f => (finList m).map fun a => Fin.cons a f

theorem mem_allFuns : {n m : ℕ} → (f : Fin n → Fin m) → f ∈ allFuns n m
  | 0, _, f => by
    simp only [allFuns, List.mem_singleton]
    funext i; exact i.elim0
  | n + 1, m, f => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    exact ⟨Fin.tail f, mem_allFuns _, f 0, mem_finList _, Fin.cons_self_tail f⟩

/-- Pointwise equality of finite functions, as a `Bool`. -/
def funEqB {n m : ℕ} (f g : Fin n → Fin m) : Bool := allFin fun i => f i == g i

theorem funEqB_iff {n m : ℕ} (f g : Fin n → Fin m) : funEqB f g = true ↔ f = g := by
  rw [funEqB, allFin_iff, funext_iff]
  simp

/-- `Monotone f`, decided pairwise. -/
def monoB {n m : ℕ} (f : Fin n → Fin m) : Bool :=
  allFin fun i => allFin fun j => !decide (i ≤ j) || decide (f i ≤ f j)

theorem monoB_iff {n m : ℕ} (f : Fin n → Fin m) : monoB f = true ↔ Monotone f := by
  simp only [monoB, allFin_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Monotone]
  exact forall₂_congr fun _ _ => imp_iff_not_or.symm

/-- The monotone maps `Fin n → Fin m`. -/
def allMono (n m : ℕ) : List (Fin n → Fin m) := (allFuns n m).filter monoB

theorem mem_allMono {n m : ℕ} {f : Fin n → Fin m} : f ∈ allMono n m ↔ Monotone f := by
  simp [allMono, mem_allFuns, monoB_iff]

end Diagram.Theory.Comparison
