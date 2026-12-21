module

public import Diagram.Theory.Normalize.Bundle
public import Diagram.Theory.Normalize.Oracle
public import Mathlib.Data.List.Forall2

/-!
# Diagram.Theory.Normalize.OracleBundle — N1 over a fixed base

The brute-force oracle for bundles over a finite base: enumerate every fibrewise
choice of checked single-interval candidates (`candidates`, all order-preserving
surjective quotient data of each fibre with descended labels), keep those whose
retained family is forward closed (`closedOK`), and select the terminal ones by
the fibrewise finite factor table.  It never computes a closure.

* `isTerminalCandB_iff`: the factor table accepts exactly the candidates retaining
  the closure `closureFam` of the nontrivial singulars.
* `oracleB_eq`: the oracle returns the fibrewise step bits of N2's `normalizeB`
  — agreement of N1 and N2 over a base, for all inputs.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

/-- Cartesian product of lists. -/
def listProd {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (listProd ls).map (x :: ·)

theorem mem_listProd {α : Type} : ∀ {ls : List (List α)} {e : List α},
    e ∈ listProd ls ↔ List.Forall₂ (· ∈ ·) e ls
  | [], e => by cases e <;> simp [listProd]
  | l :: ls, e => by
    simp only [listProd, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, e', he', rfl⟩
      exact List.Forall₂.cons hx (mem_listProd.mp he')
    · intro h
      cases h with
      | cons hx h => exact ⟨_, hx, _, mem_listProd.mpr h, rfl⟩

theorem forall₂_map_finRange {α β : Type} {R : α → β → Prop} {n : ℕ} {f : Fin n → β} {e : List α} :
    List.Forall₂ R e ((List.finRange n).map f) ↔
      ∃ h : e.length = n, ∀ i : Fin n, R (e[i.val]'(by omega)) (f i) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_map, List.length_finRange, List.get_eq_getElem, List.getElem_map,
    List.getElem_finRange]
  constructor
  · rintro ⟨hl, h⟩; exact ⟨hl, fun i => h i.val (by omega) (by omega)⟩
  · rintro ⟨hl, h⟩; exact ⟨hl, fun i h1 h2 => h ⟨i, h2⟩⟩

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (B : OBundle) (X : B.Labels L)

/-- The fibre entry of a bundle candidate. -/
def entry (E : List (List Bool)) (b : Fin B.n) : List Bool := E.getD b.val []

/-- The retained family of a bundle candidate. -/
def candFam (E : List (List Bool)) (b : Fin B.n) : Fin (B.len b) → Bool :=
  ret (cmap (B.len b) (entry B E b))

/-- Forward closure check. -/
def closedOK (E : List (List Bool)) : Bool :=
  (List.finRange B.na).all fun a => (List.finRange (B.len (B.src a))).all fun j =>
    !candFam B E (B.src a) j || candFam B E (B.tgt a) (B.sing a j)

/-- All checked bundle candidates. -/
def candidatesB : List (List (List Bool)) :=
  (listProd ((List.finRange B.n).map fun b => candidates (X b))).filter (closedOK B)

/-- Terminality by the fibrewise factor table. -/
def isTerminalCandB (E : List (List Bool)) : Bool :=
  (candidatesB B X).all fun E' => (List.finRange B.n).all fun b =>
    factors (X b) (entry B E' b) (entry B E b)

/-- The terminal bundle candidates. -/
def terminalsB : List (List (List Bool)) := (candidatesB B X).filter (isTerminalCandB B X)

/-- **N1 oracle over a base.** -/
def oracleB : Option (List (List Bool)) := (terminalsB B X).head?

variable {B X}

theorem closedOK_iff {E : List (List Bool)} : closedOK B E = true ↔ B.ForwardClosed (candFam B E) := by
  simp only [closedOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h a j hj; rcases h a j with h | h
    · simp [h] at hj
    · exact h
  · intro h a j
    by_cases hj : candFam B E (B.src a) j = true
    · exact Or.inr (h a j hj)
    · exact Or.inl (by simpa using hj)

theorem mem_candidatesB {E : List (List Bool)} :
    E ∈ candidatesB B X ↔ E.length = B.n ∧ (∀ b, entry B E b ∈ candidates (X b)) ∧
      B.ForwardClosed (candFam B E) := by
  simp only [candidatesB, List.mem_filter, mem_listProd, forall₂_map_finRange, closedOK_iff]
  constructor
  · rintro ⟨⟨hl, h⟩, hc⟩
    refine ⟨hl, fun b => ?_, hc⟩
    have := h b
    simpa [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : b.val < E.length)]
      using this
  · rintro ⟨hl, h, hc⟩
    refine ⟨⟨hl, fun b => ?_⟩, hc⟩
    have := h b
    simpa [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : b.val < E.length)]
      using this

theorem entry_ok {E : List (List Bool)} (hE : E ∈ candidatesB B X) (b : Fin B.n) :
    (entry B E b).length = 2 * B.len b ∧ candOK (X b) (entry B E b) = true :=
  mem_candidates.mp ((mem_candidatesB.mp hE).2.1 b)

/-- The family of a candidate is feasible. -/
theorem candFam_feasible {E : List (List Bool)} (hE : E ∈ candidatesB B X) :
    B.ForwardClosed (candFam B E) ∧ ∀ b j, nonTriv (X b) j = true → candFam B E b j = true :=
  ⟨(mem_candidatesB.mp hE).2.2, fun b j h => (candLC (X b) _ (entry_ok hE b).2).nonTriv_le j h⟩

/-- N2's normal form as a bundle candidate. -/
def nfCand (B : OBundle) (X : B.Labels L) : List (List Bool) :=
  (List.finRange B.n).map fun b => stepBits ((normalizeB B X).fib b).map

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem getD_map_finRange {β : Type} {n : ℕ} (f : Fin n → β) (b : Fin n) (d : β) :
    ((List.finRange n).map f).getD b.val d = f b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp),
    Option.map_some, Option.getD_some]
  congr 1
  exact Fin.ext (by simp)

theorem entry_nfCand (b : Fin B.n) : entry B (nfCand B X) b = stepBits ((normalizeB B X).fib b).map :=
  getD_map_finRange (fun b => stepBits ((normalizeB B X).fib b).map) b []

theorem candFam_nfCand : candFam B (nfCand B X) = B.closureFam X := by
  funext b
  rw [candFam, entry_nfCand, ret_cmap_stepBits ((normalizeB B X).fib b).isCoarsening]
  exact congrFun (ret_normalizeB B X) b

theorem nfCand_mem : nfCand B X ∈ candidatesB B X := by
  refine mem_candidatesB.mpr ⟨by simp [nfCand], fun b => ?_, ?_⟩
  · rw [entry_nfCand]
    exact (candidates_complete (X b) ((normalizeB B X).fib b)).2.1
  · rw [candFam_nfCand]; exact B.closureFam_closed X

theorem isTerminalCandB_iff {E : List (List Bool)} (hE : E ∈ candidatesB B X) :
    isTerminalCandB B X E = true ↔ candFam B E = B.closureFam X := by
  constructor
  · intro ht
    have hf := List.all_eq_true.mp ht _ nfCand_mem
    obtain ⟨hc, hs⟩ := candFam_feasible hE
    funext b j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hj
      have := ret_le_of_factors (entry_ok hE b).2 (entry_ok nfCand_mem b).2
        (List.all_eq_true.mp hf b (List.mem_finRange b)) j hj
      have e := congrFun (congrFun (candFam_nfCand (B := B) (X := X)) b) j
      simp only [candFam] at e
      rwa [e] at this
    · intro hj; exact B.closureFam_least X _ hc hs b j hj
  · intro hr
    refine List.all_eq_true.mpr fun E' hE' => List.all_eq_true.mpr fun b _ => ?_
    obtain ⟨hc, hs⟩ := candFam_feasible hE'
    refine factors_of_ret_le (entry_ok hE b).2 (entry_ok hE' b).2 fun j hj => ?_
    have : candFam B E b j = true := hj
    rw [hr] at this
    exact B.closureFam_least X _ hc hs b j this

/-- **Agreement of N1 and N2 over a base.** -/
theorem oracleB_eq : oracleB B X = some (nfCand B X) := by
  have hT0 : nfCand B X ∈ terminalsB B X :=
    List.mem_filter.mpr ⟨nfCand_mem, (isTerminalCandB_iff nfCand_mem).mpr candFam_nfCand⟩
  have huniq : ∀ E ∈ terminalsB B X, E = nfCand B X := by
    intro E he
    obtain ⟨hE, ht⟩ := List.mem_filter.mp he
    have hr := (isTerminalCandB_iff hE).mp ht
    have hl := (mem_candidatesB.mp hE).1
    apply List.ext_getElem (by simp [nfCand, hl])
    intro i h1 h2
    have hb : i < B.n := by omega
    have e1 : E[i] = entry B E ⟨i, hb⟩ := by
      simp [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    have e2 : (nfCand B X)[i] = entry B (nfCand B X) ⟨i, hb⟩ := by
      simp [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [e1, e2, entry_nfCand]
    obtain ⟨hl', hok⟩ := entry_ok hE ⟨i, hb⟩
    refine cand_eq_stepBits hl' hok ((normalizeB B X).fib _).isCoarsening ?_
    have := congrFun hr ⟨i, hb⟩
    simp only [candFam] at this
    rw [this]
    exact (congrFun (ret_normalizeB B X) _).symm
  unfold oracleB
  cases ht : terminalsB B X with
  | nil => rw [ht] at hT0; simp at hT0
  | cons e es => simp only [List.head?_cons, Option.some.injEq]; exact huniq e (by rw [ht]; simp)

end Diagram.Theory.Normalize
