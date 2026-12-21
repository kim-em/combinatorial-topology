module

public import Diagram.Theory.Normalize.Interval

/-!
# Diagram.Theory.Normalize.Oracle — N1: the brute-force reference normaliser

PLAN §7.2 N1, dimension one.  The oracle is deliberately slow and makes no use of
the retained-set classification of `Coarsening.lean`:

1. **Enumerate quotient data.** Every order-preserving surjection of the chain
   `Pos k = {0 < ⋯ < 2k}` onto an initial chain is given by its *step bits*
   `e : List Bool` of length `2k` (`e[i]` says whether the map increases on
   `i → i+1`).  `allBits (2k)` lists all `2^{2k}` of them; the target size is
   bounded by the source (`count e ≤ 2k`).
2. **Check** each candidate: even number of steps (an open target), the map is a
   coarsening (monotone, surjective, regular-preserving — checked pointwise), and
   the labels **descend**: reading the labels off a section of the map and pulling
   them back recovers `X` on the nose.  Surjectivity is what recovers labels.
3. **Compare by factorisation.** A candidate is terminal if *every* candidate
   factors through it; the factor is read off a section and checked pointwise
   (a finite table of factors).

Theorems:

* `candidates_complete`: every labelled coarsening of `X` is (has the same size,
  map and target as) some candidate — completeness of the enumeration.
* `isTerminalCand_iff`: the finite factor table accepts exactly the candidates
  retaining the nontrivial singulars.
* `oracle_eq`: the oracle returns the step bits of N2's `normalize X`, and its
  target is N2's target (`oracle_target`).  Agreement with N2 is thus a theorem
  for **all** inputs; `Tests/Normalize/Oracle.lean` re-checks it by `decide` on
  every small poset-labelled interval.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

/-! ## Step bits -/

/-- All bit lists of length `n`. -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun l => [false :: l, true :: l]

theorem mem_allBits {n : ℕ} {l : List Bool} : l ∈ allBits n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [allBits, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allBits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨l', hl', rfl | rfl⟩ <;> simp [ih.mp hl']
    · intro h
      match l, h with
      | b :: l', h =>
        refine ⟨l', ih.mpr (by simpa using h), ?_⟩
        cases b <;> simp

/-- Number of steps among the first `p` bits. -/
def pre (e : List Bool) (p : ℕ) : ℕ := (e.take p).count true

theorem pre_succ (e : List Bool) (p : ℕ) (hp : p < e.length) :
    pre e (p + 1) = pre e p + if e[p] then 1 else 0 := by
  simp only [pre, List.take_add_one, List.count_append, List.getElem?_eq_getElem hp, Option.toList_some,
    List.count_singleton]
  cases e[p] <;> simp

theorem pre_le (e : List Bool) (p : ℕ) : pre e p ≤ e.count true := by
  unfold pre
  exact List.Sublist.count_le _ (List.take_sublist _ _)

theorem pre_length (e : List Bool) : pre e e.length = e.count true := by simp [pre]

/-- Target size of a candidate. -/
def csize (e : List Bool) : ℕ := e.count true / 2

/-- The map of positions of a candidate (clamped into range). -/
def cmap (k : ℕ) (e : List Bool) (p : Pos k) : Pos (csize e) :=
  ⟨min (pre e p.val) (2 * csize e), by omega⟩

/-- Step bits of a map of positions, read off values. -/
def stepBits {k m : ℕ} (c : Pos k → Pos m) : List Bool :=
  List.ofFn fun i : Fin (2 * k) => decide ((c i.succ).val ≠ (c i.castSucc).val)

theorem pre_stepBits {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) (p : Pos k) :
    pre (stepBits c) p.val = (c p).val := by
  obtain ⟨p, hp⟩ := p
  induction p with
  | zero => simp [pre, hc.zero]
  | succ p ih =>
    have hl : p < (stepBits c).length := by simp [stepBits]; omega
    rw [pre_succ _ _ hl, ih (by omega)]
    have a := hc.step p hp
    have b := hc.step_ge p hp
    simp only [stepBits, List.getElem_ofFn]
    have e1 : (Fin.succ (⟨p, by omega⟩ : Fin (2 * k)) : Pos k) = ⟨p + 1, hp⟩ := rfl
    have e2 : (Fin.castSucc (⟨p, by omega⟩ : Fin (2 * k)) : Pos k) = ⟨p, by omega⟩ := rfl
    rw [e1, e2]
    by_cases h : (c ⟨p + 1, hp⟩).val = (c ⟨p, by omega⟩).val
    · simp [h]
    · simp [h]; omega

theorem count_stepBits {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) :
    (stepBits c).count true = 2 * m := by
  have := pre_stepBits hc (Fin.last _)
  rw [hc.last] at this
  rw [← this, ← pre_length]
  simp [stepBits]

theorem csize_stepBits {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) :
    csize (stepBits c) = m := by
  simp [csize, count_stepBits hc]

theorem cmap_stepBits_val {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) (p : Pos k) :
    (cmap k (stepBits c) p).val = (c p).val := by
  simp only [cmap, pre_stepBits hc, csize_stepBits hc]
  have := (c p).isLt
  omega

/-! ## Candidates -/

theorem descend_toZigzag_congr {L : Level} {k m m' : ℕ} {c : Pos k → Pos m} {c' : Pos k → Pos m'}
    (hm : m' = m) (hv : ∀ p, (c' p).val = (c p).val) (X : LInt L k) :
    (descend c' X).toZigzag = (descend c X).toZigzag := by
  subst hm
  obtain rfl : c' = c := funext fun p => Fin.ext (hv p)
  rfl

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] {k : ℕ}

/-- The candidate checks: open target, coarsening, descent of labels. -/
def candOK (X : LInt L k) (e : List Bool) : Bool :=
  decide (e.count true % 2 = 0) && decide (IsCoarsening (cmap k e)) &&
    decide (pull (cmap k e) (descend (cmap k e) X) = X)

/-- All checked candidates (step bits of length `2k`). -/
def candidates (X : LInt L k) : List (List Bool) := (allBits (2 * k)).filter (candOK X)

theorem candOK_isCoarsening {X : LInt L k} {e : List Bool} (h : candOK X e = true) :
    IsCoarsening (cmap k e) := by
  simp only [candOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem candOK_pull {X : LInt L k} {e : List Bool} (h : candOK X e = true) :
    pull (cmap k e) (descend (cmap k e) X) = X := by
  simp only [candOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-- The labelled coarsening of an accepted candidate. -/
def candLC (X : LInt L k) (e : List Bool) (h : candOK X e = true) : LCoarsening X where
  m := csize e
  map := cmap k e
  tgt := descend (cmap k e) X
  isCoarsening := candOK_isCoarsening h
  pull_eq := candOK_pull h

theorem mem_candidates {X : LInt L k} {e : List Bool} :
    e ∈ candidates X ↔ e.length = 2 * k ∧ candOK X e = true := by
  simp [candidates, mem_allBits]

/-- **Completeness of the enumeration**: every labelled coarsening appears, with
the same size, the same map and the same target. -/
theorem candidates_complete (X : LInt L k) (r : LCoarsening X) :
    ∃ h : candOK X (stepBits r.map) = true, stepBits r.map ∈ candidates X ∧
      csize (stepBits r.map) = r.m ∧ (∀ p, (cmap k (stepBits r.map) p).val = (r.map p).val) ∧
      (candLC X _ h).tgt.toZigzag = r.tgt.toZigzag := by
  obtain ⟨m, c, Y, hc, hp⟩ := r
  simp only
  have hs := csize_stepBits hc
  have hv := cmap_stepBits_val hc
  have hcand : IsCoarsening (cmap k (stepBits c)) := hc.of_val_eq hs.symm hv
  have hdesc : pull (cmap k (stepBits c)) (descend (cmap k (stepBits c)) X) = X :=
    pull_descend hcand fun j hj => by
      rw [← hp]
      apply triv_pull hc
      simpa [ret, hv] using hj
  have hok : candOK X (stepBits c) = true := by
    simp only [candOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, hcand⟩, hdesc⟩
    rw [count_stepBits hc]; omega
  refine ⟨hok, mem_candidates.mpr ⟨by simp [stepBits], hok⟩, hs, hv, ?_⟩
  subst hp
  simp only [candLC]
  rw [descend_toZigzag_congr hs hv, ← eq_descend hc rfl]

/-! ## The finite table of factors -/

/-- The factor of `e` through `e'`, read off a section of `e'`. -/
def factorMap (e' e : List Bool) : Pos (csize e') → Pos (csize e) :=
  fun y => cmap k e (sec (cmap k e') y)

/-- Does candidate `e'` factor through candidate `e` (as labelled coarsenings)? -/
def factors (X : LInt L k) (e' e : List Bool) : Bool :=
  decide (IsCoarsening (factorMap (k := k) e' e)) &&
    (List.finRange (2 * k + 1)).all (fun p => decide (factorMap (k := k) e' e (cmap k e' p) = cmap k e p)) &&
    decide (pull (factorMap (k := k) e' e) (descend (cmap k e) X) = descend (cmap k e') X)

/-- `e` is terminal among the candidates. -/
def isTerminalCand (X : LInt L k) (e : List Bool) : Bool := (candidates X).all (factors X · e)

/-- All terminal candidates. -/
def terminals (X : LInt L k) : List (List Bool) := (candidates X).filter (isTerminalCand X)

/-- **N1 oracle**: the first terminal candidate. -/
def oracle (X : LInt L k) : Option (List Bool) := (terminals X).head?

/-- The factor table detects inclusion of retained sets (one direction). -/
theorem ret_le_of_factors {X : LInt L k} {e e' : List Bool} (h : candOK X e = true)
    (h' : candOK X e' = true) (hf : factors X e' e = true) :
    ∀ j, ret (cmap k e) j = true → ret (cmap k e') j = true := by
  simp only [factors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at hf
  obtain ⟨⟨hfc, hfe⟩, -⟩ := hf
  exact (factor_iff (candOK_isCoarsening h') (candOK_isCoarsening h)).mp ⟨_, hfc, funext hfe⟩

/-- The factor table detects inclusion of retained sets (other direction): the
computed factor is the labelled factor. -/
theorem factors_of_ret_le {X : LInt L k} {e e' : List Bool} (h : candOK X e = true)
    (h' : candOK X e' = true) (hsub : ∀ j, ret (cmap k e) j = true → ret (cmap k e') j = true) :
    factors X e' e = true := by
  obtain ⟨g, ⟨hg, hge, hgp⟩, -⟩ := (candLC X e' h').existsUnique_factor (candLC X e h) hsub
  have hfm : factorMap (k := k) e' e = g := by
    funext y
    simp only [factorMap]
    have := congrFun hge (sec (cmap k e') y)
    simp only [Function.comp, candLC] at this
    rw [← this, sec_spec (candOK_isCoarsening h').surj]
  simp only [factors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, hfm]
  exact ⟨⟨hg, fun p => congrFun hge p⟩, hgp⟩

theorem ret_cmap_stepBits {m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) :
    ret (cmap k (stepBits c)) = ret c := by
  funext j; simp [ret, cmap_stepBits_val hc]

/-- A candidate is recovered from its retained set: it is the step-bit list of any
coarsening with the same retained set. -/
theorem cand_eq_stepBits {X : LInt L k} {e : List Bool} (hl : e.length = 2 * k)
    (h : candOK X e = true) {m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c)
    (hr : ret (cmap k e) = ret c) : e = stepBits c := by
  have hce := candOK_isCoarsening h
  have hm : csize e = m := by rw [hce.eq_numRet, hc.eq_numRet, hr]
  have hv : ∀ p, (cmap k e p).val = (c p).val := fun p => by
    rw [hce.val_eq_cnt, hc.val_eq_cnt, hr]
  have hpre : ∀ p : Pos k, pre e p.val = (cmap k e p).val := by
    intro p
    have := pre_le e p.val
    have h2 : e.count true % 2 = 0 := by
      simp only [candOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
    simp only [cmap, csize]; omega
  apply List.ext_getElem (by simp [stepBits, hl])
  intro i h1 h2
  have hi : i < 2 * k := by omega
  simp only [stepBits, List.getElem_ofFn]
  have a := pre_succ e i h1
  have b1 := hpre ⟨i + 1, by omega⟩
  have b2 := hpre ⟨i, by omega⟩
  have c1 := hv ⟨i + 1, by omega⟩
  have c2 := hv ⟨i, by omega⟩
  have e1 : (Fin.succ (⟨i, hi⟩ : Fin (2 * k)) : Pos k) = ⟨i + 1, by omega⟩ := rfl
  have e2 : (Fin.castSucc (⟨i, hi⟩ : Fin (2 * k)) : Pos k) = ⟨i, by omega⟩ := rfl
  rw [e1, e2, ← c1, ← c2, ← b1, ← b2, a]
  cases e[i] <;> simp

/-- The factor table accepts exactly the candidates that retain the nontrivial
singulars (i.e. by `isTerminal_iff`, exactly the terminal ones). -/
theorem isTerminalCand_iff {X : LInt L k} {e : List Bool} (h : candOK X e = true) :
    isTerminalCand X e = true ↔ ret (cmap k e) = nonTriv X := by
  obtain ⟨h0, hmem, -, -, -⟩ := candidates_complete X (normalize X)
  have hr0 : ret (cmap k (stepBits (normalize X).map)) = nonTriv X := by
    rw [ret_cmap_stepBits (normalize X).isCoarsening, ret_normalize]
  constructor
  · intro ht
    have hsub := ret_le_of_factors h h0 (List.all_eq_true.mp ht _ hmem)
    funext j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hj; have := hsub j hj; rwa [hr0] at this
    · intro hj; exact (candLC X e h).nonTriv_le j hj
  · intro hr
    refine List.all_eq_true.mpr fun e' he' => ?_
    obtain ⟨-, h'⟩ := mem_candidates.mp he'
    exact factors_of_ret_le h h' fun j hj => by
      rw [hr] at hj; exact (candLC X e' h').nonTriv_le j hj

/-- **Agreement of N1 and N2**: the oracle returns the step bits of the strict
normal form. -/
theorem oracle_eq (X : LInt L k) : oracle X = some (stepBits (normalize X).map) := by
  obtain ⟨h0, hmem, -, -, -⟩ := candidates_complete X (normalize X)
  have hr0 : ret (cmap k (stepBits (normalize X).map)) = nonTriv X := by
    rw [ret_cmap_stepBits (normalize X).isCoarsening, ret_normalize]
  have hT0 : stepBits (normalize X).map ∈ terminals X :=
    List.mem_filter.mpr ⟨hmem, (isTerminalCand_iff h0).mpr hr0⟩
  have huniq : ∀ e ∈ terminals X, e = stepBits (normalize X).map := by
    intro e he
    obtain ⟨hec, het⟩ := List.mem_filter.mp he
    obtain ⟨hl, h⟩ := mem_candidates.mp hec
    exact cand_eq_stepBits hl h (normalize X).isCoarsening
      (((isTerminalCand_iff h).mp het).trans (ret_normalize X).symm)
  unfold oracle
  cases ht : terminals X with
  | nil => rw [ht] at hT0; simp at hT0
  | cons e es => simp only [List.head?_cons, Option.some.injEq]; exact huniq e (by rw [ht]; simp)

/-- The oracle's target is N2's target. -/
theorem oracle_target (X : LInt L k) :
    ∃ h : candOK X (stepBits (normalize X).map) = true,
      (candLC X _ h).tgt.toZigzag = (normalize X).tgt.toZigzag := by
  obtain ⟨h0, -, -, -, ht⟩ := candidates_complete X (normalize X)
  exact ⟨h0, ht⟩

end Diagram.Theory.Normalize
