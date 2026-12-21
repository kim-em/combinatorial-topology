module

public import Diagram.Theory.Shape.Level

/-!
# Wraith duals of monotone and strictly monotone singular maps

Facts about `regDual` (HRV's `(R f)^op`, `arxiv.tex:499–503`) used by the
relative normaliser:

* `lt_regDual_iff`: for monotone `f`, `k < regDual f i ↔ f k < i` — the defining
  Galois-type property, from which everything else follows;
* `regDual_comp`: `regDual (σ ∘ s) = regDual s ∘ regDual σ` (contravariance);
* for strictly monotone `σ` (the singular maps of degeneracies): the dual sends
  the regular heights around `σ k` to those around `k`, is constant across heights
  not hit by `σ`, and has the explicit section `rep σ`;
* `block_induction`: an induction principle over the regular heights of the
  codomain of a strictly monotone map, stepping across unhit heights.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

theorem countP_ofFn_lt_iff {n m : ℕ} (f : Fin n → Fin m) (hf : Monotone f) (i : ℕ) (k : Fin n) :
    k.val < (List.ofFn f).countP (fun j => decide (j.val < i)) ↔ (f k).val < i := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons]
    have hf' : Monotone (fun j : Fin n => f j.succ) := fun a b h => hf (Fin.succ_le_succ_iff.mpr h)
    by_cases h0 : (f 0).val < i
    · simp only [h0, decide_true, ite_true]
      refine Fin.cases ?_ (fun k' => ?_) k
      · simp [h0]
      · have := ih (fun j => f j.succ) hf' k'
        simp only [Fin.val_succ]
        omega
    · simp only [h0, decide_false]
      have hz : (List.ofFn fun j : Fin n => f j.succ).countP (fun j => decide (j.val < i)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        have := hf (Fin.zero_le j.succ)
        simp only [decide_eq_true_eq, not_lt]
        have : (f 0).val ≤ (f j.succ).val := this
        omega
      rw [hz]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      constructor
      · intro h; omega
      · intro h
        have : (f 0).val ≤ (f k).val := hf (Fin.zero_le k)
        omega

/-- The defining property of the Wraith dual of a monotone map. -/
theorem lt_regDual_iff {n m : ℕ} {f : Fin n → Fin m} (hf : Monotone f) (k : Fin n)
    (i : Fin (m + 1)) : k.val < (regDual f i).val ↔ (f k).val < i.val :=
  countP_ofFn_lt_iff f hf i.val k

theorem regDual_val_le {n m : ℕ} (f : Fin n → Fin m) (i : Fin (m + 1)) : (regDual f i).val ≤ n :=
  Nat.lt_succ_iff.mp (regDual f i).isLt

/-- Characterisation of the value of the dual. -/
theorem regDual_eq_iff {n m : ℕ} {f : Fin n → Fin m} (hf : Monotone f) (i : Fin (m + 1))
    (p : ℕ) (hp : p ≤ n) :
    (regDual f i).val = p ↔ ∀ k : Fin n, k.val < p ↔ (f k).val < i.val := by
  constructor
  · rintro h k; rw [← h]; exact lt_regDual_iff hf k i
  · intro h
    have hle := regDual_val_le f i
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have k := (⟨(regDual f i).val, by omega⟩ : Fin n)
      have h1 := h ⟨(regDual f i).val, by omega⟩
      have h2 := lt_regDual_iff hf ⟨(regDual f i).val, by omega⟩ i
      simp only at h1 h2
      omega
    · have h1 := h ⟨p, by omega⟩
      have h2 := lt_regDual_iff hf ⟨p, by omega⟩ i
      simp only at h1 h2
      omega

theorem regDual_ext {n m : ℕ} {f : Fin n → Fin m} (hf : Monotone f) (i : Fin (m + 1))
    (p : Fin (n + 1)) (h : ∀ k : Fin n, k.val < p.val ↔ (f k).val < i.val) : regDual f i = p :=
  Fin.ext ((regDual_eq_iff hf i p.val (Nat.lt_succ_iff.mp p.isLt)).mpr h)

theorem regDual_val {n m : ℕ} (f : Fin n → Fin m) (i : Fin (m + 1)) :
    (regDual f i).val = (List.ofFn f).countP (fun j => decide (j.val < i.val)) := rfl

/-- Contravariance of the Wraith dual. -/
theorem regDual_comp {a b c : ℕ} {σ : Fin b → Fin c} (hσ : Monotone σ) (s : Fin a → Fin b)
    (i : Fin (c + 1)) : regDual (fun t => σ (s t)) i = regDual s (regDual σ i) := by
  ext
  rw [regDual_val, regDual_val]
  rw [show List.ofFn (fun t => σ (s t)) = (List.ofFn s).map σ from (List.map_ofFn).symm,
    List.countP_map]
  apply List.countP_congr
  intro x hx
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
  simp only [Function.comp, decide_eq_true_eq]
  exact (lt_regDual_iff hσ (s t) i).symm

/-! ## Strictly monotone maps -/

section Strict

variable {n m : ℕ} {σ : Fin n → Fin m}

theorem regDual_castSucc_hit (hσ : StrictMono σ) (k : Fin n) :
    regDual σ (σ k).castSucc = k.castSucc :=
  regDual_ext hσ.monotone _ _ fun j => by
    simp only [Fin.val_castSucc]
    exact ⟨fun h => hσ (Fin.mk_lt_mk.mpr h), fun h => hσ.lt_iff_lt.mp h⟩

theorem regDual_succ_hit (hσ : StrictMono σ) (k : Fin n) :
    regDual σ (σ k).succ = k.succ :=
  regDual_ext hσ.monotone _ _ fun j => by
    simp only [Fin.val_succ]
    constructor
    · intro h
      have : j ≤ k := Fin.mk_le_mk.mpr (by omega)
      have := hσ.monotone this
      have : (σ j).val ≤ (σ k).val := this
      omega
    · intro h
      have : σ j ≤ σ k := Fin.mk_le_mk.mpr (by omega)
      have := hσ.le_iff_le.mp this
      have : j.val ≤ k.val := this
      omega

theorem regDual_unhit (hσ : Monotone σ) (h : Fin m) (hh : ∀ k, σ k ≠ h) :
    regDual σ h.castSucc = regDual σ h.succ := by
  apply Fin.ext
  apply (regDual_eq_iff hσ _ _ (regDual_val_le σ _)).mpr
  intro k
  rw [lt_regDual_iff hσ k h.succ]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have : (σ k).val ≠ h.val := fun e => hh k (Fin.ext e)
  omega

theorem unhit_of_regDual_eq (hσ : StrictMono σ) (i : Fin m)
    (h : regDual σ i.castSucc = regDual σ i.succ) : ∀ k, σ k ≠ i := by
  intro k hk; subst hk
  rw [regDual_castSucc_hit hσ, regDual_succ_hit hσ] at h
  exact absurd (congrArg Fin.val h) (by simp)

/-- The least regular height of the codomain over the regular height `p` of the
domain: `0` for `p = 0`, else the height just above `σ (p-1)`. -/
def rep (σ : Fin n → Fin m) (p : Fin (n + 1)) : Fin (m + 1) :=
  if hp : p.val = 0 then 0 else (σ ⟨p.val - 1, by omega⟩).succ

theorem regDual_rep (hσ : StrictMono σ) (p : Fin (n + 1)) : regDual σ (rep σ p) = p := by
  unfold rep
  split
  · rename_i hp
    rw [regDual_zero]; exact Fin.ext hp.symm
  · rename_i hp
    rw [regDual_succ_hit hσ]
    ext; simp; omega

theorem regDual_surj (hσ : StrictMono σ) (p : Fin (n + 1)) : ∃ i, regDual σ i = p :=
  ⟨rep σ p, regDual_rep hσ p⟩

theorem rep_succ (k : Fin n) : rep σ k.succ = (σ k).succ := by
  simp [rep]

theorem rep_zero : rep σ 0 = 0 := by simp [rep]

/-- Induction over the regular heights of the codomain of a strictly monotone
map: a property holding at every `rep σ p` and stepping across unhit heights holds
everywhere. -/
theorem block_induction (hσ : StrictMono σ) (Q : Fin (m + 1) → Prop)
    (h0 : Q 0) (hhit : ∀ k : Fin n, Q (σ k).succ)
    (hstep : ∀ h : Fin m, (∀ k, σ k ≠ h) → Q h.castSucc → Q h.succ) : ∀ i, Q i := by
  have _ := hσ
  intro i
  induction i using Fin.induction with
  | zero => exact h0
  | succ h ih =>
    by_cases hh : ∃ k, σ k = h
    · obtain ⟨k, rfl⟩ := hh; exact hhit k
    · exact hstep h (fun k e => hh ⟨k, e⟩) ih

theorem strictMono_injective_iff_mono {f : Fin n → Fin m} (hf : Monotone f) (hi : Function.Injective f) :
    StrictMono f := hf.strictMono_of_injective hi

end Strict

end Diagram.Theory.Normalize.Relative
