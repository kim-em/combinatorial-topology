module

public import FCT.Truss.Bordism

/-!
# Open bordisms from monotone maps

The existence half of singular determination (Dorn–Douglas, arXiv:2112.14700, Lemma 2.51
`lem:truss-trans-representations`; `docs/ReferenceResults.md` row `BD4`) for open coordinate
1-trusses: every monotone map `f : Fin k →o Fin l` of singular heights is the singular map of a
bordism `Open k ⇸ Open l`.

The relation is the one in the proof of DD Lemma 2.51: a singular element `s_j` is related to
`s_(f j)` only, and a regular element `r_i` to the frame interval between the images of its
singular neighbours, `s_(f (i-1)) ≼ b ≼ s_(f i)`, read as the endpoints `r₀`, `r_l` when a
neighbour is missing.  On positions, `a` is related to `b` iff `lo a ≤ b ≤ hi a`.

Uniqueness (every bordism of open coordinate 1-trusses is of this form) is the remaining W2.1
target.
-/

@[expose] public section

namespace FCT.Truss

namespace Coord

variable {k l : ℕ} (f : Fin k →o Fin l)

/-- `f` on positions `j < k`, extended by `0`. -/
def extMap (j : ℕ) : ℕ := if h : j < k then (f ⟨j, h⟩).val else 0

lemma extMap_mono {j j' : ℕ} (hjj : j ≤ j') (hj' : j' < k) : extMap f j ≤ extMap f j' := by
  have hj : j < k := by omega
  simp only [extMap, hj, hj', ↓reduceDIte]
  exact f.monotone (Fin.mk_le_mk.2 hjj)

lemma extMap_lt {j : ℕ} (hj : j < k) : extMap f j < l := by
  simp only [extMap, hj, ↓reduceDIte]; exact (f _).isLt

/-- Lower bound of the target positions related to source position `a`. -/
def lo (a : ℕ) : ℕ :=
  if a % 2 = 1 then 2 * extMap f (a / 2) + 1
  else if a = 0 then 0 else 2 * extMap f (a / 2 - 1) + 1

/-- Upper bound of the target positions related to source position `a`. -/
def hi (a : ℕ) : ℕ :=
  if a % 2 = 1 then 2 * extMap f (a / 2) + 1
  else if a = 2 * k then 2 * l else 2 * extMap f (a / 2) + 1

lemma lo_odd {a : ℕ} (ha : a % 2 = 1) : lo f a = 2 * extMap f (a / 2) + 1 := by
  simp [lo, ha]

lemma hi_odd {a : ℕ} (ha : a % 2 = 1) : hi f a = 2 * extMap f (a / 2) + 1 := by
  simp [hi, ha]

lemma lo_even (i : ℕ) : lo f (2 * i) = if i = 0 then 0 else 2 * extMap f (i - 1) + 1 := by
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : 2 * i / 2 = i := by omega
  simp only [lo, h1, h2]
  by_cases hi : i = 0 <;> simp [hi]

lemma hi_even (i : ℕ) : hi f (2 * i) = if i = k then 2 * l else 2 * extMap f i + 1 := by
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : 2 * i / 2 = i := by omega
  simp only [hi, h1, h2]
  by_cases hi : i = k <;> simp [hi]

lemma parity_cases (a : ℕ) : (∃ j, a = 2 * j + 1) ∨ ∃ i, a = 2 * i :=
  (Nat.mod_two_eq_zero_or_one a).elim (fun h => Or.inr ⟨a / 2, by omega⟩)
    (fun h => Or.inl ⟨a / 2, by omega⟩)

lemma lo_odd' (j : ℕ) : lo f (2 * j + 1) = 2 * extMap f j + 1 := by
  rw [lo_odd f (by omega), show (2 * j + 1) / 2 = j by omega]

lemma hi_odd' (j : ℕ) : hi f (2 * j + 1) = 2 * extMap f j + 1 := by
  rw [hi_odd f (by omega), show (2 * j + 1) / 2 = j by omega]

/-- `lo a ≤ hi a`. -/
lemma lo_le_hi {a : ℕ} (ha : a ≤ 2 * k) : lo f a ≤ hi f a := by
  rcases parity_cases a with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · rw [lo_odd', hi_odd']
  · rw [lo_even, hi_even]
    split_ifs with h0 hk hk
    · omega
    · omega
    · have := extMap_lt f (j := i - 1) (by omega); omega
    · have := extMap_mono f (j := i - 1) (j' := i) (by omega) (by omega); omega

/-- `hi a ≤ 2l`, the last target position. -/
lemma hi_le {a : ℕ} (ha : a ≤ 2 * k) : hi f a ≤ 2 * l := by
  rcases parity_cases a with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · rw [hi_odd']; have := extMap_lt f (j := j) (by omega); omega
  · rw [hi_even]
    split_ifs with hk
    · exact le_rfl
    · have := extMap_lt f (j := i) (by omega); omega

/-- Frame-earlier source positions have frame-earlier target intervals: `a < a'` gives
`hi a ≤ lo a'`. -/
lemma hi_le_lo {a a' : ℕ} (h : a < a') (ha' : a' ≤ 2 * k) : hi f a ≤ lo f a' := by
  rcases parity_cases a with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases parity_cases a' with ⟨j', rfl⟩ | ⟨i', rfl⟩
  · rw [hi_odd', lo_odd']
    have := extMap_mono f (j := j) (j' := j') (by omega) (by omega); omega
  · rw [hi_odd', lo_even]
    split_ifs with h0
    · omega
    · have := extMap_mono f (j := j) (j' := i' - 1) (by omega) (by omega); omega
  · rw [hi_even, lo_odd']
    split_ifs with hk
    · omega
    · have := extMap_mono f (j := i) (j' := j') (by omega) (by omega); omega
  · rw [hi_even, lo_even]
    split_ifs with hk h0 h0
    · omega
    · omega
    · omega
    · have := extMap_mono f (j := i) (j' := i' - 1) (by omega) (by omega); omega

/-- The bounds are odd (singular positions) except at the two ends. -/
lemma lo_parity {a : ℕ} : (a = 0 ∧ lo f a = 0) ∨ lo f a % 2 = 1 := by
  rcases parity_cases a with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · rw [lo_odd']; omega
  · rw [lo_even]; split_ifs with h0 <;> omega

lemma hi_parity {a : ℕ} : hi f a = 2 * l ∨ hi f a % 2 = 1 := by
  rcases parity_cases a with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · rw [hi_odd']; omega
  · rw [hi_even]; split_ifs with hk <;> omega

lemma lo_eq_hi_of_odd {a : ℕ} (ha : a % 2 = 1) : lo f a = hi f a := by
  rw [lo_odd f ha, hi_odd f ha]

/-- The two regular neighbours of a singular position share its bound. -/
lemma hi_pred_of_odd {a : ℕ} (ha : a % 2 = 1) (hk : a < 2 * k) : hi f (a - 1) = hi f a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 1 := ⟨a / 2, by omega⟩
  rw [hi_odd', show 2 * j + 1 - 1 = 2 * j by omega, hi_even]
  simp only [show j ≠ k by omega, ↓reduceIte]

lemma lo_succ_of_odd {a : ℕ} (ha : a % 2 = 1) : lo f (a + 1) = lo f a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 1 := ⟨a / 2, by omega⟩
  rw [lo_odd', show 2 * j + 1 + 1 = 2 * (j + 1) by omega, lo_even]
  simp

/-- The bordism relation of a monotone map of singular heights. -/
def openRel (a : Open k) (b : Open l) : Prop :=
  lo f a.idx.val ≤ b.idx.val ∧ b.idx.val ≤ hi f a.idx.val

instance : DecidableRel (openRel f) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Every monotone map of singular heights is the singular map of a bordism of open
1-trusses** (existence half of DD Lemma 2.51, open case). -/
theorem isBordism_openRel :
    IsBordism (str (2 * k + 1) 1) (str (2 * l + 1) 1) (openRel f) := by
  have hdim1 : ∀ {m : ℕ} (x : Open m), (str (2 * m + 1) 1).dim x = 1 ↔ x.idx.val % 2 = 0 := by
    intro m x; rw [str_dim, dim_eq_one_iff]; unfold IsReg; simp only [Fin.val_one]; omega
  have hdim0 : ∀ {m : ℕ} (x : Open m), (str (2 * m + 1) 1).dim x = 0 ↔ x.idx.val % 2 = 1 := by
    intro m x; rw [str_dim, dim_eq_zero_iff]; simp only [Fin.val_one]; omega
  have hle : ∀ {m : ℕ} {x y : Open m}, x ≤ y ↔
      x = y ∨ (x.idx.val % 2 = 0 ∧ (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)) := by
    intro m x y; rw [le_def]; unfold IsReg Adj; simp only [Fin.val_one]
    constructor
    · rintro (h | ⟨h1, h2⟩); exact Or.inl h; exact Or.inr ⟨by omega, h2⟩
    · rintro (h | ⟨h1, h2⟩); exact Or.inl h; exact Or.inr ⟨by omega, h2⟩
  refine
    { nonempty := ⟨⟨⟨0, by omega⟩⟩, ⟨⟨0, by omega⟩⟩, ?_⟩
      mono := ?_
      sing_exists := ?_
      sing_unique := ?_
      reg_exists := ?_
      reg_unique := ?_
      bimono := ?_ }
  · refine ⟨?_, Nat.zero_le _⟩
    rcases lo_parity f (a := 0) with ⟨-, h⟩ | h
    · simp [h]
    · rw [lo_even f 0] at h; simp at h
  · intro a a' b b' ha hb hab
    obtain ⟨hlo, hhi⟩ := hab
    have ha2 := a.idx.isLt; have ha2' := a'.idx.isLt
    have hb2 := b.idx.isLt; have hb2' := b'.idx.isLt
    have L1 := lo_le_hi f (a := a'.idx.val) (by omega)
    have Pl := lo_parity f (a := a.idx.val)
    have Ph := hi_parity f (a := a.idx.val)
    rw [hle] at ha hb
    rcases ha with rfl | ⟨ha0, ha1⟩
    · rcases hb with rfl | ⟨hb0, hb1⟩
      · exact ⟨hlo, hhi⟩
      · constructor <;> omega
    · -- `a` is singular, so `b` is its singular image and `b' = b`
      have hodd : a.idx.val % 2 = 1 := by omega
      have heq := lo_eq_hi_of_odd f hodd
      have hb' : b' = b := by
        rcases hb with rfl | ⟨hb0, hb1⟩
        · rfl
        · exfalso; rcases Pl with ⟨h0, -⟩ | h <;> omega
      subst hb'
      rcases ha1 with h | h
      · -- `a' = a - 1`
        have := hi_pred_of_odd f hodd (by omega)
        have e : a'.idx.val = a.idx.val - 1 := by omega
        unfold openRel
        rw [e]
        rw [e] at L1
        constructor <;> omega
      · -- `a' = a + 1`
        have := lo_succ_of_odd f hodd
        have e : a'.idx.val = a.idx.val + 1 := by omega
        unfold openRel
        rw [e]
        rw [e] at L1
        constructor <;> omega
  · intro a ha
    rw [hdim0] at ha
    have hlt := a.idx.isLt
    have L1 := lo_le_hi f (a := a.idx.val) (by omega)
    have L3 := hi_le f (a := a.idx.val) (by omega)
    have heq := lo_eq_hi_of_odd f ha
    refine ⟨⟨⟨lo f a.idx.val, by omega⟩⟩, ?_, le_rfl, L1⟩
    rw [hdim0]
    simp only
    rw [lo_odd f ha]; omega
  · intro a b b' _ _ h h' ha
    rw [hdim0] at ha
    have heq := lo_eq_hi_of_odd f ha
    obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
    exact Coord.ext (Fin.ext (by omega))
  · intro b hb
    rw [hdim1] at hb
    obtain ⟨m, hm⟩ : ∃ m, b.idx.val = 2 * m := ⟨b.idx.val / 2, by omega⟩
    have hbl := b.idx.isLt
    have hex : ∃ i, i = k ∨ m ≤ extMap f i := ⟨k, Or.inl rfl⟩
    classical
    let i := Nat.find hex
    have hi_spec : i = k ∨ m ≤ extMap f i := Nat.find_spec hex
    have hik : i ≤ k := Nat.find_min' hex (Or.inl rfl)
    refine ⟨⟨⟨2 * i, by omega⟩⟩, ?_, ?_, ?_⟩
    · rw [hdim1]; simp only; omega
    · simp only
      rw [lo_even]
      split_ifs with h0
      · omega
      · have hmin : ¬ (i - 1 = k ∨ m ≤ extMap f (i - 1)) := Nat.find_min hex (by omega)
        push Not at hmin
        omega
    · simp only
      rw [hi_even]
      split_ifs with hk
      · omega
      · rcases hi_spec with h | h
        · exact absurd h hk
        · omega
  · intro a a' b ha ha' h h' hb
    rw [hdim1] at ha ha' hb
    obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
    have hlt := a.idx.isLt; have hlt' := a'.idx.isLt
    by_contra hne
    have hne' : a.idx.val ≠ a'.idx.val := fun e => hne (Coord.ext (Fin.ext e))
    rcases Nat.lt_or_gt_of_ne hne' with hlt2 | hlt2
    · have := hi_le_lo f hlt2 (by omega)
      have Pl := lo_parity f (a := a'.idx.val)
      have Ph := hi_parity f (a := a.idx.val)
      have := hi_le f (a := a.idx.val) (by omega)
      rcases Pl with ⟨h0, -⟩ | Pl
      · omega
      · rcases Ph with Ph | Ph <;> omega
    · have := hi_le_lo f hlt2 (by omega)
      have Pl := lo_parity f (a := a.idx.val)
      have Ph := hi_parity f (a := a'.idx.val)
      have := hi_le f (a := a'.idx.val) (by omega)
      rcases Pl with ⟨h0, -⟩ | Pl
      · omega
      · rcases Ph with Ph | Ph <;> omega
  · intro a a' b b' haa hbb h h'
    rw [str_fLT] at haa hbb
    have := hi_le_lo f haa (by have := a'.idx.isLt; omega)
    obtain ⟨-, h2⟩ := h; obtain ⟨h1', -⟩ := h'
    omega

/-- The bordism `Open k ⇸ Open l` of a monotone map of singular heights. -/
noncomputable def openBordism : Bordism (str (2 * k + 1) 1) (str (2 * l + 1) 1) :=
  Bordism.ofIsBordism (isBordism_openRel f)

/-- Its singular map is `f`: `s_j` is related to `s_(f j)`. -/
theorem openBordism_sing (j : Fin k) :
    (openBordism f).rel (Open.sing j) (Open.sing (f j)) := by
  have h : (2 * j.val + 1) % 2 = 1 := by omega
  show lo f (2 * j.val + 1) ≤ 2 * (f j).val + 1 ∧ 2 * (f j).val + 1 ≤ hi f (2 * j.val + 1)
  rw [lo_odd' f, hi_odd' f]
  have : extMap f j.val = (f j).val := by simp [extMap]
  omega

end Coord

/-! ### Checks -/

section Checks

open Coord

/-- The empty map `Fin 0 → Fin 1` gives the bordism of a point appearing. -/
example : ∀ a b, openRel (k := 0) (l := 1) ⟨Fin.elim0, fun a => a.elim0⟩ a b := by
  decide

/-- The unique map `Fin 2 → Fin 1` gives two points merging: `s₀, s₁ ↦ s₀`, and the middle
regular element `r₁` of the source goes to the point only. -/
example :
    let R := openRel (k := 2) (l := 1) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    R ⟨1⟩ ⟨1⟩ ∧ R ⟨3⟩ ⟨1⟩ ∧ R ⟨2⟩ ⟨1⟩ ∧ ¬ R ⟨2⟩ ⟨0⟩ ∧ ¬ R ⟨2⟩ ⟨2⟩ ∧ R ⟨0⟩ ⟨0⟩ ∧ R ⟨4⟩ ⟨2⟩ := by
  decide

/-- The same bordism as the hand-written `mergeRel`. -/
example : ∀ a b, openRel (k := 2) (l := 1) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ a b ↔
    mergeRel a b := by
  decide

end Checks

end FCT.Truss
