module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Diagram.Theory.Normalize.Coarsening — coarsenings of open 1-trusses

The open 1-truss with `k` singular elements has `2k+1` elements in frame order,
`r₀ < s₀ < r₁ < ⋯ < s_{k-1} < r_k`; we use the interleaved coordinates of
`Diagram.Core.Basic` (`Pos k = Fin (2k+1)`, even positions regular, odd
positions singular; `Rᵢ ↦ 2i`, `Sⱼ ↦ 2j+1`).  The face order relates each
regular element to the adjacent singular ones.

A **coarsening** (open truss coarsening, DD `term:1-truss-surj`; Wei, Transfer
Prop. 2.17: *surjective and regular-preserving* truss map) is a map of positions
that is monotone in frame order, surjective, and sends regular elements to
regular elements.  Face monotonicity is then automatic (`IsCoarsening.face`).

Main results:

* `IsCoarsening.val_eq_cnt`: a coarsening is determined by its **retained
  singulars** `ret c : Fin k → Bool`; its value at `p` is the number of
  "retained edges" below `p` (`cnt`).  Hence `IsCoarsening.ext_ret`.
* `ofBits b` is a coarsening onto `Pos (numRet b)` with `ret (ofBits b) = b`
  (`isCoarsening_ofBits`, `ret_ofBits`).  Together: **coarsenings out of `Pos k`
  are classified by subsets of the singulars** (`ret_injective`, `ret_ofBits`).
* `factor_iff`: a coarsening `d` factors as `h ∘ c` through a coarsening `c`
  (with `h` a coarsening) iff every singular retained by `d` is retained by `c`.
  The factor is unique since `c` is surjective (`factor_unique`).
* `eq_id_of_isCoarsening`: an endo-coarsening of `Pos k` is the identity
  (rigidity), so mutually factoring coarsenings have equal targets.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

/-- Positions of the open 1-truss with `k` singular elements. -/
abbrev Pos (k : ℕ) : Type := Fin (2 * k + 1)

/-- The `j`-th singular position `2j+1`. -/
def sPos {k : ℕ} (j : Fin k) : Pos k := ⟨2 * j.val + 1, by omega⟩

/-- The `i`-th regular position `2i`. -/
def rPos {k : ℕ} (i : Fin (k + 1)) : Pos k := ⟨2 * i.val, by omega⟩

@[simp] theorem sPos_val {k : ℕ} (j : Fin k) : (sPos j).val = 2 * j.val + 1 := rfl
@[simp] theorem rPos_val {k : ℕ} (i : Fin (k + 1)) : (rPos i).val = 2 * i.val := rfl

/-- The singular index of an odd position. -/
def sIdx {m : ℕ} (q : Pos m) (h : q.val % 2 = 1) : Fin m := ⟨q.val / 2, by omega⟩

@[simp] theorem sIdx_val {m : ℕ} (q : Pos m) (h : q.val % 2 = 1) : (sIdx q h).val = q.val / 2 := rfl

theorem sPos_sIdx {m : ℕ} (q : Pos m) (h : q.val % 2 = 1) : sPos (sIdx q h) = q := by
  ext; simp; omega

theorem sIdx_sPos {m : ℕ} (j : Fin m) (h : (sPos j).val % 2 = 1) : sIdx (sPos j) h = j := by
  ext; simp; omega

/-- A coarsening of open 1-trusses, in coordinates. -/
structure IsCoarsening {k m : ℕ} (c : Pos k → Pos m) : Prop where
  mono : Monotone c
  surj : Function.Surjective c
  reg : ∀ p : Pos k, p.val % 2 = 0 → (c p).val % 2 = 0

/-- Kernel-friendly Boolean check of `IsCoarsening` (adjacent monotonicity,
surjectivity, regularity), by `List.finRange` traversal. -/
def checkCoarsening {k m : ℕ} (c : Pos k → Pos m) : Bool :=
  (List.finRange (2 * k)).all (fun i => decide (c i.castSucc ≤ c i.succ)) &&
    (List.finRange (2 * m + 1)).all (fun y => (List.finRange (2 * k + 1)).any fun x => decide (c x = y)) &&
    (List.finRange (2 * k + 1)).all (fun p => !decide (p.val % 2 = 0) || decide ((c p).val % 2 = 0))

theorem checkCoarsening_iff {k m : ℕ} (c : Pos k → Pos m) :
    checkCoarsening c = true ↔ IsCoarsening c := by
  simp only [checkCoarsening, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨Fin.monotone_iff_le_succ.mpr h1, fun y => ?_, fun p hp => ?_⟩
    · obtain ⟨x, _, hx⟩ := h2 y; exact ⟨x, hx⟩
    · rcases h3 p with h | h
      · exact absurd hp h
      · exact h
  · intro hc
    refine ⟨⟨Fin.monotone_iff_le_succ.mp hc.mono, fun y => ?_⟩, fun p => ?_⟩
    · obtain ⟨x, hx⟩ := hc.surj y; exact ⟨x, trivial, hx⟩
    · by_cases hp : p.val % 2 = 0
      · exact Or.inr (hc.reg p hp)
      · exact Or.inl hp

instance {k m : ℕ} (c : Pos k → Pos m) : Decidable (IsCoarsening c) :=
  decidable_of_iff _ (checkCoarsening_iff c)

/-- The singulars retained by `c` (those sent to singular positions). -/
def ret {k m : ℕ} (c : Pos k → Pos m) (j : Fin k) : Bool := decide ((c (sPos j)).val % 2 = 1)

/-- Extend a `Fin k`-indexed bit vector by `false`. -/
def ext {k : ℕ} (b : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then b ⟨i, h⟩ else false

/-- Number of retained edges below position `p`: edge `i → i+1` belongs to the
singular `i / 2`. -/
def cnt (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 => cnt b p + if b (p / 2) then 1 else 0

theorem cnt_mono (b : ℕ → Bool) {p q : ℕ} (h : p ≤ q) : cnt b p ≤ cnt b q := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [cnt]; omega

theorem cnt_succ_le (b : ℕ → Bool) (p : ℕ) : cnt b (p + 1) ≤ cnt b p + 1 := by
  simp only [cnt]; split <;> omega

theorem cnt_two_mul (b : ℕ → Bool) (i : ℕ) :
    cnt b (2 * i + 2) = cnt b (2 * i) + if b i then 2 else 0 := by
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i) / 2 = i := by omega
  simp only [cnt, h1, h2]
  split <;> omega

theorem cnt_even (b : ℕ → Bool) (i : ℕ) : cnt b (2 * i) % 2 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, cnt_two_mul]
    split <;> omega

theorem cnt_odd (b : ℕ → Bool) (i : ℕ) :
    cnt b (2 * i + 1) = cnt b (2 * i) + if b i then 1 else 0 := by
  have h2 : (2 * i) / 2 = i := by omega
  simp only [cnt, h2]

/-- Discrete intermediate values for `cnt`. -/
theorem exists_cnt_eq (b : ℕ → Bool) (n : ℕ) :
    ∀ y ≤ cnt b n, ∃ p ≤ n, cnt b p = y := by
  induction n with
  | zero => intro y hy; exact ⟨0, le_rfl, by simp [cnt] at hy ⊢; omega⟩
  | succ n ih =>
    intro y hy
    by_cases h : y ≤ cnt b n
    · obtain ⟨p, hp, e⟩ := ih y h; exact ⟨p, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by have := cnt_succ_le b n; omega⟩

/-- `cnt` is constant on `[p, q]` iff no edge in between is retained. -/
theorem cnt_eq_iff (b : ℕ → Bool) {p q : ℕ} (h : p ≤ q) :
    cnt b p = cnt b q ↔ ∀ i, p ≤ i → i < q → b (i / 2) = false := by
  induction h with
  | refl => simp; intro i h1 h2; omega
  | @step q hpq ih =>
    simp only [cnt]
    constructor
    · intro e i h1 h2
      have hle := cnt_mono b hpq
      by_cases hi : i < q
      · exact (ih.mp (by split at e <;> omega)) i h1 hi
      · have : i = q := by omega
        subst this
        split at e
        · omega
        · exact Bool.eq_false_iff.mpr ‹_›
    · intro H
      have e := ih.mpr (fun i h1 h2 => H i h1 (by omega))
      rw [H q hpq (by omega)]; simp [e]

/-! ## Basic properties of coarsenings -/

section
variable {k m : ℕ} {c : Pos k → Pos m}

theorem IsCoarsening.zero (hc : IsCoarsening c) : (c 0).val = 0 := by
  obtain ⟨x, hx⟩ := hc.surj 0
  have := hc.mono (Fin.zero_le x)
  rw [hx] at this
  exact Nat.le_zero.mp this

theorem IsCoarsening.last (hc : IsCoarsening c) : (c (Fin.last _)).val = 2 * m := by
  obtain ⟨x, hx⟩ := hc.surj (Fin.last _)
  have h1 := hc.mono (Fin.le_last x)
  rw [hx] at h1
  have h2 := (c (Fin.last _)).isLt
  simp only [Fin.le_def, Fin.val_last] at h1
  omega

theorem IsCoarsening.step (hc : IsCoarsening c) (p : ℕ) (hp : p + 1 < 2 * k + 1) :
    (c ⟨p + 1, hp⟩).val ≤ (c ⟨p, by omega⟩).val + 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := hc.surj ⟨(c ⟨p, by omega⟩).val + 1, by have := (c ⟨p + 1, hp⟩).isLt; omega⟩
  rcases Nat.lt_or_ge x.val (p + 1) with h | h
  · have := hc.mono (show x ≤ ⟨p, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    rw [hx] at this; simp [Fin.le_def] at this; omega
  · have := hc.mono (show (⟨p + 1, hp⟩ : Pos k) ≤ x from Fin.mk_le_mk.mpr h)
    rw [hx] at this; simp [Fin.le_def] at this; omega

theorem IsCoarsening.step_ge (hc : IsCoarsening c) (p : ℕ) (hp : p + 1 < 2 * k + 1) :
    (c ⟨p, by omega⟩).val ≤ (c ⟨p + 1, hp⟩).val :=
  hc.mono (Fin.mk_le_mk.mpr (by omega))

/-- At a singular `j`, a coarsening either collapses `r_j, s_j, r_{j+1}` to one
regular position or maps them to three consecutive positions. -/
theorem IsCoarsening.sing_cases (hc : IsCoarsening c) (j : ℕ) (hj : j < k) :
    ((c ⟨2 * j + 1, by omega⟩).val = (c ⟨2 * j, by omega⟩).val ∧
      (c ⟨2 * j + 2, by omega⟩).val = (c ⟨2 * j, by omega⟩).val) ∨
    ((c ⟨2 * j + 1, by omega⟩).val = (c ⟨2 * j, by omega⟩).val + 1 ∧
      (c ⟨2 * j + 2, by omega⟩).val = (c ⟨2 * j, by omega⟩).val + 2) := by
  have a1 := hc.step (2 * j) (by omega)
  have a2 := hc.step_ge (2 * j) (by omega)
  have b1 : (c ⟨2 * j + 2, by omega⟩).val ≤ (c ⟨2 * j + 1, by omega⟩).val + 1 :=
    hc.step (2 * j + 1) (by omega)
  have b2 : (c ⟨2 * j + 1, by omega⟩).val ≤ (c ⟨2 * j + 2, by omega⟩).val :=
    hc.step_ge (2 * j + 1) (by omega)
  have e0 := hc.reg ⟨2 * j, by omega⟩ (by simp)
  have e2 := hc.reg ⟨2 * j + 2, by omega⟩ (by show (2 * j + 2) % 2 = 0; omega)
  omega

theorem ret_iff {j : Fin k} : ret c j = true ↔ (c (sPos j)).val % 2 = 1 := by
  simp [ret]

/-- Value formula: the position `c p` counts the retained edges below `p`. -/
theorem IsCoarsening.val_eq_cnt (hc : IsCoarsening c) (p : Pos k) :
    (c p).val = cnt (ext (ret c)) p.val := by
  obtain ⟨p, hp⟩ := p
  induction p with
  | zero => simp [cnt, hc.zero]
  | succ p ih =>
    rw [cnt, ← ih (by omega)]
    have hpk : p / 2 < k := by omega
    have hb : ext (ret c) (p / 2) = ret c ⟨p / 2, hpk⟩ := by simp [ext, hpk]
    rw [hb]
    obtain ⟨i, rfl | rfl⟩ : ∃ i, p = 2 * i ∨ p = 2 * i + 1 := ⟨p / 2, by omega⟩
    · have e : (⟨2 * i / 2, hpk⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by simp only; omega)
      rw [e]
      have hs := hc.sing_cases i (by omega)
      have e0 := hc.reg ⟨2 * i, by omega⟩ (by simp)
      have hr : ret c ⟨i, by omega⟩ = true ↔ (c ⟨2 * i + 1, by omega⟩).val % 2 = 1 := ret_iff
      by_cases hret : ret c ⟨i, by omega⟩ = true
      · simp only [hret, ↓reduceIte]; have := hr.mp hret; omega
      · simp only [hret, ↓reduceIte, Bool.false_eq_true]
        have : ¬ ((c ⟨2 * i + 1, by omega⟩).val % 2 = 1) := fun h => hret (hr.mpr h)
        omega
    · have e : (⟨(2 * i + 1) / 2, hpk⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by simp only; omega)
      rw [e]
      have e2 : (⟨2 * i + 1 + 1, hp⟩ : Pos k) = ⟨2 * i + 2, by omega⟩ := rfl
      rw [e2]
      have hs := hc.sing_cases i (by omega)
      have e0 := hc.reg ⟨2 * i, by omega⟩ (by simp)
      have hr : ret c ⟨i, by omega⟩ = true ↔ (c ⟨2 * i + 1, by omega⟩).val % 2 = 1 := ret_iff
      by_cases hret : ret c ⟨i, by omega⟩ = true
      · simp only [hret, ↓reduceIte]; have := hr.mp hret; omega
      · simp only [hret, ↓reduceIte, Bool.false_eq_true]
        have : ¬ ((c ⟨2 * i + 1, by omega⟩).val % 2 = 1) := fun h => hret (hr.mpr h)
        omega

/-- A coarsening is determined by its retained singulars. -/
theorem IsCoarsening.ext_ret {c' : Pos k → Pos m} (hc : IsCoarsening c) (hc' : IsCoarsening c')
    (h : ret c = ret c') : c = c' := by
  funext p; ext; rw [hc.val_eq_cnt, hc'.val_eq_cnt, h]

/-- The target size of a coarsening is the number of retained singulars. -/
theorem IsCoarsening.two_mul_eq (hc : IsCoarsening c) : 2 * m = cnt (ext (ret c)) (2 * k) := by
  rw [← hc.last, hc.val_eq_cnt]; rfl

/-- Face monotonicity: an incidence `r ⊴ s` (`|r - s| = 1`, `r` even) goes to an
incidence or an identity. -/
theorem IsCoarsening.face (hc : IsCoarsening c) (p q : Pos k) (hp : p.val % 2 = 0)
    (hpq : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    c p = c q ∨ ((c p).val % 2 = 0 ∧ ((c p).val + 1 = (c q).val ∨ (c q).val + 1 = (c p).val)) := by
  have hr := hc.reg p hp
  rcases hpq with h | h
  · have a := hc.step p.val (by omega)
    have b := hc.step_ge p.val (by omega)
    simp only [Fin.eta, show (⟨p.val + 1, _⟩ : Pos k) = q from Fin.ext (by simp; omega)] at a b
    by_cases e : (c p).val = (c q).val
    · exact Or.inl (Fin.ext e)
    · exact Or.inr ⟨hr, Or.inl (by omega)⟩
  · have a := hc.step q.val (by omega)
    have b := hc.step_ge q.val (by omega)
    simp only [Fin.eta, show (⟨q.val + 1, _⟩ : Pos k) = p from Fin.ext (by simp; omega)] at a b
    by_cases e : (c p).val = (c q).val
    · exact Or.inl (Fin.ext e)
    · exact Or.inr ⟨hr, Or.inr (by omega)⟩

/-- Every position in the image of a singular retained element is hit only by it. -/
theorem IsCoarsening.odd_preimage (hc : IsCoarsening c) {x : Pos k} (hx : (c x).val % 2 = 1) :
    x.val % 2 = 1 := by
  by_contra h
  have := hc.reg x (by omega)
  omega

/-- Every regular position has a regular preimage. -/
theorem IsCoarsening.exists_even_preimage (hc : IsCoarsening c) (y : Pos m) (hy : y.val % 2 = 0) :
    ∃ x : Pos k, x.val % 2 = 0 ∧ c x = y := by
  obtain ⟨x, hx⟩ := hc.surj y
  by_cases h : x.val % 2 = 0
  · exact ⟨x, h, hx⟩
  · have hs := hc.sing_cases (x.val / 2) (by omega)
    have ex : (⟨2 * (x.val / 2) + 1, by omega⟩ : Pos k) = x := Fin.ext (by simp; omega)
    rw [ex, hx] at hs
    have e0 := hc.reg ⟨2 * (x.val / 2), by omega⟩ (by simp)
    refine ⟨⟨2 * (x.val / 2), by omega⟩, by simp, Fin.ext ?_⟩
    omega

/-- A retained singular determines its image singular, injectively. -/
theorem IsCoarsening.sing_inj (hc : IsCoarsening c) {j j' : Fin k}
    (hj : ret c j = true) (e : c (sPos j) = c (sPos j')) : j = j' := by
  rw [ret_iff] at hj
  have hv := congrArg Fin.val e
  rw [hc.val_eq_cnt, hc.val_eq_cnt] at hv
  simp only [sPos_val] at hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := (cnt_eq_iff _ (show 2 * j.val + 1 ≤ 2 * j'.val + 1 by omega)).mp hv (2 * j.val + 1)
      le_rfl (by omega)
    have h2 : (2 * j.val + 1) / 2 = j.val := by omega
    rw [h2] at this
    have := hc.val_eq_cnt (sPos j)
    have h3 := cnt_odd (ext (ret c)) j.val
    simp [ext, j.isLt] at this h3 ‹ext (ret c) j.val = false›
    rw [ret_iff.mpr hj] at *
    simp_all
  · have := (cnt_eq_iff _ (show 2 * j'.val + 1 ≤ 2 * j.val + 1 by omega)).mp hv.symm
      (2 * j.val) (by omega) (by omega)
    have h2 : (2 * j.val) / 2 = j.val := by omega
    rw [h2] at this
    simp [ext, j.isLt, ret_iff.mpr hj] at this

/-- Fibres are intervals of collapsed singulars: if `c x = c x'` with `x ≤ x'`,
every singular strictly between (or at) them is deleted. -/
theorem IsCoarsening.collapsed (hc : IsCoarsening c) {x x' : Pos k} (hxx : x ≤ x')
    (e : c x = c x') (i : ℕ) (h1 : x.val ≤ i) (h2 : i < x'.val) : ret c ⟨i / 2, by omega⟩ = false := by
  have hv := congrArg Fin.val e
  rw [hc.val_eq_cnt, hc.val_eq_cnt] at hv
  have := (cnt_eq_iff _ hxx).mp hv i h1 h2
  simpa [ext, show i / 2 < k by omega] using this

end

/-! ## The canonical coarsening of a retained set -/

section
variable {k : ℕ}

/-- Number of retained singulars. -/
def numRet (b : Fin k → Bool) : ℕ := cnt (ext b) (2 * k) / 2

theorem two_mul_numRet (b : Fin k → Bool) : 2 * numRet b = cnt (ext b) (2 * k) := by
  have := cnt_even (ext b) k; unfold numRet; omega

/-- The canonical coarsening retaining exactly `b`. -/
def ofBits (b : Fin k → Bool) (p : Pos k) : Pos (numRet b) :=
  ⟨cnt (ext b) p.val, by
    have := cnt_mono (ext b) (show p.val ≤ 2 * k by omega)
    rw [two_mul_numRet]; omega⟩

@[simp] theorem ofBits_val (b : Fin k → Bool) (p : Pos k) : (ofBits b p).val = cnt (ext b) p.val := rfl

theorem isCoarsening_ofBits (b : Fin k → Bool) : IsCoarsening (ofBits b) where
  mono p q h := by simp only [Fin.le_def, ofBits_val]; exact cnt_mono _ h
  surj y := by
    obtain ⟨p, hp, e⟩ := exists_cnt_eq (ext b) (2 * k) y.val (by rw [← two_mul_numRet]; omega)
    exact ⟨⟨p, by omega⟩, Fin.ext e⟩
  reg p hp := by
    obtain ⟨i, hi⟩ : ∃ i, p.val = 2 * i := ⟨p.val / 2, by omega⟩
    simp only [ofBits_val, hi, cnt_even]

theorem ret_ofBits (b : Fin k → Bool) : ret (ofBits b) = b := by
  funext j
  have h := cnt_odd (ext b) j.val
  have he := cnt_even (ext b) j.val
  have hb : ext b j.val = b j := by simp [ext, j.isLt]
  rw [hb] at h
  rw [ret, ofBits_val, sPos_val, h]
  cases b j <;> simp <;> omega

theorem ret_injective {m : ℕ} {c c' : Pos k → Pos m} (hc : IsCoarsening c) (hc' : IsCoarsening c')
    (h : ret c = ret c') : c = c' := hc.ext_ret hc' h

/-- Every coarsening is the canonical one of its retained set (values agree). -/
theorem IsCoarsening.val_eq_ofBits {m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) (p : Pos k) :
    (c p).val = (ofBits (ret c) p).val := hc.val_eq_cnt p

theorem IsCoarsening.eq_numRet {m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) :
    m = numRet (ret c) := by
  have := hc.two_mul_eq; have := two_mul_numRet (ret c); omega

end

/-! ## Composition and factorisation -/

section
variable {k m n : ℕ}

theorem IsCoarsening.id : IsCoarsening (id : Pos k → Pos k) :=
  ⟨monotone_id, Function.surjective_id, fun _ h => h⟩

theorem IsCoarsening.comp {c : Pos k → Pos m} {h : Pos m → Pos n} (hc : IsCoarsening c)
    (hh : IsCoarsening h) : IsCoarsening (h ∘ c) :=
  ⟨hh.mono.comp hc.mono, hh.surj.comp hc.surj, fun p hp => hh.reg _ (hc.reg p hp)⟩

theorem ret_comp {c : Pos k → Pos m} {h : Pos m → Pos n}
    (hh : IsCoarsening h) (j : Fin k) :
    ret (h ∘ c) j = true ↔ ∃ hj : ret c j = true,
      ret h (sIdx (c (sPos j)) (ret_iff.mp hj)) = true := by
  rw [ret_iff]
  constructor
  · intro h1
    have h0 : (c (sPos j)).val % 2 = 1 := by
      by_contra h2; have := hh.reg (c (sPos j)) (by omega); simp only [Function.comp] at h1; omega
    refine ⟨ret_iff.mpr h0, ?_⟩
    rw [ret_iff, sPos_sIdx]; exact h1
  · rintro ⟨_, h1⟩
    rw [ret_iff, sPos_sIdx] at h1; exact h1

/-- Factorisation through a coarsening (unlabelled). -/
theorem factor_iff {c : Pos k → Pos m} {d : Pos k → Pos n} (hc : IsCoarsening c)
    (hd : IsCoarsening d) :
    (∃ h : Pos m → Pos n, IsCoarsening h ∧ h ∘ c = d) ↔ ∀ j, ret d j = true → ret c j = true := by
  constructor
  · rintro ⟨h, hh, rfl⟩ j hj
    exact ((ret_comp hh j).mp hj).1
  · intro H
    -- `d` is constant on the fibres of `c`
    have hconst : ∀ x x' : Pos k, x ≤ x' → c x = c x' → d x = d x' := by
      intro x x' hxx e
      apply Fin.ext
      rw [hd.val_eq_cnt, hd.val_eq_cnt]
      refine (cnt_eq_iff _ hxx).mpr fun i h1 h2 => ?_
      have hi : i / 2 < k := by omega
      have := hc.collapsed hxx e i h1 h2
      simp only [ext, hi, dite_true]
      by_contra hne
      simp only [Bool.not_eq_false] at hne
      rw [H _ hne] at this; cases this
    have hconst' : ∀ x x' : Pos k, c x = c x' → d x = d x' := by
      intro x x' e
      rcases le_total x x' with h | h
      · exact hconst x x' h e
      · exact (hconst x' x h e.symm).symm
    let s := Function.surjInv hc.surj
    have hs : ∀ y, c (s y) = y := Function.surjInv_eq hc.surj
    refine ⟨fun y => d (s y), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro y y' hy
      by_cases hle : s y ≤ s y'
      · exact hd.mono hle
      · push Not at hle
        have := hc.mono hle.le
        rw [hs, hs] at this
        have e : y = y' := le_antisymm hy this
        subst e; exact le_rfl
    · intro z
      obtain ⟨x, rfl⟩ := hd.surj z
      exact ⟨c x, hconst' _ _ (hs _)⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hc.exists_even_preimage y hy
      rw [hconst' _ x (hs _)]
      exact hd.reg x hx
    · funext x; exact hconst' _ _ (hs _)

theorem factor_unique {c : Pos k → Pos m} (hc : IsCoarsening c) {h h' : Pos m → Pos n}
    (e : h ∘ c = h' ∘ c) : h = h' := hc.surj.injective_comp_right e

theorem cnt_le_add (b : ℕ → Bool) {p q : ℕ} (h : p ≤ q) : cnt b q ≤ cnt b p + (q - p) := by
  induction h with
  | refl => simp
  | @step q hpq ih =>
    have hpq' : p ≤ q := hpq
    show cnt b (q + 1) ≤ _; have := cnt_succ_le b q; omega

/-- Rigidity: an endo-coarsening is the identity. -/
theorem eq_id_of_isCoarsening {c : Pos k → Pos k} (hc : IsCoarsening c) : c = id := by
  funext p
  apply Fin.ext
  have h1 := cnt_le_add (ext (ret c)) (Nat.zero_le p.val)
  have h2 := cnt_le_add (ext (ret c)) (show p.val ≤ 2 * k by omega)
  have h3 := hc.two_mul_eq
  rw [hc.val_eq_cnt]
  simp only [cnt, id] at h1 ⊢
  omega

/-- Transport of a coarsening along an equality of target sizes. -/
theorem IsCoarsening.of_val_eq {c : Pos k → Pos m} {m' : ℕ} {c' : Pos k → Pos m'}
    (hc : IsCoarsening c) (hm : m = m') (hv : ∀ p, (c' p).val = (c p).val) : IsCoarsening c' := by
  subst hm
  obtain rfl : c' = c := funext fun p => Fin.ext (hv p)
  exact hc

/-- Coarsenings that factor through each other have the same target size. -/
theorem le_of_isCoarsening {c : Pos k → Pos m} (hc : IsCoarsening c) : m ≤ k := by
  have := Fintype.card_le_of_surjective c hc.surj
  simp at this; omega

end

end Diagram.Theory.Normalize
