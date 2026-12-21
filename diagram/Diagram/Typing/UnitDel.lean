module

public import Diagram.Typing.Rigid

/-!
# Diagram.Typing.UnitDel — deleting the weak units of a dense 1-diagram

A dense 1-diagram `A` of the label level may contain weak units: cospans whose two legs are
identities. `unitDel A` deletes all of them. It keeps the non-unit heights (`keep A`, listed in
order), and its regular points are the points of `A` at the start of each kept height. Weak
units have equal end points, so the regular points of `A` are constant across a run of units
(`reg_run`), and `unitDel A` is valid (`unitDel_ok`).

The map `unitIns A : unitDel A → A` re-inserts the units. It has identity components and the
kept heights as singular map. It is an HRV degeneracy (`unitIns_deg`): a height it misses is a
weak unit, so the missed slice is an identity. `unitDel A` has no weak unit (`unitDel_uf`).
-/

@[expose] public section

namespace Diagram.Typing.UnitDel

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable {sig : Signature}

/-! ## Sorted lists of kept heights -/

theorem lt_of_getElem_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : l[a] < l[b]) : a < b := by
  by_contra hab
  rcases Nat.lt_or_ge b a with h' | h'
  · exact absurd (List.pairwise_iff_getElem.mp hl b a hb ha h') (by omega)
  · obtain rfl : a = b := by omega
    omega

theorem getElem_lt_of_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a < b) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b ha hb h

/-! ## Weak units of a dense 1-diagram -/

/-- Height `j` of `A` is a weak unit. -/
def IsUnitH (A : Zigzag (labLevel sig)) (j : Fin A.len) : Prop :=
  A.fwd j = (labLevel sig).id (A.reg j.castSucc) ∧ A.bwd j = (labLevel sig).id (A.reg j.succ)

instance (A : Zigzag (labLevel sig)) (j : Fin A.len) : Decidable (IsUnitH A j) := by
  unfold IsUnitH; infer_instance

/-- Height `j` (a natural number) of `A` is a weak unit; heights out of range are not. -/
def unitN (A : Zigzag (labLevel sig)) (j : ℕ) : Bool :=
  if h : j < A.len then decide (IsUnitH A ⟨j, h⟩) else false

/-- The non-unit heights of `A`, in order. -/
def keep (A : Zigzag (labLevel sig)) : List ℕ := (List.range A.len).filter fun j => !unitN A j

theorem keep_sorted (A : Zigzag (labLevel sig)) : (keep A).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

theorem mem_keep {A : Zigzag (labLevel sig)} {j : ℕ} :
    j ∈ keep A ↔ ∃ h : j < A.len, ¬ IsUnitH A ⟨j, h⟩ := by
  simp only [keep, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, unitN]
  constructor
  · rintro ⟨h, h'⟩; rw [dite_eq_left h] at h'; exact ⟨h, by simpa using h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by rw [dite_eq_left h]; simpa using h'⟩

theorem keep_lt {A : Zigzag (labLevel sig)} (k : ℕ) (hk : k < (keep A).length) :
    (keep A)[k] < A.len :=
  (mem_keep.mp (List.getElem_mem hk)).1

/-- The `k`-th kept height. -/
def idx (A : Zigzag (labLevel sig)) (k : Fin (keep A).length) : Fin A.len :=
  ⟨(keep A)[k.val], keep_lt k.val k.isLt⟩

theorem idx_strictMono (A : Zigzag (labLevel sig)) : StrictMono (idx A) := fun a b h =>
  getElem_lt_of_lt (keep_sorted A) a.isLt b.isLt h

theorem idx_not_unit (A : Zigzag (labLevel sig)) (k : Fin (keep A).length) :
    ¬ IsUnitH A (idx A k) :=
  (mem_keep.mp (List.getElem_mem k.isLt)).2

/-- A height not in the list of kept heights is a weak unit. -/
theorem unit_of_not_mem {A : Zigzag (labLevel sig)} (j : Fin A.len) (h : j.val ∉ keep A) :
    IsUnitH A j := by
  by_contra hu
  exact h (mem_keep.mpr ⟨j.isLt, hu⟩)

/-- The regular points of `A`, indexed by `ℕ` (the last one beyond the end). -/
def regAt (A : Zigzag (labLevel sig)) (i : ℕ) : Cell0 :=
  if h : i < A.len + 1 then A.reg ⟨i, h⟩ else A.reg (Fin.last _)

theorem regAt_fin (A : Zigzag (labLevel sig)) (i : Fin (A.len + 1)) : regAt A i.val = A.reg i := by
  simp [regAt, i.isLt]

/-- **Regular points are constant across a run of weak units.** -/
theorem reg_run {A : Zigzag (labLevel sig)} (hA : A.OK) :
    ∀ (n j₁ : ℕ), j₁ + n ≤ A.len → (∀ j (h : j < A.len), j₁ ≤ j → j < j₁ + n → IsUnitH A ⟨j, h⟩) →
      regAt A j₁ = regAt A (j₁ + n)
  | 0, j₁, _, _ => rfl
  | n + 1, j₁, hn, hu => by
    rw [reg_run hA n j₁ (by omega) (fun j h h1 h2 => hu j h h1 (by omega))]
    have hj : j₁ + n < A.len := by omega
    obtain ⟨hf, hb⟩ := hu (j₁ + n) hj (by omega) (by omega)
    let J : Fin A.len := ⟨j₁ + n, hj⟩
    have e1 : A.sing J = A.reg J.castSucc := by
      rw [← hA.fwd_tgt J, hf]
    have e2 : A.sing J = A.reg J.succ := by
      rw [← hA.bwd_tgt J, hb]
    rw [show j₁ + (n + 1) = (J.succ : Fin (A.len + 1)).val from by simp [J]; omega,
      show j₁ + n = (J.castSucc : Fin (A.len + 1)).val from rfl, regAt_fin, regAt_fin, ← e1, e2]

/-- The two end points of a weak unit agree. -/
theorem unit_reg_eq {A : Zigzag (labLevel sig)} (hA : A.OK) {j : Fin A.len} (hu : IsUnitH A j) :
    A.reg j.castSucc = A.reg j.succ := by
  have e1 : A.sing j = A.reg j.castSucc := by rw [← hA.fwd_tgt j, hu.1]
  have e2 : A.sing j = A.reg j.succ := by rw [← hA.bwd_tgt j, hu.2]
  rw [← e1, e2]

/-! ## Deleting the weak units -/

/-- **Delete the weak units** of a dense 1-diagram. -/
def unitDel (A : Zigzag (labLevel sig)) : Zigzag (labLevel sig) where
  len := (keep A).length
  reg i := if h : i.val < (keep A).length then A.reg (idx A ⟨i.val, h⟩).castSucc
    else A.reg (Fin.last _)
  sing k := A.sing (idx A k)
  fwd k := A.fwd (idx A k)
  bwd k := A.bwd (idx A k)

/-- The regular point of `unitDel A` at `i` is the point of `A` at the start of the `i`-th kept
height. -/
theorem unitDel_reg_lt (A : Zigzag (labLevel sig)) (i : Fin ((unitDel A).len + 1))
    (h : i.val < (keep A).length) :
    (unitDel A).reg i = regAt A (keep A)[i.val] := by
  simp only [unitDel, dite_eq_left h]
  rw [← regAt_fin]; rfl

theorem unitDel_reg_last (A : Zigzag (labLevel sig)) (i : Fin ((unitDel A).len + 1))
    (h : ¬ i.val < (keep A).length) : (unitDel A).reg i = regAt A A.len := by
  simp only [unitDel, dite_eq_right h]
  rw [← regAt_fin]; rfl

/-- The heights between two consecutive kept heights are weak units. -/
theorem gap_units {A : Zigzag (labLevel sig)} (k : ℕ) (hk : k + 1 < (keep A).length) (j : ℕ)
    (h : j < A.len) (h1 : (keep A)[k] < j) (h2 : j < (keep A)[k + 1]) : IsUnitH A ⟨j, h⟩ := by
  apply unit_of_not_mem
  intro hm
  obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem hm
  have a := lt_of_getElem_lt (keep_sorted A) (by omega) hm' h1
  have b := lt_of_getElem_lt (keep_sorted A) hm' hk h2
  omega

/-- The heights before the first kept height are weak units. -/
theorem gap_units_first {A : Zigzag (labLevel sig)} (j : ℕ) (h : j < A.len)
    (h2 : ∀ (h0 : 0 < (keep A).length), j < (keep A)[0]) : IsUnitH A ⟨j, h⟩ := by
  apply unit_of_not_mem
  intro hm
  obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem hm
  have := h2 (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · omega
  · have := getElem_lt_of_lt (keep_sorted A) (by omega : 0 < (keep A).length) hm' hp; omega

/-- The heights after the last kept height are weak units. -/
theorem gap_units_last {A : Zigzag (labLevel sig)} (j : ℕ) (h : j < A.len)
    (h1 : ∀ (hl : 0 < (keep A).length), (keep A)[(keep A).length - 1] < j) :
    IsUnitH A ⟨j, h⟩ := by
  apply unit_of_not_mem
  intro hm
  obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem hm
  have := h1 (by omega)
  rcases Nat.lt_or_ge m ((keep A).length - 1) with hp | hp
  · have := getElem_lt_of_lt (keep_sorted A) hm' (by omega : (keep A).length - 1 < _) hp; omega
  · obtain rfl : m = (keep A).length - 1 := by omega
    omega

/-- The point after the `k`-th kept height is the next regular point of `unitDel A`. -/
theorem unitDel_reg_succ {A : Zigzag (labLevel sig)} (hA : A.OK) (k : Fin (unitDel A).len) :
    (unitDel A).reg k.succ = regAt A ((keep A)[k.val] + 1) := by
  have hk := keep_lt k.val k.isLt
  have hk' : k.val < (keep A).length := k.isLt
  by_cases h : k.val + 1 < (keep A).length
  · rw [unitDel_reg_lt _ _ (by simpa using h)]
    have hlt := getElem_lt_of_lt (keep_sorted A) k.isLt h (Nat.lt_succ_self _)
    have := reg_run hA ((keep A)[k.val + 1] - ((keep A)[k.val] + 1)) ((keep A)[k.val] + 1)
      (by have := keep_lt (k.val + 1) h; omega)
      (fun j hj h1 h2 => gap_units k.val h j hj (by omega) (by omega))
    rw [this]; congr 1; simp; omega
  · rw [unitDel_reg_last _ _ (by simpa using h)]
    have := reg_run hA (A.len - ((keep A)[k.val] + 1)) ((keep A)[k.val] + 1) (by omega)
      (fun j hj h1 h2 => gap_units_last j hj (fun hl => by
        have e : (keep A)[(keep A).length - 1] = (keep A)[k.val] := by congr 1; omega
        omega))
    rw [this]; congr 1; omega

theorem unitDel_reg_zero {A : Zigzag (labLevel sig)} (hA : A.OK) :
    (unitDel A).reg (0 : Fin ((unitDel A).len + 1)) = A.reg 0 := by
  by_cases h : 0 < (keep A).length
  · rw [unitDel_reg_lt _ 0 h]
    have := reg_run hA (keep A)[0] 0 (by have := keep_lt 0 h; omega)
      (fun j hj _ h2 => gap_units_first j hj (fun _ => by simpa using h2))
    rw [Nat.zero_add] at this
    show regAt A (keep A)[0] = _
    rw [← this]; exact regAt_fin A 0
  · rw [unitDel_reg_last _ 0 (by simpa using h)]
    have := reg_run hA A.len 0 (by omega)
      (fun j hj _ _ => gap_units_first j hj (fun h0 => absurd h0 h))
    rw [Nat.zero_add] at this
    rw [← this]; exact regAt_fin A 0

/-- **Deleting the weak units of a valid diagram gives a valid diagram.** -/
theorem unitDel_ok {A : Zigzag (labLevel sig)} (hA : A.OK) : (unitDel A).OK where
  reg_ok i := by
    simp only [unitDel]; split <;> exact hA.reg_ok _
  sing_ok k := hA.sing_ok _
  fwd_ok k := hA.fwd_ok _
  bwd_ok k := hA.bwd_ok _
  fwd_src k := (hA.fwd_src (idx A k)).trans
    ((regAt_fin A _).symm.trans (unitDel_reg_lt A k.castSucc k.isLt).symm)
  fwd_tgt k := hA.fwd_tgt _
  bwd_src k := (hA.bwd_src (idx A k)).trans
    ((regAt_fin A _).symm.trans (unitDel_reg_succ hA k).symm)
  bwd_tgt k := hA.bwd_tgt _

/-! ## Re-inserting the weak units -/

/-- In a sorted list, the entries below `i` are exactly the first `countP (· < i)`. -/
theorem lt_countP_sorted (i : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ k (hk : k < l.length),
    l[k] < i ↔ k < l.countP (fun x => decide (x < i))
  | [], _, k, hk => absurd hk (by simp)
  | x :: l, hs, k, hk => by
    have hs' := hs.of_cons
    by_cases hx : x < i
    · rw [List.countP_cons_of_pos (by simpa using hx)]
      cases k with
      | zero => simp [hx]
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [lt_countP_sorted i l hs' k (by simpa using hk)]
        omega
    · rw [List.countP_cons_of_neg (by simpa using hx)]
      have h0 : l.countP (fun x => decide (x < i)) = 0 :=
        List.countP_eq_zero.mpr (fun y hy => by
          have := List.rel_of_pairwise_cons hs hy
          simp only [decide_eq_true_eq]; omega)
      rw [h0]
      cases k with
      | zero => simpa using hx
      | succ k =>
        simp only [List.getElem_cons_succ]
        have := List.rel_of_pairwise_cons hs (List.getElem_mem (l := l) (n := k) (by simpa using hk))
        simp only [Nat.not_lt_zero, iff_false, not_lt]; omega

/-- The Wraith dual of the kept heights counts the kept heights below `i`. -/
theorem regDual_idx (A : Zigzag (labLevel sig)) (i : Fin (A.len + 1)) :
    (regDual (idx A) i).val = (keep A).countP fun j => decide (j < i.val) := by
  have e : (List.ofFn (idx A)).map Fin.val = keep A := by
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂; simp [idx]
  show (List.ofFn (idx A)).countP ((fun j => decide (j < i.val)) ∘ Fin.val) = _
  rw [← List.countP_map, e]

theorem lt_regDual_idx (A : Zigzag (labLevel sig)) (i : Fin (A.len + 1)) (k : ℕ)
    (hk : k < (keep A).length) : (keep A)[k] < i.val ↔ k < (regDual (idx A) i).val := by
  rw [regDual_idx]; exact lt_countP_sorted _ _ (keep_sorted A) k hk

/-- A run of heights containing no kept height consists of weak units. -/
theorem units_of_gap {A : Zigzag (labLevel sig)} (a b : ℕ)
    (hg : ∀ m (hm : m < (keep A).length), ¬ (a ≤ (keep A)[m] ∧ (keep A)[m] < b)) :
    ∀ j (h : j < A.len), a ≤ j → j < b → IsUnitH A ⟨j, h⟩ := by
  intro j h h1 h2
  apply unit_of_not_mem
  intro hm
  obtain ⟨m, hm', e⟩ := List.getElem_of_mem hm
  exact hg m hm' ⟨by simp only at e; omega, by simp only at e; omega⟩

/-- **The regular point of `unitDel A` over a regular point of `A`** is that point. -/
theorem unitDel_reg_dual {A : Zigzag (labLevel sig)} (hA : A.OK) (i : Fin (A.len + 1)) :
    (unitDel A).reg (regDual (idx A) i) = A.reg i := by
  rw [← regAt_fin A i]
  obtain ⟨r, hr⟩ : ∃ r, (regDual (idx A) i).val = r := ⟨_, rfl⟩
  have lt_iff : ∀ m (hm : m < (keep A).length), (keep A)[m] < i.val ↔ m < r := fun m hm => by
    rw [← hr]; exact lt_regDual_idx A i m hm
  by_cases h : r < (keep A).length
  · refine (unitDel_reg_lt A (regDual (idx A) i)
      (by show (regDual (idx A) i).val < (keep A).length; omega)).trans ?_
    show regAt A (keep A)[(regDual (idx A) i).val] = _
    simp only [hr]
    have hge : i.val ≤ (keep A)[r] := by
      have := (lt_iff r h).not.mpr (by omega); omega
    have := reg_run hA ((keep A)[r] - i.val) i.val (by have := keep_lt r h; omega)
      (units_of_gap i.val (i.val + ((keep A)[r] - i.val)) (fun m hm ⟨h1, h2⟩ => by
        rcases Nat.lt_or_ge m r with hmr | hmr
        · have := (lt_iff m hm).mpr hmr; omega
        · rcases Nat.eq_or_lt_of_le hmr with rfl | hmr
          · omega
          · have := getElem_lt_of_lt (keep_sorted A) h hm hmr; omega))
    rw [this]; congr 1; omega
  · refine (unitDel_reg_last A (regDual (idx A) i)
      (by show ¬ (regDual (idx A) i).val < (keep A).length; omega)).trans ?_
    have := reg_run hA (A.len - i.val) i.val (by omega)
      (units_of_gap i.val (i.val + (A.len - i.val)) (fun m hm ⟨h1, _⟩ => by
        have := (lt_iff m hm).mpr (by
          have := (regDual (idx A) i).isLt; simp at this; omega)
        omega))
    rw [this]; congr 1; omega

/-- A height missed by the kept heights is a weak unit. -/
theorem unit_of_unhit {A : Zigzag (labLevel sig)} (h : Fin A.len) (hh : ∀ k, idx A k ≠ h) :
    IsUnitH A h := by
  apply unit_of_not_mem
  intro hm
  obtain ⟨m, hm', e⟩ := List.getElem_of_mem hm
  exact hh ⟨m, hm'⟩ (Fin.ext e)

/-! ## Composites with identities in the label level -/

theorem lc_idl (a : Cell0) (g : LMor) : lcomp sig ((labLevel sig).id a) g = g := lcomp_idl a none g

theorem lc_idr {f : LMor} (hf : (labLevel sig).MorOK f) : lcomp sig f ((labLevel sig).id f.2.2) = f := by
  obtain ⟨a, l, b⟩ := f
  by_cases h : a = b
  · subst h
    have : l = none := ((morOK_id (sig := sig) (f := (a, l, a)) rfl).mp hf).1
    subst this; exact lcomp_idl a none _
  · exact lcomp_idr h l none

theorem id_ok' {a : Cell0} (ha : ptOK sig a) : (labLevel sig).MorOK ((labLevel sig).id a) :=
  (morOK_id (sig := sig) (f := (a, none, a)) rfl).mpr ⟨rfl, ha⟩

/-! ## Re-inserting the weak units -/

/-- **Re-insert the weak units**: the map `unitDel A → A` with identity components. -/
def unitIns (A : Zigzag (labLevel sig)) : ZMap (labLevel sig) where
  dom := unitDel A
  cod := A
  sing := idx A
  reg := regDual (idx A)
  singC k := (labLevel sig).id (A.sing (idx A k))
  regC i := (labLevel sig).id (A.reg i)

theorem unitIns_ok {A : Zigzag (labLevel sig)} (hA : A.OK) : (unitIns A).OK where
  dom_ok := unitDel_ok hA
  cod_ok := hA
  mono := (idx_strictMono A).monotone
  reg_eq := rfl
  singC_ok k := id_ok' (hA.sing_ok _)
  regC_ok i := id_ok' (hA.reg_ok _)
  singC_src k := rfl
  singC_tgt k := rfl
  regC_src i := (unitDel_reg_dual hA i).symm
  regC_tgt i := rfl
  left i j _ hs := by
    subst hs
    show lcomp sig (A.fwd (idx A j)) ((labLevel sig).id (A.sing (idx A j))) =
      lcomp sig ((labLevel sig).id _) (A.fwd (idx A j))
    rw [lc_idl, ← hA.fwd_tgt]; exact lc_idr (hA.fwd_ok _)
  right i j _ hs := by
    subst hs
    show lcomp sig (A.bwd (idx A j)) ((labLevel sig).id (A.sing (idx A j))) =
      lcomp sig ((labLevel sig).id _) (A.bwd (idx A j))
    rw [lc_idl, ← hA.bwd_tgt]; exact lc_idr (hA.bwd_ok _)
  inner j j' hj e := by
    have := (idx_strictMono A).injective e
    subst this; omega
  empty i he := by
    obtain ⟨hf, hb⟩ := unit_of_unhit (A := A) i (unhit_of_regDual_eq (idx_strictMono A) i he)
    show lcomp sig ((labLevel sig).id _) (A.fwd i) = lcomp sig ((labLevel sig).id _) (A.bwd i)
    rw [lc_idl, lc_idl, hf, hb, unit_reg_eq hA ⟨hf, hb⟩]

theorem unitIns_unhit {A : Zigzag (labLevel sig)} (hA : A.OK) (h : Fin A.len)
    (hh : ∀ k, idx A k ≠ h) :
    (labOps sig).Deg (lcomp sig ((labLevel sig).id (A.reg h.castSucc)) (A.fwd h)) := by
  obtain ⟨hf, -⟩ := unit_of_unhit h hh
  rw [lc_idl, hf]
  exact ⟨id_ok' (hA.reg_ok _), rfl⟩

/-- **Re-inserting the weak units is a degeneracy.** -/
theorem unitIns_deg {A : Zigzag (labLevel sig)} (hA : A.OK) :
    NormOps.DegZ (labOps sig).Deg (unitIns A) where
  ok := unitIns_ok hA
  strict := idx_strictMono A
  singC _ := ⟨id_ok' (hA.sing_ok _), rfl⟩
  regC _ := ⟨id_ok' (hA.reg_ok _), rfl⟩
  unhit h hh := unitIns_unhit hA h hh

/-- Height `k` of `unitDel A` is a weak unit exactly when the `k`-th kept height of `A` is. -/
theorem unitDel_isUnit_iff {A : Zigzag (labLevel sig)} (hA : A.OK) (k : Fin (unitDel A).len) :
    IsUnitH (unitDel A) k ↔ IsUnitH A (idx A k) := by
  have e1 : (unitDel A).reg k.castSucc = A.reg (idx A k).castSucc :=
    (unitDel_reg_lt A k.castSucc k.isLt).trans (regAt_fin A (idx A k).castSucc)
  have e2 : (unitDel A).reg k.succ = A.reg (idx A k).succ :=
    (unitDel_reg_succ hA k).trans (regAt_fin A (idx A k).succ)
  unfold IsUnitH
  rw [e1, e2]; rfl

/-- **`unitDel A` has no weak unit.** -/
theorem unitDel_uf {A : Zigzag (labLevel sig)} (hA : A.OK) :
    UF (labLevel sig) 1 (unitDel A) :=
  ⟨fun _ => trivial, fun _ => trivial, fun k hk =>
    idx_not_unit A k ((unitDel_isUnit_iff hA k).mp hk)⟩

end Diagram.Typing.UnitDel
