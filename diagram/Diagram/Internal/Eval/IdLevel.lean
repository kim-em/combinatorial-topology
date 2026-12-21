module

public import Diagram.Internal.Eval.Normal

/-!
# Diagram.Internal.Eval.IdLevel — identity levels and N4 (PLAN §7.1 K1, §7.2 N4)

Inserting one identity level is a top-level degeneracy.

* `insDeg`: for a dense zigzag `D` that is `D₀` with an identity level inserted at height `k`,
  the zigzag map `D₀ → D` that skips `k`, with identity components, is a `TopDeg`
  (`insDeg_topDeg`). So `D` and `D₀` have the same normal form.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

section Dense

variable {L : Level}

/-- The heights of `D₀` among those of `D`, skipping `k`. -/
def skipAt (n k : Nat) (m : Nat) (hm : m = n + 1) (j : Fin n) : Fin m :=
  ⟨if j.val < k then j.val else j.val + 1, by split <;> omega⟩

/-- The regular height of `D₀` under the regular height `i` of `D`. -/
def underAt (k i : Nat) : Nat := if i ≤ k then i else i - 1

theorem skipAt_strictMono (n k m : Nat) (hm : m = n + 1) : StrictMono (skipAt n k m hm) := by
  intro a b h
  have : a.val < b.val := h
  simp only [skipAt, Fin.lt_def]
  split <;> split <;> omega

theorem regDual_skipAt (n k m : Nat) (hm : m = n + 1) (hk : k ≤ n) (i : Fin (m + 1)) :
    (regDual (skipAt n k m hm) i).val = underAt k i.val := by
  have hi := i.isLt
  apply (regDual_eq_iff (skipAt_strictMono n k m hm).monotone i _ (by unfold underAt; split <;> omega)).mpr
  intro j
  have hj := j.isLt
  simp only [skipAt, underAt]
  split <;> split <;> omega

theorem comp_id_left (hL : Lawful L) {D₀ : Zigzag L} (h₀ : D₀.OK) (j : Fin D₀.len) (x : L.Mor)
    (hx : x = D₀.fwd j) :
    L.comp (D₀.fwd j) (L.id (D₀.sing j)) = L.comp (L.id (D₀.reg j.castSucc)) x := by
  subst hx
  have a := hL.comp_id _ (h₀.fwd_ok j)
  rw [h₀.fwd_tgt] at a
  have b := hL.id_comp _ (h₀.fwd_ok j)
  rw [h₀.fwd_src] at b
  rw [a, b]

theorem comp_id_right (hL : Lawful L) {D₀ : Zigzag L} (h₀ : D₀.OK) (j : Fin D₀.len) (x : L.Mor)
    (hx : x = D₀.bwd j) :
    L.comp (D₀.bwd j) (L.id (D₀.sing j)) = L.comp (L.id (D₀.reg j.succ)) x := by
  subst hx
  have a := hL.comp_id _ (h₀.bwd_ok j)
  rw [h₀.bwd_tgt] at a
  have b := hL.id_comp _ (h₀.bwd_ok j)
  rw [h₀.bwd_src] at b
  rw [a, b]

theorem comp_id_congr {n : Nat} (r : Fin (n + 1) → L.Obj) {p q : Fin (n + 1)} (hpq : p = q)
    {x y : L.Mor} (hxy : x = y) : L.comp (L.id (r p)) x = L.comp (L.id (r q)) y := by
  subst hpq hxy; rfl

variable (L) in
/-- The degeneracy that inserts the identity level `k` of `D` into `D₀`. -/
def insDeg (D₀ D : Zigzag L) (hm : D.len = D₀.len + 1) (k : Nat) : ZMap L where
  dom := D₀
  cod := D
  sing := skipAt D₀.len k D.len hm
  reg := regDual (skipAt D₀.len k D.len hm)
  singC := fun j => L.id (D₀.sing j)
  regC := fun i => L.id (D₀.reg (regDual (skipAt D₀.len k D.len hm) i))

theorem unhit_skipAt {n k m : Nat} {hm : m = n + 1} (hk : k ≤ n) (t : Fin m)
    (ht : ∀ j, skipAt n k m hm j ≠ t) : t.val = k := by
  by_contra hne
  have htl := t.isLt
  by_cases h : t.val < k
  · exact ht ⟨t.val, by omega⟩ (Fin.ext (by simp [skipAt, h]))
  · exact ht ⟨t.val - 1, by omega⟩ (Fin.ext (by simp only [skipAt]; split <;> omega))

/-- **Inserting an identity level is a top-level degeneracy.** -/
theorem insDeg_topDeg (hL : Lawful L) {D₀ D : Zigzag L} (h₀ : D₀.OK) (h : D.OK)
    (hm : D.len = D₀.len + 1) {k : Nat} (hk : k ≤ D₀.len)
    (hreg : ∀ i : Fin (D.len + 1), D.reg i = D₀.reg ⟨underAt k i.val, by
      have := i.isLt; unfold underAt; split <;> omega⟩)
    (hsing : ∀ j, D.sing (skipAt D₀.len k D.len hm j) = D₀.sing j)
    (hfwd : ∀ j, D.fwd (skipAt D₀.len k D.len hm j) = D₀.fwd j)
    (hbwd : ∀ j, D.bwd (skipAt D₀.len k D.len hm j) = D₀.bwd j)
    (hidF : D.fwd ⟨k, by omega⟩ = L.id (D.reg ⟨k, by omega⟩))
    (hidB : D.bwd ⟨k, by omega⟩ = L.id (D.reg ⟨k + 1, by omega⟩)) :
    TopDeg (insDeg L D₀ D hm k) := by
  have hσ := skipAt_strictMono D₀.len k D.len hm
  have hR : ∀ i : Fin (D.len + 1),
      D.reg i = D₀.reg (regDual (skipAt D₀.len k D.len hm) i) := fun i => by
    rw [hreg i]; congr 1; exact Fin.ext (regDual_skipAt _ _ _ hm hk i).symm
  have hunF : ∀ t : Fin D.len, (∀ j, skipAt D₀.len k D.len hm j ≠ t) →
      D.fwd t = L.id (D.reg t.castSucc) := fun t ht => by
    obtain e : t = ⟨k, by omega⟩ := Fin.ext (unhit_skipAt hk t ht)
    subst e; exact hidF
  have hunB : ∀ t : Fin D.len, (∀ j, skipAt D₀.len k D.len hm j ≠ t) →
      D.bwd t = L.id (D.reg t.succ) := fun t ht => by
    obtain e : t = ⟨k, by omega⟩ := Fin.ext (unhit_skipAt hk t ht)
    subst e; exact hidB
  refine ⟨⟨h₀, h, hσ.monotone, rfl, fun j => hL.id_ok _ (h₀.sing_ok j),
    fun i => hL.id_ok _ (h₀.reg_ok _), fun j => hL.src_id _,
    fun j => (hL.tgt_id _).trans (hsing j).symm, fun i => hL.src_id _,
    fun i => (hL.tgt_id _).trans (hR i).symm, ?_, ?_, ?_, ?_⟩,
    hσ, fun j => rfl, fun i => rfl, hunF, hunB⟩
  · intro i j hr hs
    subst hs
    simp only [insDeg] at hr ⊢
    rw [hr]
    exact comp_id_left hL h₀ j _ (hfwd j)
  · intro i j hr hs
    subst hs
    simp only [insDeg] at hr ⊢
    rw [hr]
    exact comp_id_right hL h₀ j _ (hbwd j)
  · intro j j' hj e
    exact absurd e (ne_of_lt (hσ (Fin.mk_lt_mk.mpr (by omega))))
  · intro i hr
    have ht := unhit_of_regDual_eq hσ i hr
    simp only [insDeg]
    have e2 : D.reg (Fin.castSucc (i : Fin D.len)) = D.reg (Fin.succ (i : Fin D.len)) :=
      (hR _).trans ((congrArg D₀.reg hr).trans (hR _).symm)
    exact comp_id_congr D₀.reg hr ((hunF i ht).trans ((congrArg L.id e2).trans (hunB i ht).symm))

end Dense

/-! ## Codes: removing an identity level -/

section Code

variable {D R : Type} {o : LevelOps D R}

/-- Insert `x` twice at position `p` of a list. -/
def ins2 {α : Type} (l : List α) (p : Nat) (x : α) : List α := l.take p ++ x :: x :: l.drop p

theorem getD_ins2 {α : Type} [Inhabited α] (l : List α) {p : Nat} (hp : p ≤ l.length) (x : α)
    (q : Nat) : (ins2 l p x).getD q default =
      if q < p then l.getD q default else if q < p + 2 then x else l.getD (q - 2) default := by
  have ht : (l.take p).length = p := by simp; omega
  simp only [ins2, List.getD_eq_getElem?_getD]
  by_cases h1 : q < p
  · rw [if_pos h1, List.getElem?_append_left (by omega), List.getElem?_take, if_pos h1]
  · rw [if_neg h1, List.getElem?_append_right (by omega), ht]
    obtain ⟨t, rfl⟩ : ∃ t, q = p + t := ⟨q - p, by omega⟩
    rw [Nat.add_sub_cancel_left]
    match t with
    | 0 => simp
    | 1 => simp
    | t + 2 =>
      rw [if_neg (by omega), List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_drop,
        show p + (t + 2) - 2 = p + t by omega]

theorem succ_fwd_nil (d : DiagN D R) : (succOps o).fwd [] d = .ok d := rfl

theorem succ_bwd_nil (d : DiagN D R) : (succOps o).bwd [] d = .ok d := rfl

theorem slicesAux_idLevel [Inhabited (DiagN D R)] : ∀ (cs₁ : List (Cospan (List (Cone R))))
    (cs₂ : List (Cospan (List (Cone R)))) (r : DiagN D R) (sl₀ : List (DiagN D R)),
    slicesAux (succOps o) r (cs₁ ++ cs₂) = .ok sl₀ →
    slicesAux (succOps o) r (cs₁ ++ ⟨[], []⟩ :: cs₂) =
      .ok (ins2 sl₀ (2 * cs₁.length + 1) (sl₀.getD (2 * cs₁.length) default))
  | [], cs₂, r, sl₀, h => by
    have hh := slicesAux_head h
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (slicesAux_ne_nil _ h)
    simp only [List.getD_cons_zero] at hh
    subst hh
    simp only [List.nil_append] at h ⊢
    simp [slicesAux, succ_fwd_nil, succ_bwd_nil, h, ins2, bind, Except.bind, pure, Except.pure]
  | c :: cs₁, cs₂, r, sl₀, h => by
    simp only [List.cons_append, slicesAux] at h ⊢
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [hs]
    simp only [bind, Except.bind, hr', slicesAux_idLevel cs₁ cs₂ r' tl htl, pure, Except.pure,
      Except.ok.injEq]
    simp only [ins2, List.length_cons, show 2 * (cs₁.length + 1) + 1 = 2 * cs₁.length + 1 + 1 + 1 by
      omega, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
      show 2 * (cs₁.length + 1) = 2 * cs₁.length + 1 + 1 by omega, List.getD_cons_succ]

theorem slicesAux_idLevel_inv [Inhabited (DiagN D R)] : ∀ (cs₁ : List (Cospan (List (Cone R))))
    (cs₂ : List (Cospan (List (Cone R)))) (r : DiagN D R) (sl : List (DiagN D R)),
    slicesAux (succOps o) r (cs₁ ++ ⟨[], []⟩ :: cs₂) = .ok sl →
    ∃ sl₀, slicesAux (succOps o) r (cs₁ ++ cs₂) = .ok sl₀
  | [], cs₂, r, sl, h => by
    simp only [List.nil_append, slicesAux] at h ⊢
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    rw [succ_fwd_nil] at hs
    obtain rfl := (Except.ok.inj hs).symm
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    rw [succ_bwd_nil] at hr'
    obtain rfl := (Except.ok.inj hr').symm
    obtain ⟨tl, htl, -⟩ := bind_ok.mp h
    exact ⟨tl, htl⟩
  | c :: cs₁, cs₂, r, sl, h => by
    simp only [List.cons_append, slicesAux] at h ⊢
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, -⟩ := bind_ok.mp h
    obtain ⟨tl₀, htl₀⟩ := slicesAux_idLevel_inv cs₁ cs₂ r' tl htl
    refine ⟨r :: s :: tl₀, ?_⟩
    rw [hs]
    simp only [bind, Except.bind, hr', htl₀, pure, Except.pure]

theorem getElem_del {α : Type} (cs₁ cs₂ : List α) (c : α) (i : Nat) (hi : i < (cs₁ ++ cs₂).length) :
    (cs₁ ++ cs₂)[i] = (cs₁ ++ c :: cs₂)[if i < cs₁.length then i else i + 1]'(by
      have := List.length_append (as := cs₁) (bs := cs₂)
      simp only [List.length_append, List.length_cons]; split <;> omega) := by
  by_cases h : i < cs₁.length
  · simp only [h, ↓reduceIte, List.getElem_append_left h]
  · simp only [h, ↓reduceIte]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [show i + 1 - cs₁.length = (i - cs₁.length) + 1 by omega, List.getElem_cons_succ]

/-- Removing a level keeps the slice conditions of the others. -/
theorem sliceOK_del [Inhabited D] {o : LevelOps D R} {sl₀ : List D} {cs₁ cs₂ : List (Cospan R)}
    {c : Cospan R} {x : D} (hlen : sl₀.length = 2 * (cs₁.length + cs₂.length) + 1)
    (hx : x = sl₀.getD (2 * cs₁.length) default) (h : SliceOK o (ins2 sl₀ (2 * cs₁.length + 1) x) (cs₁ ++ c :: cs₂)) :
    SliceOK o sl₀ (cs₁ ++ cs₂) := by
  have g := getD_ins2 sl₀ (p := 2 * cs₁.length + 1) (by omega) x
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [List.length_append] at hi
    by_cases hm : i ≤ cs₁.length
    · have := h.reg_ok i (by simp; omega)
      rwa [g, if_pos (by omega)] at this
    · have := h.reg_ok (i + 1) (by simp; omega)
      rwa [g, if_neg (by omega), if_neg (by omega), show 2 * (i + 1) - 2 = 2 * i by omega] at this
  · have e := getElem_del cs₁ cs₂ c i hi
    simp only [List.length_append] at hi
    by_cases hm : i < cs₁.length
    · have := h.fwd_ok i (by simp; omega)
      rw [g, g, if_pos (by omega), if_pos (by omega)] at this
      rw [e]; simpa only [hm, ↓reduceIte] using this
    · have := h.fwd_ok (i + 1) (by simp; omega)
      by_cases him : i = cs₁.length
      · subst him
        rw [g, g, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
          show 2 * (cs₁.length + 1) + 1 - 2 = 2 * cs₁.length + 1 by omega, hx] at this
        rw [e]; simpa only [hm, ↓reduceIte] using this
      rw [g, g, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 2 * (i + 1) - 2 = 2 * i by omega, show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega] at this
      rw [e]; simpa only [hm, ↓reduceIte] using this
  · have e := getElem_del cs₁ cs₂ c i hi
    simp only [List.length_append] at hi
    by_cases hm : i < cs₁.length
    · have := h.bwd_ok i (by simp; omega)
      rw [g, g, if_pos (by omega), if_pos (by omega)] at this
      rw [e]; simpa only [hm, ↓reduceIte] using this
    · have := h.bwd_ok (i + 1) (by simp; omega)
      rw [g, g, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 2 * (i + 1 + 1) - 2 = 2 * (i + 1) by omega,
        show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega] at this
      rw [e]; simpa only [hm, ↓reduceIte] using this

end Code

end Diagram.Internal.Eval
