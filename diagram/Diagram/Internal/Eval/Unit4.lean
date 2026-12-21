module

public import Diagram.Internal.Eval.Unit3

/-!
# Diagram.Internal.Eval.Unit4 — heights with a weak unit (PLAN §7.1 K1, §7.2 N4)

The events of a height lie on disjoint blocks of its source word, left to right (`SortedE`),
each on one side of the weak unit. Deleting the unit from the flat event list (`erEv`, with the
position of the unit moving) is deleting it in each height at the position of the unit in the
source word of the height (`erEv_height`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

section Arith

variable (P : CheckedPres)

/-- The length of the declared source of an event's generator. -/
def lenS (e : Event) : Nat :=
  match bd2 P .cell e.2 with
  | some (s, _) => s.cospans.length
  | none => 0

/-- The length of the declared target of an event's generator. -/
def lenT (e : Event) : Nat :=
  match bd2 P .cell e.2 with
  | some (_, t) => t.cospans.length
  | none => 0

/-- The events lie on disjoint blocks, left to right, from `pos`. -/
def SortedE : Nat → List Event → Prop
  | _, [] => True
  | pos, e :: es => pos ≤ e.1 ∧ SortedE (e.1 + lenS P e) es

/-- Every event lies on one side of position `p`. -/
def SideE (p : Nat) (es : List Event) : Prop := ∀ e ∈ es, e.1 + lenS P e ≤ p ∨ p < e.1

/-- The total source length of the events left of `p`. -/
def SL (p : Nat) : List Event → Nat
  | [] => 0
  | e :: es => (if e.1 + lenS P e ≤ p then lenS P e else 0) + SL p es

/-- The total target length of the events left of `p`. -/
def TL (p : Nat) : List Event → Nat
  | [] => 0
  | e :: es => (if e.1 + lenS P e ≤ p then lenT P e else 0) + TL p es

variable {P}

theorem erP_eq (p : Nat) (e : Event) :
    erP P p e = if p < e.1 then p else p + lenT P e - lenS P e := by
  rcases h : bd2 P .cell e.2 with _ | ⟨s, t⟩
  · simp [erP, lenT, lenS, h]
  · simp [erP, lenT, lenS, h]

theorem erEv_append (p : Nat) (A B : List Event) :
    erEv P p (A ++ B) = erEv P p A ++ erEv P (erPos P p A) B := by
  induction A generalizing p with
  | nil => rfl
  | cons e A ih => simp only [List.cons_append, erEv, erPos, ih]

theorem erPos_append (p : Nat) (A B : List Event) :
    erPos P p (A ++ B) = erPos P (erPos P p A) B := by
  induction A generalizing p with
  | nil => rfl
  | cons e A ih => simp only [List.cons_append, erPos, ih]

theorem SL_le {p : Nat} : ∀ {pos : Nat} {es : List Event}, SortedE P pos es → SideE P p es →
    SL P p es ≤ p - pos
  | _, [], _, _ => Nat.zero_le _
  | pos, e :: es, ⟨h1, h2⟩, hs => by
    have ih := SL_le h2 (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [SL]
    split <;> omega

theorem TL_zero {p : Nat} : ∀ {pos : Nat} {es : List Event}, SortedE P pos es → p < pos →
    TL P p es = 0 ∧ SL P p es = 0
  | _, [], _, _ => ⟨rfl, rfl⟩
  | pos, e :: es, ⟨h1, h2⟩, hp => by
    obtain ⟨a, b⟩ := TL_zero (p := p) h2 (by omega)
    simp only [TL, SL, a, b, if_neg (show ¬ (e.1 + lenS P e ≤ p) by omega)]
    simp

/-- **Deleting the unit from a height.** -/
theorem erEv_height {p : Nat} : ∀ {pos : Nat} {es : List Event}, SortedE P pos es → SideE P p es →
    erEv P p es.reverse = (es.map (erE p)).reverse ∧
      erPos P p es.reverse = p + TL P p es - SL P p es
  | _, [], _, _ => ⟨rfl, by simp [erPos, TL, SL]⟩
  | pos, e :: es, ⟨h1, h2⟩, hs => by
    have hs' : SideE P p es := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨ih1, ih2⟩ := erEv_height h2 hs'
    have hle := SL_le h2 hs'
    simp only [List.reverse_cons, List.map_cons, erEv_append, erPos_append, ih1, ih2]
    rcases hs e List.mem_cons_self with hL | hR
    · have ex : erE (p + TL P p es - SL P p es) e = erE p e := by
        simp only [erE]; rw [if_neg (by omega), if_neg (by omega)]
      refine ⟨by simp [erEv, ex], ?_⟩
      simp only [erPos, erP_eq, TL, SL]
      rw [if_neg (by omega), if_pos hL, if_pos hL]
      omega
    · obtain ⟨a, b⟩ := TL_zero h2 (show p < e.1 + lenS P e by omega)
      have ex : erE (p + TL P p es - SL P p es) e = erE p e := by rw [a, b]; simp
      refine ⟨by simp [erEv, ex], ?_⟩
      simp only [erPos, erP_eq, TL, SL, a, b, Nat.add_zero, Nat.sub_zero,
        if_neg (show ¬ (e.1 + lenS P e ≤ p) by omega), if_pos hR]

end Arith

/-! ## Codes of heights with the unit deleted -/

section Code

variable {P : CheckedPres}

theorem shift_single (k : Cone Rew0) (hk : k.index = 0) (n : Nat) :
    (show List (Cone Rew0) from Rew.shift 1 [n] (Rew.mk [k] : Rew 1)) = [{ k with index := n }] := by
  have e : k = { k with index := 0 } := by cases k; simp only at hk; subst hk; rfl
  rw [e]
  exact shift_atomCone _ n

theorem shift_single' (k : Cone Rew0) (hk : k.index = 0) (n : Nat) :
    Rew.shift 1 [n] (([k] : List (Cone Rew0)) : Rew 1) =
      (([{ k with index := n }] : List (Cone Rew0)) : Rew 1) :=
  shift_single k hk n

theorem dropC_single (P n : Nat) (k : Cone Rew0) :
    dropC P [{ k with index := n }] = [{ k with index := if P < n then n - 1 else n }] := by
  simp only [dropC, List.map_cons, List.map_nil, Cone.dec]
  split <;> rfl

/-- The backward cones agree with the forward cones about the side of the unit. -/
def AgreeB (P : CheckedPres) (p q : Nat) : Nat → Nat → List Event → Prop
  | _, _, [] => True
  | S, T, e :: es => (q < e.1 + T - S ↔ p < e.1) ∧ AgreeB P p q (S + lenS P e) (T + lenT P e) es

/-- **The code of a height with the unit deleted**: its cones are the cones of the height with
the indices right of the unit lowered by one. -/
theorem heightAux_drop (hA : AtomBdry P) {p q : Nat} : ∀ {S T : Nat} {es : List Event}
    {F B : List (Cone Rew0)}, heightAux P S T es = some (F, B) → AgreeB P p q S T es →
    heightAux P S T (es.map (erE p)) = some (dropC p F, dropC q B)
  | S, T, [], F, B, h, _ => by
    simp only [heightAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | S, T, e :: es, F, B, h, ⟨hag, hrest⟩ => by
    simp only [heightAux] at h
    rcases ha : atom2 P e.2 with _ | c
    · simp [ha] at h
    rcases hb : bd2 P .cell e.2 with _ | ⟨s, t⟩
    · simp [ha, hb] at h
    simp only [ha, hb] at h
    obtain ⟨⟨F', B'⟩, h', hFB⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hFB
    obtain ⟨rfl, rfl⟩ := hFB
    have hlS : lenS P e = s.cospans.length := by simp [lenS, hb]
    have hlT : lenT P e = t.cospans.length := by simp [lenT, hb]
    rw [hlS, hlT] at hrest
    have ih := heightAux_drop hA h' hrest
    obtain ⟨s', t', k, kb, hst, hf, hbw, hk, hkb, -, -⟩ := hA _ _ ha
    rcases c with ⟨cf', cb'⟩
    change List (Cone Rew0) at cf' cb'
    simp only at hf hbw
    subst hf hbw
    simp only [List.map_cons, heightAux, erE, ha, hb, ih, Option.map_some]
    rw [shift_single' k hk, shift_single' kb hkb, shift_single' k hk, shift_single' kb hkb]
    simp only [dropC, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true]
    by_cases hp : p < e.1
    · have hq := hag.mpr hp
      simp only [hp, hq, ↓reduceIte, Cone.dec, Cone.mk.injEq, and_true]
      exact ⟨trivial, by omega⟩
    · have hq : ¬ q < e.1 + T - S := fun h => hp (hag.mp h)
      simp only [hp, hq, ↓reduceIte, and_self]

theorem heightAux_nil {S T : Nat} {F B : List (Cone Rew0)} (h : heightAux P S T [] = some (F, B)) :
    F = [] ∧ B = [] := by
  simp only [heightAux, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem heightAux_cons (hA : AtomBdry P) {S T : Nat} {e : Event} {es : List Event}
    {F B : List (Cone Rew0)} (h : heightAux P S T (e :: es) = some (F, B)) :
    ∃ (k kb : Cone Rew0) (F' B' : List (Cone Rew0)), F = { k with index := e.1 } :: F' ∧ B = { kb with index := e.1 + T - S } :: B' ∧
      k.body.source.length = lenS P e ∧ kb.body.source.length = lenT P e ∧
      heightAux P (S + lenS P e) (T + lenT P e) es = some (F', B') := by
  simp only [heightAux] at h
  rcases ha : atom2 P e.2 with _ | c
  · simp [ha] at h
  rcases hb : bd2 P .cell e.2 with _ | ⟨s, t⟩
  · simp [ha, hb] at h
  simp only [ha, hb] at h
  obtain ⟨⟨F', B'⟩, h', hFB⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hFB
  obtain ⟨rfl, rfl⟩ := hFB
  have hlS : lenS P e = s.cospans.length := by simp [lenS, hb]
  have hlT : lenT P e = t.cospans.length := by simp [lenT, hb]
  obtain ⟨s', t', k, kb, hst, hf, hbw, hk, hkb, hs, ht⟩ := hA _ _ ha
  rw [hb] at hst
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
  rcases c with ⟨cf', cb'⟩
  change List (Cone Rew0) at cf' cb'
  simp only at hf hbw
  subst hf hbw
  refine ⟨k, kb, F', B', ?_, ?_, ?_, ?_, ?_⟩
  · first | (rw [shift_single k hk]; rfl) | (erw [shift_single' k hk]; rfl)
  · first | (rw [shift_single kb hkb]; rfl) | (erw [shift_single' kb hkb]; rfl)
  · rw [hlS, ← hs]; rfl
  · rw [hlT, ← ht]; rfl
  · rw [hlS, hlT]; exact h'

/-- Every backward cone lies on one side of position `q` of the target word. -/
def SideB (P : CheckedPres) (q : Nat) : Nat → Nat → List Event → Prop
  | _, _, [] => True
  | S, T, e :: es => (e.1 + T - S + lenT P e ≤ q ∨ q < e.1 + T - S) ∧
      SideB P q (S + lenS P e) (T + lenT P e) es

theorem agree_right {p q : Nat} : ∀ {S T Pf : Nat} {es : List Event}, SortedE P Pf es → S ≤ Pf →
    p < Pf → q < Pf + T - S → AgreeB P p q S T es
  | _, _, _, [], _, _, _, _ => trivial
  | S, T, Pf, e :: es, ⟨h1, h2⟩, hS, hp, hq =>
    ⟨⟨fun _ => by omega, fun _ => by omega⟩,
      agree_right h2 (by omega) (by omega) (by omega)⟩

/-- **The two legs of a height agree about the unit**: if the forward cones place the unit at
the same singular position as the backward cones, then each event is on the same side of the
unit in the source and the target, and the unit moves by the change of length to its left. -/
theorem agree_of_posF (hA : AtomBdry P) {p q : Nat} : ∀ {S T Pf Pb : Nat} {es : List Event}
    {F B : List (Cone Rew0)}, heightAux P S T es = some (F, B) → SortedE P Pf es → SideE P p es →
    SideB P q S T es → S ≤ Pf → Pf ≤ p → Pb = Pf + T - S → Pb ≤ q →
    posF Pf (p - Pf) F = posF Pb (q - Pb) B →
    AgreeB P p q S T es ∧ q + S + SL P p es = p + T + TL P p es
  | S, T, Pf, Pb, [], F, B, h, _, _, _, hS, hp, hb, hq, hpos => by
    obtain ⟨rfl, rfl⟩ := heightAux_nil h
    simp only [posF] at hpos
    exact ⟨trivial, by simp [SL, TL]; omega⟩
  | S, T, Pf, Pb, e :: es, F, B, h, ⟨h1, h2⟩, hs, ⟨hb1, hb2⟩, hS, hp, hb, hq, hpos => by
    obtain ⟨k, kb, F', B', rfl, rfl, hk, hkb, h'⟩ := heightAux_cons hA h
    simp only [posF] at hpos
    rw [hk, hkb] at hpos
    have hs' : SideE P p es := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    rcases hs e List.mem_cons_self with hL | hR
    · rw [if_pos (by omega)] at hpos
      rcases hb1 with hbL | hbR
      · rw [if_pos (by omega)] at hpos
        have r1 : p - Pf - (e.1 - Pf) - lenS P e = p - (e.1 + lenS P e) := by omega
        have r2 : q - Pb - (e.1 + T - S - Pb) - lenT P e = q - (e.1 + T - S + lenT P e) := by omega
        have r3 : e.1 + T - S - Pb = e.1 - Pf := by omega
        rw [r1, r2, r3] at hpos
        have ih := agree_of_posF hA h' h2 hs' hb2 (by omega) hL (Pb := e.1 + T - S + lenT P e)
          (by omega) (by omega) (Nat.add_left_cancel hpos)
        refine ⟨⟨⟨fun _ => by omega, fun _ => by omega⟩, ih.1⟩, ?_⟩
        have := ih.2
        simp only [SL, TL, if_pos hL]
        omega
      · rw [if_neg (by omega)] at hpos
        omega
    · rw [if_neg (by omega)] at hpos
      rcases hb1 with hbL | hbR
      · rw [if_pos (by omega)] at hpos
        omega
      · rw [if_neg (by omega)] at hpos
        refine ⟨⟨⟨fun _ => hR, fun _ => hbR⟩, agree_right h2 (by omega) (by omega) (by omega)⟩, ?_⟩
        obtain ⟨a, b⟩ := TL_zero (p := p) h2 (show p < e.1 + lenS P e by omega)
        simp only [SL, TL, a, b, if_neg (show ¬ (e.1 + lenS P e ≤ p) by omega)]
        omega

end Code

/-! ## Sorted and sided heights from the checker -/

section Splice

variable {D R : Type} (o : LevelOps D R)

/-- Cones on disjoint blocks, left to right, from `pos`. -/
def SortedC : Nat → List (Cone R) → Prop
  | _, [] => True
  | pos, k :: ks => pos ≤ k.index ∧ SortedC (k.index + k.body.source.length) ks

theorem spliceFwd_sorted : ∀ (ks : List (Cone R)) (pos : Nat) (cs out : List (Cospan R)),
    spliceFwd o pos ks cs = .ok out → SortedC pos ks
  | [], _, _, _, _ => trivial
  | c :: ks, pos, cs, out, h => by
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp only [h1, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp only [h2, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp only [h3, ne_eq, not_false_eq_true, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, -⟩ := bind_ok.mp h
    exact ⟨by omega, spliceFwd_sorted ks _ _ _ htl⟩

end Splice

section Events

variable {P : CheckedPres}

theorem sortedE_of (hA : AtomBdry P) : ∀ {S T pos : Nat} {es : List Event} {F B : List (Cone Rew0)},
    heightAux P S T es = some (F, B) → SortedC pos F → SortedE P pos es
  | _, _, _, [], _, _, _, _ => trivial
  | S, T, pos, e :: es, F, B, h, hF => by
    obtain ⟨k, kb, F', B', rfl, rfl, hk, -, h'⟩ := heightAux_cons hA h
    obtain ⟨h1, h2⟩ := hF
    refine ⟨h1, sortedE_of hA h' ?_⟩
    have : ({ k with index := e.1 } : Cone Rew0).body.source.length = lenS P e := hk
    simpa [this] using h2

theorem sideE_of (hA : AtomBdry P) {p : Nat} : ∀ {S T : Nat} {es : List Event}
    {F B : List (Cone Rew0)}, heightAux P S T es = some (F, B) →
    (∀ k ∈ F, k.index + k.body.source.length ≤ p ∨ p < k.index) → SideE P p es
  | _, _, [], _, _, _, _ => fun _ h => absurd h (by simp)
  | S, T, e :: es, F, B, h, hF => by
    obtain ⟨k, kb, F', B', rfl, rfl, hk, -, h'⟩ := heightAux_cons hA h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hF _ List.mem_cons_self
      simp only at this
      rwa [hk] at this
    · exact sideE_of hA h' (fun k hk => hF k (List.mem_cons_of_mem _ hk)) x hx

theorem sideB_of (hA : AtomBdry P) {q : Nat} : ∀ {S T : Nat} {es : List Event}
    {F B : List (Cone Rew0)}, heightAux P S T es = some (F, B) →
    (∀ k ∈ B, k.index + k.body.source.length ≤ q ∨ q < k.index) → SideB P q S T es
  | _, _, [], _, _, _, _ => trivial
  | S, T, e :: es, F, B, h, hB => by
    obtain ⟨k, kb, F', B', rfl, rfl, -, hkb, h'⟩ := heightAux_cons hA h
    refine ⟨?_, sideB_of hA h' (fun k hk => hB k (List.mem_cons_of_mem _ hk))⟩
    have := hB _ List.mem_cons_self
    simp only at this
    rwa [hkb] at this

end Events

/-! ## All the heights of a resolved code -/

section Heights

variable {P : CheckedPres}

theorem checkR_splice {D R : Type} {o : LevelOps D R} [Inhabited D] {src : D}
    {cs : List (Cospan R)} {ks : List (Cone R)} {e : DiagN D R}
    (h : (succOps o).checkR ks ⟨src, cs⟩ = .ok e) : ∃ out, spliceFwd o 0 ks cs = .ok out := by
  change (do
    let sl ← slicesAux o src cs
    let cs' ← spliceFwd o 0 ks cs
    checkCones o sl 0 ks
    pure (⟨src, cs'⟩ : DiagN D R)) = .ok e at h
  obtain ⟨sl, -, h⟩ := bind_ok.mp h
  obtain ⟨out, hout, -⟩ := bind_ok.mp h
  exact ⟨out, hout⟩

/-- The cones of a resolved height avoid the weak unit. -/
theorem heightAux_avoid (hU : BdUnitFree P) (hA : AtomBdry P) (hC : AtomCone P) :
    ∀ {S T : Nat} {es : List Event} {F B : List (Cone Rew0)}, heightAux P S T es = some (F, B) →
    (∀ k ∈ F, AvoidC u0 k) ∧ (∀ k ∈ B, AvoidC u0 k)
  | S, T, [], F, B, h => by
    obtain ⟨rfl, rfl⟩ := heightAux_nil h
    simp
  | S, T, e :: es, F, B, h => by
    have h0 := h
    simp only [heightAux] at h
    rcases ha : atom2 P e.2 with _ | c
    · simp [ha] at h
    rcases hb : bd2 P .cell e.2 with _ | ⟨s, t⟩
    · simp [ha, hb] at h
    obtain ⟨k, kb, F', B', rfl, rfl, -, -, h'⟩ := heightAux_cons hA h0
    obtain ⟨s', t', k', kb', hst, hf, hbw, hk, hkb, hs, ht⟩ := hA _ _ ha
    rw [hb] at hst
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
    obtain ⟨ihF, ihB⟩ := heightAux_avoid hU hA hC h'
    -- the cones of the height are the atomic cones, shifted
    simp only [ha, hb] at h
    obtain ⟨⟨F'', B''⟩, -, hFB⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hFB
    rcases c with ⟨cf', cb'⟩
    change List (Cone Rew0) at cf' cb'
    simp only at hf hbw
    subst hf hbw
    have eF := hFB.1
    have eB := hFB.2
    erw [shift_single' k' hk] at eF
    erw [shift_single' kb' hkb] at eB
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at eF eB
    have bk : k.body = k'.body := by
      first | exact (congrArg Cone.body eF.1).symm | exact congrArg Cone.body eF.1
    have bkb : kb.body = kb'.body := by
      first | exact (congrArg Cone.body eB.1).symm | exact congrArg Cone.body eB.1
    obtain ⟨htg, g, l, hg⟩ := hC _ _ _ _ ha hb k' (List.mem_singleton_self _) kb'
      (List.mem_singleton_self _)
    have hnu : k'.body.target ≠ u0 := by
      intro e'; rw [e'] at hg; cases hg
    obtain ⟨hus, hut⟩ := hU _ _ _ hb
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨?_, ?_⟩
        · show u0 ∉ ({ k with index := e.1 } : Cone Rew0).body.source
          simp only; rw [bk]
          exact fun hm => hus (hs ▸ hm)
        · show ({ k with index := e.1 } : Cone Rew0).body.target ≠ u0
          simp only; rw [bk]; exact hnu
      · exact ihF x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨?_, ?_⟩
        · show u0 ∉ ({ kb with index := e.1 + T - S } : Cone Rew0).body.source
          simp only; rw [bkb]
          exact fun hm => hut (ht ▸ hm)
        · show ({ kb with index := e.1 + T - S } : Cone Rew0).body.target ≠ u0
          simp only; rw [bkb, htg]; exact hnu
      · exact ihB x hx

variable (P) in
/-- The heights with the weak unit at `p` of the source word deleted, height by height. -/
def erH : Nat → List (List Event) → List (List Event)
  | _, [] => []
  | p, es :: hs => es.map (erE p) :: erH (erPos P p es.reverse) hs

/-- **Deleting a unit strand from a resolved code**: the heights with the unit deleted form the
code with the strand deleted, and their flat event list is the flat list with the unit deleted. -/
theorem heights_erase2 (hU : BdUnitFree P) (hA : AtomBdry P) (hC : AtomCone P) :
    ∀ (cs : List (Cospan (Rew 1))) (i : Nat) (src : Cell0) (a b : List (Cospan (Rew 0)))
    (hs : List (List Event)),
    walkCheck (ops P.sig 1) i (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) cs = .ok () →
    heightsCode P hs = some cs →
    heightsCode P (erH P a.length hs) = some (erase2 a.length cs) ∧
      erEv P a.length (flat hs) = flat (erH P a.length hs) ∧
      erPos P a.length (flat hs) = posEnd a.length cs
  | cs, _, _, a, _, [], _, hc => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, rfl, rfl⟩
  | cs, i, src, a, b, es :: hs, h, hc => by
    obtain ⟨c, cs', hc1, hc2, rfl⟩ := heightsCode_cons hc
    obtain ⟨⟨F, B⟩, hFB, rfl⟩ := Option.map_eq_some_iff.mp hc1
    obtain ⟨hAf, hAb⟩ := heightAux_avoid hU hA hC hFB
    simp only [walkCheck] at h
    obtain ⟨s, hw1, h1⟩ := bind_ok.mp h
    obtain ⟨r', hr', h2⟩ := bind_ok.mp h1
    obtain ⟨u1, hu, h3⟩ := bind_ok.mp h2
    obtain ⟨s', hs', h4⟩ := bind_ok.mp h3
    cases u1
    rw [withCtx_ok] at hw1 hr' hu hs'
    split at h4
    · simp [raise, bind, Except.bind] at h4
    rename_i hss
    simp only [ne_eq, not_not] at hss
    subst hss
    have hsF := hw1
    obtain ⟨o₁, o₂, rfl, hq, -⟩ := checkR_drop (o := ops P.sig 0) fwd0_u0 bwd0_u0 hAf hw1
    obtain ⟨a', b', rfl, hP', hF, -⟩ := bwd_drop (o := ops P.sig 0) fwd0_u0 bwd0_u0 hAb hr'
    -- sorted and sided
    obtain ⟨outF, hoF⟩ := checkR_splice (o := ops P.sig 0) hsF
    obtain ⟨outB, hoB⟩ := checkR_splice (o := ops P.sig 0) hs'
    have hSo : SortedE P 0 es := sortedE_of hA hFB (spliceFwd_sorted _ _ _ _ _ hoF)
    have hSi : SideE P a.length es := sideE_of hA hFB (by
      have := spliceFwd_side (o := ops P.sig 0) u0 _ 0 _ _ _ hAf hoF
      exact fun k hk => by have h' := this k hk; rw [Nat.zero_add] at h'; exact h')
    have hSb : SideB P a'.length 0 0 es := sideB_of hA hFB (by
      have := spliceFwd_side (o := ops P.sig 0) u0 _ 0 _ _ _ hAb hoB
      exact fun k hk => by have h' := this k hk; rw [Nat.zero_add] at h'; exact h')
    have hpos : posF 0 (a.length - 0) F = posF 0 (a'.length - 0) B := by
      simp only [Nat.sub_zero]
      exact hq.symm.trans hF.symm
    obtain ⟨hag, heq⟩ := agree_of_posF hA hFB hSo hSi hSb (le_refl _) (Nat.zero_le _) rfl
      (Nat.zero_le _) hpos
    have hd := heightAux_drop hA hFB hag
    obtain ⟨hev, hep⟩ := erEv_height hSo hSi
    have eq' : erPos P a.length es.reverse = a'.length := by rw [hep]; omega
    have eP : posB 0 (posF 0 a.length F) B = a'.length := by rw [hP', hq]; rfl
    obtain ⟨ih1, ih2, ih3⟩ := heights_erase2 hU hA hC cs' (i + 1) src a' b' hs h4 hc2
    refine ⟨?_, ?_, ?_⟩
    · have ee : erase2 a.length (⟨Rew.mk F, Rew.mk B⟩ :: cs') =
          ⟨Rew.mk (dropC a.length F), Rew.mk (dropC a'.length B)⟩ :: erase2 a'.length cs' := by
        show (⟨Rew.mk (dropC a.length F), Rew.mk (dropC (posB 0 (posF 0 a.length F) B) B)⟩ ::
          erase2 (posB 0 (posF 0 a.length F) B) cs') = _
        rw [eP]
      simp only [erH, eq']
      rw [ee]
      exact heightsCode_cons_of (by simp only [heightCode, hd, Option.map_some]; rfl) ih1
    · simp only [flat_cons, erEv_append, hev, erH, eq', ih2]
    · simp only [flat_cons, erPos_append, eq', ih3]
      show posEnd a'.length cs' = posEnd (posB 0 (posF 0 a.length F) B) cs'
      rw [eP]

end Heights

end Diagram.Internal.Eval
