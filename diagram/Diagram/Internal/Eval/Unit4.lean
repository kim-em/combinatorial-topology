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

end Diagram.Internal.Eval
