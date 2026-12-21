module

public import Diagram.Core.Check

/-!
# Diagram.Internal.Walk — walking the cospans of a code

Lemmas about `slicesAux` and `walkCheck` over concatenated cospan lists.  They give the
validity of composition along the top boundary (`Diagram.Internal.Cell.comp`) and the lens
laws of `Diagram.Internal.Lens`.

The one property of the lower level that is needed is `FwdSound`: a successful check of a
rewrite computes the same codomain as applying it.  It holds at every level of `ops sig`
(`fwdSound_ops`).
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core

variable {D R : Type} (o : LevelOps D R)

/-- A successful check computes the same codomain as forward application. -/
def FwdSound : Prop := ∀ r d s, o.checkR r d = .ok s → o.fwd r d = .ok s

/-- The last regular slice reached by walking cospans. -/
def walkEnd : D → List (Cospan R) → Except CoreError D
  | r, [] => .ok r
  | r, c :: cs => do
    let s ← o.fwd c.fwd r
    let r' ← o.bwd c.bwd s
    walkEnd r' cs

theorem withCtx_ok {α : Type} (i : Nat) (x : Except CoreError α) (a : α) :
    withCtx i x = .ok a ↔ x = .ok a := by
  cases x <;> simp [withCtx]

theorem bind_ok {α β : Type} {x : Except CoreError α} {f : α → Except CoreError β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem walkEnd_append (r : D) (a b : List (Cospan R)) :
    walkEnd o r (a ++ b) = (walkEnd o r a >>= fun r' => walkEnd o r' b) := by
  induction a generalizing r with
  | nil => simp [walkEnd, bind, Except.bind]
  | cons c a ih =>
    simp only [List.cons_append, walkEnd]
    rcases h1 : o.fwd c.fwd r with e | s
    · simp [bind, Except.bind]
    rcases h2 : o.bwd c.bwd s with e | r'
    · simp [bind, Except.bind, h2]
    simpa [bind, Except.bind, h2] using ih r'

theorem slicesAux_ne_nil {r : D} {cs : List (Cospan R)} {sl : List D}
    (h : slicesAux o r cs = .ok sl) : sl ≠ [] := by
  cases cs with
  | nil => simp [slicesAux] at h; subst h; simp
  | cons c cs =>
    simp only [slicesAux] at h
    obtain ⟨s, -, h⟩ := bind_ok.mp h
    obtain ⟨r', -, h⟩ := bind_ok.mp h
    obtain ⟨t, -, h⟩ := bind_ok.mp h
    simp [pure, Except.pure] at h; subst h; simp

/-- The last slice is the end of the walk. -/
theorem slicesAux_getLast (r : D) (cs : List (Cospan R)) :
    (slicesAux o r cs).map List.getLast? = (walkEnd o r cs).map some := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    simp only [slicesAux, walkEnd]
    rcases h1 : o.fwd c.fwd r with e | s
    · simp [bind, Except.bind, Except.map]
    rcases h2 : o.bwd c.bwd s with e | r'
    · simp [bind, Except.bind, h2, Except.map]
    have := ih r'
    rcases h3 : slicesAux o r' cs with e | t
    · rw [h3] at this
      rcases hw : walkEnd o r' cs <;> rw [hw] at this <;>
        simp_all [bind, Except.bind, Except.map]
    · rw [h3] at this
      have hne := slicesAux_ne_nil o h3
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
      rcases hw : walkEnd o r' cs <;> rw [hw] at this <;>
        simp_all [bind, Except.bind, Except.map, pure, Except.pure, List.getLast?_cons_cons]

theorem slicesAux_ok_of_walkEnd {r r' : D} {cs : List (Cospan R)} (h : walkEnd o r cs = .ok r') :
    ∃ sl, slicesAux o r cs = .ok sl ∧ sl.getLast? = some r' := by
  have := slicesAux_getLast o r cs
  rw [h] at this
  cases hs : slicesAux o r cs with
  | error e => rw [hs] at this; simp [Except.map] at this
  | ok sl => rw [hs] at this; simp [Except.map] at this; exact ⟨sl, rfl, this⟩

/-- The trace index of `walkCheck` does not affect success. -/
theorem walkCheck_index {i j : Nat} {r : D} {cs : List (Cospan R)}
    (h : walkCheck o i r cs = .ok ()) : walkCheck o j r cs = .ok () := by
  induction cs generalizing i j r with
  | nil => rfl
  | cons c cs ih =>
    simp only [walkCheck] at h ⊢
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨u, hu, h⟩ := bind_ok.mp h
    obtain ⟨s', hs', h⟩ := bind_ok.mp h
    rw [withCtx_ok] at hs hr' hu hs'
    refine bind_ok.mpr ⟨s, (withCtx_ok _ _ _).mpr hs, bind_ok.mpr ⟨r', (withCtx_ok _ _ _).mpr hr',
      bind_ok.mpr ⟨u, (withCtx_ok _ _ _).mpr hu, bind_ok.mpr ⟨s', (withCtx_ok _ _ _).mpr hs', ?_⟩⟩⟩⟩
    by_cases hne : s' ≠ s
    · simp [hne, raise, bind, Except.bind] at h
    · simp only [hne, ite_false] at h ⊢
      exact ih h

/-- A successful walk reaches its end. -/
theorem walkEnd_of_walkCheck (hf : FwdSound o) {i : Nat} {r : D} {cs : List (Cospan R)}
    (h : walkCheck o i r cs = .ok ()) : ∃ r', walkEnd o r cs = .ok r' := by
  induction cs generalizing i r with
  | nil => exact ⟨r, rfl⟩
  | cons c cs ih =>
    simp only [walkCheck] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨u, -, h⟩ := bind_ok.mp h
    obtain ⟨s', -, h⟩ := bind_ok.mp h
    rw [withCtx_ok] at hs hr'
    by_cases hne : s' ≠ s
    · simp [hne, raise, bind, Except.bind] at h
    · simp only [hne, ite_false] at h
      obtain ⟨r'', hr''⟩ := ih h
      exact ⟨r'', by simp [walkEnd, hf _ _ _ hs, hr', bind, Except.bind, hr'']⟩

/-- Walking a concatenation: check the first part, then the second from where it ends. -/
theorem walkCheck_append (hf : FwdSound o) {i : Nat} {r r' : D} {a b : List (Cospan R)}
    (ha : walkCheck o i r a = .ok ()) (he : walkEnd o r a = .ok r') :
    walkCheck o i r (a ++ b) = walkCheck o (i + a.length) r' b := by
  induction a generalizing i r with
  | nil => simp [walkEnd] at he; subst he; simp
  | cons c a ih =>
    simp only [walkCheck] at ha
    obtain ⟨s, hs, ha⟩ := bind_ok.mp ha
    obtain ⟨q, hq, ha⟩ := bind_ok.mp ha
    obtain ⟨u, hu, ha⟩ := bind_ok.mp ha
    obtain ⟨s', hs', ha⟩ := bind_ok.mp ha
    rw [withCtx_ok] at hs hq hu hs'
    by_cases hne : s' ≠ s
    · simp [hne, raise, bind, Except.bind] at ha
    · simp only [hne, ite_false] at ha
      have he' : walkEnd o q a = .ok r' := by
        simpa [walkEnd, hf _ _ _ hs, hq, bind, Except.bind] using he
      simp only [List.cons_append, walkCheck, withCtx, hs, hq, hu, hs', bind, Except.bind, hne,
        ite_false, List.length_cons]
      rw [ih ha he']
      congr 1; omega

/-- The level-zero operations are forward sound. -/
theorem fwdSound_ops0 (sig : Signature) : FwdSound (ops0 sig) := by
  intro r d s h
  cases r with
  | id => simpa [ops0] using h
  | step a b l =>
    simp only [ops0] at h ⊢
    by_cases had : a = d
    · subst had
      simp only [ite_true]
      by_cases hd : a.gen.dim < b.gen.dim
      · simp only [ne_eq, not_true_eq_false, ite_false, hd, ite_true] at h
        obtain ⟨_, -, h⟩ := bind_ok.mp h
        obtain ⟨_, -, h⟩ := bind_ok.mp h
        obtain ⟨_, -, h⟩ := bind_ok.mp h
        simpa [pure, Except.pure] using h
      · simp [hd, raise, bind, Except.bind] at h
        obtain ⟨_, -, h⟩ := bind_ok.mp h
        obtain ⟨_, -, h⟩ := bind_ok.mp h
        simp at h
    · simp [had, raise, bind, Except.bind] at h

/-- The successor operations are forward sound. -/
theorem fwdSound_succOps : FwdSound (succOps o) := by
  intro r d s h
  simp only [succOps] at h ⊢
  obtain ⟨sl, -, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  simp [pure, Except.pure] at h
  simp [hcs, bind, Except.bind, pure, Except.pure, h]

/-- Every level of a signature's operations is forward sound. -/
theorem fwdSound_ops (sig : Signature) : (n : Nat) → FwdSound (ops sig n)
  | 0 => fwdSound_ops0 sig
  | n + 1 => fwdSound_succOps (ops sig n)

end Diagram.Internal
