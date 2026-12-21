module

public import Diagram.Typing.Whisker

/-!
# Diagram.Typing.DecWhisker — decoding whiskered codes

Splicing cones into a list of cospans is unchanged by cospans appended after it
(`spliceFwd_append`, `spliceBwd_append`). This is how rewrites act on a right-whiskered
1-diagram.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

section Splice

variable {D R : Type} (o : LevelOps D R)

theorem spliceFwd_append (cones : List (Cone R)) :
    ∀ (pos : Nat) (cs ws cs' : List (Cospan R)), spliceFwd o pos cones cs = .ok cs' →
      spliceFwd o pos cones (cs ++ ws) = .ok (cs' ++ ws) := by
  induction cones with
  | nil =>
    intro pos cs ws cs' h
    simp only [spliceFwd, Except.ok.injEq] at h ⊢; rw [h]
  | cons c cones ih =>
    intro pos cs ws cs' h
    simp only [spliceFwd] at h ⊢
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ↓reduceIte] at h
    have h2' : ¬ (cs ++ ws).length < c.index - pos + c.body.source.length := by
      simp only [List.length_append]; omega
    simp only [h2', ↓reduceIte]
    have hd : (cs ++ ws).drop (c.index - pos) = cs.drop (c.index - pos) ++ ws :=
      List.drop_append_of_le_length (by omega)
    have ht : (cs.drop (c.index - pos) ++ ws).take c.body.source.length =
        (cs.drop (c.index - pos)).take c.body.source.length :=
      List.take_append_of_le_length (by simp; omega)
    have hd2 : (cs.drop (c.index - pos) ++ ws).drop c.body.source.length =
        (cs.drop (c.index - pos)).drop c.body.source.length ++ ws :=
      List.drop_append_of_le_length (by simp; omega)
    rw [hd, ht, hd2]
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h ⊢
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [ih _ _ ws _ htl]
    simp [bind, Except.bind, pure, Except.pure, List.take_append_of_le_length (show
      c.index - pos ≤ cs.length by omega)]

theorem spliceBwd_append (cones : List (Cone R)) :
    ∀ (pos : Nat) (cs ws cs' : List (Cospan R)), spliceBwd o pos cones cs = .ok cs' →
      spliceBwd o pos cones (cs ++ ws) = .ok (cs' ++ ws) := by
  induction cones with
  | nil =>
    intro pos cs ws cs' h
    simp only [spliceBwd, Except.ok.injEq] at h ⊢; rw [h]
  | cons c cones ih =>
    intro pos cs ws cs' h
    simp only [spliceBwd] at h ⊢
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h ⊢
    rcases hdr : cs.drop (c.index - pos) with _ | ⟨t, rest⟩
    · rw [hdr] at h; simp [raise] at h
    rw [hdr] at h
    have hlen : c.index - pos < cs.length := by
      have := congrArg List.length hdr
      simp only [List.length_drop, List.length_cons] at this; omega
    have hd : (cs ++ ws).drop (c.index - pos) = t :: (rest ++ ws) := by
      rw [List.drop_append_of_le_length (by omega), hdr]; rfl
    rw [hd]
    simp only at h ⊢
    by_cases h3 : cs.length < c.index - pos + 1 ∨ t ≠ c.body.target
    · simp [h3, raise] at h
    have h3' : ¬ ((cs ++ ws).length < c.index - pos + 1 ∨ t ≠ c.body.target) := by
      simp only [List.length_append, not_or] at h3 ⊢; exact ⟨by omega, h3.2⟩
    simp only [h3, h3', ↓reduceIte] at h ⊢
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [ih _ _ ws _ htl]
    simp [bind, Except.bind, pure, Except.pure, List.take_append_of_le_length (show
      c.index - pos ≤ cs.length by omega)]

end Splice

end Diagram.Typing
