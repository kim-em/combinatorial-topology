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

section Segs

variable {R : Type}

theorem segsOf_append (m : Nat) (cones : List (Cone R)) :
    ∀ (pos k : Nat) (s : List (Seg R)), segsOf pos k cones = some s →
      segsOf pos (k + m) cones = some (s ++ List.replicate m .keep) := by
  induction cones with
  | nil =>
    intro pos k s h
    simp only [segsOf] at h ⊢
    by_cases hp : pos ≤ k
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show k + m - pos = (k - pos) + m by omega, List.replicate_add]
    · simp [hp] at h
  | cons c cones ih =>
    intro pos k s h
    simp only [segsOf] at h ⊢
    by_cases hp : pos ≤ c.index ∧ c.index + c.body.source.length ≤ k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp.1, by omega⟩)]
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih _ _ _ ht]
      simp
    · simp [hp] at h

theorem expandSegs_append (idR : R) (ws : List (Cospan R)) :
    ∀ (s : List (Seg R)) (dom : List (Cospan R)), segsWidth s = dom.length →
      expandSegs idR (dom ++ ws) (s ++ List.replicate ws.length .keep) =
        expandSegs idR dom s ++ ws.map (idBody idR)
  | [], dom, h => by
    have : dom = [] := List.eq_nil_of_length_eq_zero (by simp [segsWidth] at h; omega)
    subst this
    simp only [List.nil_append, expandSegs]
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.length_cons, List.replicate_succ, expandSegs,
        List.map_cons, ih]
  | .keep :: s, dom, h => by
    match dom, h with
    | c :: dom, h =>
      simp only [segsWidth, Seg.width, List.length_cons] at h
      simp only [List.cons_append, expandSegs]
      rw [expandSegs_append idR ws s dom (by omega)]
    | [], h => simp [segsWidth, Seg.width] at h
  | .cone b :: s, dom, h => by
    simp only [segsWidth, Seg.width] at h
    simp only [List.cons_append, expandSegs]
    rw [List.drop_append_of_le_length (by omega),
      expandSegs_append idR ws s _ (by simp only [List.length_drop]; omega)]

theorem sparseToDense_append (idR : R) {dom ws : List (Cospan R)} {cones : List (Cone R)}
    {bs : List (ConeBody R)} (h : sparseToDense idR dom cones = some bs) :
    sparseToDense idR (dom ++ ws) cones = some (bs ++ ws.map (idBody idR)) := by
  unfold sparseToDense at h ⊢
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_append, segsOf_append ws.length cones 0 dom.length s hs]
  simp only [Option.map_some]
  rw [expandSegs_append idR ws s dom (by have := segsOf_width hs; omega)]

theorem bodiesMap_append (t : Nat) (a b : List (ConeBody R)) :
    bodiesMap t (a ++ b) = bodiesMap t a ++ bodiesMap (t + a.length) b := by
  induction a generalizing t with
  | nil => simp [bodiesMap]
  | cons x a ih =>
    simp only [List.cons_append, bodiesMap, ih, List.append_assoc, List.length_cons]
    congr 3; omega

theorem bodiesMap_idBody (idR : R) (t : Nat) (ws : List (Cospan R)) :
    bodiesMap t (ws.map (idBody idR)) = List.range' t ws.length := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, bodiesMap, idBody, 
      ih, List.length_cons, List.range'_succ]
    rfl

theorem flatMap_source_idBody (idR : R) (ws : List (Cospan R)) :
    (ws.map (idBody idR)).flatMap ConeBody.source = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, idBody, ih]; rfl

theorem flatMap_sing_idBody (idR : R) (ws : List (Cospan R)) :
    (ws.map (idBody idR)).flatMap ConeBody.sing = List.replicate ws.length idR := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, idBody, ih]; rfl

end Segs

end Diagram.Typing
