module

public import Diagram.Typing.CheckWhisker

/-!
# Diagram.Typing.Embed — embeddings of 1-diagrams

An embedding of a 1-diagram `p` into a 1-diagram `t` (`embeddings sig 1 p t`) is a position
`i`: the cospans of `t` from `i` on are those of `p`, and the slice of `t` at `i` is the source
of `p` (`mem_embeddings1`). So `t = A · p · B` (`split_of_embeddings1`), with `A` and `B` checked
when `t` is (`check_prefix`, `check_suffix`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

theorem flatMapM_loop_mem {α β : Type} {f : α → Except CoreError (List β)} :
    ∀ (as : List α) (bs : List (List β)) {res : List β},
      List.flatMapM.loop f as bs = .ok res → ∀ x ∈ res,
        (∃ l ∈ bs, x ∈ l) ∨ ∃ a ∈ as, ∃ ys, f a = .ok ys ∧ x ∈ ys
  | [], bs, res, h, x, hx => by
    simp only [List.flatMapM.loop, pure, Except.pure, Except.ok.injEq] at h
    subst h
    left
    simpa using hx
  | a :: as, bs, res, h, x, hx => by
    simp only [List.flatMapM.loop] at h
    obtain ⟨ys, hys, h⟩ := bind_ok.mp h
    rcases flatMapM_loop_mem as (ys :: bs) h x hx with ⟨l, hl, hxl⟩ | ⟨a', ha', ys', h', hx'⟩
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact .inr ⟨a, by simp, l, hys, hxl⟩
      · exact .inl ⟨l, hl, hxl⟩
    · exact .inr ⟨a', by simp [ha'], ys', h', hx'⟩

theorem flatMapM_mem {α β : Type} {f : α → Except CoreError (List β)} {as : List α}
    {res : List β} (h : as.flatMapM f = .ok res) {x : β} (hx : x ∈ res) :
    ∃ a ∈ as, ∃ ys, f a = .ok ys ∧ x ∈ ys := by
  rcases flatMapM_loop_mem as [] h x hx with ⟨l, hl, -⟩ | h
  · simp at hl
  · exact h

variable {sig : Signature}

/-- **Embeddings of 1-diagrams** are positions where the pattern's cospans occur, starting at
the slice that is the pattern's source. -/
theorem mem_embeddings1 {p t : Diag 1} {es : List (List Nat)}
    (h : embeddings sig 1 p t = .ok es) {emb : List Nat} (hm : emb ∈ es) :
    ∃ i, emb = [i] ∧ ∃ sl, slicesAux (ops sig 0) t.src t.cospans = .ok sl ∧
      nthE 1 sl (2 * i) = .ok p.src ∧ i + p.cospans.length ≤ t.cospans.length ∧
      (t.cospans.drop i).take p.cospans.length = p.cospans := by
  unfold embeddings at h
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hm
  rename_i hk
  obtain ⟨i, hi, ys, hys, hm⟩ := flatMapM_mem h hm
  obtain ⟨r, hr, hys⟩ := bind_ok.mp hys
  obtain ⟨inner, hinner, hys⟩ := bind_ok.mp hys
  simp only [embeddings, pure, Except.pure, Except.ok.injEq] at hinner hys
  subst hinner hys
  rw [List.mem_filterMap] at hm
  obtain ⟨es', hes', hm⟩ := hm
  have hes'' : es' = [] ∧ p.src = r := by
    split at hes'
    · simp only [List.mem_singleton] at hes'; exact ⟨hes', by assumption⟩
    · simp at hes'
  obtain ⟨rfl, hpr⟩ := hes''
  split at hm
  · rename_i htk
    simp only [Option.some.injEq] at hm
    subst hm
    refine ⟨i, rfl, sl, hsl, by rw [hpr]; exact hr, ?_, ?_⟩
    · simp only [List.mem_range] at hi; omega
    · rw [htk]
      exact List.map_id' _
  · simp at hm

/-- **An embedded 1-diagram splits its target** as `A · p · B`. -/
theorem split_of_embeddings1 {p t : Diag 1} {es : List (List Nat)}
    (h : embeddings sig 1 p t = .ok es) {emb : List Nat} (hm : emb ∈ es) :
    ∃ A B : Diag 1, emb = [A.cospans.length] ∧
      t = Diag.mk A.src (A.cospans ++ p.cospans ++ B.cospans) ∧
      A.tgt sig = .ok p.src ∧ p.tgt sig = .ok B.src := by
  let _ := instInhabitedDiag 0
  obtain ⟨i, rfl, sl, hsl, hr, hle, htk⟩ := mem_embeddings1 h hm
  refine ⟨Diag.mk t.src (t.cospans.take i),
    Diag.mk (sl.getD (2 * (i + p.cospans.length)) default) (t.cospans.drop (i + p.cospans.length)),
    ?_, ?_, ?_, ?_⟩
  · show [i] = [(t.cospans.take i).length]
    rw [List.length_take]; congr 1; omega
  · show t = Diag.mk t.src (t.cospans.take i ++ p.cospans ++ t.cospans.drop (i + p.cospans.length))
    have e : t.cospans = t.cospans.take i ++ p.cospans ++ t.cospans.drop (i + p.cospans.length) := by
      conv_lhs => rw [← List.take_append_drop i t.cospans,
        ← List.take_append_drop p.cospans.length (t.cospans.drop i)]
      rw [htk, List.drop_drop, List.append_assoc]
    rw [← e]
    rfl
  · rw [Diag.tgt_eq_walkEnd]
    show walkEnd (ops sig 0) t.src (t.cospans.take i) = _
    rw [walkEnd_take hsl i (by omega), nthE_getD hr]
  · rw [Diag.tgt_eq_walkEnd]
    show _ = Except.ok (sl.getD (2 * (i + p.cospans.length)) default)
    have e := walkEnd_take hsl (i + p.cospans.length) hle
    rw [List.take_add, walkEnd_append, walkEnd_take hsl i (by omega), nthE_getD hr, htk] at e
    simpa [bind, Except.bind] using e

/-- A prefix of a checked code is checked. -/
theorem check_prefix {n : Nat} {r : Diag n} {a b : List (Cospan (Rew n))}
    (h : (Diag.mk r (a ++ b)).check sig = .ok ()) : (Diag.mk r a).check sig = .ok () :=
  (checkD_split (o := ops sig n) (fwdSound_ops sig n) h).1

/-- A suffix of a checked code is checked, from where the prefix ends. -/
theorem check_suffix {n : Nat} {r r' : Diag n} {a b : List (Cospan (Rew n))}
    (h : (Diag.mk r (a ++ b)).check sig = .ok ()) (he : (Diag.mk r a).tgt sig = .ok r') :
    (Diag.mk r' b).check sig = .ok () := by
  obtain ⟨-, r'', h1, h2⟩ := checkD_split (o := ops sig n) (fwdSound_ops sig n) h
  rw [Diag.tgt_eq_walkEnd] at he
  have : r'' = r' := by
    have := h1.symm.trans he
    exact Except.ok.inj this
  subst this
  exact h2

end Diagram.Typing
