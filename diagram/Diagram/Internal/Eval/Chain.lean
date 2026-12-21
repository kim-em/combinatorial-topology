module

public import Diagram.Internal.Eval.Place
public import Diagram.Internal.Eval.Resolve

/-!
# Diagram.Internal.Eval.Chain — placed atomic cones are heights (PLAN §7.1 K1)

A cospan whose two legs are placed (`Placed`), with every pair of paired cones the atomic cone
of one 2-generator (`AtomPair`), is a height: the events read off its forward leg
(`readHeight`) have the cospan as their merged code (`heightCode`), they split the slice
(`Split`), and applied right to left they produce the next slice (`height_of_placed`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

theorem shiftEvs_shiftEvs (a b : Nat) (es : List Event) :
    shiftEvs a (shiftEvs b es) = shiftEvs (b + a) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih, Nat.add_assoc]

/-- Shifting the atomic cone `{k with index := 0}` to `n` puts `k` at `n`. -/
theorem shift_atomCone (k : Cone Rew0) (n : Nat) :
    Rew.shift 1 [n] (Rew.mk [{ k with index := 0 }] : Rew 1) =
      (Rew.mk [{ k with index := n }] : Rew 1) := by
  rcases k with ⟨i, ⟨src, tgt, reg, sing⟩⟩
  simp only [Rew.shift, Rew.mk, List.map_cons, List.map_nil, Nat.zero_add]
  congr
  · conv_rhs => rw [← List.map_id src]
    rfl
  · conv_rhs => rw [← List.map_id reg]
    rfl
  · conv_rhs => rw [← List.map_id sing]
    rfl

theorem mapM_readCone_cons (k : Cone Rew0) (F : List (Cone Rew0)) (e : Event)
    (es : List Event) (h1 : readCone k = some e) (h2 : F.mapM readCone = some es) :
    (k :: F).mapM readCone = some (e :: es) := by
  simp [h1, h2]

variable (P : CheckedPres)

/-- The forward cone `k` and the backward cone `kb` are the atomic cone of the 2-generator
`i`, and `k` reads as the event of `i` at its own index. -/
def AtomPair (k kb : Cone Rew0) (i : Nat) : Prop :=
  readCone k = some (k.index, i) ∧
    atom2 P i = some ⟨Rew.mk [{ k with index := 0 }], Rew.mk [{ kb with index := 0 }]⟩

theorem AtomPair.bdry (hA : AtomBdry P) {k kb : Cone Rew0} {i : Nat} (h : AtomPair P k kb i) :
    ∃ s t, bd2 P .cell i = some (s, t) ∧ k.body.source = s.cospans ∧ kb.body.source = t.cospans := by
  obtain ⟨s, t, k', kb', hst, hf, hb, -, -, hs, ht⟩ := hA i _ h.2
  simp only [Rew.mk] at hf hb
  cases List.singleton_inj.mp hf
  cases List.singleton_inj.mp hb
  exact ⟨s, t, hst, hs, ht⟩

/-- **Placed atomic cones form a height.** -/
theorem height_of_placed (hB : BdTyped P) (hA : AtomBdry P) (pt : Nat → Option Nat) :
    ∀ {pos posb : Nat} {w w' : Word} {F B : List (Cone Rew0)}, Placed pos posb w F B w' →
    ∀ {a b S T : Nat},
    (∀ (q : Nat) (k kb : Cone Rew0), F[q]? = some k → B[q]? = some kb → ∃ i, AtomPair P k kb i) →
    (∀ k ∈ F, ∀ i s t, readCone k = some (k.index, i) → bd2 P .cell i = some (s, t) →
      pt k.index = some s.src.gen.id) →
    (∀ n, pt (pos + n) = wEnd P a (w.take n)) → wEnd P a w = some b → posb + S = pos + T →
    ∃ es, F.mapM readCone = some (shiftEvs pos es) ∧
      heightAux P S T (shiftEvs pos es) = some (F, B) ∧ Split P a b w es ∧
      seqApply P w es.reverse = w'
  | pos, posb, w, _, _, _, .nil, a, b, S, T, _, _, _, hw, _ =>
    ⟨[], rfl, rfl, Split.nil hw, rfl⟩
  | pos, posb, _, _, _, _, @Placed.cons _ _ _ u v v' k kb F B hk hkb hpl, a, b, S, T,
      hc, hpt, hpos, hw, hST => by
    obtain ⟨i, hpair⟩ := hc 0 k kb rfl rfl
    obtain ⟨s, t, hst, hks, hkbs⟩ := AtomPair.bdry P hA hpair
    -- typing of the blocks
    rw [hks] at hw
    obtain ⟨x, hu, hrest⟩ : ∃ x, wEnd P a u = some x ∧ wEnd P x (s.cospans ++ v) = some b := by
      rw [List.append_assoc, wEnd_append] at hw
      rcases hx : wEnd P a u with _ | x
      · rw [hx] at hw; cases hw
      · rw [hx] at hw; exact ⟨x, rfl, hw⟩
    obtain ⟨y, hs, hv⟩ : ∃ y, wEnd P x s.cospans = some y ∧ wEnd P y v = some b := by
      rw [wEnd_append] at hrest
      rcases hy : wEnd P x s.cospans with _ | y
      · rw [hy] at hrest; cases hrest
      · rw [hy] at hrest; exact ⟨y, rfl, hrest⟩
    have hsx : s.src.gen.id = x := by
      have h1 := hpt k List.mem_cons_self i s t hpair.1 hst
      rw [hk, hpos u.length, List.append_assoc, List.take_left' rfl, hu] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨y', hs', ht⟩ := hB i s t hst
    -- the rest of the height
    have hpos' : ∀ n, pt (k.index + k.body.source.length + n) = wEnd P y (v.take n) := by
      intro n
      have e : (u ++ s.cospans ++ v).take (u.length + s.cospans.length + n) =
          u ++ s.cospans ++ v.take n := by
        simp only [List.append_assoc, List.take_append, List.length_append]
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        congr 3 <;> omega
      rw [hk, hks, Nat.add_assoc, Nat.add_assoc, hpos, hks, ← Nat.add_assoc, e,
        wEnd_append_of P _ (by rw [wEnd_append_of P _ hu]; exact hs)]
    obtain ⟨es, hr, hh, hS, happ⟩ := height_of_placed hB hA pt hpl (S := S + s.cospans.length)
      (T := T + t.cospans.length)
      (fun q k' kb' h1 h2 => hc (q + 1) k' kb' h1 h2)
      (fun k' hk' => hpt k' (List.mem_cons_of_mem _ hk')) hpos' hv (by rw [hk, hkb, hks, hkbs]; omega)
    have ey : y' = y := by
      rw [hsx, hs] at hs'
      exact (Option.some.inj hs').symm
    subst ey
    have ht' : wEnd P x t.cospans = some y' := by rw [← hsx]; exact ht
    refine ⟨(u.length, i) :: shiftEvs (u.length + s.cospans.length) es, ?_, ?_, ?_, ?_⟩
    · rw [shiftEvs_cons, shiftEvs_shiftEvs]
      have e1 : k.index + k.body.source.length = u.length + s.cospans.length + pos := by
        rw [hk, hks]; omega
      rw [e1] at hr
      rw [show (u.length, i).1 + pos = k.index by simp [hk]; omega]
      exact mapM_readCone_cons _ _ _ _ hpair.1 hr
    · rw [shiftEvs_cons, shiftEvs_shiftEvs]
      have e1 : k.index + k.body.source.length = u.length + s.cospans.length + pos := by
        rw [hk, hks]; omega
      rw [e1] at hh
      simp only [heightAux, hpair.2, hst, hh, Option.map_some, Option.some.injEq]
      have e2 : u.length + pos + T - S = kb.index := by omega
      rw [e2, show u.length + pos = k.index by omega]
      erw [shift_atomCone k k.index, shift_atomCone kb kb.index]
      rfl
    · rw [← hks]
      exact hks ▸ Split.cons hst hu hsx hs ht' hS
    · rw [hks]
      have hok := (Split.seqOK P hS).1
      have e1 := seqApply_whisker P (u := u ++ s.cospans) (v := []) hok
      simp only [List.append_nil, List.length_append] at e1
      rw [List.reverse_cons, ← shiftEvs_reverse, seqApply_append, e1, happ]
      show evApply P (u ++ s.cospans ++ v') (u.length, i) = _
      rw [evApply_split P hst, hkbs]

end Diagram.Internal.Eval
