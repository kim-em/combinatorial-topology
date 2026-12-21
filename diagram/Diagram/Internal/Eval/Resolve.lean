module

public import Diagram.Internal.Eval.Height
public import Diagram.Internal.Eval.GComp

/-!
# Diagram.Internal.Eval.Resolve — assembling the resolution of heights (PLAN §7.1 K1)

`resolveH` reads a 2-diagram height by height. This file shows when it succeeds. The
facts that come from local typing are hypotheses here.

* `BdTyped`, decided by `bdTypedB`: the declared boundaries of every 2-generator are typed
  words between the same points. `AtomBdry`, decided by `atomBdryB`: the atomic cone of every
  2-generator is one forward and one backward cone at offset `0` over its declared source and
  target. `Atom1Letter`, decided by `atom1LetterB`: the atomic cone of every 1-generator is the
  letter of its declared boundary. These are checks on the presentation, like `taggedB`.
* `Split a b w es`: the events `es` of a height sit left to right in `w` on disjoint blocks,
  each on its generator's declared source, at a point where that source starts, with typed
  words between the blocks. `Split.seqOK`: the height is then typed when it is applied right
  to left (`flat`), and `Split.seqApply` gives the word it produces.
* `HChain a b w cs`: every cospan of `cs`, from the slice `w`, reads as a height (`readHeight`)
  whose merged code is the cospan (`heightCode`) and which splits its slice. `resolveH_of_chain`:
  `resolveH` then succeeds, and it returns the heights read off the cospans.
* `Cell.resolveH?_isSome`: a checked 2-cell resolves if its cospans form an `HChain`.

**What is assumed.** That the cospans of a checked, locally typed 2-diagram with no weak unit
under a cone form an `HChain` is the resolution theorem. Its typing content consists of two K2
lemmas, requested and not yet on `main`: each forward cone with a unit-free source is the
atomic cone of its generator, moved to its offset, and the regular slices are typed words. The
geometric content is that the checker places each cone at its index in the slice. Weak units
under cones are a real boundary, not a missing lemma (`Tests/Internal/EvalResolve.lean`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

variable (P : CheckedPres)

/-! ## Checks on the presentation -/

/-- The declared boundaries of every 2-generator are typed words from the start point of the
source to a common end point. -/
def BdTyped : Prop :=
  ∀ i s t, bd2 P .cell i = some (s, t) →
    ∃ y, wEnd P s.src.gen.id s.cospans = some y ∧ wEnd P s.src.gen.id t.cospans = some y

/-- Decide `BdTyped` (declarations beyond the list have no boundary). -/
def bdTypedB : Bool :=
  (List.range P.pres.gens.length).all fun i =>
    match bd2 P .cell i with
    | some (s, t) =>
      match wEnd P s.src.gen.id s.cospans with
      | some y => decide (wEnd P s.src.gen.id t.cospans = some y)
      | none => false
    | none => true

theorem bdTyped_of_bdTypedB (h : bdTypedB P = true) : BdTyped P := by
  intro i s t hst
  by_cases hi : i < P.pres.gens.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hst] at this
    split at this
    · rename_i y hy
      exact ⟨y, hy, by simpa using this⟩
    · exact absurd this (by simp)
  · rw [bd2_none P (Nat.le_of_not_lt hi)] at hst
    exact absurd hst (by simp)

/-- The atomic cone of a 2-generator is one forward and one backward cone at offset `0`,
over its declared source and its declared target. -/
def AtomBdry : Prop :=
  ∀ i c, atom2 P i = some c → ∃ s t k kb, bd2 P .cell i = some (s, t) ∧
    (show List (Cone Rew0) from c.fwd) = [k] ∧ (show List (Cone Rew0) from c.bwd) = [kb] ∧
    k.index = 0 ∧ kb.index = 0 ∧ (show Word from k.body.source) = s.cospans ∧ (show Word from kb.body.source) = t.cospans

/-- The Boolean form of `AtomBdry` on one atomic cone. -/
def atomBdry1 (i : Nat) (c : Cospan (Rew 1)) : Bool :=
  match bd2 P .cell i, (show List (Cone Rew0) from c.fwd), (show List (Cone Rew0) from c.bwd) with
  | some (s, t), [k], [kb] =>
    decide (k.index = 0) && decide (kb.index = 0) && decide ((show Word from k.body.source) = s.cospans) &&
      decide ((show Word from kb.body.source) = t.cospans)
  | _, _, _ => false

theorem atomBdry1_sound {i : Nat} {c : Cospan (Rew 1)} (h : atomBdry1 P i c = true) :
    ∃ s t k kb, bd2 P .cell i = some (s, t) ∧
      (show List (Cone Rew0) from c.fwd) = [k] ∧ (show List (Cone Rew0) from c.bwd) = [kb] ∧
      k.index = 0 ∧ kb.index = 0 ∧ (show Word from k.body.source) = s.cospans ∧ (show Word from kb.body.source) = t.cospans := by
  unfold atomBdry1 at h
  split at h
  · rename_i s t k kb hst hf hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨s, t, k, kb, hst, hf, hb, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact absurd h (by simp)

/-- Decide `AtomBdry` (atomic cones beyond the list are absent). -/
def atomBdryB : Bool :=
  (List.range P.cones.length).all fun i =>
    match atom2 P i with
    | some c => atomBdry1 P i c
    | none => true

theorem atomBdry_of_atomBdryB (h : atomBdryB P = true) : AtomBdry P := by
  intro i c hc
  by_cases hi : i < P.cones.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hc] at this
    exact atomBdry1_sound P this
  · rw [atom2_none P (Nat.le_of_not_lt hi)] at hc
    exact absurd hc (by simp)

/-- The single cospan of the atomic cone of the 1-generator `i`. -/
def atom1 (i : Nat) : Option (Cospan (Rew 0)) :=
  match P.cones[i]? with
  | some (some d) =>
    match asDim 1 d with
    | some (d : Diag 1) =>
      match (show DiagN (Diag 0) (Rew 0) from d).cospans with
      | [c] => some c
      | _ => none
    | none => none
  | _ => none

/-- The atomic cone of every 1-generator is the letter of its declared boundary: a word slice
whose cospans are atomic 1-cones is a word of letters. -/
def Atom1Letter : Prop :=
  ∀ i c, atom1 P i = some c → ∃ a b, bd1 P .cell i = some (a, b) ∧ letter? P a c = some (.gen i b)

/-- Decide `Atom1Letter` (atomic cones beyond the list are absent). -/
def atom1LetterB : Bool :=
  (List.range P.cones.length).all fun i =>
    match atom1 P i, bd1 P .cell i with
    | some c, some (a, b) => decide (letter? P a c = some (.gen i b))
    | some _, none => false
    | none, _ => true

theorem atom1_none {i : Nat} (h : P.cones.length ≤ i) : atom1 P i = none := by
  simp [atom1, List.getElem?_eq_none h]

theorem atom1Letter_of_atom1LetterB (h : atom1LetterB P = true) : Atom1Letter P := by
  intro i c hc
  by_cases hi : i < P.cones.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rcases hb : bd1 P .cell i with _ | ⟨a, b⟩
    · simp [hc, hb] at this
    · simp only [hc, hb, decide_eq_true_eq] at this
      exact ⟨a, b, rfl, this⟩
  · rw [atom1_none P (Nat.le_of_not_lt hi)] at hc
    exact absurd hc (by simp)

/-! ## A height in its slice -/

/-- The events `es` of a height sit left to right on disjoint blocks of `w` (a word from `a`
to `b`). Each block is the declared source of its generator, starting at the start point of
that source. The words between the blocks are typed. Offsets are in `w`. -/
inductive Split : Nat → Nat → Word → List Event → Prop
  | nil {a b : Nat} {w : Word} : wEnd P a w = some b → Split a b w []
  | cons {a x y b i : Nat} {u w : Word} {s t : Diag 1} {es : List Event} :
      bd2 P .cell i = some (s, t) → wEnd P a u = some x → s.src.gen.id = x →
      wEnd P x s.cospans = some y → wEnd P x t.cospans = some y → Split y b w es →
      Split a b (u ++ s.cospans ++ w)
        ((u.length, i) :: shiftEvs (u.length + s.cospans.length) es)

/-- The cons case of `Split`, with the target typing from `BdTyped`. -/
theorem Split.cons' (hB : BdTyped P) {a x y b i : Nat} {u w : Word} {s t : Diag 1}
    {es : List Event} (hst : bd2 P .cell i = some (s, t)) (hu : wEnd P a u = some x)
    (hsx : s.src.gen.id = x) (hs : wEnd P x s.cospans = some y) (h : Split P y b w es) :
    Split P a b (u ++ s.cospans ++ w)
      ((u.length, i) :: shiftEvs (u.length + s.cospans.length) es) := by
  obtain ⟨y', hs', ht'⟩ := hB i s t hst
  rw [hsx, hs] at hs'
  obtain rfl := Option.some.inj hs'
  exact Split.cons hst hu hsx hs (by rw [← hsx]; exact ht') h

theorem shiftEvs_reverse (k : Nat) (es : List Event) :
    shiftEvs k es.reverse = (shiftEvs k es).reverse := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [shiftEvs_append, ih]

/-- **A split height is typed**, applied right to left, and it replaces each block by the
declared target of its generator. -/
theorem Split.seqOK {a b : Nat} {w : Word} {es : List Event} (h : Split P a b w es) :
    seqOK P a b w es.reverse ∧ wEnd P a (seqApply P w es.reverse) = some b := by
  induction h with
  | nil hw => exact ⟨hw, hw⟩
  | @cons a x y b i u w s t es hst hu hsx hs ht _ ih =>
    have hus : wEnd P a (u ++ s.cospans) = some y := by
      rw [wEnd_append_of P _ hu]; exact hs
    have h1 := seqOK_whisker P (u := u ++ s.cospans) (v := []) hus (rfl : wEnd P b [] = some b) ih.1
    have e1 := seqApply_whisker P (u := u ++ s.cospans) (v := []) ih.1
    simp only [List.append_nil, List.length_append] at h1 e1
    have hv := ih.2
    have hev := evOK_of_split P (v := seqApply P w es.reverse) hst hu hsx hs ht hv
    rw [List.reverse_cons, ← shiftEvs_reverse, seqApply_append, e1]
    refine ⟨(seqOK_append P).mpr ⟨h1, ?_⟩, ?_⟩
    · rw [e1]
      exact ⟨hev, hev.tgt_end⟩
    · exact hev.tgt_end

/-! ## Assembling the resolution -/

/-- The cospans `cs`, from the slice `w` to the slice `w'`, are heights: each reads as a list of
events whose merged code is the cospan and which splits the current slice. -/
inductive HChain : Nat → Nat → Word → List (Cospan (Rew 1)) → Word → Prop
  | nil {a b : Nat} {w : Word} : wEnd P a w = some b → HChain a b w [] w
  | cons {a b : Nat} {w w' : Word} {c : Cospan (Rew 1)} {cs : List (Cospan (Rew 1))}
      {es : List Event} : readHeight c = some es → heightCode P es = some c → Split P a b w es →
      HChain a b (seqApply P w es.reverse) cs w' → HChain a b w (c :: cs) w'

theorem HChain.src_end {a b : Nat} {w w' : Word} {cs : List (Cospan (Rew 1))}
    (h : HChain P a b w cs w') : wEnd P a w = some b := by
  induction h with
  | nil hw => exact hw
  | cons _ _ hS _ _ => exact seqOK.src_end P (Split.seqOK P hS).1

/-- A cospan that reads as a height with its own code decodes to it. -/
theorem decodeHeight_of {c : Cospan (Rew 1)} {es : List Event} (hr : readHeight c = some es)
    (hc : heightCode P es = some c) : decodeHeight P c = some es := by
  simp [decodeHeight, hr, hc]

/-- **Resolution from heights.** `resolveH` succeeds on an `HChain`. It returns one height per
cospan, and the heights, applied right to left, end at the last slice. -/
theorem resolveH_of_chain {a b : Nat} {w w' : Word} {cs : List (Cospan (Rew 1))}
    (h : HChain P a b w cs w') :
    ∃ hs, resolveH P a b w cs = some hs ∧ hs.length = cs.length ∧ seqApply P w (flat hs) = w' := by
  induction h with
  | nil hw => exact ⟨[], by simp [resolveH, hw], rfl, rfl⟩
  | @cons w w' c cs es hr hc hS _ ih =>
    obtain ⟨hs, hres, hlen, happ⟩ := ih
    refine ⟨es :: hs, ?_, by simp [hlen], ?_⟩
    · simp only [resolveH, decodeHeight_of P hr hc, (Split.seqOK P hS).1, ↓reduceIte, hres,
        Option.map_some]
    · rw [flat_cons, seqApply_append, happ]

/-- **A checked 2-cell resolves** if its cospans form an `HChain` from the word of its source
to the word of its target. -/
theorem Cell.resolveH?_isSome {s t : Diag 1} (c : Cell P 2 s t) {b : Nat}
    (h : HChain P s.src.gen.id b s.cospans c.code.cospans t.cospans) :
    (Cell.resolveH? c).isSome := by
  have hb := HChain.src_end P h
  obtain ⟨hs, hres, -, happ⟩ := resolveH_of_chain P h
  unfold Cell.resolveH?
  split
  · rename_i b' hb'
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    split
    · rename_i hs' hr'
      rw [hres] at hr'
      obtain rfl := Option.some.inj hr'
      simp [happ]
    · rename_i hr'
      rw [hres] at hr'
      exact absurd hr' (by simp)
  · rename_i hb'
    rw [hb] at hb'
    exact absurd hb' (by simp)

end Diagram.Internal.Eval
