module

public import Diagram.Internal.Eval.SegsWhisk

/-!
# Diagram.Internal.Eval.Model4H — 4-events on 3-slices of cospan steps (PLAN §7.1 K1, `n = 4`)

4-diagrams whose 3-slices are lists of cospan steps (`Eval.MergeSeg`, read by `resolve3H`):
3-generators, contractions, merge cospans and interchangers. This generalises `Eval.Model4`, whose
3-slices are lists of 3-generator events.

* `Bd4H`, `bd4H?`: the declared boundary of a 4-generator: the heights of the source 2-diagram of
  its source, its two sides as typed lists of steps (by `resolve3H`) with a common end, every step
  of which can be shifted (`MStep.ShiftOK`).
* `BlkAt`: the heights `H` have the source heights of a generator at `j` heights and `k` letters,
  `H = pre ++ shiftH k hs ++ post` with `|pre| = j`, and the word below them is `U' w V'` with
  `|U'| = k`. The block heights are exactly the shifted heights: no other event shares a height
  with the generator's events.
* A **4-event** `(p, j, k, i)` on a list of steps `L` from heights `H` replaces the steps of `L`
  from position `p` that are the source steps of `i` shifted by `(j, k)` by its target steps,
  shifted likewise (`ev4HAt`, `ev4HApplyAt`). The heights at position `p` have the source heights
  of `i` at `(j, k)`, and the list after the 4-event is typed (a decidable check: shifted steps
  are not shown to stay typed). Its code is `ev4Code`, as in dimension 4 with 3-events.
* `steps3Apply_append`, `steps3OK_append`, `ev4HAt.apply_tgt`: a 4-event does not change the
  heights at the end of the 3-slice.
* `Gens3S.evalSteps_append`: the composition law for lists of steps, up to transports.
* `Gens2S.ctx₄`: a 4-cell in the context of `ctx₃`.
* `Gens4H`, `Gens3S.evalEv4HAt`, `Gens4H.evalEv4H`, `Gens4H.evalSeq4H`: the value of a 4-event is
  its generator in context (`Gens2S.ctx₄`), whiskered by the values of the steps before and after
  it; its source and target are the values of the two lists of steps, by the whiskering law for
  steps (`Gens3S.evalSteps_whisk`) and the composition law.
* `Model4H`: the relations of dimensions 1–4 as equations, and 5-dimensional declarations as
  equations between the values of the resolutions of their sides into 4-events.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## Boundaries and 4-events -/

section Bdry4H

variable (P : CheckedPres)

/-- The declared boundary of a 4-generator whose sides are lists of steps: the source word `w`
from `a` to `b`, the heights `hs` of the source 2-diagram, and its two sides as typed lists of
steps `L` and `L'` from `hs`, with a common end, every step of which can be shifted. -/
structure Bd4H where
  /-- The start point of the source word. -/
  a : Nat
  /-- The end point of the source word. -/
  b : Nat
  /-- The source word. -/
  w : Word
  /-- The heights of the source 2-diagram. -/
  hs : List (List Event)
  /-- The steps of the source 3-diagram. -/
  L : List MStep
  /-- The steps of the target 3-diagram. -/
  L' : List MStep
  ok : seqOK P a b w (flat hs)
  okL : Steps3OK P a b w hs L
  okL' : Steps3OK P a b w hs L'
  tgt : steps3Apply P hs L' = steps3Apply P hs L
  sh : ∀ s ∈ L, s.ShiftOK P
  sh' : ∀ s ∈ L', s.ShiftOK P

/-- Read the declared boundary of a 4-generator: its source 2-diagram into heights, and its
sides into steps. -/
def bd4H? (i : Nat) : Option (Bd4H P) :=
  match bd4 P .cell i with
  | some (S, T) =>
    match wEnd P S.src.src.src.gen.id S.src.src.cospans with
    | some b =>
      match resolveH P S.src.src.src.gen.id b S.src.src.cospans S.src.cospans with
      | some hs =>
        match h₁ : resolve3H P S.src.src.src.gen.id b S.src.src.cospans hs S.cospans,
          h₂ : resolve3H P S.src.src.src.gen.id b S.src.src.cospans hs T.cospans with
        | some L, some L' =>
          if ht : steps3Apply P hs L' = steps3Apply P hs L ∧ (∀ s ∈ L, s.ShiftOK P) ∧
              (∀ s ∈ L', s.ShiftOK P) then
            some ⟨S.src.src.src.gen.id, b, S.src.src.cospans, hs, L, L',
              (resolve3H_sound P h₁).1, (resolve3H_sound P h₁).2.1, (resolve3H_sound P h₂).2.1,
              ht.1, ht.2.1, ht.2.2⟩
          else none
        | _, _ => none
      | none => none
    | none => none
  | none => none

/-- **The heights `H` have the source heights of `d` at `j` heights and `k` letters**: they are
`pre ++ shiftH k d.hs ++ post` with `|pre| = j`, and the word below them is `U' d.w V'` with
`|U'| = k`. -/
def BlkAt (d : Bd4H P) (a b : Nat) (w : Word) (H : List (List Event)) (j k : Nat) : Prop :=
  j + d.hs.length ≤ H.length ∧ (H.drop j).take d.hs.length = shiftH k d.hs ∧
    k + d.w.length ≤ (seqApply P w (flat (H.take j))).length ∧
    ((seqApply P w (flat (H.take j))).drop k).take d.w.length = d.w ∧
    wEnd P a ((seqApply P w (flat (H.take j))).take k) = some d.a ∧
    wEnd P d.b ((seqApply P w (flat (H.take j))).drop (k + d.w.length)) = some b

instance (d : Bd4H P) (a b : Nat) (w : Word) (H : List (List Event)) (j k : Nat) :
    Decidable (BlkAt P d a b w H j k) := by
  unfold BlkAt; infer_instance

/-- The list of steps after a 4-event with boundary `d`. -/
def ev4HApplyAt (d : Bd4H P) (L : List MStep) (e : Ev4) : List MStep :=
  L.take e.1 ++ (d.L'.map (MStep.shift e.2.1 e.2.2.1) ++ L.drop (e.1 + d.L.length))

/-- Is the 4-event `e` with boundary `d` typed on the list of steps `L` from the heights `H` (on
`w`, from `a` to `b`)? The steps of `L` from position `p` are the source steps of `d`, shifted by
`(j, k)`; the heights they start from have the source heights of `d` at `(j, k)`; and the list of
steps after the 4-event is typed. -/
def ev4HAt (d : Bd4H P) (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep)
    (e : Ev4) : Prop :=
  seqOK P a b w (flat H) ∧ Steps3OK P a b w H L ∧ e.1 ≤ L.length ∧
    (L.drop e.1).take d.L.length = d.L.map (MStep.shift e.2.1 e.2.2.1) ∧
    BlkAt P d a b w (steps3Apply P H (L.take e.1)) e.2.1 e.2.2.1 ∧
    Steps3OK P a b w H (ev4HApplyAt P d L e)

instance (d : Bd4H P) (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) (e : Ev4) :
    Decidable (ev4HAt P d a b w H L e) := by
  unfold ev4HAt; infer_instance

/-- Is the 4-event `e` typed on the list of steps `L` from `H`? -/
def ev4HOK (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) (e : Ev4) : Prop :=
  ∃ d, bd4H? P e.2.2.2 = some d ∧ ev4HAt P d a b w H L e

instance (a b : Nat) (w : Word) (H : List (List Event)) (L : List MStep) (e : Ev4) :
    Decidable (ev4HOK P a b w H L e) :=
  match hd : bd4H? P e.2.2.2 with
  | some d =>
    if h : ev4HAt P d a b w H L e then isTrue ⟨d, hd, h⟩
    else isFalse (by
      rintro ⟨d', hd', h'⟩
      rw [hd] at hd'
      cases hd'
      exact h h')
  | none => isFalse (by rintro ⟨d', hd', -⟩; rw [hd] at hd'; cases hd')

/-- The list of steps after a 4-event. -/
def ev4HApply (L : List MStep) (e : Ev4) : List MStep :=
  match bd4H? P e.2.2.2 with
  | some d => ev4HApplyAt P d L e
  | none => L

/-- Is the list of 4-events typed from the list of steps `L` from `H`? -/
def seq4HOK (a b : Nat) (w : Word) (H : List (List Event)) : List MStep → List Ev4 → Prop
  | _, [] => True
  | L, e :: M => ev4HOK P a b w H L e ∧ seq4HOK a b w H (ev4HApply P L e) M

instance (a b : Nat) (w : Word) (H : List (List Event)) :
    (L : List MStep) → (M : List Ev4) → Decidable (seq4HOK P a b w H L M)
  | _, [] => isTrue trivial
  | L, e :: M =>
    have := ev4HOK P a b w H L e
    have : Decidable (seq4HOK P a b w H (ev4HApply P L e) M) :=
      instDecidableSeq4HOK _ _ _ _ _ _
    inferInstanceAs (Decidable (_ ∧ _))

/-- The list of steps after a list of 4-events. -/
def seq4HApply : List MStep → List Ev4 → List MStep
  | L, [] => L
  | L, e :: M => seq4HApply (ev4HApply P L e) M

end Bdry4H

/-! ## Typing -/

section Typing

variable {P : CheckedPres} {a b : Nat} {w : Word}

theorem steps3Apply_append : (H : List (List Event)) → (A C : List MStep) →
    steps3Apply P H (A ++ C) = steps3Apply P (steps3Apply P H A) C
  | _, [], _ => rfl
  | H, s :: A, C => steps3Apply_append (s.next P H) A C

theorem steps3OK_append : (H : List (List Event)) → (A C : List MStep) →
    (Steps3OK P a b w H (A ++ C) ↔ Steps3OK P a b w H A ∧ Steps3OK P a b w (steps3Apply P H A) C)
  | _, [], _ => by simp [Steps3OK, steps3Apply]
  | H, s :: A, C => by
    simp only [List.cons_append, Steps3OK, steps3Apply, steps3OK_append (s.next P H) A C,
      and_assoc]

variable {d : Bd4H P} {H : List (List Event)} {L : List MStep} {e : Ev4}

theorem ev4HOK.at (h : ev4HOK P a b w H L e) (hd : bd4H? P e.2.2.2 = some d) :
    ev4HAt P d a b w H L e := by
  obtain ⟨d', hd', h'⟩ := h
  rw [hd] at hd'
  cases hd'
  exact h'

theorem ev4HApply_eq (hd : bd4H? P e.2.2.2 = some d) : ev4HApply P L e = ev4HApplyAt P d L e := by
  unfold ev4HApply; rw [hd]

section At

variable (h : ev4HAt P d a b w H L e)
include h

theorem ev4HAt.len : e.1 + d.L.length ≤ L.length := by
  have h4 := congrArg List.length h.2.2.2.1
  simp only [List.length_take, List.length_drop, List.length_map] at h4
  have := h.2.2.1
  omega

/-- The list of steps in three parts. -/
theorem ev4HAt.split :
    L = L.take e.1 ++ (d.L.map (MStep.shift e.2.1 e.2.2.1) ++ L.drop (e.1 + d.L.length)) := by
  rw [← h.2.2.2.1, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- The steps before the 4-event are typed. -/
theorem ev4HAt.hA : Steps3OK P a b w H (L.take e.1) := by
  have hL := h.2.1
  rw [h.split, steps3OK_append] at hL
  exact hL.1

/-- The source steps at the 4-event are typed. -/
theorem ev4HAt.hB : Steps3OK P a b w (steps3Apply P H (L.take e.1))
    (d.L.map (MStep.shift e.2.1 e.2.2.1)) := by
  have hL := h.2.1
  rw [h.split, steps3OK_append, steps3OK_append] at hL
  exact hL.2.1

/-- The steps after the 4-event are typed. -/
theorem ev4HAt.hC : Steps3OK P a b w (steps3Apply P (steps3Apply P H (L.take e.1))
    (d.L.map (MStep.shift e.2.1 e.2.2.1))) (L.drop (e.1 + d.L.length)) := by
  have hL := h.2.1
  rw [h.split, steps3OK_append, steps3OK_append] at hL
  exact hL.2.2

/-- The target steps at the 4-event are typed. -/
theorem ev4HAt.hB' : Steps3OK P a b w (steps3Apply P H (L.take e.1))
    (d.L'.map (MStep.shift e.2.1 e.2.2.1)) := by
  have hL := h.2.2.2.2.2
  rw [ev4HApplyAt, steps3OK_append, steps3OK_append] at hL
  exact hL.2.1

/-- The steps after the 4-event, from the end of its target steps, are typed. -/
theorem ev4HAt.hC' : Steps3OK P a b w (steps3Apply P (steps3Apply P H (L.take e.1))
    (d.L'.map (MStep.shift e.2.1 e.2.2.1))) (L.drop (e.1 + d.L.length)) := by
  have hL := h.2.2.2.2.2
  rw [ev4HApplyAt, steps3OK_append, steps3OK_append] at hL
  exact hL.2.2

theorem ev4HAt.e1ok : seqOK P a b w (flat (steps3Apply P H (L.take e.1))) :=
  h.hA.apply_ok h.1

theorem ev4HAt.e1tgt : seqApply P w (flat (steps3Apply P H (L.take e.1))) =
    seqApply P w (flat H) :=
  h.hA.apply_tgt

/-- The heights below the block of the 4-event. -/
abbrev ev4HAt.pre (_ : ev4HAt P d a b w H L e) : List (List Event) :=
  (steps3Apply P H (L.take e.1)).take e.2.1

/-- The heights above the block of the 4-event. -/
abbrev ev4HAt.post (_ : ev4HAt P d a b w H L e) : List (List Event) :=
  (steps3Apply P H (L.take e.1)).drop (e.2.1 + d.hs.length)

/-- The word below the block, left of it. -/
abbrev ev4HAt.U (_ : ev4HAt P d a b w H L e) : Word :=
  (seqApply P w (flat ((steps3Apply P H (L.take e.1)).take e.2.1))).take e.2.2.1

/-- The word below the block, right of it. -/
abbrev ev4HAt.V (_ : ev4HAt P d a b w H L e) : Word :=
  (seqApply P w (flat ((steps3Apply P H (L.take e.1)).take e.2.1))).drop (e.2.2.1 + d.w.length)

/-- The heights at the 4-event, in three parts. -/
theorem ev4HAt.blk_split :
    steps3Apply P H (L.take e.1) = h.pre ++ shiftH e.2.2.1 d.hs ++ h.post := by
  have hb := h.2.2.2.2.1.2.1
  conv_lhs => rw [← List.take_append_drop e.2.1 (steps3Apply P H (L.take e.1)),
    ← List.take_append_drop d.hs.length ((steps3Apply P H (L.take e.1)).drop e.2.1)]
  rw [hb, List.drop_drop, List.append_assoc]

theorem ev4HAt.pre_len : h.pre.length = e.2.1 := by
  have hb := h.2.2.2.2.1.1
  simp only [List.length_take]; omega

theorem ev4HAt.U_len : h.U.length = e.2.2.1 := by
  have hb := h.2.2.2.2.1.2.2.1
  simp only [List.length_take]; omega

/-- The word below the block, in three parts. -/
theorem ev4HAt.word : seqApply P w (flat h.pre) = h.U ++ d.w ++ h.V := by
  have hb := h.2.2.2.2.1
  conv_lhs => rw [← List.take_append_drop e.2.2.1 (seqApply P w (flat h.pre)),
    ← List.take_append_drop d.w.length ((seqApply P w (flat h.pre)).drop e.2.2.1)]
  rw [hb.2.2.2.1, List.drop_drop, List.append_assoc]

theorem ev4HAt.hU : wEnd P a h.U = some d.a := h.2.2.2.2.1.2.2.2.2.1

theorem ev4HAt.hV : wEnd P d.b h.V = some b := h.2.2.2.2.1.2.2.2.2.2

/-- The events at the 4-event, in three parts. -/
theorem ev4HAt.flat_blk : flat (steps3Apply P H (L.take e.1)) =
    flat h.pre ++ (shiftEvs h.U.length (flat d.hs) ++ flat h.post) := by
  rw [h.blk_split, flat_block, h.U_len]

theorem ev4HAt.hpre : seqOK P a b w (flat h.pre) := by
  have := h.e1ok
  rw [h.flat_blk] at this
  exact ((seqOK_append P).mp this).1

theorem ev4HAt.mid_word : seqApply P (seqApply P w (flat h.pre)) (shiftEvs h.U.length (flat d.hs)) =
    h.U ++ seqApply P d.w (flat d.hs) ++ h.V :=
  seqApply_shift_of h.word rfl d.ok

theorem ev4HAt.hpost : seqOK P a b (h.U ++ seqApply P d.w (flat d.hs) ++ h.V) (flat h.post) := by
  have := h.e1ok
  rw [h.flat_blk] at this
  have h2 := ((seqOK_append P).mp ((seqOK_append P).mp this).2).2
  rw [h.mid_word] at h2
  exact h2

theorem ev4HAt.hFp {F : Word} (hF : seqApply P w (flat H) = F) :
    seqApply P (h.U ++ seqApply P d.w (flat d.hs) ++ h.V) (flat h.post) = F := by
  rw [← hF, ← h.e1tgt, h.flat_blk, seqApply_append, seqApply_append, h.mid_word]

/-- Shifted steps of the generator at the 4-event end at the shifted heights. -/
theorem ev4HAt.blk_steps {L₀ : List MStep} (h₀ : Steps3OK P d.a d.b d.w d.hs L₀)
    (hsh : ∀ s ∈ L₀, s.ShiftOK P) :
    steps3Apply P (steps3Apply P H (L.take e.1)) (L₀.map (MStep.shift e.2.1 e.2.2.1)) =
      h.pre ++ shiftH e.2.2.1 (steps3Apply P d.hs L₀) ++ h.post := by
  have := steps3Apply_shift (pre := h.pre) (post := h.post) (k := e.2.2.1) hsh h₀
  rw [h.pre_len] at this
  conv_lhs => rw [h.blk_split]
  exact this

/-- The target steps at the 4-event end where its source steps end. -/
theorem ev4HAt.blk_tgt :
    steps3Apply P (steps3Apply P H (L.take e.1)) (d.L'.map (MStep.shift e.2.1 e.2.2.1)) =
      steps3Apply P (steps3Apply P H (L.take e.1)) (d.L.map (MStep.shift e.2.1 e.2.2.1)) := by
  rw [h.blk_steps d.okL' d.sh', h.blk_steps d.okL d.sh, d.tgt]

/-- **A 4-event does not change the heights at the end of the 3-slice.** -/
theorem ev4HAt.apply_tgt : steps3Apply P H (ev4HApplyAt P d L e) = steps3Apply P H L := by
  conv_rhs => rw [h.split]
  simp only [ev4HApplyAt, steps3Apply_append, h.blk_tgt]

theorem ev4HAt.apply_ok : Steps3OK P a b w H (ev4HApplyAt P d L e) := h.2.2.2.2.2

theorem ev4HAt.hHb : steps3Apply P H (L.take e.1) = h.pre ++ shiftH h.U.length d.hs ++ h.post := by
  rw [h.U_len]; exact h.blk_split

theorem ev4HAt.hLb (L₀ : List MStep) : L₀.map (MStep.shift e.2.1 e.2.2.1) =
    L₀.map (MStep.shift h.pre.length h.U.length) := by
  rw [h.pre_len, h.U_len]

end At

theorem ev4HOK.ok (h : ev4HOK P a b w H L e) : Steps3OK P a b w H L := by
  obtain ⟨d, -, h⟩ := h; exact h.2.1

theorem ev4HOK.apply_ok (h : ev4HOK P a b w H L e) : Steps3OK P a b w H (ev4HApply P L e) := by
  obtain ⟨d, hd, h⟩ := h; rw [ev4HApply_eq hd]; exact h.apply_ok

theorem ev4HOK.apply_tgt (h : ev4HOK P a b w H L e) :
    steps3Apply P H (ev4HApply P L e) = steps3Apply P H L := by
  obtain ⟨d, hd, h⟩ := h; rw [ev4HApply_eq hd]; exact h.apply_tgt

theorem seq4HOK.apply_ok : {L : List MStep} → {M : List Ev4} → Steps3OK P a b w H L →
    seq4HOK P a b w H L M → Steps3OK P a b w H (seq4HApply P L M)
  | _, [], hL, _ => hL
  | L, e :: M, _, h => seq4HOK.apply_ok (L := ev4HApply P L e) (M := M) h.1.apply_ok h.2

theorem seq4HOK.apply_tgt : {L : List MStep} → {M : List Ev4} → seq4HOK P a b w H L M →
    steps3Apply P H (seq4HApply P L M) = steps3Apply P H L
  | _, [], _ => rfl
  | L, e :: M, h => (seq4HOK.apply_tgt (L := ev4HApply P L e) (M := M) h.2).trans h.1.apply_tgt

end Typing

/-! ## Values -/

namespace EqConj

variable {C : Type*} [Category C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}

theorem src (h : EqConj f g) : X = X' := h.elim fun p _ => p

theorem tgt (h : EqConj f g) : Y' = Y := by obtain ⟨-, q, -⟩ := h; exact q

theorem eq (h : EqConj f g) : f = eqToHom h.src ≫ g ≫ eqToHom h.tgt := by
  obtain ⟨p, q, e⟩ := h; exact e

theorem comp_eqToHom {Z : C} (f : X ⟶ Y) (p : Y = Z) : EqConj (f ≫ eqToHom p) f :=
  ⟨rfl, p, by simp⟩

end EqConj

section Conj4

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B] {a b : B} {S Z : a ⟶ b}

/-- A 4-cell between 3-cells, transported along equalities up to transports with the same ends. -/
def conj₄ {X Y X' Y' : S ⟶ Z} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'} (h : EqConj f g)
    (h' : EqConj f' g') (α : g ⟶ g') : f ⟶ f' :=
  eqToHom h.eq ≫ (eqToHom h.src ◁ (α ▷ eqToHom h.tgt)) ≫ eqToHom h'.eq.symm

end Conj4

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B) {a b x y : Nat} {w s U V Z F : Word} {E₁ E₂ : List Event}
  (hE₁ : seqOK P a b w E₁) (hU : wEnd P a U = some x) (hV : wEnd P y V = some b)
  (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y) (hW : seqApply P w E₁ = U ++ s ++ V)
  (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)

/-- **A 4-cell in context**, the context of `ctx₃`. -/
def ctx₄ {φ ψ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} {Θ Φ : φ ⟶ ψ} (α : Θ ⟶ Φ) :
    G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF Θ ⟶ G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF Φ :=
  cx₄ (G.evalSeq a b w E₁ hE₁) (G.ctx_e1 hE₁ hU hV hs hW) (G.ctx_e2 hU hV hZ hE₂)
    (G.evalSeqTo a b _ F E₂ hE₂ hF) α

end Gens2S

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S P B) {a b : Nat} {w F : Word}

/-! ### Lists of steps -/

theorem evalSteps_congrL {hs : List (List Event)} (hE : seqOK P a b w (flat hs))
    (hF : seqApply P w (flat hs) = F) {L L' : List MStep} (e : L = L')
    (h : Steps3OK P a b w hs L) (h' : Steps3OK P a b w hs L') :
    EqConj (G.evalSteps hs hE hF L h) (G.evalSteps hs hE hF L' h') := by
  subst e; exact EqConj.refl _

theorem evalSteps_congrH {hs hs' : List (List Event)} (e : hs = hs')
    (hE : seqOK P a b w (flat hs)) (hE' : seqOK P a b w (flat hs'))
    (hF : seqApply P w (flat hs) = F) (hF' : seqApply P w (flat hs') = F) (L : List MStep)
    (h : Steps3OK P a b w hs L) (h' : Steps3OK P a b w hs' L) :
    EqConj (G.evalSteps hs hE hF L h) (G.evalSteps hs' hE' hF' L h') := by
  subst e; exact EqConj.refl _

/-- **The composition law for lists of steps**, up to transports. -/
theorem evalSteps_append : (hs : List (List Event)) → (hE : seqOK P a b w (flat hs)) →
    (hF : seqApply P w (flat hs) = F) → (A C : List MStep) →
    (h : Steps3OK P a b w hs (A ++ C)) → (hA : Steps3OK P a b w hs A) →
    (hC : Steps3OK P a b w (steps3Apply P hs A) C) →
    EqConj (G.evalSteps hs hE hF (A ++ C) h)
      (G.evalSteps hs hE hF A hA ≫
        G.evalSteps (steps3Apply P hs A) (hA.apply_ok hE) (hA.apply_tgt.trans hF) C hC)
  | _, _, _, [], _, _, _, _ => EqConj.of_eq (Category.id_comp _).symm
  | hs, _, hF, s :: A, C, h, hA, hC =>
    (EqConj.comp (EqConj.refl (G.mstepVal s h.1.1 hF))
      (evalSteps_append (s.next P hs) h.1.1.next_ok (h.1.1.next_tgt.trans hF) A C h.2 hA.2
        hC)).trans (EqConj.of_eq (Category.assoc _ _ _).symm)

/-! ### The value of a 4-event -/

variable {d : Bd4H P} {H : List (List Event)} {L : List MStep} {e : Ev4}
  (h : ev4HAt P d a b w H L e) (hF : seqApply P w (flat H) = F)

/-- The context of a 4-event, applied to a 3-cell between 2-cells of the source word of its
generator. -/
def blk4H {φ ψ : G.evalW d.a d.w d.b (seqOK.src_end P d.ok) ⟶
      G.evalW d.a (seqApply P d.w (flat d.hs)) d.b (seqOK.tgt_end P d.ok)} (Γ : φ ⟶ ψ) :=
  G.toGens2S.ctx₃ h.hpre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word h.hpost
    (h.hFp hF) Γ

/-- The context of a 4-event, applied to a 4-cell. -/
def blk4H₄ {φ ψ : G.evalW d.a d.w d.b (seqOK.src_end P d.ok) ⟶
      G.evalW d.a (seqApply P d.w (flat d.hs)) d.b (seqOK.tgt_end P d.ok)} {Γ Γ' : φ ⟶ ψ}
    (α : Γ ⟶ Γ') : G.blk4H h hF Γ ⟶ G.blk4H h hF Γ' :=
  G.toGens2S.ctx₄ h.hpre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word h.hpost
    (h.hFp hF) α

/-- The shifted source steps of a 4-event have the value of its source steps in context. -/
theorem ev4H_blk : EqConj (G.evalSteps (steps3Apply P H (L.take e.1)) h.e1ok (h.e1tgt.trans hF)
      (d.L.map (MStep.shift e.2.1 e.2.2.1)) h.hB) (G.blk4H h hF (G.evalSteps d.hs d.ok rfl d.L d.okL)) :=
  G.evalSteps_whisk h.hU h.hV h.hpre h.word (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.hpost
    (h.hFp hF) d.L d.sh d.ok rfl d.okL h.hHb _ (h.hLb _) h.e1ok (h.e1tgt.trans hF) h.hB

/-- The shifted target steps of a 4-event have the value of its target steps in context. -/
theorem ev4H_blk' : EqConj (G.evalSteps (steps3Apply P H (L.take e.1)) h.e1ok (h.e1tgt.trans hF)
      (d.L'.map (MStep.shift e.2.1 e.2.2.1)) h.hB')
      (G.blk4H h hF (G.evalSteps d.hs d.ok rfl d.L' d.okL')) :=
  G.evalSteps_whisk h.hU h.hV h.hpre h.word (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.hpost
    (h.hFp hF) d.L' d.sh' d.ok rfl d.okL' h.hHb _ (h.hLb _) h.e1ok (h.e1tgt.trans hF) h.hB'

/-- The value of the steps of a 4-event: the steps before it, its source steps, the steps
after it. -/
theorem ev4H_src : EqConj (G.evalSteps H h.1 hF L h.2.1)
    (G.evalSteps H h.1 hF (L.take e.1) h.hA ≫
      G.evalSteps (steps3Apply P H (L.take e.1)) h.e1ok (h.e1tgt.trans hF)
        (d.L.map (MStep.shift e.2.1 e.2.2.1)) h.hB ≫
      G.evalSteps _ (h.hB.apply_ok h.e1ok) (h.hB.apply_tgt.trans (h.e1tgt.trans hF))
        (L.drop (e.1 + d.L.length)) h.hC) := by
  have hRest := (steps3OK_append _ _ _).mpr ⟨h.hB, h.hC⟩
  exact (G.evalSteps_congrL h.1 hF h.split h.2.1 (h.split ▸ h.2.1)).trans
    ((G.evalSteps_append H h.1 hF _ _ _ h.hA hRest).trans (EqConj.comp (EqConj.refl _)
      (G.evalSteps_append _ h.e1ok (h.e1tgt.trans hF) _ _ hRest h.hB h.hC)))

/-- The value of the steps after a 4-event: the steps before it, its target steps, the steps
after it. -/
theorem ev4H_tgt : EqConj (G.evalSteps H h.1 hF (ev4HApplyAt P d L e) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat h.apply_tgt) (h.apply_ok.apply_ok h.1)
        (h.2.1.apply_ok h.1) (h.apply_ok.apply_tgt.trans hF) (h.2.1.apply_tgt.trans hF)))
    (G.evalSteps H h.1 hF (L.take e.1) h.hA ≫
      G.evalSteps (steps3Apply P H (L.take e.1)) h.e1ok (h.e1tgt.trans hF)
        (d.L'.map (MStep.shift e.2.1 e.2.2.1)) h.hB' ≫
      G.evalSteps _ (h.hB'.apply_ok h.e1ok) (h.hB'.apply_tgt.trans (h.e1tgt.trans hF))
        (L.drop (e.1 + d.L.length)) h.hC') := by
  have hRest := (steps3OK_append _ _ _).mpr ⟨h.hB', h.hC'⟩
  exact (EqConj.comp_eqToHom _ _).trans
    ((G.evalSteps_append H h.1 hF _ _ h.apply_ok h.hA hRest).trans (EqConj.comp (EqConj.refl _)
      (G.evalSteps_append _ h.e1ok (h.e1tgt.trans hF) _ _ hRest h.hB' h.hC')))

/-- The value of a 4-event with boundary `d`, given the value `α` of its generator: the generator
in context (`blk4H₄`), whiskered by the values of the steps before and after it. -/
noncomputable def evalEv4HAt (α : G.evalSteps d.hs d.ok rfl d.L d.okL ⟶
      G.evalSteps d.hs d.ok rfl d.L' d.okL' ≫
        eqToHom (G.evalSeqTo_congr (congrArg flat d.tgt) _ _ _ _)) :
    G.evalSteps H h.1 hF L h.2.1 ⟶ G.evalSteps H h.1 hF (ev4HApplyAt P d L e) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat h.apply_tgt) (h.apply_ok.apply_ok h.1)
        (h.2.1.apply_ok h.1) (h.apply_ok.apply_tgt.trans hF) (h.2.1.apply_tgt.trans hF)) :=
  have wB := G.ev4H_blk h hF
  have i := (G.ev4H_src h hF).trans (EqConj.comp (EqConj.refl _)
    (EqConj.comp (EqConj.of_eq wB.eq) (EqConj.refl _)))
  have ii := (G.ev4H_tgt h hF).trans (EqConj.comp (EqConj.refl _)
    (EqConj.comp ((G.ev4H_blk' h hF).trans ((EqConj.comp_eqToHom _ _).symm.trans
      ((EqConj.of_eq (Gens2S.ctx₃_comp_eqToHom _ _ _ _ _ _ _ _ _ _ _).symm).trans
        (EqConj.eqToHom_left wB.src _ wB.tgt).symm)))
      (G.evalSteps_congrH h.blk_tgt _ _ _ _ _ _ _)))
  conj₄ i ii (G.evalSteps H h.1 hF (L.take e.1) h.hA ◁
    ((eqToHom wB.src ◁ (G.blk4H₄ h hF α ▷ eqToHom wB.tgt)) ▷
      G.evalSteps _ (h.hB.apply_ok h.e1ok) (h.hB.apply_tgt.trans (h.e1tgt.trans hF))
        (L.drop (e.1 + d.L.length)) h.hC))

end Gens3S

/-! ## Generators and models -/

/-- Points and 1-, 2-, 3- and 4-generators in a Gray-enriched sesquicategory with the
interchanger: each 4-generator whose sides are lists of steps is a 4-cell between the values of
the lists of steps of its declared boundary. -/
structure Gens4H (P : CheckedPres) (B : Type u) [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    [GraySesquiI.{w₄, w₃, w₂, v} B] extends Gens3S P B where
  /-- Interpretation of 4-generators on their declared boundary. -/
  hom4H : (i : Nat) → (d : Bd4H P) → bd4H? P i = some d →
    (toGens3S.evalSteps d.hs d.ok rfl d.L d.okL ⟶
      toGens3S.evalSteps d.hs d.ok rfl d.L' d.okL' ≫
        eqToHom (toGens2S.evalSeqTo_congr (congrArg flat d.tgt) _ _ _ _))

namespace Gens4H

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens4H P B) {a b : Nat} {w F : Word}
  {H : List (List Event)}

/-- Lists of steps that are equal have equal values, up to the transport to a common end. -/
theorem evalSteps_comp_congr (hE : seqOK P a b w (flat H)) (hF : seqApply P w (flat H) = F)
    {L L' : List MStep} (hL : L = L') (h : Steps3OK P a b w H L) (h' : Steps3OK P a b w H L')
    {Y : G.evalW a w b hE.src_end ⟶ G.evalW a F b (by rw [← hF]; exact hE.tgt_end)}
    (p : G.evalSeqTo a b w F (flat (steps3Apply P H L)) (h.apply_ok hE) (h.apply_tgt.trans hF) = Y)
    (p' : G.evalSeqTo a b w F (flat (steps3Apply P H L')) (h'.apply_ok hE)
      (h'.apply_tgt.trans hF) = Y) :
    G.evalSteps H hE hF L h ≫ eqToHom p = G.evalSteps H hE hF L' h' ≫ eqToHom p' := by
  subst hL; rfl

/-- The value of a typed 4-event: its generator in context. -/
noncomputable def evalEv4H (hE : seqOK P a b w (flat H)) {L : List MStep} {e : Ev4}
    (h : ev4HOK P a b w H L e) (hF : seqApply P w (flat H) = F) :
    G.evalSteps H hE hF L h.ok ⟶ G.evalSteps H hE hF (ev4HApply P L e) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat h.apply_tgt) (h.apply_ok.apply_ok hE)
        (h.ok.apply_ok hE) (h.apply_ok.apply_tgt.trans hF) (h.ok.apply_tgt.trans hF)) :=
  match hd : bd4H? P e.2.2.2 with
  | some d =>
    G.evalEv4HAt (h.at hd) hF (G.hom4H e.2.2.2 d hd) ≫
      eqToHom (G.evalSteps_comp_congr _ _ (ev4HApply_eq hd).symm _ _ _ _)
  | none => absurd h (by rintro ⟨d, hd', -⟩; rw [hd] at hd'; cases hd')

/-- The value of a typed list of 4-events: the vertical composite of their values. -/
noncomputable def evalSeq4H (hE : seqOK P a b w (flat H)) (hF : seqApply P w (flat H) = F) :
    (L : List MStep) → (hL : Steps3OK P a b w H L) → (M : List Ev4) →
    (h : seq4HOK P a b w H L M) →
    (G.evalSteps H hE hF L hL ⟶ G.evalSteps H hE hF (seq4HApply P L M) (seq4HOK.apply_ok hL h) ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat (seq4HOK.apply_tgt h))
        ((seq4HOK.apply_ok hL h).apply_ok hE) (hL.apply_ok hE)
        ((seq4HOK.apply_ok hL h).apply_tgt.trans hF) (hL.apply_tgt.trans hF)))
  | _, _, [], _ => eqToHom (comp_eqToHom_self _ _)
  | L, _, e :: M, h =>
    G.evalEv4H hE h.1 hF ≫ (evalSeq4H hE hF (ev4HApply P L e) h.1.apply_ok M h.2 ▷ eqToHom _) ≫
      eqToHom (comp_eqToHom_eqToHom _ _ _ _)

end Gens4H

/-- A model in dimension 4 for 4-diagrams whose 3-slices are lists of steps: a Gray-enriched
sesquicategory with the interchanger and the generators of `P` (`Gens4H`), the relations of
dimensions 1–4 as equations, and 5-dimensional declarations as equations between 4-cells.
4-relations and 5-dimensional declarations are stated on the resolutions of their sides into
steps and 4-events, from the same heights of the source. -/
structure Model4H (P : CheckedPres) (B : Type u) [Category.{v} B]
    [GraySesqui.{w₄, w₃, w₂, v} B] [GraySesquiI.{w₄, w₃, w₂, v} B] extends Gens4H P B where
  /-- 1-relations are equalities of points. -/
  rel1 : ∀ i a b, bd1 P .relation i = some (a, b) → obj a = obj b
  /-- 2-relations are equalities of composites. -/
  rel2 : ∀ i (s t : Diag 1), bd2 P .relation i = some (s, t) → ∀ a b
    (hs : wEnd P a s.cospans = some b) (ht : wEnd P a t.cospans = some b), s.src.gen.id = a →
    toGens1.evalW a s.cospans b hs = toGens1.evalW a t.cospans b ht
  /-- 3-relations are equalities of 2-cells. -/
  rel3 : ∀ i (s t : Diag 2), bd3 P .relation i = some (s, t) → ∀ a b (hs hs' : List (List Event))
    (h : seqOK P a b s.src.cospans (flat hs)) (h' : seqOK P a b s.src.cospans (flat hs')),
    s.src.src.gen.id = a → heightsCode P hs = some s.cospans → heightsCode P hs' = some t.cospans →
    (hw : seqApply P s.src.cospans (flat hs') = seqApply P s.src.cospans (flat hs)) →
    toGens2S.evalSeqTo a b _ _ (flat hs) h rfl = toGens2S.evalSeqTo a b _ _ (flat hs') h' hw
  /-- 4-relations are equalities of 3-cells, for every resolution of their sides into steps. -/
  rel4 : ∀ i (S T : Diag 3), bd4 P .relation i = some (S, T) → ∀ a b (hs : List (List Event))
    (L L' : List MStep) (hE : seqOK P a b S.src.src.cospans (flat hs))
    (h : Steps3OK P a b _ hs L) (h' : Steps3OK P a b _ hs L'),
    S.src.src.src.gen.id = a → heightsCode P hs = some S.src.cospans →
    steps3Code P L = some S.cospans → steps3Code P L' = some T.cospans →
    (hL : steps3Apply P hs L' = steps3Apply P hs L) →
    toGens3S.evalSteps hs hE rfl L h =
      toGens3S.evalSteps hs hE rfl L' h' ≫
        eqToHom (toGens2S.evalSeqTo_congr (congrArg flat hL) _ _ _ _)
  /-- 5-cells and 5-relations are equalities of 4-cells, for every resolution of their sides
  into 4-events. -/
  eq5 : ∀ k i (S T : Diag 4), bd5 P k i = some (S, T) → ∀ a b (hs : List (List Event))
    (L : List MStep) (M M' : List Ev4) (hE : seqOK P a b S.src.src.src.cospans (flat hs))
    (hL : Steps3OK P a b _ hs L) (h : seq4HOK P a b _ hs L M)
    (h' : seq4HOK P a b _ hs L M'), S.src.src.src.src.gen.id = a →
    heightsCode P hs = some S.src.src.cospans → steps3Code P L = some S.src.cospans →
    seq4Code P M = some S.cospans → seq4Code P M' = some T.cospans →
    (hM : seq4HApply P L M = seq4HApply P L M') →
    toGens4H.evalSeq4H hE rfl L hL M h ≫
        eqToHom (toGens4H.evalSteps_comp_congr _ _ hM _ _ _ _) =
      toGens4H.evalSeq4H hE rfl L hL M' h'

end Diagram.Internal.Eval
