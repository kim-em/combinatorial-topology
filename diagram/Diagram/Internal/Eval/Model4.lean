module

public import Diagram.Internal.Eval.Ev3Whisker
public import Diagram.Internal.Eval.Resolve3

/-!
# Diagram.Internal.Eval.Model4 — 4-events (PLAN §7.1 K1, `n = 4`)

4-diagrams whose 3-slices are lists of 3-generator events, as `Eval.Model3` reads 3-diagrams
whose 2-slices are event lists.

* `Bd4`, `bd4Ev?`: the declared boundary of a 4-generator: the heights of the source 2-diagram
  of its source (by `resolveH`), and its two sides as lists of 3-events (by `resolve3`), with a
  common end. `Bd4.blk`: the source 2-diagram as the boundary of an identity 3-generator, so
  that `ev3At` says where it sits in an event list.
* A **4-event** `(p, j, k, i)` applies the 4-generator `i` to a list of 3-events `L` on an event
  list `E`. It replaces the `|L₀|` 3-events of `L` from position `p` by the target 3-events
  `L₀'`, all shifted by `j` events and `k` letters (`ev4OK`, `ev4Apply`). The event list at
  position `p` has the source events of the generator at `(j, k)`. Its code is the atomic cospan
  of `i` shifted by `[p, j, k]` (`ev4Code`).
* `seq3OK_append`, `seq3Apply_append`, `ev4At.apply_ok`, `ev4At.apply_tgt`: a 4-event keeps the
  list typed and does not change the final event list.
* `Gens3S.evalSeq3_append`: the composition law for lists of 3-events.
* `cx₄`, `Gens3S.blk4`, `Gens3S.blk4₄`: 3- and 4-cells in the context of a 4-event.
  `Gens3S.ev4_src`, `Gens3S.ev4_tgt`: the value of the 3-events of a 4-event is the value of the
  3-events before it, then the source (target) of its generator in context
  (`Gens3S.evalSeq3_whisker`), then the 3-events after it.
* `Gens4`: values of 4-generators, as 4-cells between the values of their declared sides.
  `Gens3S.evalEv4At`, `Gens4.evalEv4`: the value of a 4-event, its generator in context,
  whiskered (`◁`, `▷` in the hom Gray categories) by the values of the 3-events before and after
  it. `Gens4.evalSeq4`: the value of a list of 4-events, their vertical composite.
* `Model4`: the relations of dimensions 1–4 as equations, and 5-dimensional declarations as
  equations between the values of the resolutions of their sides into 4-events.

Only generators are 3-events in the 3-slices here: interchanger steps and merge cospans of
3-slices need the interchanger of 2-cells along a 0-cell, which `GraySesqui` does not have.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

section Bdry4

variable (P : CheckedPres)

/-- The single cospan of the atomic cone of the 4-generator `i`. -/
def atom4 (i : Nat) : Option (Cospan (Rew 3)) :=
  match P.cones[i]? with
  | some (some d) =>
    match asDim 4 d with
    | some (d : Diag 4) =>
      match (show DiagN (Diag 3) (Rew 3) from d).cospans with
      | [c] => some c
      | _ => none
    | none => none
  | _ => none

/-- The declared boundary of a 4-generator: the source word `w` from `a` to `b`, the heights
`hs` of the source 2-diagram, and its two sides as typed lists of 3-events `L` and `L'` on the
events `flat hs`, with a common end. -/
structure Bd4 where
  /-- The start point of the source word. -/
  a : Nat
  /-- The end point of the source word. -/
  b : Nat
  /-- The source word. -/
  w : Word
  /-- The heights of the source 2-diagram. -/
  hs : List (List Event)
  /-- The 3-events of the source 3-diagram. -/
  L : List Ev3
  /-- The 3-events of the target 3-diagram. -/
  L' : List Ev3
  ok : seqOK P a b w (flat hs)
  okL : seq3OK P a b w (flat hs) L
  okL' : seq3OK P a b w (flat hs) L'
  tgt : seq3Apply P (flat hs) L' = seq3Apply P (flat hs) L
  /-- The events of each source height are left to right and disjoint. -/
  srt : ∀ h ∈ hs, HSorted P 0 h

/-- The events of the source 2-diagram of a 4-generator. -/
abbrev Bd4.E {P : CheckedPres} (d : Bd4 P) : List Event := flat d.hs

/-- The source 2-diagram of a 4-generator, as the boundary of an identity 3-generator. -/
def Bd4.blk {P : CheckedPres} (d : Bd4 P) : Bd3 P :=
  ⟨d.a, d.b, d.w, d.hs, d.hs, flat d.hs, flat d.hs, rfl, rfl, d.ok, d.ok, rfl, d.srt, d.srt⟩

/-- Read the declared boundary of a 4-generator: its source 2-diagram into heights, and its
sides into 3-events. -/
def bd4Ev? (i : Nat) : Option (Bd4 P) :=
  match bd4 P .cell i with
  | some (S, T) =>
    match wEnd P S.src.src.src.gen.id S.src.src.cospans with
    | some b =>
      match resolveH P S.src.src.src.gen.id b S.src.src.cospans S.src.cospans with
      | some hs =>
        match h₁ : resolve3 P S.src.src.src.gen.id b S.src.src.cospans (flat hs) S.cospans,
          h₂ : resolve3 P S.src.src.src.gen.id b S.src.src.cospans (flat hs) T.cospans with
        | some L, some L' =>
          if ht : seq3Apply P (flat hs) L' = seq3Apply P (flat hs) L ∧
              ∀ h ∈ hs, HSorted P 0 h then
            some ⟨S.src.src.src.gen.id, b, S.src.src.cospans, hs, L, L',
              (resolve3_sound P h₁).1, (resolve3_sound P h₁).2.1, (resolve3_sound P h₂).2.1,
              ht.1, ht.2⟩
          else none
        | _, _ => none
      | none => none
    | none => none
  | none => none

/-- `bd4Ev?` reads the declared boundary. -/
theorem bd4Ev?_spec {i : Nat} {d : Bd4 P} (h : bd4Ev? P i = some d) :
    ∃ S T, bd4 P .cell i = some (S, T) ∧ d.a = S.src.src.src.gen.id ∧ d.w = S.src.src.cospans ∧
      heightsCode P d.hs = some S.src.cospans ∧ seq3Code P d.L = some S.cospans ∧
      seq3Code P d.L' = some T.cospans := by
  unfold bd4Ev? at h
  split at h
  · rename_i S T hST
    split at h
    · split at h
      · rename_i hs h₀
        split at h
        · rename_i L L' h₁ h₂
          split_ifs at h with ht
          obtain rfl := Option.some.inj h
          exact ⟨S, T, hST, rfl, rfl, (resolveH_sound P h₀).2, (resolve3_sound P h₁).2.2,
            (resolve3_sound P h₂).2.2⟩
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A 4-event: the 4-generator `e.2.2.2` applied at 3-event position `e.1`, event offset
`e.2.1` and letter offset `e.2.2.1`. -/
abbrev Ev4 := Nat × Nat × Nat × Nat

/-- Is the 4-event `e` with boundary `d` typed on the list of 3-events `L` on `E` (on `w`, from
`a` to `b`)? The 3-events of `L` from position `p` are the source 3-events of `d`, shifted by
`(j, k)`, and the event list they act on has the source events of `d` at `(j, k)`. -/
def ev4At (d : Bd4 P) (a b : Nat) (w : Word) (E : List Event) (L : List Ev3) (e : Ev4) : Prop :=
  seqOK P a b w E ∧ seq3OK P a b w E L ∧ e.1 ≤ L.length ∧
    (L.drop e.1).take d.L.length = d.L.map (Ev3.shift e.2.1 e.2.2.1) ∧
    ev3At P d.blk a b w (seq3Apply P E (L.take e.1)) e.2

/-- Is the 4-event `e` typed on the list of 3-events `L` on `E`? -/
def ev4OK (a b : Nat) (w : Word) (E : List Event) (L : List Ev3) (e : Ev4) : Prop :=
  ∃ d, bd4Ev? P e.2.2.2 = some d ∧ ev4At P d a b w E L e

instance (d : Bd4 P) (a b : Nat) (w : Word) (E : List Event) (L : List Ev3) (e : Ev4) :
    Decidable (ev4At P d a b w E L e) := by
  unfold ev4At; infer_instance

instance (a b : Nat) (w : Word) (E : List Event) (L : List Ev3) (e : Ev4) :
    Decidable (ev4OK P a b w E L e) :=
  match hd : bd4Ev? P e.2.2.2 with
  | some d =>
    if h : ev4At P d a b w E L e then isTrue ⟨d, hd, h⟩
    else isFalse (by
      rintro ⟨d', hd', h'⟩
      rw [hd] at hd'
      cases hd'
      exact h h')
  | none => isFalse (by rintro ⟨d', hd', -⟩; rw [hd] at hd'; cases hd')

/-- The list of 3-events after a 4-event with boundary `d`. -/
def ev4ApplyAt (d : Bd4 P) (L : List Ev3) (e : Ev4) : List Ev3 :=
  L.take e.1 ++ (d.L'.map (Ev3.shift e.2.1 e.2.2.1) ++ L.drop (e.1 + d.L.length))

/-- The list of 3-events after a 4-event. -/
def ev4Apply (L : List Ev3) (e : Ev4) : List Ev3 :=
  match bd4Ev? P e.2.2.2 with
  | some d => ev4ApplyAt P d L e
  | none => L

/-- The code of a 4-event: the atomic cospan of its generator, shifted to its position. -/
def ev4Code (e : Ev4) : Option (Cospan (Rew 3)) :=
  (atom4 P e.2.2.2).map (Cospan.shift 3 [e.1, e.2.1, e.2.2.1])

/-- Is the list of 4-events typed from the list of 3-events `L` on `E`? -/
def seq4OK (a b : Nat) (w : Word) (E : List Event) : List Ev3 → List Ev4 → Prop
  | _, [] => True
  | L, e :: M => ev4OK P a b w E L e ∧ seq4OK a b w E (ev4Apply P L e) M

instance (a b : Nat) (w : Word) (E : List Event) :
    (L : List Ev3) → (M : List Ev4) → Decidable (seq4OK P a b w E L M)
  | _, [] => isTrue trivial
  | L, e :: M =>
    have := ev4OK P a b w E L e
    have : Decidable (seq4OK P a b w E (ev4Apply P L e) M) := instDecidableSeq4OK _ _ _ _ _ _
    inferInstanceAs (Decidable (_ ∧ _))

/-- The list of 3-events after a list of 4-events. -/
def seq4Apply : List Ev3 → List Ev4 → List Ev3
  | L, [] => L
  | L, e :: M => seq4Apply (ev4Apply P L e) M

/-- The code of a list of 4-events: the cospans of the 4-diagram it forms. -/
def seq4Code (M : List Ev4) : Option (List (Cospan (Rew 3))) := M.mapM (ev4Code P)

end Bdry4

section Typing4

variable {P : CheckedPres} {a b : Nat} {w : Word}

theorem seq3Apply_append : (E : List Event) → (A C : List Ev3) →
    seq3Apply P E (A ++ C) = seq3Apply P (seq3Apply P E A) C
  | _, [], _ => rfl
  | E, e :: A, C => seq3Apply_append (ev3Apply P E e) A C

theorem seq3OK_append : (E : List Event) → (A C : List Ev3) →
    (seq3OK P a b w E (A ++ C) ↔ seq3OK P a b w E A ∧ seq3OK P a b w (seq3Apply P E A) C)
  | _, [], _ => by simp [seq3OK, seq3Apply]
  | E, e :: A, C => by
    simp only [List.cons_append, seq3OK, seq3Apply, seq3OK_append (ev3Apply P E e) A C, and_assoc]

variable {d : Bd4 P} {E : List Event} {L : List Ev3} {e : Ev4}

theorem ev4OK.at (h : ev4OK P a b w E L e) (hd : bd4Ev? P e.2.2.2 = some d) :
    ev4At P d a b w E L e := by
  obtain ⟨d', hd', h'⟩ := h
  rw [hd] at hd'
  cases hd'
  exact h'

theorem ev4Apply_eq (hd : bd4Ev? P e.2.2.2 = some d) : ev4Apply P L e = ev4ApplyAt P d L e := by
  unfold ev4Apply; rw [hd]

variable (h : ev4At P d a b w E L e)
include h

theorem ev4At.len : e.1 + d.L.length ≤ L.length := by
  have h4 := congrArg List.length h.2.2.2.1
  simp only [List.length_take, List.length_drop, List.length_map] at h4
  have := h.2.2.1
  omega

/-- The list of 3-events in three parts. -/
theorem ev4At.split :
    L = L.take e.1 ++ (d.L.map (Ev3.shift e.2.1 e.2.2.1) ++ L.drop (e.1 + d.L.length)) := by
  rw [← h.2.2.2.1, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- The events at the 4-event, in three parts. -/
theorem ev4At.events : seq3Apply P E (L.take e.1) =
    (seq3Apply P E (L.take e.1)).take e.2.1 ++
      (shiftEvs ((seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).take e.2.2.1).length
        d.E ++ (seq3Apply P E (L.take e.1)).drop (e.2.1 + d.E.length)) := by
  rw [h.2.2.2.2.len]; exact h.2.2.2.2.split

/-- The source and target 3-events of the 4-event, at its position: shifted into the block of
the event list there. -/
theorem ev4At.blk {L₀ : List Ev3} (h₀ : seq3OK P d.a d.b d.w d.E L₀) :
    seq3OK P a b w (seq3Apply P E (L.take e.1)) (L₀.map (Ev3.shift e.2.1 e.2.2.1)) ∧
      seq3Apply P (seq3Apply P E (L.take e.1)) (L₀.map (Ev3.shift e.2.1 e.2.2.1)) =
        (seq3Apply P E (L.take e.1)).take e.2.1 ++
          (shiftEvs ((seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).take e.2.2.1).length
            (seq3Apply P d.E L₀) ++ (seq3Apply P E (L.take e.1)).drop (e.2.1 + d.E.length)) := by
  have hb := h.2.2.2.2
  have hj : ((seq3Apply P E (L.take e.1)).take e.2.1).length = e.2.1 := by
    simp only [List.length_take]; have := hb.2.1; omega
  have hpost := (hb.after _ d.ok) ▸ hb.post
  have key := seq3_whisker hb.word hb.hU hb.hV hb.pre d.ok h₀ hpost
  have hk := hb.len
  dsimp only [Bd4.blk] at key
  rw [← h.events, hj, hk] at key
  rw [hk]
  exact key

theorem ev4At.apply_tgt' : seq3Apply P (seq3Apply P E (L.take e.1))
    (d.L'.map (Ev3.shift e.2.1 e.2.2.1)) =
      seq3Apply P (seq3Apply P E (L.take e.1)) (d.L.map (Ev3.shift e.2.1 e.2.2.1)) := by
  rw [(h.blk d.okL').2, (h.blk d.okL).2, d.tgt]

/-- A typed 4-event gives a typed list of 3-events. -/
theorem ev4At.apply_ok : seq3OK P a b w E (ev4ApplyAt P d L e) := by
  have hL := h.2.1
  rw [h.split, seq3OK_append, seq3OK_append] at hL
  refine (seq3OK_append _ _ _).mpr ⟨hL.1, (seq3OK_append _ _ _).mpr ⟨(h.blk d.okL').1, ?_⟩⟩
  rw [h.apply_tgt']; exact hL.2.2

/-- A 4-event does not change the final event list. -/
theorem ev4At.apply_tgt : seq3Apply P E (ev4ApplyAt P d L e) = seq3Apply P E L := by
  conv_rhs => rw [h.split]
  simp only [ev4ApplyAt, seq3Apply_append, h.apply_tgt']

end Typing4

section Typing4'

variable {P : CheckedPres} {a b : Nat} {w : Word} {E : List Event} {L : List Ev3} {e : Ev4}

theorem ev4OK.ok (h : ev4OK P a b w E L e) : seq3OK P a b w E L := by
  obtain ⟨d, -, h⟩ := h; exact h.2.1

theorem ev4OK.apply_ok (h : ev4OK P a b w E L e) : seq3OK P a b w E (ev4Apply P L e) := by
  obtain ⟨d, hd, h⟩ := h; rw [ev4Apply_eq hd]; exact h.apply_ok

theorem ev4OK.apply_tgt (h : ev4OK P a b w E L e) : seq3Apply P E (ev4Apply P L e) = seq3Apply P E L := by
  obtain ⟨d, hd, h⟩ := h; rw [ev4Apply_eq hd]; exact h.apply_tgt

theorem seq4OK.apply_ok : {L : List Ev3} → {M : List Ev4} → seq3OK P a b w E L →
    seq4OK P a b w E L M → seq3OK P a b w E (seq4Apply P L M)
  | _, [], hL, _ => hL
  | L, e :: M, _, h => seq4OK.apply_ok (L := ev4Apply P L e) (M := M) h.1.apply_ok h.2

theorem seq4OK.apply_tgt : {L : List Ev3} → {M : List Ev4} → seq4OK P a b w E L M →
    seq3Apply P E (seq4Apply P L M) = seq3Apply P E L
  | _, [], _ => rfl
  | L, e :: M, h => (seq4OK.apply_tgt (L := ev4Apply P L e) (M := M) h.2).trans h.1.apply_tgt

end Typing4'

/-! ## Lists of 3-events -/

theorem reassoc_src {D : Type*} [Category D] {X0 X1 Y1 Y2 Z X2 X3 W1 W2 W3 : D} (Pre : X0 ⟶ X1)
    (K : Y1 ⟶ Y2) (Post : X2 ⟶ X3) (p p' : X1 = Y1) (q : Y2 = Z) (r0 : Z = X2) (q' : Y2 = X2)
    (r1 : X3 = W1) (r2 : W1 = W2) (r3 : W2 = W3) (r4 : X3 = W3) :
    (Pre ≫ (((eqToHom p ≫ K ≫ eqToHom q) ≫ eqToHom r0) ≫ Post ≫ eqToHom r1) ≫ eqToHom r2) ≫
        eqToHom r3 = Pre ≫ (eqToHom p' ≫ K ≫ eqToHom q') ≫ Post ≫ eqToHom r4 := by
  subst p q r0 r1 r2 r3; simp

theorem reassoc_tgt {D : Type*} [Category D] {X0 X1 Y1 Y2 Y2' X2 X3 W Z M N N1 N2 : D}
    (Pre : X0 ⟶ X1) (K : Y1 ⟶ Y2') (K' : Y1 ⟶ Y2) {t : Y2' = Y2} (hK : K' = K ≫ eqToHom t)
    (Post : X2 ⟶ X3) (p p' : X1 = Y1) (q' : Y2 = X2) (c : X3 = W) (q : Y2' = Z) (r0 : Z = M)
    (s0 : M = X2) (s1 : X3 = N) (r1 : N = N1) (r2 : N1 = N2) (r3 : N2 = W) :
    Pre ≫ (eqToHom p' ≫ K' ≫ eqToHom q') ≫ Post ≫ eqToHom c =
      (Pre ≫ (((eqToHom p ≫ K ≫ eqToHom q) ≫ eqToHom r0) ≫
        (eqToHom s0 ≫ Post ≫ eqToHom s1) ≫ eqToHom r1) ≫ eqToHom r2) ≫ eqToHom r3 := by
  subst hK; subst p t q r0 s0 s1 r1 r2 r3; simp

theorem comp_eqToHom_eqToHom {D : Type*} [Category D] {X Y Z W : D} (f : X ⟶ Y) (p : Y = Z)
    (q : Z = W) (r : Y = W) : (f ≫ eqToHom p) ≫ eqToHom q = f ≫ eqToHom r := by
  simp

theorem comp_eqToHom_self {D : Type*} [Category D] {X Y : D} (f : X ⟶ Y) (p : Y = Y) :
    f = f ≫ eqToHom p := by
  simp

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens3S P B) {a b : Nat} {w F : Word}

theorem evalSeq3_congrL {E : List Event} (hE : seqOK P a b w E) (hF : seqApply P w E = F)
    {L L' : List Ev3} (hL : L = L') (h : seq3OK P a b w E L) (h' : seq3OK P a b w E L') :
    G.evalSeq3 E hE hF L h = G.evalSeq3 E hE hF L' h' ≫
      eqToHom (G.evalSeqTo_congr (congrArg (seq3Apply P E) hL).symm _ _ _ _) := by
  subst hL; simp

theorem evalSeq3_congrE {E E' : List Event} (hEE : E = E') (hE : seqOK P a b w E)
    (hE' : seqOK P a b w E') (hF : seqApply P w E = F) (hF' : seqApply P w E' = F)
    (L : List Ev3) (h : seq3OK P a b w E L) (h' : seq3OK P a b w E' L) :
    G.evalSeq3 E hE hF L h = eqToHom (G.evalSeqTo_congr hEE _ _ _ _) ≫
      G.evalSeq3 E' hE' hF' L h' ≫
      eqToHom (G.evalSeqTo_congr (congrArg (seq3Apply P · L) hEE).symm _ _ _ _) := by
  subst hEE; simp

/-- Lists of 3-events that are equal have equal values, up to the transport to a common end. -/
theorem evalSeq3_comp_congr {E : List Event} {L L' : List Ev3} (hL : L = L') (hE : seqOK P a b w E)
    (hF : seqApply P w E = F) (h : seq3OK P a b w E L) (h' : seq3OK P a b w E L')
    {Y : G.evalW a w b hE.src_end ⟶ G.evalW a F b (by rw [← hF]; exact hE.tgt_end)}
    (p : G.evalSeqTo a b w F (seq3Apply P E L) (h.apply_ok hE) (h.apply_tgt.trans hF) = Y)
    (p' : G.evalSeqTo a b w F (seq3Apply P E L') (h'.apply_ok hE) (h'.apply_tgt.trans hF) = Y) :
    G.evalSeq3 E hE hF L h ≫ eqToHom p = G.evalSeq3 E hE hF L' h' ≫ eqToHom p' := by
  subst hL; rfl

/-- **The composition law for lists of 3-events.** -/
theorem evalSeq3_append : (E : List Event) → (hE : seqOK P a b w E) → (hF : seqApply P w E = F) →
    (A C : List Ev3) → (h : seq3OK P a b w E (A ++ C)) → (hA : seq3OK P a b w E A) →
    (hC : seq3OK P a b w (seq3Apply P E A) C) →
    G.evalSeq3 E hE hF (A ++ C) h = G.evalSeq3 E hE hF A hA ≫
      G.evalSeq3 (seq3Apply P E A) (hA.apply_ok hE) (hA.apply_tgt.trans hF) C hC ≫
      eqToHom (G.evalSeqTo_congr (seq3Apply_append E A C).symm _ _ _ _)
  | E, hE, hF, [], C, h, hA, hC => by
    change G.evalSeq3 E hE hF C h = 𝟙 _ ≫ G.evalSeq3 E hE hF C hC ≫ eqToHom _
    simp only [Category.id_comp]
    exact (comp_eqToHom_self _ _)
  | E, hE, hF, e :: A, C, h, hA, hC => by
    change G.evalEv3 h.1 hF ≫ G.evalSeq3 _ h.1.apply_ok (h.1.apply_tgt.trans hF) (A ++ C) h.2 =
      (G.evalEv3 hA.1 hF ≫ G.evalSeq3 _ hA.1.apply_ok (hA.1.apply_tgt.trans hF) A hA.2) ≫ _
    rw [evalSeq3_append _ _ _ A C h.2 hA.2 hC]
    exact (Category.assoc _ _ _).symm

end Gens3S

/-! ## 4-cells in context -/

section Cx4

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  {a x y b : B} {U : a ⟶ x} {V : y ⟶ b} {S Z : x ⟶ y} {W N N' F : a ⟶ b}

/-- **A 4-cell in context**: whiskered by the 1-cells `U` and `V`, then by the 2-cells `A` before
and `Bq` after, as `cx` for 3-cells. -/
def cx₄ (A : W ⟶ N) (e₁ : N = (U ≫ S) ≫ V) (e₂ : (U ≫ Z) ≫ V = N') (Bq : N' ⟶ F)
    {φ ψ : S ⟶ Z} {Θ Φ : φ ⟶ ψ} (α : Θ ⟶ Φ) : cx A e₁ e₂ Bq Θ ⟶ cx A e₁ e₂ Bq Φ :=
  A ⊲₃ ((eqToHom e₁ ⊲₃ ((U ⊴₄ α) ⊵₄ V ⊳₃ eqToHom e₂)) ⊳₃ Bq)

end Cx4

section Typing4''

variable {P : CheckedPres} {a b : Nat} {w : Word} {d : Bd4 P} {E : List Event} {L : List Ev3}
  {e : Ev4} (h : ev4At P d a b w E L e)
include h

/-- The 3-events before a 4-event are typed. -/
theorem ev4At.hA : seq3OK P a b w E (L.take e.1) := by
  have hL := h.2.1
  rw [h.split, seq3OK_append] at hL
  exact hL.1

/-- The 3-events after a 4-event are typed. -/
theorem ev4At.hC : seq3OK P a b w
    (seq3Apply P (seq3Apply P E (L.take e.1)) (d.L.map (Ev3.shift e.2.1 e.2.2.1)))
    (L.drop (e.1 + d.L.length)) := by
  have hL := h.2.1
  rw [h.split, seq3OK_append, seq3OK_append] at hL
  exact hL.2.2

theorem ev4At.e1ok : seqOK P a b w (seq3Apply P E (L.take e.1)) := h.hA.apply_ok h.1

theorem ev4At.e2ok : seqOK P a b w
    (seq3Apply P (seq3Apply P E (L.take e.1)) (d.L.map (Ev3.shift e.2.1 e.2.2.1))) :=
  (h.blk d.okL).1.apply_ok h.e1ok

theorem ev4At.hpost : seqOK P a b
    ((seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).take e.2.2.1 ++ seqApply P d.w d.E ++
      (seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).drop (e.2.2.1 + d.w.length))
    ((seq3Apply P E (L.take e.1)).drop (e.2.1 + d.E.length)) := by
  have h1 := (h.2.2.2.2.after _ d.ok) ▸ h.2.2.2.2.post
  exact h1

theorem ev4At.hF₂ {F : Word} (hF : seqApply P w E = F) : seqApply P
    ((seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).take e.2.2.1 ++ seqApply P d.w d.E ++
      (seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).drop (e.2.2.1 + d.w.length))
    ((seq3Apply P E (L.take e.1)).drop (e.2.1 + d.E.length)) = F := by
  have hb := h.2.2.2.2
  have ha := hb.after _ d.ok
  dsimp only [Bd4.blk] at ha
  rw [← ha, ← hF, ← h.hA.apply_tgt]
  conv_rhs => rw [hb.split]
  simp only [seqApply_append]
  rfl

theorem ev4At.hEnd : seq3Apply P
    (seq3Apply P (seq3Apply P E (L.take e.1)) (d.L.map (Ev3.shift e.2.1 e.2.2.1)))
    (L.drop (e.1 + d.L.length)) = seq3Apply P E L := by
  conv_rhs => rw [h.split]
  simp only [seq3Apply_append]

end Typing4''

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B) {a b x y : Nat} {w s U V Z F : Word} {E₁ E₂ : List Event}
  (hE₁ : seqOK P a b w E₁) (hU : wEnd P a U = some x) (hV : wEnd P y V = some b)
  (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y) (hW : seqApply P w E₁ = U ++ s ++ V)
  (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)

theorem ctx₃_eqToHom {φ ψ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (p : φ = ψ) :
    G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF (eqToHom p) = eqToHom (by rw [p]) :=
  cx_eqToHom _ _ _ _ _

theorem ctx₃_comp_eqToHom {φ ψ χ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (Θ : φ ⟶ ψ) (p : ψ = χ) :
    G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF (Θ ≫ eqToHom p) =
      G.ctx₃ hE₁ hU hV hs hZ hW hE₂ hF Θ ≫ eqToHom (by rw [p]) := by
  rw [ctx₃_comp, ctx₃_eqToHom]

end Gens2S

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens3S P B) {a b : Nat} {w F : Word} {d : Bd4 P} {E : List Event} {L : List Ev3}
  {e : Ev4} (h : ev4At P d a b w E L e) (hF : seqApply P w E = F)


/-- The 3-cells at a 4-event: a 3-cell `Γ` out of the source events of the generator, in the
context of the 4-event. -/
def blk4 (Γ : G.evalSeqTo d.a d.b d.w (seqApply P d.w d.E) d.E d.ok rfl ⟶
      G.evalSeqTo d.a d.b d.w (seqApply P d.w d.E) (seq3Apply P d.E d.L)
        (d.okL.apply_ok d.ok) d.okL.apply_tgt) :
    G.evalSeqTo a b w F (seq3Apply P E (L.take e.1)) h.e1ok (h.hA.apply_tgt.trans hF) ⟶
      G.evalSeqTo a b w F (seq3Apply P (seq3Apply P E (L.take e.1))
        (d.L.map (Ev3.shift e.2.1 e.2.2.1))) h.e2ok
        (((h.blk d.okL).1.apply_tgt).trans (h.hA.apply_tgt.trans hF)) :=
  have hb := h.2.2.2.2
  eqToHom ((G.evalSeqTo_congr h.events _ (h.events ▸ h.e1ok) _ (h.events ▸ (h.hA.apply_tgt.trans hF))).trans
      (G.evalSeqTo_ctx hb.pre hb.hU hb.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) hb.word
        h.hpost (h.hF₂ hF) d.ok rfl _ _)) ≫
    G.ctx₃ hb.pre hb.hU hb.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) hb.word h.hpost
      (h.hF₂ hF) Γ ≫
    eqToHom ((G.evalSeqTo_congr (h.blk d.okL).2 _ ((h.blk d.okL).2 ▸ h.e2ok) _
      ((h.blk d.okL).2 ▸ (((h.blk d.okL).1.apply_tgt).trans (h.hA.apply_tgt.trans hF)))).trans
      (G.evalSeqTo_ctx hb.pre hb.hU hb.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) hb.word
        h.hpost (h.hF₂ hF) (d.okL.apply_ok d.ok) d.okL.apply_tgt _ _)).symm

/-- A 4-cell between 3-cells at a 4-event, in its context. -/
def blk4₄ {Γ Γ' : G.evalSeqTo d.a d.b d.w (seqApply P d.w d.E) d.E d.ok rfl ⟶
      G.evalSeqTo d.a d.b d.w (seqApply P d.w d.E) (seq3Apply P d.E d.L)
        (d.okL.apply_ok d.ok) d.okL.apply_tgt} (α : Γ ⟶ Γ') :
    G.blk4 h hF Γ ⟶ G.blk4 h hF Γ' :=
  have hb := h.2.2.2.2
  (eqToHom _ ◁ (cx₄ (G.evalSeq a b w _ hb.pre) (G.ctx_e1 hb.pre hb.hU hb.hV (seqOK.src_end P d.ok) hb.word)
    (G.ctx_e2 hb.hU hb.hV (seqOK.tgt_end P d.ok) h.hpost)
    (G.evalSeqTo a b _ F _ h.hpost (h.hF₂ hF)) α ▷ eqToHom _) : _)

/-- The 3-cell of the 3-events of a 4-event, in three parts: before, at and after it. -/
theorem ev4_src : G.evalSeq3 E h.1 hF L h.2.1 =
    G.evalSeq3 E h.1 hF (L.take e.1) h.hA ≫
      (G.blk4 h hF (G.evalSeq3 d.E d.ok rfl d.L d.okL) ≫ (G.evalSeq3 _ h.e2ok _ _ h.hC ≫ eqToHom (G.evalSeqTo_congr h.hEnd _ _ _ _))) := by
  have hb := h.2.2.2.2
  have hj : ((seq3Apply P E (L.take e.1)).take e.2.1).length = e.2.1 := by
    simp only [List.length_take]; have := hb.2.1; omega
  have hk := hb.len
  have hRest : seq3OK P a b w (seq3Apply P E (L.take e.1))
      (d.L.map (Ev3.shift e.2.1 e.2.2.1) ++ L.drop (e.1 + d.L.length)) :=
    (seq3OK_append _ _ _).mpr ⟨(h.blk d.okL).1, h.hC⟩
  have hsh : d.L.map (Ev3.shift e.2.1 e.2.2.1) =
      d.L.map (Ev3.shift ((seq3Apply P E (L.take e.1)).take e.2.1).length
        ((seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).take e.2.2.1).length) := by
    rw [hj, hk]
  rw [G.evalSeq3_congrL h.1 hF h.split h.2.1 (h.split ▸ h.2.1),
    G.evalSeq3_append E h.1 hF (L.take e.1) _ _ h.hA hRest,
    G.evalSeq3_append _ h.e1ok _ _ _ hRest (h.blk d.okL).1 h.hC,
    G.evalSeq3_congrL h.e1ok _ hsh (h.blk d.okL).1 (hsh ▸ (h.blk d.okL).1)]
  obtain ⟨p, q, hw⟩ := G.evalSeq3_whisker hb.pre hb.word hb.hU hb.hV (seqOK.src_end P d.ok)
    (seqOK.tgt_end P d.ok) h.hpost (h.hF₂ hF) d.ok d.okL rfl h.events h.e1ok
    (hsh ▸ (h.blk d.okL).1) (h.hA.apply_tgt.trans hF)
  rw [hw]
  unfold blk4
  dsimp only
  apply reassoc_src

/-- The 3-cell of the 3-events after a 4-event, in three parts. -/
theorem ev4_tgt : G.evalSeq3 E h.1 hF (L.take e.1) h.hA ≫
      (G.blk4 h hF (G.evalSeq3 d.E d.ok rfl d.L' d.okL' ≫
        eqToHom (G.evalSeqTo_congr d.tgt _ _ _ _)) ≫ (G.evalSeq3 _ h.e2ok _ _ h.hC ≫ eqToHom (G.evalSeqTo_congr h.hEnd _ _ _ _))) =
    G.evalSeq3 E h.1 hF (ev4ApplyAt P d L e) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr h.apply_tgt (h.apply_ok.apply_ok h.1) (h.2.1.apply_ok h.1)
        (h.apply_ok.apply_tgt.trans hF) (h.2.1.apply_tgt.trans hF)) := by
  have hb := h.2.2.2.2
  have hj : ((seq3Apply P E (L.take e.1)).take e.2.1).length = e.2.1 := by
    simp only [List.length_take]; have := hb.2.1; omega
  have hk := hb.len
  have hC' := h.hC
  rw [← h.apply_tgt'] at hC'
  have hRest : seq3OK P a b w (seq3Apply P E (L.take e.1))
      (d.L'.map (Ev3.shift e.2.1 e.2.2.1) ++ L.drop (e.1 + d.L.length)) :=
    (seq3OK_append _ _ _).mpr ⟨(h.blk d.okL').1, hC'⟩
  have hsh : d.L'.map (Ev3.shift e.2.1 e.2.2.1) =
      d.L'.map (Ev3.shift ((seq3Apply P E (L.take e.1)).take e.2.1).length
        ((seqApply P w ((seq3Apply P E (L.take e.1)).take e.2.1)).take e.2.2.1).length) := by
    rw [hj, hk]
  have happ := G.evalSeq3_append E h.1 hF (L.take e.1) _ h.apply_ok h.hA hRest
  rw [show G.evalSeq3 E h.1 hF (ev4ApplyAt P d L e) h.apply_ok = _ from happ,
    G.evalSeq3_append _ h.e1ok _ _ _ hRest (h.blk d.okL').1 hC',
    G.evalSeq3_congrL h.e1ok _ hsh (h.blk d.okL').1 (hsh ▸ (h.blk d.okL').1),
    G.evalSeq3_congrE h.apply_tgt' ((h.blk d.okL').1.apply_ok h.e1ok) h.e2ok
      ((h.blk d.okL').1.apply_tgt.trans (h.hA.apply_tgt.trans hF))
      ((h.blk d.okL).1.apply_tgt.trans (h.hA.apply_tgt.trans hF)) _ hC' h.hC]
  obtain ⟨p, q, hw⟩ := G.evalSeq3_whisker hb.pre hb.word hb.hU hb.hV (seqOK.src_end P d.ok)
    (seqOK.tgt_end P d.ok) h.hpost (h.hF₂ hF) d.ok d.okL' rfl h.events h.e1ok
    (hsh ▸ (h.blk d.okL').1) (h.hA.apply_tgt.trans hF)
  rw [hw]
  unfold blk4
  dsimp only
  exact reassoc_tgt _ _ _ (Gens2S.ctx₃_comp_eqToHom _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _

/-- The value of a 4-event with boundary `d`, given the value `α` of its generator: the
generator in context, whiskered by the values of the 3-events before and after it. -/
def evalEv4At (α : G.evalSeq3 d.E d.ok rfl d.L d.okL ⟶
      G.evalSeq3 d.E d.ok rfl d.L' d.okL' ≫ eqToHom (G.evalSeqTo_congr d.tgt _ _ _ _)) :
    G.evalSeq3 E h.1 hF L h.2.1 ⟶ G.evalSeq3 E h.1 hF (ev4ApplyAt P d L e) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr h.apply_tgt (h.apply_ok.apply_ok h.1) (h.2.1.apply_ok h.1)
        (h.apply_ok.apply_tgt.trans hF) (h.2.1.apply_tgt.trans hF)) :=
  eqToHom (G.ev4_src h hF) ≫
    (G.evalSeq3 E h.1 hF (L.take e.1) h.hA ◁ (G.blk4₄ h hF α ▷ (G.evalSeq3 _ h.e2ok _ _ h.hC ≫ eqToHom (G.evalSeqTo_congr h.hEnd _ _ _ _)))) ≫
    eqToHom (G.ev4_tgt h hF)

end Gens3S

/-! ## Generators in dimension 4 -/

/-- The declared boundary 4-diagrams of a 5-dimensional declaration of kind `k`. -/
def bd5 (P : CheckedPres) (k : GenKind) (i : Nat) : Option (Diag 4 × Diag 4) :=
  match P.pres.gens[i]? with
  | some { kind := k', bdry := some ⟨4, s, t⟩, .. } => if k' = k then some (s, t) else none
  | _ => none

/-- Points and 1-, 2-, 3- and 4-generators in a Gray-enriched sesquicategory: each 4-generator
is a 4-cell between the values of the lists of 3-events of its declared boundary. -/
structure Gens4 (P : CheckedPres) (B : Type u) [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    extends Gens3S P B where
  /-- Interpretation of 4-generators on their declared boundary. -/
  hom4 : (i : Nat) → (d : Bd4 P) → bd4Ev? P i = some d →
    (toGens3S.evalSeq3 d.E d.ok rfl d.L d.okL ⟶
      toGens3S.evalSeq3 d.E d.ok rfl d.L' d.okL' ≫
        eqToHom (toGens2S.evalSeqTo_congr d.tgt _ _ _ _))

namespace Gens4

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens4 P B) {a b : Nat} {w F : Word} {E : List Event}

/-- The value of a typed 4-event: its generator in context. -/
def evalEv4 (hE : seqOK P a b w E) {L : List Ev3} {e : Ev4} (h : ev4OK P a b w E L e)
    (hF : seqApply P w E = F) :
    G.evalSeq3 E hE hF L h.ok ⟶ G.evalSeq3 E hE hF (ev4Apply P L e) h.apply_ok ≫
      eqToHom (G.evalSeqTo_congr h.apply_tgt (h.apply_ok.apply_ok hE) (h.ok.apply_ok hE)
        (h.apply_ok.apply_tgt.trans hF) (h.ok.apply_tgt.trans hF)) :=
  match hd : bd4Ev? P e.2.2.2 with
  | some d =>
    G.evalEv4At (h.at hd) hF (G.hom4 e.2.2.2 d hd) ≫
      eqToHom (G.evalSeq3_comp_congr (ev4Apply_eq hd).symm _ _ _ _ _ _)
  | none => absurd h (by rintro ⟨d, hd', -⟩; rw [hd] at hd'; cases hd')

/-- The value of a typed list of 4-events: the vertical composite of their values. -/
def evalSeq4 (hE : seqOK P a b w E) (hF : seqApply P w E = F) :
    (L : List Ev3) → (hL : seq3OK P a b w E L) → (M : List Ev4) → (h : seq4OK P a b w E L M) →
    (G.evalSeq3 E hE hF L hL ⟶ G.evalSeq3 E hE hF (seq4Apply P L M) (seq4OK.apply_ok hL h) ≫
      eqToHom (G.evalSeqTo_congr (seq4OK.apply_tgt h) ((seq4OK.apply_ok hL h).apply_ok hE)
        (hL.apply_ok hE) ((seq4OK.apply_ok hL h).apply_tgt.trans hF) (hL.apply_tgt.trans hF)))
  | _, _, [], _ => eqToHom (comp_eqToHom_self _ _)
  | L, _, e :: M, h =>
    G.evalEv4 hE h.1 hF ≫ (evalSeq4 hE hF (ev4Apply P L e) h.1.apply_ok M h.2 ▷ eqToHom _) ≫
      eqToHom (comp_eqToHom_eqToHom _ _ _ _)

end Gens4

/-! ## Models in dimension 4 -/

/-- A model in dimension 4: a Gray-enriched sesquicategory with the generators of `P`
(`Gens4`), the relations of dimensions 1–4 as equations, and 5-dimensional declarations as
equations between 4-cells. 4-relations and 5-dimensional declarations are stated on the
resolutions of their sides into 3-events and 4-events, from the same heights of the source. -/
structure Model4 (P : CheckedPres) (B : Type u) [Category.{v} B]
    [GraySesqui.{w₄, w₃, w₂, v} B] extends Gens4 P B where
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
  /-- 4-relations are equalities of 3-cells, for every resolution of their sides into 3-events. -/
  rel4 : ∀ i (S T : Diag 3), bd4 P .relation i = some (S, T) → ∀ a b (hs : List (List Event))
    (L L' : List Ev3) (hE : seqOK P a b S.src.src.cospans (flat hs))
    (h : seq3OK P a b _ (flat hs) L) (h' : seq3OK P a b _ (flat hs) L'),
    S.src.src.src.gen.id = a → heightsCode P hs = some S.src.cospans →
    seq3Code P L = some S.cospans → seq3Code P L' = some T.cospans →
    (hL : seq3Apply P (flat hs) L' = seq3Apply P (flat hs) L) →
    toGens3S.evalSeq3 (flat hs) hE rfl L h =
      toGens3S.evalSeq3 (flat hs) hE rfl L' h' ≫
        eqToHom (toGens2S.evalSeqTo_congr hL _ _ _ _)
  /-- 5-cells and 5-relations are equalities of 4-cells, for every resolution of their sides
  into 4-events. -/
  eq5 : ∀ k i (S T : Diag 4), bd5 P k i = some (S, T) → ∀ a b (hs : List (List Event))
    (L : List Ev3) (M M' : List Ev4) (hE : seqOK P a b S.src.src.src.cospans (flat hs))
    (hL : seq3OK P a b _ (flat hs) L) (h : seq4OK P a b _ (flat hs) L M)
    (h' : seq4OK P a b _ (flat hs) L M'), S.src.src.src.src.gen.id = a →
    heightsCode P hs = some S.src.src.cospans → seq3Code P L = some S.src.cospans →
    seq4Code P M = some S.cospans → seq4Code P M' = some T.cospans →
    (hM : seq4Apply P L M = seq4Apply P L M') →
    toGens4.evalSeq4 hE rfl L hL M h ≫
        eqToHom (toGens3S.evalSeq3_comp_congr hM _ _ _ _ _ _) =
      toGens4.evalSeq4 hE rfl L hL M' h'

end Diagram.Internal.Eval
