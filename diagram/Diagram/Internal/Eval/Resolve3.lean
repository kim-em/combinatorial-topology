module

public import Diagram.Internal.Eval.Model3

/-!
# Diagram.Internal.Eval.Resolve3 — reading 3-diagrams as 3-events (PLAN §7.1 K1)

A 3-diagram is read as a list of 3-events, one per cospan, as `Eval.Eval` reads a 2-diagram as
a list of events.

* `readEv3`: the 3-event of a cospan. Its single forward cone gives the event position, and the
  event read off the cone's target cospan gives the letter offset and the generator.
  `decodeEv3` keeps it only if its code is exactly the cospan.
* `Tagged3`/`tagged3B`: every atomic 3-cone reads as its own generator at `(0, 0)`. Then the code
  determines the 3-events (`seq3Code_inj`).
* `resolve3`, `resolve3_sound`, `resolve3_complete`: the 3-events of the cospans of a 3-diagram,
  starting from an event list. They are typed and form the code, and in the tagged case every
  typed list of 3-events is found from its code.
* `Resolution3`, `Cell.resolve3?`, `Resolution3.ext_tagged`, `evalCell3`, `evalCell3_unique`:
  resolution and evaluation of checked 3-cells in a `Gens3`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory

universe w₃ w₂ v u

/-! ## Reading 3-events -/

section Read

variable (P : CheckedPres)

/-- Read a cospan of a 3-diagram as a 3-event: its single forward cone, at its index, with the
event of the cone's target cospan. Purely syntactic; `decodeEv3` checks the result. -/
def readEv3 (c : Cospan (Rew 2)) : Option Ev3 :=
  match (show List (Cone (Rew 1)) from c.fwd) with
  | [cone] => (readEv cone.body.target).map fun e => (cone.index, e.1, e.2)
  | _ => none

/-- Shifting a cospan by `[j, k]` shifts the 3-event read off it. -/
theorem readEv3_shift (j k : Nat) (c : Cospan (Rew 2)) :
    readEv3 (Cospan.shift 2 [j, k] c) =
      (readEv3 c).map fun e => (e.1 + j, e.2.1 + k, e.2.2) := by
  rcases c with ⟨f, g⟩
  simp only [Cospan.shift, readEv3]
  change List (Cone (Rew 1)) at f
  rcases f with _ | ⟨cone, _ | ⟨_, _⟩⟩
  · rfl
  · show Option.map _ (readEv (Cospan.shift 1 [k] cone.body.target)) = _
    rw [readEv_shift]
    show _ = Option.map _ (Option.map _ (readEv cone.body.target))
    simp only [Option.map_map]
    rfl
  · rfl

/-- Every atomic 3-cone is read as its own generator at `(0, 0)`. -/
def Tagged3 : Prop := ∀ i c, atom3 P i = some c → readEv3 c = some (0, 0, i)

/-- Decide `Tagged3`. -/
def tagged3B : Bool :=
  (List.range P.cones.length).all fun i =>
    match atom3 P i with
    | some c => decide (readEv3 c = some (0, 0, i))
    | none => true

theorem atom3_none {i : Nat} (h : P.cones.length ≤ i) : atom3 P i = none := by
  simp [atom3, List.getElem?_eq_none h]

theorem tagged3_of_tagged3B (h : tagged3B P = true) : Tagged3 P := by
  intro i c hc
  by_cases hi : i < P.cones.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hc, decide_eq_true_eq] at this
    exact this
  · rw [atom3_none P (Nat.le_of_not_lt hi)] at hc
    exact absurd hc (by simp)

variable {P}

/-- Under `Tagged3`, the code of a 3-event determines it. -/
theorem readEv3_ev3Code (hT : Tagged3 P) {e : Ev3} {c : Cospan (Rew 2)}
    (h : ev3Code P e = some c) : readEv3 c = some e := by
  unfold ev3Code at h
  rcases ha : atom3 P e.2.2 with _ | a
  · rw [ha] at h; exact absurd h (by simp)
  · rw [ha] at h
    obtain rfl := Option.some.inj h
    rw [readEv3_shift, hT _ _ ha]
    simp

theorem ev3Code_inj (hT : Tagged3 P) {e e' : Ev3} {c : Cospan (Rew 2)}
    (h : ev3Code P e = some c) (h' : ev3Code P e' = some c) : e = e' :=
  Option.some.inj ((readEv3_ev3Code hT h).symm.trans (readEv3_ev3Code hT h'))

theorem seq3Code_cons {e : Ev3} {L : List Ev3} {cs : List (Cospan (Rew 2))}
    (h : seq3Code P (e :: L) = some cs) :
    ∃ c r, ev3Code P e = some c ∧ seq3Code P L = some r ∧ cs = c :: r := by
  simp only [seq3Code, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  rcases he : ev3Code P e with _ | c <;> rw [he] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at h
  rcases hr : List.mapM (ev3Code P) L with _ | r <;> rw [hr] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨c, r, rfl, hr, h.symm⟩

/-- Under `Tagged3`, lists of 3-events with the same code are equal. -/
theorem seq3Code_inj (hT : Tagged3 P) : {L L' : List Ev3} → {cs : List (Cospan (Rew 2))} →
    seq3Code P L = some cs → seq3Code P L' = some cs → L = L'
  | [], [], _, _, _ => rfl
  | [], _ :: _, cs, h, h' => by
    simp only [seq3Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨_, _, _, _, h⟩ := seq3Code_cons h'
    exact absurd h (by simp)
  | _ :: _, [], cs, h, h' => by
    simp only [seq3Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
    subst h'
    obtain ⟨_, _, _, _, h⟩ := seq3Code_cons h
    exact absurd h (by simp)
  | e :: L, e' :: L', cs, h, h' => by
    obtain ⟨c, r, he, hr, rfl⟩ := seq3Code_cons h
    obtain ⟨c', r', he', hr', h2⟩ := seq3Code_cons h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h2
    rw [ev3Code_inj hT he he', seq3Code_inj hT hr hr']

end Read

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- Decode one cospan: the 3-event read off it, if its code is exactly the cospan. -/
def decodeEv3 (c : Cospan (Rew 2)) : Option Ev3 :=
  match readEv3 c with
  | some e => if ev3Code P e = some c then some e else none
  | none => none

theorem decodeEv3_sound {c : Cospan (Rew 2)} {e : Ev3} (h : decodeEv3 P c = some e) :
    ev3Code P e = some c := by
  unfold decodeEv3 at h
  split at h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact hc
  · exact absurd h (by simp)

/-- Resolve the cospans of a 3-diagram, starting from the event list `E` on the word `w`, into
typed 3-events, one per cospan. -/
def resolve3 (a b : Nat) (w : Word) : List Event → List (Cospan (Rew 2)) → Option (List Ev3)
  | E, [] => if seqOK P a b w E then some [] else none
  | E, c :: cs =>
    match decodeEv3 P c with
    | some e => if ev3OK P a b w E e then (resolve3 a b w (ev3Apply P E e) cs).map (e :: ·) else none
    | none => none

/-- Resolution is sound: the 3-events are typed and form the code. -/
theorem resolve3_sound {a b : Nat} {w : Word} : {E : List Event} → {cs : List (Cospan (Rew 2))} →
    {L : List Ev3} → resolve3 P a b w E cs = some L →
    seqOK P a b w E ∧ seq3OK P a b w E L ∧ seq3Code P L = some cs
  | E, [], L, h => by
    simp only [resolve3] at h
    split_ifs at h with hE
    obtain rfl := Option.some.inj h
    exact ⟨hE, trivial, rfl⟩
  | E, c :: cs, L, h => by
    simp only [resolve3] at h
    split at h
    · rename_i e he
      split_ifs at h with hok
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, h2, h3⟩ := resolve3_sound hL'
      refine ⟨hok.ok, ⟨hok, h2⟩, ?_⟩
      simp only [seq3Code, List.mapM_cons, decodeEv3_sound P he]
      simp only [seq3Code] at h3
      simp [h3]
    · exact absurd h (by simp)

/-- Resolution is complete on a tagged presentation: a typed list of 3-events is found from its
code. -/
theorem resolve3_complete (hT : Tagged3 P) {a b : Nat} {w : Word} : {E : List Event} →
    {L : List Ev3} → {cs : List (Cospan (Rew 2))} → seqOK P a b w E → seq3OK P a b w E L →
    seq3Code P L = some cs → resolve3 P a b w E cs = some L
  | E, [], cs, hE, _, hc => by
    simp only [seq3Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [resolve3, hE, ↓reduceIte]
  | E, e :: L, cs, _, h, hc => by
    obtain ⟨c, r, he, hr, rfl⟩ := seq3Code_cons hc
    have hd : decodeEv3 P c = some e := by
      simp [decodeEv3, readEv3_ev3Code hT he, he]
    simp only [resolve3, hd, h.1, ↓reduceIte]
    rw [resolve3_complete hT h.1.apply_ok h.2 hr]
    rfl

end Resolve

/-! ## Evaluation of checked 3-cells -/

section Cell3

variable {P : CheckedPres}

/-- A resolution of a checked 3-cell `s ⇛ t`: the events of `s`, and typed 3-events forming the
code, ending at the events of `t`. -/
structure Resolution3 {s t : Diag 2} (c : Cell P 3 s t) where
  /-- The end point of the source word. -/
  b : Nat
  /-- The events of the source 2-diagram. -/
  E : List Event
  /-- The 3-events, one per singular height. -/
  L : List Ev3
  okE : seqOK P s.src.src.gen.id b s.src.cospans E
  codeE : seqCode P E = some s.cospans
  ok : seq3OK P s.src.src.gen.id b s.src.cospans E L
  code : seq3Code P L = some c.code.cospans
  tgt : seqCode P (seq3Apply P E L) = some t.cospans

/-- Find a resolution of a checked 3-cell. -/
def Cell.resolve3? {s t : Diag 2} (c : Cell P 3 s t) : Option (Resolution3 c) :=
  match wEnd P s.src.src.gen.id s.src.cospans with
  | some b =>
    match hE : resolve P s.src.src.gen.id b s.src.cospans s.cospans with
    | some E =>
      match hr : resolve3 P s.src.src.gen.id b s.src.cospans E c.code.cospans with
      | some L =>
        if ht : seqCode P (seq3Apply P E L) = some t.cospans then
          some ⟨b, E, L, (resolve_sound P hE).1, (resolve_sound P hE).2,
            (resolve3_sound P hr).2.1, (resolve3_sound P hr).2.2, ht⟩
        else none
      | none => none
    | none => none
  | none => none

/-- On a presentation tagged in dimensions 2 and 3, a checked 3-cell has at most one resolution. -/
theorem Resolution3.ext_tagged (hT : Tagged P) (hT3 : Tagged3 P) {s t : Diag 2}
    {c : Cell P 3 s t} (r r' : Resolution3 c) : r = r' := by
  rcases r with ⟨b, E, L, okE, codeE, ok, code, tgt⟩
  rcases r' with ⟨b', E', L', okE', codeE', ok', code', tgt'⟩
  have hb : b = b' := Option.some.inj ((seqOK.src_end P okE).symm.trans (seqOK.src_end P okE'))
  subst hb
  obtain rfl := seqCode_inj hT codeE codeE'
  obtain rfl := seq3Code_inj hT3 code code'
  rfl

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 P B)

/-- The value of a resolved checked 3-cell: a 3-cell between the values of the event lists of
its source and target. -/
def evalCell3 {s t : Diag 2} {c : Cell P 3 s t} (r : Resolution3 c) :
    G.evalSeqTo _ _ _ _ r.E r.okE rfl ⟶
      G.evalSeqTo _ _ _ _ (seq3Apply P r.E r.L) (r.ok.apply_ok r.okE) r.ok.apply_tgt :=
  G.evalSeq3 r.E r.okE rfl r.L r.ok

/-- Evaluation depends only on the code: all resolutions of a cell agree (tagged case). -/
theorem evalCell3_unique (hT : Tagged P) (hT3 : Tagged3 P) {s t : Diag 2} {c : Cell P 3 s t}
    (r r' : Resolution3 c) : HEq (evalCell3 G r) (evalCell3 G r') := by
  rw [Resolution3.ext_tagged hT hT3 r r']

end Cell3

end Diagram.Internal.Eval
