module

public import Diagram.Internal.Eval.Model4

/-!
# Diagram.Internal.Eval.Resolve4 — reading 4-diagrams as 4-events (PLAN §7.1 K1, `n = 4`)

A 4-diagram whose 3-slices are lists of 3-generator events is read as a list of 4-events, one
per cospan, as `Eval.Resolve3` reads a 3-diagram as a list of 3-events.

* `readEv4`: the 4-event of a cospan. Its single forward cone gives the 3-event position, and the
  3-event read off the cone's target cospan gives the event offset, the letter offset and the
  generator. `decodeEv4` keeps it only if its code is exactly the cospan.
* `Tagged4`/`tagged4B`: every atomic 4-cone reads as its own generator at `(0, 0, 0)`. Then the
  code determines the 4-events (`seq4Code_inj`).
* `resolve4`, `resolve4_sound`, `resolve4_complete`: the 4-events of the cospans of a
  4-diagram, starting from a list of 3-events. They are typed and form the code, and in the
  tagged case every typed list of 4-events is found from its code.
* `Resolution4`, `Cell.resolve4?`, `Resolution4.ext_tagged`, `Cell.resolve4?_eq`, `evalCell4`,
  `evalCell4_unique`: resolution and evaluation of checked 4-cells in a `Gens4`. The source
  2-diagram is resolved into heights, the source 3-diagram into 3-events and the cell into
  4-events. On a tagged presentation a checked 4-cell has at most one resolution, `resolve4?`
  finds it, and its value depends only on its code.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory

universe w₄ w₃ w₂ v u

/-! ## Reading 4-events -/

section Read

variable (P : CheckedPres)

/-- Read a cospan of a 4-diagram as a 4-event: its single forward cone, at its index, with the
3-event of the cone's target cospan. Purely syntactic; `decodeEv4` checks the result. -/
def readEv4 (c : Cospan (Rew 3)) : Option Ev4 :=
  match (show List (Cone (Rew 2)) from c.fwd) with
  | [cone] => (readEv3 cone.body.target).map fun e => (cone.index, e.1, e.2.1, e.2.2)
  | _ => none

/-- Shifting a cospan by `[p, j, k]` shifts the 4-event read off it. -/
theorem readEv4_shift (p j k : Nat) (c : Cospan (Rew 3)) :
    readEv4 (Cospan.shift 3 [p, j, k] c) =
      (readEv4 c).map fun e => (e.1 + p, e.2.1 + j, e.2.2.1 + k, e.2.2.2) := by
  rcases c with ⟨f, g⟩
  simp only [Cospan.shift, readEv4]
  change List (Cone (Rew 2)) at f
  rcases f with _ | ⟨cone, _ | ⟨_, _⟩⟩
  · rfl
  · show Option.map _ (readEv3 (Cospan.shift 2 [j, k] cone.body.target)) = _
    rw [readEv3_shift]
    show _ = Option.map _ (Option.map _ (readEv3 cone.body.target))
    simp only [Option.map_map]
    rfl
  · rfl

/-- Every atomic 4-cone is read as its own generator at `(0, 0, 0)`. -/
def Tagged4 : Prop := ∀ i c, atom4 P i = some c → readEv4 c = some (0, 0, 0, i)

/-- Decide `Tagged4`. -/
def tagged4B : Bool :=
  (List.range P.cones.length).all fun i =>
    match atom4 P i with
    | some c => decide (readEv4 c = some (0, 0, 0, i))
    | none => true

theorem atom4_none {i : Nat} (h : P.cones.length ≤ i) : atom4 P i = none := by
  simp [atom4, List.getElem?_eq_none h]

theorem tagged4_of_tagged4B (h : tagged4B P = true) : Tagged4 P := by
  intro i c hc
  by_cases hi : i < P.cones.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hc, decide_eq_true_eq] at this
    exact this
  · rw [atom4_none P (Nat.le_of_not_lt hi)] at hc
    exact absurd hc (by simp)

variable {P}

/-- Under `Tagged4`, the code of a 4-event determines it. -/
theorem readEv4_ev4Code (hT : Tagged4 P) {e : Ev4} {c : Cospan (Rew 3)}
    (h : ev4Code P e = some c) : readEv4 c = some e := by
  unfold ev4Code at h
  rcases ha : atom4 P e.2.2.2 with _ | a
  · rw [ha] at h; exact absurd h (by simp)
  · rw [ha] at h
    obtain rfl := Option.some.inj h
    rw [readEv4_shift, hT _ _ ha]
    simp

theorem ev4Code_inj (hT : Tagged4 P) {e e' : Ev4} {c : Cospan (Rew 3)}
    (h : ev4Code P e = some c) (h' : ev4Code P e' = some c) : e = e' :=
  Option.some.inj ((readEv4_ev4Code hT h).symm.trans (readEv4_ev4Code hT h'))

theorem seq4Code_cons {e : Ev4} {M : List Ev4} {cs : List (Cospan (Rew 3))}
    (h : seq4Code P (e :: M) = some cs) :
    ∃ c r, ev4Code P e = some c ∧ seq4Code P M = some r ∧ cs = c :: r := by
  simp only [seq4Code, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  rcases he : ev4Code P e with _ | c <;> rw [he] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at h
  rcases hr : List.mapM (ev4Code P) M with _ | r <;> rw [hr] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨c, r, rfl, hr, h.symm⟩

/-- Under `Tagged4`, lists of 4-events with the same code are equal. -/
theorem seq4Code_inj (hT : Tagged4 P) : {M M' : List Ev4} → {cs : List (Cospan (Rew 3))} →
    seq4Code P M = some cs → seq4Code P M' = some cs → M = M'
  | [], [], _, _, _ => rfl
  | [], _ :: _, cs, h, h' => by
    simp only [seq4Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨_, _, _, _, h⟩ := seq4Code_cons h'
    exact absurd h (by simp)
  | _ :: _, [], cs, h, h' => by
    simp only [seq4Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
    subst h'
    obtain ⟨_, _, _, _, h⟩ := seq4Code_cons h
    exact absurd h (by simp)
  | e :: M, e' :: M', cs, h, h' => by
    obtain ⟨c, r, he, hr, rfl⟩ := seq4Code_cons h
    obtain ⟨c', r', he', hr', h2⟩ := seq4Code_cons h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h2
    rw [ev4Code_inj hT he he', seq4Code_inj hT hr hr']

end Read

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- Decode one cospan: the 4-event read off it, if its code is exactly the cospan. -/
def decodeEv4 (c : Cospan (Rew 3)) : Option Ev4 :=
  match readEv4 c with
  | some e => if ev4Code P e = some c then some e else none
  | none => none

theorem decodeEv4_sound {c : Cospan (Rew 3)} {e : Ev4} (h : decodeEv4 P c = some e) :
    ev4Code P e = some c := by
  unfold decodeEv4 at h
  split at h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact hc
  · exact absurd h (by simp)

/-- Resolve the cospans of a 4-diagram, starting from the list of 3-events `L` on the event list
`E` on the word `w`, into typed 4-events, one per cospan. -/
def resolve4 (a b : Nat) (w : Word) (E : List Event) :
    List Ev3 → List (Cospan (Rew 3)) → Option (List Ev4)
  | L, [] => if seqOK P a b w E ∧ seq3OK P a b w E L then some [] else none
  | L, c :: cs =>
    match decodeEv4 P c with
    | some e =>
      if ev4OK P a b w E L e then (resolve4 a b w E (ev4Apply P L e) cs).map (e :: ·) else none
    | none => none

/-- Resolution is sound: the 4-events are typed and form the code. -/
theorem resolve4_sound {a b : Nat} {w : Word} {E : List Event} : {L : List Ev3} →
    {cs : List (Cospan (Rew 3))} → {M : List Ev4} → resolve4 P a b w E L cs = some M →
    seqOK P a b w E ∧ seq3OK P a b w E L ∧ seq4OK P a b w E L M ∧ seq4Code P M = some cs
  | L, [], M, h => by
    simp only [resolve4] at h
    split_ifs at h with hE
    obtain rfl := Option.some.inj h
    exact ⟨hE.1, hE.2, trivial, rfl⟩
  | L, c :: cs, M, h => by
    simp only [resolve4] at h
    split at h
    · rename_i e he
      split_ifs at h with hok
      obtain ⟨M', hM', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hE, -, h2, h3⟩ := resolve4_sound hM'
      refine ⟨hE, hok.ok, ⟨hok, h2⟩, ?_⟩
      simp only [seq4Code, List.mapM_cons, decodeEv4_sound P he]
      simp only [seq4Code] at h3
      simp [h3]
    · exact absurd h (by simp)

/-- Resolution is complete on a tagged presentation: a typed list of 4-events is found from its
code. -/
theorem resolve4_complete (hT : Tagged4 P) {a b : Nat} {w : Word} {E : List Event}
    (hE : seqOK P a b w E) : {L : List Ev3} → {M : List Ev4} → {cs : List (Cospan (Rew 3))} →
    seq3OK P a b w E L → seq4OK P a b w E L M → seq4Code P M = some cs →
    resolve4 P a b w E L cs = some M
  | L, [], cs, hL, _, hc => by
    simp only [seq4Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [resolve4, hE, hL, and_self, ↓reduceIte]
  | L, e :: M, cs, _, h, hc => by
    obtain ⟨c, r, he, hr, rfl⟩ := seq4Code_cons hc
    have hd : decodeEv4 P c = some e := by
      simp [decodeEv4, readEv4_ev4Code hT he, he]
    simp only [resolve4, hd, h.1, ↓reduceIte]
    rw [resolve4_complete hT hE h.1.apply_ok h.2 hr]
    rfl

end Resolve

/-! ## Evaluation of checked 4-cells -/

section Cell4

variable {P : CheckedPres}

/-- A resolution of a checked 4-cell `S ⇛ T`: the heights of the source 2-diagram of `S`, the
3-events of `S`, and typed 4-events forming the code, ending at the 3-events of `T`. -/
structure Resolution4 {S T : Diag 3} (c : Cell P 4 S T) where
  /-- The end point of the source word. -/
  b : Nat
  /-- The heights of the source 2-diagram. -/
  hs : List (List Event)
  okE : seqOK P S.src.src.src.gen.id b S.src.src.cospans (flat hs)
  codeE : heightsCode P hs = some S.src.cospans
  /-- The 3-events of the source 3-diagram. -/
  L : List Ev3
  okL : seq3OK P S.src.src.src.gen.id b S.src.src.cospans (flat hs) L
  codeL : seq3Code P L = some S.cospans
  /-- The 4-events, one per singular height. -/
  M : List Ev4
  ok : seq4OK P S.src.src.src.gen.id b S.src.src.cospans (flat hs) L M
  code : seq4Code P M = some c.code.cospans
  tgt : seq3Code P (seq4Apply P L M) = some T.cospans

/-- Find a resolution of a checked 4-cell. -/
def Cell.resolve4? {S T : Diag 3} (c : Cell P 4 S T) : Option (Resolution4 c) :=
  match wEnd P S.src.src.src.gen.id S.src.src.cospans with
  | some b =>
    match hE : resolveH P S.src.src.src.gen.id b S.src.src.cospans S.src.cospans with
    | some hs =>
      match hL : resolve3 P S.src.src.src.gen.id b S.src.src.cospans (flat hs) S.cospans with
      | some L =>
        match hr : resolve4 P S.src.src.src.gen.id b S.src.src.cospans (flat hs) L
            c.code.cospans with
        | some M =>
          if ht : seq3Code P (seq4Apply P L M) = some T.cospans then
            some ⟨b, hs, (resolveH_sound P hE).1, (resolveH_sound P hE).2, L,
              (resolve3_sound P hL).2.1, (resolve3_sound P hL).2.2, M,
              (resolve4_sound P hr).2.2.1, (resolve4_sound P hr).2.2.2, ht⟩
          else none
        | none => none
      | none => none
    | none => none
  | none => none

/-- On a presentation tagged in dimensions 2, 3 and 4, a checked 4-cell has at most one
resolution. -/
theorem Resolution4.ext_tagged (hT : Tagged P) (hT3 : Tagged3 P) (hT4 : Tagged4 P)
    {S T : Diag 3} {c : Cell P 4 S T} (r r' : Resolution4 c) : r = r' := by
  rcases r with ⟨b, hs, okE, codeE, L, okL, codeL, M, ok, code, tgt⟩
  rcases r' with ⟨b', hs', okE', codeE', L', okL', codeL', M', ok', code', tgt'⟩
  have hb : b = b' := Option.some.inj ((seqOK.src_end P okE).symm.trans (seqOK.src_end P okE'))
  subst hb
  obtain rfl := heightsCode_inj hT codeE codeE'
  obtain rfl := seq3Code_inj hT3 codeL codeL'
  obtain rfl := seq4Code_inj hT4 code code'
  rfl

/-- **Resolution is complete** on a tagged presentation: if a checked 4-cell has a resolution,
`resolve4?` finds it. -/
theorem Cell.resolve4?_eq (hT : Tagged P) (hT3 : Tagged3 P) (hT4 : Tagged4 P) {S T : Diag 3}
    {c : Cell P 4 S T} (r : Resolution4 c) : Cell.resolve4? c = some r := by
  have hb : wEnd P S.src.src.src.gen.id S.src.src.cospans = some r.b := seqOK.src_end P r.okE
  have hE := resolveH_complete hT r.okE r.codeE
  have hL := resolve3_complete P hT3 r.okE r.okL r.codeL
  have hr := resolve4_complete P hT4 r.okE r.okL r.ok r.code
  unfold Cell.resolve4?
  split
  · rename_i b' hb'
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    split
    · rename_i hs' hE'
      rw [hE] at hE'
      obtain rfl := Option.some.inj hE'
      split
      · rename_i L' hL'
        rw [hL] at hL'
        obtain rfl := Option.some.inj hL'
        split
        · rename_i M' hr'
          rw [hr] at hr'
          obtain rfl := Option.some.inj hr'
          simp only [r.tgt, ↓reduceDIte]
        · rename_i hr'
          rw [hr] at hr'
          exact absurd hr' (by simp)
      · rename_i hL'
        rw [hL] at hL'
        exact absurd hL' (by simp)
    · rename_i hE'
      rw [hE] at hE'
      exact absurd hE' (by simp)
  · rename_i hb'
    rw [hb] at hb'
    exact absurd hb' (by simp)

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B] (G : Gens4 P B)

/-- The value of a resolved checked 4-cell: a 4-cell between the values of the lists of
3-events of its source and target. -/
def evalCell4 {S T : Diag 3} {c : Cell P 4 S T} (r : Resolution4 c) :
    G.evalSeq3 (flat r.hs) r.okE rfl r.L r.okL ⟶
      G.evalSeq3 (flat r.hs) r.okE rfl (seq4Apply P r.L r.M) (seq4OK.apply_ok r.okL r.ok) ≫
        eqToHom (G.evalSeqTo_congr (seq4OK.apply_tgt r.ok)
          ((seq4OK.apply_ok r.okL r.ok).apply_ok r.okE) (r.okL.apply_ok r.okE)
          ((seq4OK.apply_ok r.okL r.ok).apply_tgt.trans rfl) (r.okL.apply_tgt.trans rfl)) :=
  G.evalSeq4 r.okE rfl r.L r.okL r.M r.ok

/-- Evaluation depends only on the code: all resolutions of a cell agree (tagged case). -/
theorem evalCell4_unique (hT : Tagged P) (hT3 : Tagged3 P) (hT4 : Tagged4 P) {S T : Diag 3}
    {c : Cell P 4 S T} (r r' : Resolution4 c) : HEq (evalCell4 G r) (evalCell4 G r') := by
  rw [Resolution4.ext_tagged hT hT3 hT4 r r']

end Cell4

end Diagram.Internal.Eval
