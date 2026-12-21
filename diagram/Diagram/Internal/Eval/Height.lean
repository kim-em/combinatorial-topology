module

public import Diagram.Internal.Eval.Eval

/-!
# Diagram.Internal.Eval.Height — several events per singular height (PLAN §7.1 K1)

A cospan of a 2-diagram may hold several cones: disjoint events at one singular height (this is
what contraction produces, e.g. two beads on parallel wires).  A *height* is the list of its
events, left to right, each at its offset in the **source** word of the height.

* `heightCode`: the merged cospan of a height.  The forward cones are the atomic forward cones
  shifted to the source offsets; the backward cones are the atomic backward cones shifted to
  the target offsets (the source offset, plus the change of length of the events to the left).
  A one-event height has the code of its event (`heightCode_single`).
* `readHeight`: the events read off a cospan (one per forward cone).  On a tagged presentation
  it inverts `heightCode` (`readHeight_heightCode`), so the code determines the heights
  (`heightsCode_inj`).
* A height is evaluated by applying its events right to left (`flat`): the offsets of the
  events to the left of an event are unchanged by it.  Any other order has the same value by
  the interchanger (`Gens2.evalSeq_interchange`).
* `resolveH`, `resolveH_sound`, `resolveH_complete`, `ResolutionH`, `Cell.resolveH?`,
  `evalCellH`, `evalCellH_unique`: resolution and evaluation of checked 2-cells with several
  events per height, as in `Eval.Eval` for one event per height.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory Bicategory

universe w v u

/-! ## Codes of heights -/

section Code

variable (P : CheckedPres)

/-- The cones of a height whose events start after source length `S` and target length `T` of
the events to their left. -/
def heightAux : Nat → Nat → List Event → Option (List (Cone Rew0) × List (Cone Rew0))
  | _, _, [] => some ([], [])
  | S, T, e :: es =>
    match atom2 P e.2, bd2 P .cell e.2 with
    | some c, some (s, t) =>
      (heightAux (S + s.cospans.length) (T + t.cospans.length) es).map fun r =>
        ((show List (Cone Rew0) from Rew.shift 1 [e.1] c.fwd) ++ r.1,
          (show List (Cone Rew0) from Rew.shift 1 [e.1 + T - S] c.bwd) ++ r.2)
    | _, _ => none

/-- The code of a height: its events merged into one cospan. -/
def heightCode (es : List Event) : Option (Cospan (Rew 1)) :=
  (heightAux P 0 0 es).map fun r => ⟨Rew.mk r.1, Rew.mk r.2⟩

/-- The codes of a list of heights. -/
def heightsCode (hs : List (List Event)) : Option (List (Cospan (Rew 1))) :=
  hs.mapM (heightCode P)

/-- A one-event height has the code of its event. -/
theorem heightCode_single {e : Event} {s t : Diag 1} (hst : bd2 P .cell e.2 = some (s, t)) :
    heightCode P [e] = evCode P e := by
  rcases e with ⟨k, i⟩
  simp only [heightCode, heightAux, evCode]
  rcases ha : atom2 P i with _ | c
  · simp
  · simp only [hst, Option.map_some, Nat.add_zero, Nat.sub_zero]
    rcases c with ⟨f, g⟩
    simp only [Cospan.shift, Rew.mk, Option.some.injEq]
    exact congr (congrArg Cospan.mk (List.append_nil _)) (List.append_nil _)

end Code

/-- The events of a height in the order they are applied: right to left. -/
def flat (hs : List (List Event)) : List Event := (hs.map List.reverse).flatten

@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_cons (es : List Event) (hs : List (List Event)) :
    flat (es :: hs) = es.reverse ++ flat hs := rfl

/-! ## Reading heights -/

section Read

/-- The event of a forward cone: its index and the generator at its singular point. -/
def readCone (cone : Cone Rew0) : Option Event :=
  match (show Rew0 from cone.body.target.fwd) with
  | .step _ g _ => some (cone.index, g.gen.id)
  | .id => none

/-- The events of a cospan, one per forward cone. -/
def readHeight (c : Cospan (Rew 1)) : Option (List Event) :=
  (show List (Cone Rew0) from c.fwd).mapM readCone

theorem readEv_eq_readCone {c : Cospan (Rew 1)} {e : Event} (h : readEv c = some e) :
    ∃ cone, c.fwd = Rew.mk [cone] ∧ readCone cone = some e := by
  rcases c with ⟨f, g⟩
  change List (Cone Rew0) at f
  unfold readEv at h
  rcases f with _ | ⟨cone, _ | ⟨_, _⟩⟩ <;> simp only at h
  · exact absurd h (by simp)
  · exact ⟨cone, rfl, h⟩
  · exact absurd h (by simp)

theorem readCone_shift (k : Nat) (cone : Cone Rew0) :
    ((show List (Cone Rew0) from Rew.shift 1 [k] (Rew.mk [cone])).mapM readCone) =
      (readCone cone).map fun e => [(e.1 + k, e.2)] := by
  rcases cone with ⟨i, ⟨src, ⟨tf, tb⟩, reg, sing⟩⟩
  change Rew0 at tf
  cases tf <;> rfl

variable {P : CheckedPres}

theorem readHeight_heightAux (hT : Tagged P) : {S T : Nat} → {es : List Event} →
    {r : List (Cone Rew0) × List (Cone Rew0)} → heightAux P S T es = some r →
    r.1.mapM readCone = some es
  | _, _, [], r, h => by
    simp only [heightAux, Option.some.injEq] at h
    subst h; rfl
  | S, T, e :: es, r, h => by
    simp only [heightAux] at h
    split at h
    · rename_i c s t hc hst
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨cone, hcone, hread⟩ := readEv_eq_readCone (hT _ _ hc)
      have ih := readHeight_heightAux hT hr'
      have e1 : (show List (Cone Rew0) from Rew.shift 1 [e.1] c.fwd) =
          (show List (Cone Rew0) from Rew.shift 1 [e.1] (Rew.mk [cone])) := by rw [hcone]
      show List.mapM readCone ((show List (Cone Rew0) from Rew.shift 1 [e.1] c.fwd) ++ r'.1) = _
      rw [List.mapM_append, e1]
      erw [readCone_shift]
      rw [hread, ih]
      simp
    · exact absurd h (by simp)

/-- Under `Tagged`, the events of a height are read off its code. -/
theorem readHeight_heightCode (hT : Tagged P) {es : List Event} {c : Cospan (Rew 1)}
    (h : heightCode P es = some c) : readHeight c = some es := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact readHeight_heightAux hT hr

theorem heightCode_inj (hT : Tagged P) {es es' : List Event} {c : Cospan (Rew 1)}
    (h : heightCode P es = some c) (h' : heightCode P es' = some c) : es = es' :=
  Option.some.inj ((readHeight_heightCode hT h).symm.trans (readHeight_heightCode hT h'))

theorem heightsCode_cons {es : List Event} {hs : List (List Event)} {cs : List (Cospan (Rew 1))}
    (h : heightsCode P (es :: hs) = some cs) :
    ∃ c r, heightCode P es = some c ∧ heightsCode P hs = some r ∧ cs = c :: r := by
  simp only [heightsCode, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  rcases he : heightCode P es with _ | c <;> rw [he] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at h
  rcases hr : List.mapM (heightCode P) hs with _ | r <;> rw [hr] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨c, r, rfl, hr, h.symm⟩

theorem heightsCode_cons_of {es : List Event} {hs : List (List Event)} {c : Cospan (Rew 1)}
    {r : List (Cospan (Rew 1))} (he : heightCode P es = some c) (hr : heightsCode P hs = some r) :
    heightsCode P (es :: hs) = some (c :: r) := by
  simp only [heightsCode] at hr ⊢
  simp [List.mapM_cons, he, hr]

/-- Under `Tagged`, lists of heights with the same code are equal. -/
theorem heightsCode_inj (hT : Tagged P) : {hs hs' : List (List Event)} →
    {cs : List (Cospan (Rew 1))} → heightsCode P hs = some cs → heightsCode P hs' = some cs →
    hs = hs'
  | [], [], _, _, _ => rfl
  | [], _ :: _, cs, h, h' => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨_, _, _, _, h⟩ := heightsCode_cons h'
    exact absurd h (by simp)
  | _ :: _, [], cs, h, h' => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
    subst h'
    obtain ⟨_, _, _, _, h⟩ := heightsCode_cons h
    exact absurd h (by simp)
  | es :: hs, es' :: hs', cs, h, h' => by
    obtain ⟨c, r, he, hr, rfl⟩ := heightsCode_cons h
    obtain ⟨c', r', he', hr', h2⟩ := heightsCode_cons h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h2
    rw [heightCode_inj hT he he', heightsCode_inj hT hr hr']

end Read

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- Decode one cospan: the events read off it, if their merged code is exactly the cospan. -/
def decodeHeight (c : Cospan (Rew 1)) : Option (List Event) :=
  match readHeight c with
  | some es => if heightCode P es = some c then some es else none
  | none => none

theorem decodeHeight_sound {c : Cospan (Rew 1)} {es : List Event} (h : decodeHeight P c = some es) :
    heightCode P es = some c := by
  unfold decodeHeight at h
  split at h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact hc
  · exact absurd h (by simp)

/-- Resolve the cospans of a 2-diagram, from the word `w` (from `a` to `b`), into typed
heights, one per cospan. -/
def resolveH (a b : Nat) : Word → List (Cospan (Rew 1)) → Option (List (List Event))
  | w, [] => if wEnd P a w = some b then some [] else none
  | w, c :: cs =>
    match decodeHeight P c with
    | some es =>
      if seqOK P a b w es.reverse then
        (resolveH a b (seqApply P w es.reverse) cs).map (es :: ·)
      else none
    | none => none

/-- Resolution is sound: the heights are typed and form the code. -/
theorem resolveH_sound {a b : Nat} : {w : Word} → {cs : List (Cospan (Rew 1))} →
    {hs : List (List Event)} → resolveH P a b w cs = some hs →
    seqOK P a b w (flat hs) ∧ heightsCode P hs = some cs
  | w, [], hs, h => by
    simp only [resolveH] at h
    split_ifs at h with hw
    obtain rfl := Option.some.inj h
    exact ⟨hw, rfl⟩
  | w, c :: cs, hs, h => by
    simp only [resolveH] at h
    split at h
    · rename_i es he
      split_ifs at h with hok
      obtain ⟨hs', hhs', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := resolveH_sound hhs'
      exact ⟨(seqOK_append P).mpr ⟨hok, h1⟩, heightsCode_cons_of (decodeHeight_sound P he) h2⟩
    · exact absurd h (by simp)

variable {P}

/-- Resolution is complete on tagged presentations: typed heights are found from their code. -/
theorem resolveH_complete (hT : Tagged P) {a b : Nat} : {w : Word} → {hs : List (List Event)} →
    {cs : List (Cospan (Rew 1))} → seqOK P a b w (flat hs) → heightsCode P hs = some cs →
    resolveH P a b w cs = some hs
  | w, [], cs, h, hc => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [resolveH, show wEnd P a w = some b from h, ↓reduceIte]
  | w, es :: hs, cs, h, hc => by
    obtain ⟨c, r, he, hr, rfl⟩ := heightsCode_cons hc
    have hd : decodeHeight P c = some es := by
      simp [decodeHeight, readHeight_heightCode hT he, he]
    have h' := (seqOK_append P).mp h
    simp only [resolveH, hd, h'.1, ↓reduceIte]
    rw [resolveH_complete hT h'.2 hr]
    rfl

end Resolve

/-! ## Evaluation of checked 2-cells -/

section Cell2

variable {P : CheckedPres}

/-- A resolution of a checked 2-cell `s ⇒ t` into heights of several events: typed heights
forming its code, from the word of `s` to the word of `t`. -/
structure ResolutionH {s t : Diag 1} (c : Cell P 2 s t) where
  /-- The common end point of the words. -/
  b : Nat
  /-- The heights, one per cospan; each lists its events left to right. -/
  hs : List (List Event)
  ok : seqOK P s.src.gen.id b s.cospans (flat hs)
  code : heightsCode P hs = some c.code.cospans
  tgt : seqApply P s.cospans (flat hs) = t.cospans

/-- Find a resolution of a checked 2-cell into typed heights. -/
def Cell.resolveH? {s t : Diag 1} (c : Cell P 2 s t) : Option (ResolutionH c) :=
  match wEnd P s.src.gen.id s.cospans with
  | some b =>
    match hr : resolveH P s.src.gen.id b s.cospans c.code.cospans with
    | some hs =>
      if ht : seqApply P s.cospans (flat hs) = t.cospans then
        some ⟨b, hs, (resolveH_sound P hr).1, (resolveH_sound P hr).2, ht⟩
      else none
    | none => none
  | none => none

/-- Under `Tagged`, a checked 2-cell has at most one resolution into heights. -/
theorem ResolutionH.ext_tagged (hT : Tagged P) {s t : Diag 1} {c : Cell P 2 s t}
    (r r' : ResolutionH c) : r = r' := by
  rcases r with ⟨b, hs, ok, code, tgt⟩
  rcases r' with ⟨b', hs', ok', code', tgt'⟩
  have hb : b = b' := Option.some.inj ((seqOK.src_end P ok).symm.trans (seqOK.src_end P ok'))
  subst hb
  obtain rfl := heightsCode_inj hT code code'
  rfl

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- The value of a checked 2-cell resolved into heights. -/
def evalCellH {s t : Diag 1} {c : Cell P 2 s t} (r : ResolutionH c) :
    G.evalW s.src.gen.id s.cospans r.b (seqOK.src_end P r.ok) ⟶
      G.evalW s.src.gen.id t.cospans r.b (r.tgt ▸ seqOK.tgt_end P r.ok) :=
  G.evalSeq _ _ _ _ r.ok ≫ eqToHom (G.evalW_congr r.tgt _ _)

/-- Evaluation depends only on the code (tagged case). -/
theorem evalCellH_unique (hT : Tagged P) {s t : Diag 1} {c : Cell P 2 s t}
    (r r' : ResolutionH c) : HEq (evalCellH G r) (evalCellH G r') := by
  rw [ResolutionH.ext_tagged hT r r']

end Cell2

end Diagram.Internal.Eval
