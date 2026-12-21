module

public import Diagram.Internal.Eval.Model

/-!
# Diagram.Internal.Eval.Eval — evaluation of checked cells and resolution (PLAN §7.1 K1)

* **Dimension 1.** A checked 1-cell `c : Cell P 1 x y` whose word is typed evaluates to the
  unbiased composite of its letters (`evalCell1`).  The composite of cells evaluates to the
  composite of the values (`evalCell1_comp`).
* **Dimension 2, one event per singular height.** `resolve` reads each cospan of a 2-diagram
  as an event (`readEv`: the cone index and the generator at its singular point), and keeps
  it only if the event is typed on the current word and its code is exactly the cospan.  A
  `Resolution` of `c : Cell P 2 s t` is such an event list, with the final word `t`; `evalCell`
  is the value of its events.
* **Soundness and uniqueness.** `resolve_sound`: the events of a resolution form the code.
  `resolve_complete`: on a presentation whose atomic cones are tagged by their generator
  (`Tagged`, decided by `taggedB`), the events forming a code are unique (`seqCode_inj`), so
  `resolve` finds them, and the value of a cell does not depend on the resolution
  (`evalCell_unique`): evaluation depends only on the code.
* **Composition law.** `evalSeq_append`: the value of a concatenation of event lists is the
  composite of the values; `evalCell_comp` for `Cell.comp`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory Bicategory

universe w v u

/-! ## Dimension 1 -/

section Dim1

variable {P : CheckedPres} {C : Type u} [Category.{v} C] (G : Gens1 P C)

/-- The value of a 1-cell whose word is typed. -/
def evalCell1 {x y : Cell0} (c : Cell P 1 x y)
    (h : wEnd P x.gen.id (show DiagN Cell0 Rew0 from c.code).cospans = some y.gen.id) :
    G.obj x.gen.id ⟶ G.obj y.gen.id :=
  G.evalW _ _ _ h

/-- Composition law in dimension 1: the composite of cells evaluates to the composite. -/
theorem evalCell1_comp {x y z : Cell0} (c : Cell P 1 x y) (d : Cell P 1 y z)
    (hc : wEnd P x.gen.id (show DiagN Cell0 Rew0 from c.code).cospans = some y.gen.id)
    (hd : wEnd P y.gen.id (show DiagN Cell0 Rew0 from d.code).cospans = some z.gen.id)
    (h : wEnd P x.gen.id (show DiagN Cell0 Rew0 from (Cell.comp c d).code).cospans =
      some z.gen.id) :
    evalCell1 G (Cell.comp c d) h = evalCell1 G c hc ≫ evalCell1 G d hd :=
  G.evalW_append _ _ hc h

end Dim1

/-! ## Reading events -/

section Read

variable (P : CheckedPres)

/-- Read a cospan as an event: its single forward cone, at its index, onto the generator at
its singular point.  Purely syntactic; `decodeEv` checks the result. -/
def readEv (c : Cospan (Rew 1)) : Option Event :=
  match (show List (Cone Rew0) from c.fwd) with
  | [cone] =>
    match (show Rew0 from cone.body.target.fwd) with
    | .step _ g _ => some (cone.index, g.gen.id)
    | .id => none
  | _ => none

/-- Shifting a cospan by `k` shifts the event read off it. -/
theorem readEv_shift (k : Nat) (c : Cospan (Rew 1)) :
    readEv (Cospan.shift 1 [k] c) = (readEv c).map fun e => (e.1 + k, e.2) := by
  rcases c with ⟨f, g⟩
  simp only [Cospan.shift, readEv]
  change List (Cone Rew0) at f
  rcases f with _ | ⟨cone, _ | ⟨_, _⟩⟩ <;> simp only [Rew.shift, Rew.mk, List.map] <;> try rfl
  rcases cone with ⟨i, ⟨src, ⟨tf, tb⟩, reg, sing⟩⟩
  change Rew0 at tf
  cases tf <;> rfl

/-- Every atomic 2-cone is read as its own generator at offset `0`. -/
def Tagged : Prop := ∀ i c, atom2 P i = some c → readEv c = some (0, i)

/-- Decide `Tagged` (atomic cones beyond the list are absent). -/
def taggedB : Bool :=
  (List.range P.cones.length).all fun i =>
    match atom2 P i with
    | some c => decide (readEv c = some (0, i))
    | none => true

theorem atom2_none {i : Nat} (h : P.cones.length ≤ i) : atom2 P i = none := by
  simp [atom2, List.getElem?_eq_none h]

theorem tagged_of_taggedB (h : taggedB P = true) : Tagged P := by
  intro i c hc
  by_cases hi : i < P.cones.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hc, decide_eq_true_eq] at this
    exact this
  · rw [atom2_none P (Nat.le_of_not_lt hi)] at hc
    exact absurd hc (by simp)

variable {P}

/-- Under `Tagged`, the code of an event determines the event. -/
theorem readEv_evCode (hT : Tagged P) {e : Event} {c : Cospan (Rew 1)} (h : evCode P e = some c) :
    readEv c = some e := by
  unfold evCode at h
  rcases ha : atom2 P e.2 with _ | a
  · rw [ha] at h; exact absurd h (by simp)
  · rw [ha] at h
    obtain rfl := Option.some.inj h
    rw [readEv_shift, hT _ _ ha]
    simp

theorem evCode_inj (hT : Tagged P) {e e' : Event} {c : Cospan (Rew 1)} (h : evCode P e = some c)
    (h' : evCode P e' = some c) : e = e' :=
  Option.some.inj ((readEv_evCode hT h).symm.trans (readEv_evCode hT h'))

theorem seqCode_cons {e : Event} {es : List Event} {cs : List (Cospan (Rew 1))}
    (h : seqCode P (e :: es) = some cs) :
    ∃ c r, evCode P e = some c ∧ seqCode P es = some r ∧ cs = c :: r := by
  simp only [seqCode, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  rcases he : evCode P e with _ | c <;> rw [he] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at h
  rcases hr : List.mapM (evCode P) es with _ | r <;> rw [hr] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨c, r, rfl, hr, h.symm⟩

theorem seqCode_cons_of {e : Event} {es : List Event} {c : Cospan (Rew 1)}
    {r : List (Cospan (Rew 1))} (he : evCode P e = some c) (hr : seqCode P es = some r) :
    seqCode P (e :: es) = some (c :: r) := by
  simp only [seqCode] at hr ⊢
  simp [List.mapM_cons, he, hr]

/-- Under `Tagged`, event lists with the same code are equal. -/
theorem seqCode_inj (hT : Tagged P) : {es es' : List Event} → {cs : List (Cospan (Rew 1))} →
    seqCode P es = some cs → seqCode P es' = some cs → es = es'
  | [], [], _, _, _ => rfl
  | [], _ :: _, cs, h, h' => by
    simp only [seqCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨_, _, _, _, h⟩ := seqCode_cons h'
    exact absurd h (by simp)
  | _ :: _, [], cs, h, h' => by
    simp only [seqCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
    subst h'
    obtain ⟨_, _, _, _, h⟩ := seqCode_cons h
    exact absurd h (by simp)
  | e :: es, e' :: es', cs, h, h' => by
    obtain ⟨c, r, he, hr, rfl⟩ := seqCode_cons h
    obtain ⟨c', r', he', hr', h2⟩ := seqCode_cons h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h2
    rw [evCode_inj hT he he', seqCode_inj hT hr hr']

end Read

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- Decode one cospan: the event read off it, if its code is exactly the cospan. -/
def decodeEv (c : Cospan (Rew 1)) : Option Event :=
  match readEv c with
  | some e => if evCode P e = some c then some e else none
  | none => none

theorem decodeEv_sound {c : Cospan (Rew 1)} {e : Event} (h : decodeEv P c = some e) :
    evCode P e = some c := by
  unfold decodeEv at h
  split at h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact hc
  · exact absurd h (by simp)

/-- Resolve the cospans of a 2-diagram, starting from the word `w` (from `a` to `b`), into
typed events, one per cospan. -/
def resolve (a b : Nat) : Word → List (Cospan (Rew 1)) → Option (List Event)
  | w, [] => if wEnd P a w = some b then some [] else none
  | w, c :: cs =>
    match decodeEv P c with
    | some e =>
      if evOK P a b w e then (resolve a b (evApply P w e) cs).map (e :: ·) else none
    | none => none

/-- Resolution is sound: the events are typed and form the code. -/
theorem resolve_sound {a b : Nat} : {w : Word} → {cs : List (Cospan (Rew 1))} → {es : List Event} →
    resolve P a b w cs = some es → seqOK P a b w es ∧ seqCode P es = some cs
  | w, [], es, h => by
    simp only [resolve] at h
    split_ifs at h with hw
    obtain rfl := Option.some.inj h
    exact ⟨hw, rfl⟩
  | w, c :: cs, es, h => by
    simp only [resolve] at h
    split at h
    · rename_i e he
      split_ifs at h with hok
      obtain ⟨es', hes', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := resolve_sound hes'
      exact ⟨⟨hok, h1⟩, seqCode_cons_of (decodeEv_sound P he) h2⟩
    · exact absurd h (by simp)

variable {P}

/-- Resolution is complete on tagged presentations: typed events are found from their code. -/
theorem resolve_complete (hT : Tagged P) {a b : Nat} : {w : Word} → {es : List Event} →
    {cs : List (Cospan (Rew 1))} → seqOK P a b w es → seqCode P es = some cs →
    resolve P a b w cs = some es
  | w, [], cs, h, hc => by
    simp only [seqCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [resolve, if_pos (show wEnd P a w = some b from h)]
  | w, e :: es, cs, h, hc => by
    obtain ⟨c, r, he, hr, rfl⟩ := seqCode_cons hc
    have hd : decodeEv P c = some e := by
      simp [decodeEv, readEv_evCode hT he, he]
    simp only [resolve, hd, if_pos h.1]
    rw [resolve_complete hT h.2 hr]
    rfl

end Resolve

/-! ## Evaluation of checked 2-cells -/

section Cell2

variable {P : CheckedPres}

/-- A resolution of a checked 2-cell `s ⇒ t`: typed events forming its code, from the word
of `s` to the word of `t`. -/
structure Resolution {s t : Diag 1} (c : Cell P 2 s t) where
  /-- The common end point of the words. -/
  b : Nat
  /-- The events, one per singular height. -/
  es : List Event
  ok : seqOK P s.src.gen.id b s.cospans es
  code : seqCode P es = some c.code.cospans
  tgt : seqApply P s.cospans es = t.cospans

/-- The source of a checked 2-cell's code is its declared source. -/
theorem Cell.src_eq {s t : Diag 1} (c : Cell P 2 s t) : c.code.src = s := by
  have := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- Find a resolution of a checked 2-cell, if its code is one event per singular height and
typed. -/
def Cell.resolve? {s t : Diag 1} (c : Cell P 2 s t) : Option (Resolution c) :=
  match wEnd P s.src.gen.id s.cospans with
  | some b =>
    match hr : resolve P s.src.gen.id b s.cospans c.code.cospans with
    | some es =>
      if ht : seqApply P s.cospans es = t.cospans then
        some ⟨b, es, (resolve_sound P hr).1, (resolve_sound P hr).2, ht⟩
      else none
    | none => none
  | none => none

/-- Under `Tagged`, a checked 2-cell has at most one resolution. -/
theorem Resolution.ext_tagged (hT : Tagged P) {s t : Diag 1} {c : Cell P 2 s t}
    (r r' : Resolution c) : r = r' := by
  rcases r with ⟨b, es, ok, code, tgt⟩
  rcases r' with ⟨b', es', ok', code', tgt'⟩
  have hb : b = b' := Option.some.inj ((seqOK.src_end P ok).symm.trans (seqOK.src_end P ok'))
  subst hb
  obtain rfl := seqCode_inj hT code code'
  rfl

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- The value of a resolved checked 2-cell `s ⇒ t`: a 2-cell between the values of the words
of `s` and `t`. -/
def evalCell {s t : Diag 1} {c : Cell P 2 s t} (r : Resolution c) :
    G.evalW s.src.gen.id s.cospans r.b (seqOK.src_end P r.ok) ⟶
      G.evalW s.src.gen.id t.cospans r.b (r.tgt ▸ seqOK.tgt_end P r.ok) :=
  G.evalSeq _ _ _ _ r.ok ≫ eqToHom (G.evalW_congr r.tgt _ _)

/-- Evaluation depends only on the code: all resolutions of a cell agree (tagged case). -/
theorem evalCell_unique (hT : Tagged P) {s t : Diag 1} {c : Cell P 2 s t} (r r' : Resolution c) :
    HEq (evalCell G r) (evalCell G r') := by
  rw [Resolution.ext_tagged hT r r']

/-- Composition law: the value of a concatenation of event lists is the composite. -/
theorem Gens2.evalSeq_append {a b : Nat} (w : Word) (es fs : List Event)
    (h : seqOK P a b w (es ++ fs)) :
    G.evalSeq a b w (es ++ fs) h =
      G.evalSeq a b w es ((seqOK_append P).mp h).1 ≫
        G.evalSeq a b (seqApply P w es) fs ((seqOK_append P).mp h).2 ≫
        eqToHom (G.evalW_congr (seqApply_append P w es fs).symm _ _) := by
  induction es generalizing w with
  | nil =>
    change G.evalSeq a b w fs h = 𝟙 _ ≫ G.evalSeq a b w fs h ≫ eqToHom _
    rw [Category.id_comp]
    exact (Category.comp_id (G.evalSeq a b w fs h)).symm
  | cons e es ih =>
    change G.evalEv a b w e _ ≫ G.evalSeq a b (evApply P w e) (es ++ fs) _ = _
    rw [ih]
    exact (Category.assoc _ _ _).symm

end Cell2

end Diagram.Internal.Eval
