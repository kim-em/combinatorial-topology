module

public import Diagram.Internal.Eval.GrayEval

/-!
# Diagram.Internal.Eval.Model3 — stated models in dimension 3 (PLAN §7.1 K1)

A model of a checked presentation in dimension 3 is a Gray category (`Eval.Gray`) with values
for the generators of dimension `≤ 3`. Every 4-dimensional declaration and every relation of
dimension `≤ 3` holds as an equation. 2-diagrams are evaluated as event lists (`Eval.GrayEval`).

* `Bd3`, `bd3Ev?`: the declared boundary of a 3-generator, read as two event lists on its
  declared source word (by `resolve`, so one event per height).
* A **3-event** `(j, k, i)` applies the 3-generator `i` to an event list `E`. It replaces the
  `|es|` events of `E` from position `j` by the target events `es'`, all shifted `k` letters to
  the right (`ev3OK`, `ev3Apply`). Its code is the atomic cospan of `i` shifted by `[j, k]`
  (`ev3Code`).
* `Gens3`: values of 3-generators, as 3-cells between the values of their declared boundary
  event lists. `Gens3.evalEv3`: the value of a 3-event. It is the generator, whiskered by the
  values of the words left and right of its block (`⊲₃`, `⊳₃`), and composed with the values of
  the events before and after it (`◁`, `▷` in the hom 2-category). `Gens3.evalSeq3`: the value of
  a list of 3-events, their vertical composite.
* `Model3`: the relations of dimensions 1–3, and 4-dimensional declarations as equations between
  the values of 3-event lists.

Only generators are 3-events here. Interchanger steps of homotopy.io 3-diagrams are not yet read.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

section Bdry

variable (P : CheckedPres)

/-- The declared boundary 3-diagrams of a 4-dimensional declaration of kind `k`. -/
def bd4 (k : GenKind) (i : Nat) : Option (Diag 3 × Diag 3) :=
  match P.pres.gens[i]? with
  | some { kind := k', bdry := some ⟨3, s, t⟩, .. } => if k' = k then some (s, t) else none
  | _ => none

/-- The single cospan of the atomic double cone of the 3-generator `i`. -/
def atom3 (i : Nat) : Option (Cospan (Rew 2)) :=
  match P.cones[i]? with
  | some (some d) =>
    match asDim 3 d with
    | some (d : Diag 3) =>
      match (show DiagN (Diag 2) (Rew 2) from d).cospans with
      | [c] => some c
      | _ => none
    | none => none
  | _ => none

/-- The declared boundary of a 3-generator as event lists: the source word `w` from `a` to `b`,
and typed event lists `es` and `es'` for the source and target 2-diagrams, with a common end. -/
structure Bd3 where
  /-- The start point of the source word. -/
  a : Nat
  /-- The end point of the source word. -/
  b : Nat
  /-- The source word. -/
  w : Word
  /-- The events of the source 2-diagram. -/
  es : List Event
  /-- The events of the target 2-diagram. -/
  es' : List Event
  ok : seqOK P a b w es
  ok' : seqOK P a b w es'
  tgt : seqApply P w es' = seqApply P w es

/-- Read the declared boundary of a 3-generator as event lists. -/
def bd3Ev? (i : Nat) : Option (Bd3 P) :=
  match bd3 P .cell i with
  | some (s, t) =>
    match wEnd P s.src.src.gen.id s.src.cospans with
    | some b =>
      match h₁ : resolve P s.src.src.gen.id b s.src.cospans s.cospans,
        h₂ : resolve P s.src.src.gen.id b s.src.cospans t.cospans with
      | some es, some es' =>
        if ht : seqApply P s.src.cospans es' = seqApply P s.src.cospans es then
          some ⟨s.src.src.gen.id, b, s.src.cospans, es, es', (resolve_sound P h₁).1,
            (resolve_sound P h₂).1, ht⟩
        else none
      | _, _ => none
    | none => none
  | none => none

/-- `bd3Ev?` reads the declared boundary. -/
theorem bd3Ev?_spec {i : Nat} {d : Bd3 P} (h : bd3Ev? P i = some d) :
    ∃ s t, bd3 P .cell i = some (s, t) ∧ d.a = s.src.src.gen.id ∧ d.w = s.src.cospans ∧
      seqCode P d.es = some s.cospans ∧ seqCode P d.es' = some t.cospans := by
  unfold bd3Ev? at h
  split at h
  · rename_i s t hst
    split at h
    · split at h
      · rename_i es es' h₁ h₂
        split_ifs at h with ht
        obtain rfl := Option.some.inj h
        exact ⟨s, t, hst, rfl, rfl, (resolve_sound P h₁).2, (resolve_sound P h₂).2⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A 3-event: the 3-generator `e.2.2` applied at event position `e.1` and letter offset `e.2.1`. -/
abbrev Ev3 := Nat × Nat × Nat

/-- Is the 3-event `e` with boundary `d` typed on the event list `E` on `w` (from `a` to `b`)?
The events of `E` from position `j` are the source events of `d`, shifted by `k`. The word they
act on has the source word of `d` at offset `k`, between a prefix from `a` and a suffix to `b`. -/
def ev3At (d : Bd3 P) (a b : Nat) (w : Word) (E : List Event) (e : Ev3) : Prop :=
  seqOK P a b w E ∧ e.1 ≤ E.length ∧ (E.drop e.1).take d.es.length = shiftEvs e.2.1 d.es ∧
    e.2.1 ≤ (seqApply P w (E.take e.1)).length ∧
    wEnd P a ((seqApply P w (E.take e.1)).take e.2.1) = some d.a ∧
    ((seqApply P w (E.take e.1)).drop e.2.1).take d.w.length = d.w ∧
    wEnd P d.b ((seqApply P w (E.take e.1)).drop (e.2.1 + d.w.length)) = some b

/-- Is the 3-event `e` typed on the event list `E` on `w`? -/
def ev3OK (a b : Nat) (w : Word) (E : List Event) (e : Ev3) : Prop :=
  ∃ d, bd3Ev? P e.2.2 = some d ∧ ev3At P d a b w E e

instance (d : Bd3 P) (a b : Nat) (w : Word) (E : List Event) (e : Ev3) :
    Decidable (ev3At P d a b w E e) := by
  unfold ev3At; infer_instance

instance (a b : Nat) (w : Word) (E : List Event) (e : Ev3) : Decidable (ev3OK P a b w E e) :=
  match hd : bd3Ev? P e.2.2 with
  | some d =>
    if h : ev3At P d a b w E e then isTrue ⟨d, hd, h⟩
    else isFalse (by
      rintro ⟨d', hd', h'⟩
      rw [hd] at hd'
      cases hd'
      exact h h')
  | none => isFalse (by rintro ⟨d', hd', -⟩; rw [hd] at hd'; cases hd')

/-- The event list after a 3-event with boundary `d`. -/
def ev3ApplyAt (d : Bd3 P) (E : List Event) (e : Ev3) : List Event :=
  E.take e.1 ++ (shiftEvs e.2.1 d.es' ++ E.drop (e.1 + d.es.length))

/-- The event list after a 3-event. -/
def ev3Apply (E : List Event) (e : Ev3) : List Event :=
  match bd3Ev? P e.2.2 with
  | some d => ev3ApplyAt P d E e
  | none => E

/-- The code of a 3-event: the atomic cospan of its generator, shifted to its position. -/
def ev3Code (e : Ev3) : Option (Cospan (Rew 2)) :=
  (atom3 P e.2.2).map (Cospan.shift 2 [e.1, e.2.1])

/-- Is the list of 3-events typed from the event list `E` on `w`? -/
def seq3OK (a b : Nat) (w : Word) : List Event → List Ev3 → Prop
  | _, [] => True
  | E, e :: L => ev3OK P a b w E e ∧ seq3OK a b w (ev3Apply P E e) L

instance (a b : Nat) (w : Word) : (E : List Event) → (L : List Ev3) → Decidable (seq3OK P a b w E L)
  | _, [] => isTrue trivial
  | E, e :: L =>
    have := (inferInstance : Decidable (ev3OK P a b w E e))
    have := (instDecidableSeq3OK a b w (ev3Apply P E e) L)
    inferInstanceAs (Decidable (_ ∧ _))

/-- The event list after a list of 3-events. -/
def seq3Apply : List Event → List Ev3 → List Event
  | E, [] => E
  | E, e :: L => seq3Apply (ev3Apply P E e) L

/-- The code of a list of 3-events: the cospans of the 3-diagram it forms. -/
def seq3Code (L : List Ev3) : Option (List (Cospan (Rew 2))) := L.mapM (ev3Code P)

end Bdry

/-! ## Typing lemmas -/

section Typing

variable {P : CheckedPres} {d : Bd3 P} {a b : Nat} {w : Word} {E : List Event} {e : Ev3}

theorem seqApply_shift_of {W U s V : Word} (hW : W = U ++ s ++ V) {k : Nat} (hk : U.length = k)
    {x y : Nat} {es : List Event} (hes : seqOK P x y s es) :
    seqApply P W (shiftEvs k es) = U ++ seqApply P s es ++ V := by
  subst hW hk; exact seqApply_whisker P hes

theorem seqOK_shift_of {W U s V : Word} (hW : W = U ++ s ++ V) {k : Nat} (hk : U.length = k)
    {x y : Nat} (hU : wEnd P a U = some x) (hV : wEnd P y V = some b) {es : List Event}
    (hes : seqOK P x y s es) : seqOK P a b W (shiftEvs k es) := by
  subst hW hk; exact seqOK_whisker P hU hV hes

theorem ev3OK.at (h : ev3OK P a b w E e) (hd : bd3Ev? P e.2.2 = some d) : ev3At P d a b w E e := by
  obtain ⟨d', hd', h⟩ := h
  obtain rfl := Option.some.inj (hd'.symm.trans hd)
  exact h

theorem ev3Apply_eq (hd : bd3Ev? P e.2.2 = some d) : ev3Apply P E e = ev3ApplyAt P d E e := by
  simp [ev3Apply, hd]

variable (h : ev3At P d a b w E e)
include h

/-- The event list in three parts. -/
theorem ev3At.split : E = E.take e.1 ++ (shiftEvs e.2.1 d.es ++ E.drop (e.1 + d.es.length)) := by
  obtain ⟨-, -, h3, -⟩ := h
  conv_lhs => rw [← List.take_append_drop e.1 E, ← List.take_append_drop d.es.length (E.drop e.1)]
  rw [h3, List.drop_drop]

/-- The word at the 3-event, in three parts. -/
theorem ev3At.word : seqApply P w (E.take e.1) =
    (seqApply P w (E.take e.1)).take e.2.1 ++ d.w ++
      (seqApply P w (E.take e.1)).drop (e.2.1 + d.w.length) := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := h
  generalize seqApply P w (E.take e.1) = W at h6 ⊢
  conv_lhs => rw [← List.take_append_drop e.2.1 W,
    ← List.take_append_drop d.w.length (W.drop e.2.1)]
  rw [h6, List.drop_drop, List.append_assoc]

theorem ev3At.len : ((seqApply P w (E.take e.1)).take e.2.1).length = e.2.1 := by
  obtain ⟨-, -, -, h4, -⟩ := h
  simp [h4]

theorem ev3At.pre : seqOK P a b w (E.take e.1) := by
  have hE := h.1
  rw [h.split] at hE
  exact ((seqOK_append P).mp hE).1

theorem ev3At.mid : seqOK P a b (seqApply P w (E.take e.1)) (shiftEvs e.2.1 d.es) := by
  have hE := h.1
  rw [h.split] at hE
  exact ((seqOK_append P).mp ((seqOK_append P).mp hE).2).1

/-- The word after the source events of the 3-event. -/
theorem ev3At.after {x y : Nat} (es : List Event) (hes : seqOK P x y d.w es) :
    seqApply P (seqApply P w (E.take e.1)) (shiftEvs e.2.1 es) =
      (seqApply P w (E.take e.1)).take e.2.1 ++ seqApply P d.w es ++
        (seqApply P w (E.take e.1)).drop (e.2.1 + d.w.length) :=
  seqApply_shift_of h.word h.len hes

theorem ev3At.post : seqOK P a b (seqApply P (seqApply P w (E.take e.1)) (shiftEvs e.2.1 d.es))
    (E.drop (e.1 + d.es.length)) := by
  have hE := h.1
  rw [h.split] at hE
  exact ((seqOK_append P).mp ((seqOK_append P).mp hE).2).2

theorem ev3At.hU : wEnd P a ((seqApply P w (E.take e.1)).take e.2.1) = some d.a := h.2.2.2.2.1

theorem ev3At.hV : wEnd P d.b ((seqApply P w (E.take e.1)).drop (e.2.1 + d.w.length)) = some b :=
  h.2.2.2.2.2.2

/-- The source and target events of the 3-event end at the same word. -/
theorem ev3At.after_eq : seqApply P (seqApply P w (E.take e.1)) (shiftEvs e.2.1 d.es') =
    seqApply P (seqApply P w (E.take e.1)) (shiftEvs e.2.1 d.es) := by
  rw [h.after _ d.ok', h.after _ d.ok, d.tgt]

/-- A typed 3-event gives a typed event list. -/
theorem ev3At.apply_ok : seqOK P a b w (ev3ApplyAt P d E e) := by
  refine (seqOK_append P).mpr ⟨h.pre, (seqOK_append P).mpr ⟨?_, ?_⟩⟩
  · exact seqOK_shift_of h.word h.len h.hU h.hV d.ok'
  · rw [h.after_eq]; exact h.post

/-- A 3-event does not change the final word. -/
theorem ev3At.apply_tgt : seqApply P w (ev3ApplyAt P d E e) = seqApply P w E := by
  conv_rhs => rw [h.split]
  simp only [ev3ApplyAt, seqApply_append, h.after_eq]

end Typing

section Typing'

variable {P : CheckedPres} {a b : Nat} {w : Word} {E : List Event} {e : Ev3}

theorem ev3OK.ok (h : ev3OK P a b w E e) : seqOK P a b w E := by
  obtain ⟨d, -, h⟩ := h; exact h.1

theorem ev3OK.apply_ok (h : ev3OK P a b w E e) : seqOK P a b w (ev3Apply P E e) := by
  obtain ⟨d, hd, h⟩ := h; rw [ev3Apply_eq hd]; exact h.apply_ok

theorem ev3OK.apply_tgt (h : ev3OK P a b w E e) : seqApply P w (ev3Apply P E e) = seqApply P w E := by
  obtain ⟨d, hd, h⟩ := h; rw [ev3Apply_eq hd]; exact h.apply_tgt

theorem seq3OK.apply_ok : {E : List Event} → {L : List Ev3} → seqOK P a b w E →
    seq3OK P a b w E L → seqOK P a b w (seq3Apply P E L)
  | _, [], hE, _ => hE
  | E, e :: L, _, h => seq3OK.apply_ok (E := ev3Apply P E e) (L := L) h.1.apply_ok h.2

theorem seq3OK.apply_tgt : {E : List Event} → {L : List Ev3} → seq3OK P a b w E L →
    seqApply P w (seq3Apply P E L) = seqApply P w E
  | _, [], _ => rfl
  | E, e :: L, h => (seq3OK.apply_tgt (E := ev3Apply P E e) (L := L) h.2).trans h.1.apply_tgt

end Typing'

/-! ## Values in context -/

namespace Gens2G

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens2G P B)

/-- The value of a typed event list, ending at a given word `F`. -/
def evalSeqTo (a b : Nat) (w F : Word) (es : List Event) (h : seqOK P a b w es)
    (hF : seqApply P w es = F) :
    G.evalW a w b h.src_end ⟶ G.evalW a F b (by rw [← hF]; exact h.tgt_end) :=
  G.evalSeq a b w es h ≫ eqToHom (G.evalW_congr hF _ _)

theorem evalSeqTo_congr {a b : Nat} {w F : Word} {es es' : List Event} (he : es = es')
    (h : seqOK P a b w es) (h' : seqOK P a b w es') (hF : seqApply P w es = F)
    (hF' : seqApply P w es' = F) : G.evalSeqTo a b w F es h hF = G.evalSeqTo a b w F es' h' hF' := by
  subst he; rfl

section Ctx

variable {a b x y : Nat} {w s U V Z F : Word} {E₁ E₂ : List Event}
  (hE₁ : seqOK P a b w E₁) (hU : wEnd P a U = some x) (hV : wEnd P y V = some b)
  (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y) (hW : seqApply P w E₁ = U ++ s ++ V)
  (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)

include hW in
theorem ctx_e1 : G.evalW a (seqApply P w E₁) b (seqOK.tgt_end P hE₁) =
    (G.evalW a U x hU ≫ G.evalW x s y hs) ≫ G.evalW y V b hV :=
  (G.evalW_congr hW _ (wEnd_append₃ P hU hs hV)).trans
    ((G.evalW_append₃ _ _ _ hU hs hV _).trans (Category.assoc _ _ _).symm)

theorem ctx_e2 : (G.evalW a U x hU ≫ G.evalW x Z y hZ) ≫ G.evalW y V b hV =
    G.evalW a (U ++ Z ++ V) b (seqOK.src_end P hE₂) :=
  (Category.assoc _ _ _).trans (G.evalW_append₃ _ _ _ hU hZ hV _).symm

/-- A 2-cell `φ` from `s` to `Z` in context: whiskered by the values of `U` and `V`, after the
events `E₁` and before the events `E₂`. -/
def ctx (φ : G.evalW x s y hs ⟶ G.evalW x Z y hZ) :
    G.evalW a w b (seqOK.src_end P hE₁) ⟶ G.evalW a F b (by rw [← hF]; exact seqOK.tgt_end P hE₂) :=
  G.evalSeq a b w E₁ hE₁ ≫ ((eqToHom (G.ctx_e1 hE₁ hU hV hs hW) ≫
    ((G.evalW a U x hU ⊲ φ) ⊳ G.evalW y V b hV ≫ eqToHom (G.ctx_e2 hU hV hZ hE₂))) ≫
    G.evalSeqTo a b _ F E₂ hE₂ hF)

/-- A 3-cell in the same context. -/
def ctx₃ {φ ψ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (Θ : φ ⟶ ψ) :
    G.ctx hE₁ hU hV hs hZ hW hE₂ hF φ ⟶ G.ctx hE₁ hU hV hs hZ hW hE₂ hF ψ :=
  G.evalSeq a b w E₁ hE₁ ◁ ((eqToHom (G.ctx_e1 hE₁ hU hV hs hW) ◁
    ((G.evalW a U x hU ⊲₃ Θ) ⊳₃ G.evalW y V b hV ▷ eqToHom (G.ctx_e2 hU hV hZ hE₂))) ▷
    G.evalSeqTo a b _ F E₂ hE₂ hF)

/-- **Events in context.** The events `E₁`, then `es` shifted by `|U|`, then `E₂`, have the
value of `es` in context. -/
theorem evalSeqTo_ctx {es : List Event} (ok : seqOK P x y s es) (hZes : seqApply P s es = Z)
    (hE : seqOK P a b w (E₁ ++ (shiftEvs U.length es ++ E₂)))
    (hF' : seqApply P w (E₁ ++ (shiftEvs U.length es ++ E₂)) = F) :
    G.evalSeqTo a b w F _ hE hF' =
      G.ctx hE₁ hU hV hs hZ hW hE₂ hF (G.evalSeqTo x y s Z es ok hZes) := by
  have hA : seqApply P (seqApply P w E₁) (shiftEvs U.length es) = U ++ Z ++ V := by
    rw [seqApply_shift_of hW rfl ok, hZes]
  unfold evalSeqTo ctx
  rw [G.evalSeq_append w E₁ _ hE, G.evalSeq_append _ (shiftEvs U.length es) E₂ _,
    G.evalSeq_congrW hW _ (seqOK_whisker P hU hV ok), G.evalSeq_whisker hU hV ok,
    G.evalSeq_congrW hA _ hE₂]
  simp only [evalSeqTo, whiskerLeft_comp, comp_whiskerRight, gray_whiskerLeft_eqToHom,
    gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Ctx

/-! ## Values of 3-events -/

variable {a b : Nat} {w F : Word} {E : List Event} {e : Ev3} {d : Bd3 P}

/-- The value of a 3-event with boundary `d`, given the value `Γ` of its generator. -/
def evalEv3At (h : ev3At P d a b w E e) (hF : seqApply P w E = F)
    (Γ : G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es d.ok rfl ⟶
      G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es' d.ok' d.tgt) :
    G.evalSeqTo a b w F E h.1 hF ⟶
      G.evalSeqTo a b w F (ev3ApplyAt P d E e) h.apply_ok (h.apply_tgt.trans hF) :=
  have hE₂ := (h.after _ d.ok) ▸ h.post
  have hF₂ : seqApply P (_ ++ seqApply P d.w d.es ++ _) (E.drop (e.1 + d.es.length)) = F := by
    rw [← h.after _ d.ok, ← hF]
    conv_rhs => rw [h.split]
    simp only [seqApply_append]
  have hsplit : E = E.take e.1 ++ (shiftEvs ((seqApply P w (E.take e.1)).take e.2.1).length d.es ++
      E.drop (e.1 + d.es.length)) := by rw [h.len]; exact h.split
  have happ : ev3ApplyAt P d E e = E.take e.1 ++
      (shiftEvs ((seqApply P w (E.take e.1)).take e.2.1).length d.es' ++
        E.drop (e.1 + d.es.length)) := by rw [h.len]; rfl
  eqToHom ((G.evalSeqTo_congr hsplit h.1 (hsplit ▸ h.1) hF (hsplit ▸ hF)).trans
      (G.evalSeqTo_ctx h.pre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word
        hE₂ hF₂ d.ok rfl _ _)) ≫
    G.ctx₃ h.pre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word hE₂ hF₂ Γ ≫
    eqToHom ((G.evalSeqTo_congr happ h.apply_ok (happ ▸ h.apply_ok) (h.apply_tgt.trans hF)
      (happ ▸ h.apply_tgt.trans hF)).trans
      (G.evalSeqTo_ctx h.pre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word
        hE₂ hF₂ d.ok' d.tgt _ _)).symm

end Gens2G

/-! ## Generators in dimension 3 -/

/-- Points and 1-, 2- and 3-generators in a Gray category: each 3-generator is a 3-cell between
the values of the event lists of its declared boundary. -/
structure Gens3 (P : CheckedPres) (B : Type u) [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
    extends Gens2G P B where
  /-- Interpretation of 3-generators on their declared boundary. -/
  hom3 : (i : Nat) → (d : Bd3 P) → bd3Ev? P i = some d →
    (toGens2G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es d.ok rfl ⟶
      toGens2G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es' d.ok' d.tgt)

namespace Gens3

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens3 P B) {a b : Nat} {w F : Word}

/-- The value of a typed 3-event: its generator in context. -/
def evalEv3 {E : List Event} {e : Ev3} (h : ev3OK P a b w E e) (hF : seqApply P w E = F) :
    G.evalSeqTo a b w F E h.ok hF ⟶
      G.evalSeqTo a b w F (ev3Apply P E e) h.apply_ok (h.apply_tgt.trans hF) :=
  match hd : bd3Ev? P e.2.2 with
  | some d =>
    G.evalEv3At (h.at hd) hF (G.hom3 e.2.2 d hd) ≫
      eqToHom (G.evalSeqTo_congr (ev3Apply_eq hd).symm _ _ _ _)
  | none => absurd h (by rintro ⟨d, hd', -⟩; rw [hd] at hd'; cases hd')

/-- The value of a typed list of 3-events: the vertical composite of their values. -/
def evalSeq3 : (E : List Event) → (hE : seqOK P a b w E) → (hF : seqApply P w E = F) →
    (L : List Ev3) → (h : seq3OK P a b w E L) →
    (G.evalSeqTo a b w F E hE hF ⟶
      G.evalSeqTo a b w F (seq3Apply P E L) (h.apply_ok hE) ((h.apply_tgt).trans hF))
  | _, _, _, [], _ => 𝟙 _
  | E, _, hF, e :: L, h =>
    G.evalEv3 h.1 hF ≫ evalSeq3 (ev3Apply P E e) h.1.apply_ok (h.1.apply_tgt.trans hF) L h.2

end Gens3

/-! ## Models in dimension 3 -/

/-- A model in dimension 3: a Gray category, with 4-dimensional declarations (cells or relations)
and lower relations holding as equalities. A 4-dimensional declaration `S ⇛ T` asks that any
two lists of 3-events forming `S` and `T` have equal values. -/
structure Model3 (P : CheckedPres) (B : Type u) [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
    extends Gens3 P B where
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
    toGens2G.evalSeqTo a b _ _ (flat hs) h rfl = toGens2G.evalSeqTo a b _ _ (flat hs') h' hw
  /-- 4-cells and 4-relations are equalities of 3-cells. -/
  eq4 : ∀ k i (S T : Diag 3), bd4 P k i = some (S, T) → ∀ a b (E : List Event)
    (L L' : List Ev3) (hE : seqOK P a b S.src.src.cospans E) (h : seq3OK P a b _ E L)
    (h' : seq3OK P a b _ E L'), S.src.src.src.gen.id = a → seqCode P E = some S.src.cospans →
    seq3Code P L = some S.cospans → seq3Code P L' = some T.cospans →
    (hL : seq3Apply P E L = seq3Apply P E L') →
    toGens3.evalSeq3 E hE rfl L h ≫ eqToHom (toGens2G.evalSeqTo_congr hL _ _ _ _) =
      toGens3.evalSeq3 E hE rfl L' h'


/-! ## Strict 2-categories -/

theorem eqToHom_comp_cancel {C : Type*} [Category C] {X Y Z W : C} (f : X ⟶ Y) (p : Y = Z)
    (q : Y = W) (r : W = Z) : f ≫ eqToHom p = (f ≫ eqToHom q) ≫ eqToHom r := by
  simp

/-- **A model in a strict 2-category is a model in its Gray category.** The 3-generators are
the equations `eq3` of the 2-dimensional model, and every 4-dimensional declaration holds
because 3-cells are equalities. -/
def Model2.toModel3 {P : CheckedPres} {B : Type u} [Bicategory.{w₂, v} B] [Bicategory.Strict B]
    (M : Model2 P B) : Model3 P (StrictGray B) where
  toGens2G := M.toGens2.toGray
  hom3 i d hd := ⟨by
    obtain ⟨s, t, hst, ha, hw, hes, hes'⟩ := bd3Ev?_spec P hd
    obtain ⟨a, b, w, es, es', ok, ok', tgt⟩ := d
    simp only at ha hw hes hes' ⊢
    subst hw
    have hs₁ : seqOK P a b s.src.cospans (flat (es.map ([·]))) := by rwa [flat_singletons]
    have hs₂ : seqOK P a b s.src.cospans (flat (es'.map ([·]))) := by rwa [flat_singletons]
    have key₀ := M.eq3 .cell i s t hst a b _ _ hs₁ hs₂ ha.symm
      ((heightsCode_singletons P (seqOK.bd2 P ok)).trans hes)
      ((heightsCode_singletons P (seqOK.bd2 P ok')).trans hes')
      (by rw [flat_singletons, flat_singletons]; exact tgt.symm)
    have gen : ∀ (L L' : List Event), L = es → L' = es' →
        ∀ (h1 : seqOK P a b s.src.cospans L) (h2 : seqOK P a b s.src.cospans L')
        (hw : seqApply P s.src.cospans L = seqApply P s.src.cospans L'),
        M.toGens2.evalSeq a b _ L h1 ≫ eqToHom (M.toGens1.evalW_congr hw _ _) =
          M.toGens2.evalSeq a b _ L' h2 →
        M.toGens2.evalSeq a b _ es ok ≫ eqToHom (M.toGens1.evalW_congr tgt.symm _ _) =
          M.toGens2.evalSeq a b _ es' ok' := by
      intro L L' eL eL'
      subst eL eL'
      intro _ _ _ h
      exact h
    have key := gen _ _ (flat_singletons es) (flat_singletons es') hs₁ hs₂
      (by rw [flat_singletons, flat_singletons]; exact tgt.symm) key₀
    change M.toGens2.toGray.evalSeq a b _ es ok ≫ eqToHom _ =
      M.toGens2.toGray.evalSeq a b _ es' ok' ≫ eqToHom _
    rw [Gens2.evalSeq_toGray, Gens2.evalSeq_toGray]
    change M.toGens2.evalSeq a b _ es ok ≫ eqToHom _ = M.toGens2.evalSeq a b _ es' ok' ≫ eqToHom _
    rw [← key]
    exact eqToHom_comp_cancel _ _ _ _⟩
  rel1 := M.rel1
  rel2 := M.rel2
  rel3 i s t hst a b hs hs' h h' ha hes hes' hw := by
    have key := M.eq3 .relation i s t hst a b hs hs' h h' ha hes hes' hw.symm
    change M.toGens2.toGray.evalSeq a b _ (flat hs) h ≫ eqToHom _ =
      M.toGens2.toGray.evalSeq a b _ (flat hs') h' ≫ eqToHom _
    rw [Gens2.evalSeq_toGray, Gens2.evalSeq_toGray]
    change M.toGens2.evalSeq a b _ (flat hs) h ≫ eqToHom _ =
      M.toGens2.evalSeq a b _ (flat hs') h' ≫ eqToHom _
    rw [← key]
    exact eqToHom_comp_cancel _ _ _ _
  eq4 := by intros; rfl

end Diagram.Internal.Eval
