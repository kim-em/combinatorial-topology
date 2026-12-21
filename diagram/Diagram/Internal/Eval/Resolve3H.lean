module

public import Diagram.Internal.Eval.Ctr
public import Diagram.Internal.Eval.Resolve3

/-!
# Diagram.Internal.Eval.Resolve3H — 3-diagrams with interchanger steps (PLAN §7.1 K1)

A homotopy.io 3-diagram has two kinds of cospan. A 3-generator applied in context
(`Eval.Resolve3`). And a cospan whose legs are identities or contractions (`Eval.Ctr`): its
forward leg contracts two heights of the regular slice below into one height of the singular
slice, and its backward leg does the same from the regular slice above. An interchanger is a
contraction followed by an expansion, in one cospan or in two.

The regular slices are therefore lists of heights, not event lists. They are evaluated through
their canonical event order (`flat`).

* `Step3`: a 3-generator `gen e`, or a cospan `cosp f g` with legs `f` and `g`, each an
  identity (`none`) or a contraction. `Step3.next`: the regular slice after a step.
  `Step3.OK`: the step is typed. A 3-generator acts only on heights of one event each.
* `Step3.code`: the cospan of a step. `decodeStep` reads a cospan back; under `Tagged` and
  `Tagged3` it inverts `Step3.code` on typed steps (`decodeStep_code`).
* `resolve3H`, `resolve3H_sound`, `resolve3H_complete`: the steps of a 3-diagram.
* `Gens2G.legIso`, `Gens3.evalStep`, `Gens3.evalSteps`: values. A contraction leg has the value
  `ctrIso`; a cospan has the value of its forward leg followed by the inverse of its backward leg.
* `Resolution3H`, `Cell.resolve3H?`, `Resolution3H.ext_tagged`, `evalCell3H`,
  `evalCell3H_unique`: resolution and evaluation of checked 3-cells.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

/-! ## Heights of one event each -/

/-- The heights of an event list, one event each. -/
def singles (E : List Event) : List (List Event) := E.map ([·])

@[simp] theorem flat_singles (E : List Event) : flat (singles E) = E := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [singles, List.map_cons, flat_cons, List.reverse_singleton,
      List.singleton_append] at ih ⊢; rw [ih]

/-- The event list of heights of one event each. -/
def events? : List (List Event) → Option (List Event)
  | [] => some []
  | [e] :: hs => (events? hs).map (e :: ·)
  | _ => none

theorem events?_eq : {hs : List (List Event)} → {E : List Event} → events? hs = some E →
    hs = singles E
  | [], E, h => by simp only [events?, Option.some.injEq] at h; subst h; rfl
  | [e] :: hs, E, h => by
    simp only [events?] at h
    obtain ⟨E', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [events?_eq h']; rfl
  | [] :: _, _, h => by simp [events?] at h
  | (_ :: _ :: _) :: _, _, h => by simp [events?] at h

theorem events?_singles : (E : List Event) → events? (singles E) = some E
  | [] => rfl
  | e :: E => by
    show (events? (singles E)).map (e :: ·) = some (e :: E)
    rw [events?_singles E]; rfl

/-! ## Steps -/

/-- A step of a 3-diagram: a 3-generator applied in context, or a cospan whose legs are each an
identity (`none`) or a contraction. -/
inductive Step3 where
  | gen (e : Ev3)
  | cosp (f g : Option Ctr)
  deriving DecidableEq, Repr

section Steps

variable (P : CheckedPres)

/-- The heights after a leg. -/
def legApply : Option Ctr → List (List Event) → List (List Event)
  | none, hs => hs
  | some c, hs => c.apply hs

/-- The heights before a contraction, given the heights after it. -/
def legUnapply : Option Ctr → List (List Event) → List (List Event)
  | none, hs => hs
  | some c, hs => hs.take c.j ++ (c.src P ++ hs.drop (c.j + 1))

/-- Is the leg typed on the heights `hs`? -/
def legOK (a b : Nat) (w : Word) (hs : List (List Event)) : Option Ctr → Prop
  | none => seqOK P a b w (flat hs)
  | some c => c.OK P a b w hs

instance (a b : Nat) (w : Word) (hs : List (List Event)) :
    (l : Option Ctr) → Decidable (legOK P a b w hs l)
  | none => inferInstanceAs (Decidable (seqOK P a b w (flat hs)))
  | some c => inferInstanceAs (Decidable (c.OK P a b w hs))

/-- The regular slice after a step. -/
def Step3.next (hs : List (List Event)) : Step3 → List (List Event)
  | .gen e =>
    match events? hs with
    | some E => singles (ev3Apply P E e)
    | none => hs
  | .cosp f g => legUnapply P g (legApply f hs)

/-- Is the step typed on the heights `hs`? A 3-generator needs heights of one event each. A
cospan needs both legs typed, meeting at the singular slice. -/
def Step3.OK (a b : Nat) (w : Word) (hs : List (List Event)) : Step3 → Prop
  | .gen e => ∃ E, events? hs = some E ∧ ev3OK P a b w E e
  | .cosp f g => legOK P a b w hs f ∧ legOK P a b w ((Step3.cosp f g).next P hs) g ∧
      legApply g ((Step3.cosp f g).next P hs) = legApply f hs

instance (a b : Nat) (w : Word) (hs : List (List Event)) :
    (s : Step3) → Decidable (s.OK P a b w hs)
  | .gen e =>
    match h : events? hs with
    | some E =>
      if he : ev3OK P a b w E e then isTrue ⟨E, h, he⟩
      else isFalse (by rintro ⟨E', h', he'⟩; rw [h] at h'; cases h'; exact he he')
    | none => isFalse (by rintro ⟨E', h', -⟩; rw [h] at h'; cases h')
  | .cosp f g => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Is the list of steps typed from the heights `hs`? -/
def Steps3OK (a b : Nat) (w : Word) : List (List Event) → List Step3 → Prop
  | _, [] => True
  | hs, s :: L => s.OK P a b w hs ∧ Steps3OK a b w (s.next P hs) L

instance (a b : Nat) (w : Word) : (hs : List (List Event)) → (L : List Step3) →
    Decidable (Steps3OK P a b w hs L)
  | _, [] => isTrue trivial
  | hs, s :: L =>
    have := (inferInstance : Decidable (s.OK P a b w hs))
    have := (instDecidableSteps3OK a b w (s.next P hs) L)
    inferInstanceAs (Decidable (_ ∧ _))

/-- The regular slice after a list of steps. -/
def steps3Apply : List (List Event) → List Step3 → List (List Event)
  | hs, [] => hs
  | hs, s :: L => steps3Apply (s.next P hs) L

/-- The code of a leg. -/
def legCode : Option Ctr → Option (Rew 2)
  | none => some (Rew.id 2)
  | some c => c.code P

/-- The cospan of a step. -/
def Step3.code : Step3 → Option (Cospan (Rew 2))
  | .gen e => ev3Code P e
  | .cosp f g =>
    match legCode P f, legCode P g with
    | some r, some r' => some ⟨r, r'⟩
    | _, _ => none

/-- The cospans of a list of steps. -/
def steps3Code (L : List Step3) : Option (List (Cospan (Rew 2))) := L.mapM (Step3.code P)

end Steps

/-! ## Typing -/

section Typing

variable {P : CheckedPres} {a b : Nat} {w : Word} {hs : List (List Event)}

theorem legOK.ok : {l : Option Ctr} → legOK P a b w hs l → seqOK P a b w (flat hs)
  | none, h => h
  | some _, h => h.1

theorem legOK.apply_ok : {l : Option Ctr} → legOK P a b w hs l →
    seqOK P a b w (flat (legApply l hs))
  | none, h => h
  | some _, h => Ctr.OK.apply_ok h

theorem legOK.apply_tgt : {l : Option Ctr} → legOK P a b w hs l →
    seqApply P w (flat (legApply l hs)) = seqApply P w (flat hs)
  | none, _ => rfl
  | some _, h => Ctr.OK.apply_tgt h

theorem Step3.OK.gen_eq {e : Ev3} {E : List Event} (h : (Step3.gen e).OK P a b w hs)
    (hE : events? hs = some E) : ev3OK P a b w E e := by
  obtain ⟨E', h', he⟩ := h
  rw [hE] at h'; cases h'; exact he

theorem Step3.OK.ok : {s : Step3} → s.OK P a b w hs → seqOK P a b w (flat hs)
  | .gen _, ⟨E, hE, he⟩ => by rw [events?_eq hE, flat_singles]; exact he.ok
  | .cosp _ _, h => h.1.ok

theorem Step3.OK.next_ok : {s : Step3} → s.OK P a b w hs → seqOK P a b w (flat (s.next P hs))
  | .gen _, ⟨E, hE, he⟩ => by simp only [Step3.next, hE, flat_singles]; exact he.apply_ok
  | .cosp _ _, h => h.2.1.ok

theorem Step3.OK.next_tgt : {s : Step3} → s.OK P a b w hs →
    seqApply P w (flat (s.next P hs)) = seqApply P w (flat hs)
  | .gen _, ⟨E, hE, he⟩ => by
    simp only [Step3.next, hE, flat_singles]; rw [events?_eq hE, flat_singles]; exact he.apply_tgt
  | .cosp _ _, h => by rw [← h.2.1.apply_tgt, h.2.2, h.1.apply_tgt]

theorem Steps3OK.apply_ok : {hs : List (List Event)} → {L : List Step3} →
    seqOK P a b w (flat hs) → Steps3OK P a b w hs L → seqOK P a b w (flat (steps3Apply P hs L))
  | _, [], h, _ => h
  | hs, s :: L, _, h => Steps3OK.apply_ok (hs := s.next P hs) (L := L) h.1.next_ok h.2

theorem Steps3OK.apply_tgt : {hs : List (List Event)} → {L : List Step3} →
    Steps3OK P a b w hs L →
    seqApply P w (flat (steps3Apply P hs L)) = seqApply P w (flat hs)
  | _, [], _ => rfl
  | hs, s :: L, h => (Steps3OK.apply_tgt (hs := s.next P hs) (L := L) h.2).trans h.1.next_tgt

end Typing

/-! ## Values -/

namespace Gens2G

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens2G P B) {a b : Nat} {w F : Word} {hs : List (List Event)}

/-- The value of a leg: an identity, or the value of the contraction. -/
noncomputable def legIso : (l : Option Ctr) → (h : legOK P a b w hs l) →
    (hF : seqApply P w (flat hs) = F) →
    (G.evalSeqTo a b w F (flat hs) h.ok hF ≅
      G.evalSeqTo a b w F (flat (legApply l hs)) h.apply_ok (h.apply_tgt.trans hF))
  | none, _, _ => Iso.refl _
  | some _, h, hF => G.ctrIso h hF

end Gens2G

namespace Gens3

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens3 P B) {a b : Nat} {w F : Word}

/-- The value of a typed step. A 3-generator has its value in context. A cospan has the value of
its forward leg, followed by the inverse of the value of its backward leg. -/
noncomputable def evalStep {hs : List (List Event)} : (s : Step3) → (h : s.OK P a b w hs) →
    (hF : seqApply P w (flat hs) = F) →
    (G.evalSeqTo a b w F (flat hs) h.ok hF ⟶
      G.evalSeqTo a b w F (flat (s.next P hs)) h.next_ok (h.next_tgt.trans hF))
  | .gen e, h, hF =>
    match hE : events? hs with
    | some E =>
      have e₁ : flat hs = E := by rw [events?_eq hE, flat_singles]
      have e₂ : flat ((Step3.gen e).next P hs) = ev3Apply P E e := by
        simp only [Step3.next, hE, flat_singles]
      eqToHom (G.evalSeqTo_congr e₁ _ (h.gen_eq hE).ok _ (e₁ ▸ hF)) ≫
        G.evalEv3 (h.gen_eq hE) (e₁ ▸ hF) ≫
        eqToHom (G.evalSeqTo_congr e₂.symm _ _ _ _)
    | none => absurd h (by rintro ⟨E, h', -⟩; rw [hE] at h'; cases h')
  | .cosp f g, h, hF =>
    (G.legIso f h.1 hF).hom ≫
      eqToHom (G.evalSeqTo_congr (congrArg flat h.2.2.symm) _ _ _ _) ≫
      (G.legIso g h.2.1 (h.next_tgt.trans hF)).inv

/-- The value of a typed list of steps: the vertical composite of their values. -/
noncomputable def evalSteps : (hs : List (List Event)) → (hE : seqOK P a b w (flat hs)) →
    (hF : seqApply P w (flat hs) = F) → (L : List Step3) → (h : Steps3OK P a b w hs L) →
    (G.evalSeqTo a b w F (flat hs) hE hF ⟶
      G.evalSeqTo a b w F (flat (steps3Apply P hs L)) (h.apply_ok hE) (h.apply_tgt.trans hF))
  | _, _, _, [], _ => 𝟙 _
  | hs, _, hF, s :: L, h =>
    G.evalStep s h.1 hF ≫ evalSteps (s.next P hs) h.1.next_ok (h.1.next_tgt.trans hF) L h.2

end Gens3

/-! ## Reading steps -/

section Read

variable (P : CheckedPres)

/-- Read a contraction off a 3-rewrite: its single cone, at its index, with the two events of
the cone's target. The left event is first if the code of that order is the rewrite. Purely
syntactic; `decodeStep` checks the result. -/
def readCtr (r : Rew 2) : Option Ctr :=
  match (show List (Cone (Rew 1)) from r) with
  | [cone] =>
    match readHeight cone.body.target with
    | some [x, y] =>
      if Ctr.code P ⟨cone.index, x, y, true⟩ = some r then some ⟨cone.index, x, y, true⟩
      else some ⟨cone.index, x, y, false⟩
    | _ => none
  | _ => none

/-- Read a leg: an identity, or a contraction. -/
def readLeg (r : Rew 2) : Option (Option Ctr) :=
  if r = Rew.id 2 then some none else (readCtr P r).map some

/-- Decode one cospan: a 3-generator, or a cospan of legs, if its code is exactly the cospan. -/
def decodeStep (c : Cospan (Rew 2)) : Option Step3 :=
  match decodeEv3 P c with
  | some e => some (.gen e)
  | none =>
    match readLeg P c.fwd, readLeg P c.bwd with
    | some f, some g => if (Step3.cosp f g).code P = some c then some (.cosp f g) else none
    | _, _ => none

variable {P}

theorem decodeStep_sound {c : Cospan (Rew 2)} {s : Step3} (h : decodeStep P c = some s) :
    s.code P = some c := by
  unfold decodeStep at h
  split at h
  · rename_i e he
    obtain rfl := Option.some.inj h
    exact decodeEv3_sound P he
  · split at h
    · split_ifs at h with hc
      obtain rfl := Option.some.inj h
      exact hc
    · exact absurd h (by simp)

theorem mapM_length {α β : Type} {f : α → Option β} : {l : List α} → {l' : List β} →
    l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | x :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    rcases hx : f x with _ | y <;> rw [hx] at h <;> simp only [Option.bind_none,
      Option.bind_some, reduceCtorEq] at h
    rcases hl : l.mapM f with _ | r <;> rw [hl] at h <;> simp only [Option.bind_none,
      Option.bind_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp [mapM_length hl]

theorem atom2_of_heightAux : {S T : Nat} → {es : List Event} →
    {r : List (Cone Rew0) × List (Cone Rew0)} → heightAux P S T es = some r →
    ∀ e ∈ es, ∃ a, atom2 P e.2 = some a
  | _, _, [], _, _, e, he => absurd he (by simp)
  | S, T, e' :: es, r, h, e, he => by
    simp only [heightAux] at h
    split at h
    · rename_i c s t hc hst
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨c, hc⟩
      · exact atom2_of_heightAux hr' e he
    · exact absurd h (by simp)

theorem atom2_of_heightCode {es : List Event} {t : Cospan (Rew 1)} (h : heightCode P es = some t) :
    ∀ e ∈ es, ∃ a, atom2 P e.2 = some a := by
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp h
  exact atom2_of_heightAux hr

/-- Under `Tagged`, the forward cone of an event at `k` reads as the event at `k`. -/
theorem fwdAt_read (hT : Tagged P) {e : Event} {a : Cospan (Rew 1)} (ha : atom2 P e.2 = some a)
    (k : Nat) : (Ctr.fwdAt P e k).mapM readCone = some [(k, e.2)] := by
  obtain ⟨cone, hcone, hread⟩ := readEv_eq_readCone (hT _ _ ha)
  simp only [Ctr.fwdAt, ha]
  rw [hcone]
  erw [readCone_shift]
  rw [hread]
  simp

/-- A contraction whose right event comes first does not have the code of the other order:
their first singular witnesses insert different events. -/
theorem code_lf_ne (hT : Tagged P) {c : Ctr} (hd : c.x.1 + srcLen P c.x.2 ≤ c.y.1)
    (hlf : c.lf = false) {r : Rew 2} (hc : c.code P = some r) :
    Ctr.code P ⟨c.j, c.x, c.y, true⟩ ≠ some r := by
  intro hc'
  rcases c with ⟨j, x, y, lf⟩
  simp only at hlf hd
  subst hlf
  simp only [Ctr.code, Ctr.body] at hc hc'
  rcases ht : heightCode P (Ctr.tgt ⟨j, x, y, false⟩) with _ | t
  · simp [Ctr.tgt] at ht hc; simp_all
  have ht' : heightCode P (Ctr.tgt ⟨j, x, y, true⟩) = some t := ht
  rcases hs : heightsCode P (Ctr.src P ⟨j, x, y, false⟩) with _ | s₀
  · simp [hs] at hc
  rcases hs' : heightsCode P (Ctr.src P ⟨j, x, y, true⟩) with _ | s₁
  · simp [hs'] at hc'
  simp only [hs, ht, hs', ht', Option.map_some, Option.some.injEq] at hc hc'
  have e := hc'.trans hc.symm
  have e2 : Ctr.sing P ⟨j, x, y, true⟩ = Ctr.sing P ⟨j, x, y, false⟩ := by
    have := congrArg (fun l : List (Cone (Rew 1)) => l.map (·.body.sing)) e
    simpa [Rew.mk] using this
  simp only [Ctr.sing, ↓reduceIte, Bool.false_eq_true, List.cons.injEq] at e2
  have e3 : Ctr.fwdAt P y (y.1 + 1 - srcLen P x.2) = Ctr.fwdAt P x x.1 := e2.1
  have hx := atom2_of_heightCode ht x (by simp [Ctr.tgt])
  have hy := atom2_of_heightCode ht y (by simp [Ctr.tgt])
  obtain ⟨ax, hax⟩ := hx
  obtain ⟨ay, hay⟩ := hy
  have r1 := fwdAt_read hT hay (y.1 + 1 - srcLen P x.2)
  have r2 := fwdAt_read hT hax x.1
  rw [e3, r2] at r1
  simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at r1
  omega

/-- Under `Tagged`, the event list of a merged height has two events, so it is not one event. -/
theorem readEv_heightCode_none (hT : Tagged P) {x y : Event} {t : Cospan (Rew 1)}
    (ht : heightCode P [x, y] = some t) : readEv t = none := by
  rcases he : readEv t with _ | e
  · rfl
  · obtain ⟨cone, hcone, -⟩ := readEv_eq_readCone he
    have h := mapM_length (readHeight_heightCode hT ht)
    have : (show List (Cone Rew0) from t.fwd).length = 1 := by rw [hcone]; rfl
    simp [this] at h

theorem readCtr_eq {r : Rew 2} {j : Nat} {bd : ConeBody (Rew 1)} (h : r = Rew.mk [⟨j, bd⟩])
    {x y : Event} (hb : readHeight bd.target = some [x, y]) :
    readCtr P r = if Ctr.code P ⟨j, x, y, true⟩ = some r then some ⟨j, x, y, true⟩
      else some ⟨j, x, y, false⟩ := by
  subst h
  simp only [readCtr, Rew.mk]
  rw [hb]

/-- Under `Tagged`, a contraction is read off its code. -/
theorem readCtr_code (hT : Tagged P) {c : Ctr} (hd : c.x.1 + srcLen P c.x.2 ≤ c.y.1) {r : Rew 2}
    (hc : c.code P = some r) : readCtr P r = some c := by
  have hc₀ := hc
  simp only [Ctr.code, Ctr.body] at hc
  split at hc
  · rename_i s t hs ht
    simp only [Option.map_some, Option.some.injEq] at hc
    have hread := readHeight_heightCode hT ht
    simp only [Ctr.tgt] at hread
    rw [readCtr_eq hc.symm hread]
    rcases c with ⟨j, x, y, lf⟩
    cases lf
    · simp only at hd
      exact ite_eq_right (code_lf_ne hT hd rfl hc₀)
    · exact ite_eq_left hc₀
  · exact absurd hc (by simp)

theorem readEv3_legCode (hT : Tagged P) {f : Option Ctr} {r r' : Rew 2}
    (hr : legCode P f = some r) : readEv3 ⟨r, r'⟩ = none := by
  rcases f with _ | c
  · simp only [legCode, Option.some.injEq] at hr; subst hr; rfl
  · simp only [legCode, Ctr.code, Ctr.body] at hr
    split at hr
    · rename_i s t hs ht
      simp only [Option.map_some, Option.some.injEq] at hr
      subst hr
      simp only [readEv3, Rew.mk]
      rw [readEv_heightCode_none hT ht]
      rfl
    · exact absurd hr (by simp)

theorem readLeg_code (hT : Tagged P) {f : Option Ctr}
    (hd : ∀ c, f = some c → c.x.1 + srcLen P c.x.2 ≤ c.y.1) {r : Rew 2}
    (hr : legCode P f = some r) : readLeg P r = some f := by
  rcases f with _ | c
  · simp only [legCode, Option.some.injEq] at hr; subst hr; simp [readLeg]
  · have hne : r ≠ Rew.id 2 := by
      simp only [legCode, Ctr.code] at hr
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp hr
      intro h; cases h
    simp only [readLeg, hne, ↓reduceIte, readCtr_code hT (hd c rfl) hr, Option.map_some]

/-- **Under `Tagged` and `Tagged3`, a typed step is read off its code.** -/
theorem decodeStep_code (hT : Tagged P) (hT3 : Tagged3 P) {a b : Nat} {w : Word}
    {hs : List (List Event)} {s : Step3} (h : s.OK P a b w hs) {c : Cospan (Rew 2)}
    (hc : s.code P = some c) : decodeStep P c = some s := by
  rcases s with e | ⟨f, g⟩
  · have hd : decodeEv3 P c = some e := by
      simp [decodeEv3, readEv3_ev3Code hT3 hc, show ev3Code P e = some c from hc]
    simp [decodeStep, hd]
  · simp only [Step3.code] at hc
    split at hc
    · rename_i r r' hr hr'
      obtain rfl := Option.some.inj hc
      have hd : decodeEv3 P ⟨r, r'⟩ = none := by
        simp [decodeEv3, readEv3_legCode hT hr]
      have hf := readLeg_code hT (fun c hc => by subst hc; exact h.1.2.2) hr
      have hg := readLeg_code hT (fun c hc => by subst hc; exact h.2.1.2.2) hr'
      simp only [decodeStep, hd, hf, hg, Step3.code, hr, hr', ↓reduceIte]
    · exact absurd hc (by simp)

end Read

/-! ## Resolution -/

section Resolve

variable (P : CheckedPres)

/-- Resolve the cospans of a 3-diagram, from the heights `hs` on the word `w`, into typed steps,
one per cospan. -/
def resolve3H (a b : Nat) (w : Word) : List (List Event) → List (Cospan (Rew 2)) →
    Option (List Step3)
  | hs, [] => if seqOK P a b w (flat hs) then some [] else none
  | hs, c :: cs =>
    match decodeStep P c with
    | some s => if s.OK P a b w hs then (resolve3H a b w (s.next P hs) cs).map (s :: ·) else none
    | none => none

theorem steps3Code_cons {s : Step3} {L : List Step3} {cs : List (Cospan (Rew 2))}
    (h : steps3Code P (s :: L) = some cs) :
    ∃ c r, s.code P = some c ∧ steps3Code P L = some r ∧ cs = c :: r := by
  simp only [steps3Code, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  rcases he : s.code P with _ | c <;> rw [he] at h <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at h
  rcases hr : List.mapM (Step3.code P) L with _ | r <;> rw [hr] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  exact ⟨c, r, rfl, hr, h.symm⟩

/-- Resolution is sound: the steps are typed and form the code. -/
theorem resolve3H_sound {a b : Nat} {w : Word} : {hs : List (List Event)} →
    {cs : List (Cospan (Rew 2))} → {L : List Step3} → resolve3H P a b w hs cs = some L →
    seqOK P a b w (flat hs) ∧ Steps3OK P a b w hs L ∧ steps3Code P L = some cs
  | hs, [], L, h => by
    simp only [resolve3H] at h
    split_ifs at h with hE
    obtain rfl := Option.some.inj h
    exact ⟨hE, trivial, rfl⟩
  | hs, c :: cs, L, h => by
    simp only [resolve3H] at h
    split at h
    · rename_i s hs'
      split_ifs at h with hok
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, h2, h3⟩ := resolve3H_sound hL'
      refine ⟨hok.ok, ⟨hok, h2⟩, ?_⟩
      simp only [steps3Code, List.mapM_cons, decodeStep_sound hs']
      simp only [steps3Code] at h3
      simp [h3]
    · exact absurd h (by simp)

variable {P}

/-- Resolution is complete on a presentation tagged in dimensions 2 and 3. -/
theorem resolve3H_complete (hT : Tagged P) (hT3 : Tagged3 P) {a b : Nat} {w : Word} :
    {hs : List (List Event)} → {L : List Step3} → {cs : List (Cospan (Rew 2))} →
    seqOK P a b w (flat hs) → Steps3OK P a b w hs L → steps3Code P L = some cs →
    resolve3H P a b w hs cs = some L
  | hs, [], cs, hE, _, hc => by
    simp only [steps3Code, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [resolve3H, hE, ↓reduceIte]
  | hs, s :: L, cs, _, h, hc => by
    obtain ⟨c, r, he, hr, rfl⟩ := steps3Code_cons P hc
    simp only [resolve3H, decodeStep_code hT hT3 h.1 he, h.1, ↓reduceIte]
    rw [resolve3H_complete hT hT3 h.1.next_ok h.2 hr]
    rfl

/-- On a tagged presentation, typed step lists from the same heights with the same code are
equal. -/
theorem steps3Code_inj (hT : Tagged P) (hT3 : Tagged3 P) {a b : Nat} {w : Word} :
    {hs : List (List Event)} → {L L' : List Step3} → {cs : List (Cospan (Rew 2))} →
    seqOK P a b w (flat hs) → Steps3OK P a b w hs L → Steps3OK P a b w hs L' →
    steps3Code P L = some cs → steps3Code P L' = some cs → L = L' := by
  intro hs L L' cs hE h h' hc hc'
  have := (resolve3H_complete hT hT3 hE h hc).symm.trans (resolve3H_complete hT hT3 hE h' hc')
  exact Option.some.inj this

end Resolve

/-! ## Evaluation of checked 3-cells -/

section Cell3

variable {P : CheckedPres}

/-- A resolution of a checked 3-cell `s ⇛ t` into steps: the heights of `s`, and typed steps
forming the cell's code, ending at heights that form `t`. -/
structure Resolution3H {s t : Diag 2} (c : Cell P 3 s t) where
  /-- The end point of the source word. -/
  b : Nat
  /-- The heights of the source 2-diagram. -/
  hs : List (List Event)
  okE : seqOK P s.src.src.gen.id b s.src.cospans (flat hs)
  codeE : heightsCode P hs = some s.cospans
  /-- The steps, one per cospan. -/
  L : List Step3
  ok : Steps3OK P s.src.src.gen.id b s.src.cospans hs L
  code : steps3Code P L = some c.code.cospans
  tgt : heightsCode P (steps3Apply P hs L) = some t.cospans

/-- Find a resolution of a checked 3-cell into steps. -/
def Cell.resolve3H? {s t : Diag 2} (c : Cell P 3 s t) : Option (Resolution3H c) :=
  match wEnd P s.src.src.gen.id s.src.cospans with
  | some b =>
    match hE : resolveH P s.src.src.gen.id b s.src.cospans s.cospans with
    | some hs =>
      match hr : resolve3H P s.src.src.gen.id b s.src.cospans hs c.code.cospans with
      | some L =>
        if ht : heightsCode P (steps3Apply P hs L) = some t.cospans then
          some ⟨b, hs, (resolveH_sound P hE).1, (resolveH_sound P hE).2, L,
            (resolve3H_sound P hr).2.1, (resolve3H_sound P hr).2.2, ht⟩
        else none
      | none => none
    | none => none
  | none => none

/-- On a presentation tagged in dimensions 2 and 3, a checked 3-cell has at most one resolution
into steps. -/
theorem Resolution3H.ext_tagged (hT : Tagged P) (hT3 : Tagged3 P) {s t : Diag 2}
    {c : Cell P 3 s t} (r r' : Resolution3H c) : r = r' := by
  rcases r with ⟨b, hs, okE, codeE, L, ok, code, tgt⟩
  rcases r' with ⟨b', hs', okE', codeE', L', ok', code', tgt'⟩
  have hb : b = b' := Option.some.inj ((seqOK.src_end P okE).symm.trans (seqOK.src_end P okE'))
  subst hb
  obtain rfl := heightsCode_inj hT codeE codeE'
  obtain rfl := steps3Code_inj hT hT3 okE ok ok' code code'
  rfl

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 P B)

/-- The value of a checked 3-cell resolved into steps: a 3-cell between the values of the
canonical event lists of its source and target. -/
noncomputable def evalCell3H {s t : Diag 2} {c : Cell P 3 s t} (r : Resolution3H c) :
    G.evalSeqTo _ _ _ _ (flat r.hs) r.okE rfl ⟶
      G.evalSeqTo _ _ _ _ (flat (steps3Apply P r.hs r.L)) (r.ok.apply_ok r.okE)
        r.ok.apply_tgt :=
  G.evalSteps r.hs r.okE rfl r.L r.ok

/-- Evaluation depends only on the code: all resolutions of a cell agree (tagged case). -/
theorem evalCell3H_unique (hT : Tagged P) (hT3 : Tagged3 P) {s t : Diag 2} {c : Cell P 3 s t}
    (r r' : Resolution3H c) : HEq (evalCell3H G r) (evalCell3H G r') := by
  rw [Resolution3H.ext_tagged hT hT3 r r']

end Cell3

end Diagram.Internal.Eval
