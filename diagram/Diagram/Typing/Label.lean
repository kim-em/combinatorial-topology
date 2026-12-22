module

public import Diagram.Typing.Point
public import Diagram.Core.Rules
public import Diagram.Theory.Normalize.Relative
public import Batteries.Data.Except

/-!
# Diagram.Typing.Label — the label level of a signature

K2's reference predicate is stated on dense diagrams labelled in a *level*: one dimension
of labels as a typed graph (`Diagram.Theory.Shape.Level`).  For a signature `sig` the label
level `labLevel sig` keeps everything K0 checks at level zero:

* objects are points `Cell0` (generator **and orientation**); valid when the generator is
  in the signature;
* morphisms are triples `(a, l, b)`: the identity `(a, none, a)`, or a typed incidence
  `a → b` with frame label `l` (valid exactly when K0's level-zero check accepts
  `Rew0.step a b l` out of `a`);
* composition composes frame labels with the signature's table (`Signature.compose?`).

Frame labels are therefore part of the morphisms, so normalisation over this level
(N3, `Diagram.Theory.Normalize.Relative`) and comparison of normal forms see frames and
orientations, not only generator names.

`labLevel sig` is not rigid once a generator is invertible: cancellation steps `α^o → α^o'`
between any two orientations are mutually inverse (they compose to the identity, as K0's
level-zero composite and homotopy-rs's `Rewrite0::compose` do; N3 does not need rigidity).
The category laws hold when the label table is *closed* on valid incidences, unlabelled
cancellation steps are *neutral* for it, and it is *associative* (`LabelLawful sig`).  This
is a property of the finite table: `labelLawful?` decides it (`labelLawful?_sound`), and
`lawful_labLevel` gives `Lawful (labLevel sig)`, the
hypothesis under which N3's normaliser is correct.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable (sig : Signature)

/-- A morphism of the label level: source point, frame label, target point. -/
abbrev LMor := Cell0 × Option FrameLabel × Cell0

/-- A point is valid when its generator is in the signature. -/
def ptOK (a : Cell0) : Prop := (ops0 sig).checkD a = .ok ()

/-- The port typing of the signature itself: the generator recorded at port `fl` of `b`
(K0's typed `GenEntry.ports`, the one source of truth). -/
def sigPortGen (b : Gen) (fl : FrameLabel) : Option Gen :=
  (sig.find? b).bind fun e => (e.ports.find? (·.1 == fl)).map (·.2)

/-- The port `l` of `b` is typed by `a`'s generator. -/
def portOK (a : Cell0) (l : Option FrameLabel) (b : Cell0) : Prop :=
  match l with
  | some fl => sigPortGen sig b.gen fl = some a.gen
  | none => True

instance (a : Cell0) (l : Option FrameLabel) (b : Cell0) : Decidable (portOK sig a l b) := by
  unfold portOK; cases l <;> infer_instance

/-- A typed incidence `a → b` labelled `l` is valid when K0's level-zero check accepts it
and the port is typed by `a`. -/
def stepOK (a : Cell0) (l : Option FrameLabel) (b : Cell0) : Prop :=
  (ops0 sig).checkR (.step a b l) a = .ok b ∧ portOK sig a l b

instance (a : Cell0) : Decidable (ptOK sig a) := by unfold ptOK; infer_instance
instance (a : Cell0) (l : Option FrameLabel) (b : Cell0) : Decidable (stepOK sig a l b) := by
  unfold stepOK; infer_instance

/-- The composite frame label of `a → b → c` (`none` if the table has no row; such
composites are excluded by `LabelLawful`). -/
def labComp (l₁ : Option FrameLabel) (b : Cell0) (l₂ : Option FrameLabel) (c : Cell0) :
    Option FrameLabel :=
  match sig.compose? l₁ b.gen l₂ c.gen with
  | some l => l
  | none => none

/-- Composition in the label level (diagrammatic order).  Two incidences back to the start
(cancellation steps `a → a' → a` of an invertible generator) compose to the identity, as in
K0's level-zero composition. -/
def lcomp (f g : LMor) : LMor :=
  if f.1 = f.2.2 then g
  else if g.1 = g.2.2 then f
  else if f.1 = g.2.2 then (f.1, none, f.1)
  else (f.1, labComp sig f.2.1 f.2.2 g.2.1 g.2.2, g.2.2)

/-- The label level of a signature. -/
abbrev labLevel : Level where
  Obj := Cell0
  Mor := LMor
  src m := m.1
  tgt m := m.2.2
  id a := (a, none, a)
  comp := lcomp sig
  ObjOK := ptOK sig
  MorOK m := if m.1 = m.2.2 then m.2.1 = none ∧ ptOK sig m.1 else stepOK sig m.1 m.2.1 m.2.2

/-! ## Unpacking the level-zero check -/

theorem ptOK_iff {a : Cell0} : ptOK sig a ↔ (∃ e, findGen sig a.gen = .ok e) ∧ oriOK sig a = true := by
  unfold ptOK
  simp only [ops0]
  rcases h1 : findGen sig a.gen with e | ea <;> rcases h2 : oriOK sig a with _ | _ <;>
    simp [h1, h2, bind, Except.bind, raise, pure, Except.pure]

/-- A typed incidence: two valid points, joined by a cancellation step (decision 13) or by an
incidence that strictly raises dimension with a valid label. -/
theorem stepOK_iff' {a b : Cell0} {l : Option FrameLabel} :
    stepOK sig a l b ↔ ptOK sig a ∧ ptOK sig b ∧
      (isCancel sig a b l = true ∨ (a.gen.dim < b.gen.dim ∧ checkLabel sig a.gen b.gen l = .ok ())) ∧
        portOK sig a l b := by
  unfold stepOK
  rw [checkR_step_iff', ptOK_iff, ptOK_iff]
  simp only [true_and]
  tauto

/-- For a directed signature, a typed incidence strictly raises dimension. -/
theorem stepOK_iff (hd : directed sig = true) {a b : Cell0} {l : Option FrameLabel} :
    stepOK sig a l b ↔ ptOK sig a ∧ ptOK sig b ∧ a.gen.dim < b.gen.dim ∧
      checkLabel sig a.gen b.gen l = .ok () ∧ portOK sig a l b := by
  rw [stepOK_iff', isCancel_directed hd]
  simp only [Bool.false_eq_true, false_or, and_assoc]

theorem stepOK_dim_le {a b : Cell0} {l : Option FrameLabel} (h : stepOK sig a l b) :
    a.gen.dim ≤ b.gen.dim := by
  obtain ⟨-, -, hc | ⟨hd, -⟩, -⟩ := (stepOK_iff' sig).mp h
  · obtain ⟨hg, -⟩ := isCancel_iff.mp hc; rw [hg]
  · omega

theorem stepOK_dim (hd : directed sig = true) {a b : Cell0} {l : Option FrameLabel}
    (h : stepOK sig a l b) : a.gen.dim < b.gen.dim := ((stepOK_iff sig hd).mp h).2.2.1

theorem stepOK_ne {a b : Cell0} {l : Option FrameLabel} (h : stepOK sig a l b) : a ≠ b :=
  checkR_step_ne h.1

/-- An incidence that keeps the dimension is a cancellation step. -/
theorem stepOK_cancel {a b : Cell0} {l : Option FrameLabel} (h : stepOK sig a l b)
    (hd : b.gen.dim ≤ a.gen.dim) : isCancel sig a b l = true := by
  obtain ⟨-, -, hc | ⟨d, -⟩, -⟩ := (stepOK_iff' sig).mp h
  · exact hc
  · omega

/-- Incidences both ways are cancellation steps. -/
theorem stepOK_back {a b : Cell0} {l l' : Option FrameLabel} (h : stepOK sig a l b)
    (h' : stepOK sig b l' a) : isCancel sig a b l = true ∧ isCancel sig b a l' = true :=
  ⟨stepOK_cancel sig h (stepOK_dim_le sig h'), stepOK_cancel sig h' (stepOK_dim_le sig h)⟩

/-! ## Lawfulness -/

/-- The label table is closed on valid incidences (every composite of valid incidences that
does not return to its start has a row, and the composite is a valid incidence), unlabelled
cancellation steps are neutral for it, and it is associative. -/
structure LabelLawful : Prop where
  closed : ∀ a l₁ b l₂ c, stepOK sig a l₁ b → stepOK sig b l₂ c → a ≠ c →
    ∃ l, sig.compose? l₁ b.gen l₂ c.gen = some l ∧ stepOK sig a l c
  neutralL : ∀ a b l c, stepOK sig a none b → a.gen = b.gen → stepOK sig b l c → a ≠ c →
    labComp sig none b l c = l
  neutralR : ∀ a l b c, stepOK sig a l b → stepOK sig b none c → b.gen = c.gen → a ≠ c →
    labComp sig l b none c = l
  assoc : ∀ a l₁ b l₂ c l₃ d, stepOK sig a l₁ b → stepOK sig b l₂ c → stepOK sig c l₃ d →
    a ≠ c → b ≠ d → a ≠ d →
    labComp sig (labComp sig l₁ b l₂ c) c l₃ d = labComp sig l₁ b (labComp sig l₂ c l₃ d) d

variable {sig}

theorem labComp_ok (hL : LabelLawful sig) {a b c : Cell0} {l₁ l₂ : Option FrameLabel}
    (h₁ : stepOK sig a l₁ b) (h₂ : stepOK sig b l₂ c) (hac : a ≠ c) :
    stepOK sig a (labComp sig l₁ b l₂ c) c := by
  obtain ⟨l, hl, hc⟩ := hL.closed a l₁ b l₂ c h₁ h₂ hac
  have e : labComp sig l₁ b l₂ c = l := by simp [labComp, hl]
  rw [e]; exact hc

theorem morOK_step {f : LMor} (hne : f.1 ≠ f.2.2) :
    (labLevel sig).MorOK f ↔ stepOK sig f.1 f.2.1 f.2.2 := by
  simp [hne]

theorem morOK_id {f : LMor} (he : f.1 = f.2.2) :
    (labLevel sig).MorOK f ↔ f.2.1 = none ∧ ptOK sig f.1 := by
  simp [he]

theorem lcomp_idl (a : Cell0) (l : Option FrameLabel) (g : LMor) : lcomp sig (a, l, a) g = g := by
  simp [lcomp]

theorem lcomp_idr {a b : Cell0} (h : a ≠ b) (l l' : Option FrameLabel) :
    lcomp sig (a, l, b) (b, l', b) = (a, l, b) := by
  simp [lcomp, h]

theorem lcomp_steps {a b d : Cell0} (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ d)
    (l l' : Option FrameLabel) :
    lcomp sig (a, l, b) (b, l', d) = (a, labComp sig l b l' d, d) := by
  simp [lcomp, h1, h2, h3]

theorem lcomp_back {a b : Cell0} (h1 : a ≠ b) (l l' : Option FrameLabel) :
    lcomp sig (a, l, b) (b, l', a) = (a, none, a) := by
  simp [lcomp, h1, Ne.symm h1]

/-- **The label level is lawful** when the label table is. -/
theorem lawful_labLevel (hL : LabelLawful sig) : Lawful (labLevel sig) where
  src_id _ := rfl
  tgt_id _ := rfl
  id_ok a ha := by simpa using ha
  src_ok f hf := by
    by_cases he : f.1 = f.2.2
    · exact ((morOK_id he).mp hf).2
    · exact ((stepOK_iff' sig).mp ((morOK_step he).mp hf)).1
  tgt_ok f hf := by
    by_cases he : f.1 = f.2.2
    · show ptOK sig f.2.2; rw [← he]; exact ((morOK_id he).mp hf).2
    · exact ((stepOK_iff' sig).mp ((morOK_step he).mp hf)).2.1
  src_comp f g h := by
    obtain ⟨a, l, b⟩ := f; obtain ⟨c, l', d⟩ := g
    change b = c at h; subst h
    show (lcomp sig (a, l, b) (b, l', d)).1 = a
    by_cases h1 : a = b
    · subst h1; rw [lcomp_idl]
    by_cases h2 : b = d
    · subst h2; rw [lcomp_idr h1]
    by_cases h3 : a = d
    · subst h3; rw [lcomp_back h1]
    rw [lcomp_steps h1 h2 h3]
  tgt_comp f g h := by
    obtain ⟨a, l, b⟩ := f; obtain ⟨c, l', d⟩ := g
    change b = c at h; subst h
    show (lcomp sig (a, l, b) (b, l', d)).2.2 = d
    by_cases h1 : a = b
    · subst h1; rw [lcomp_idl]
    by_cases h2 : b = d
    · subst h2; rw [lcomp_idr h1]
    by_cases h3 : a = d
    · subst h3; rw [lcomp_back h1]
    rw [lcomp_steps h1 h2 h3]
  comp_ok f g hf hg h := by
    obtain ⟨a, l, b⟩ := f; obtain ⟨c, l', d⟩ := g
    change b = c at h; subst h
    show (labLevel sig).MorOK (lcomp sig (a, l, b) (b, l', d))
    by_cases h1 : a = b
    · subst h1; rw [lcomp_idl]; exact hg
    by_cases h2 : b = d
    · subst h2; rw [lcomp_idr h1]; exact hf
    have sf := (morOK_step (f := (a, l, b)) h1).mp hf
    by_cases h3 : a = d
    · subst h3; rw [lcomp_back h1]
      exact (morOK_id (f := (a, none, a)) rfl).mpr ⟨rfl, ((stepOK_iff' sig).mp sf).1⟩
    rw [lcomp_steps h1 h2 h3]
    have sg := (morOK_step (f := (b, l', d)) h2).mp hg
    have hc := labComp_ok hL sf sg h3
    exact (morOK_step (f := (a, labComp sig l b l' d, d)) h3).mpr hc
  id_comp f _ := by
    obtain ⟨a, l, b⟩ := f
    exact lcomp_idl a none _
  comp_id f hf := by
    obtain ⟨a, l, b⟩ := f
    show lcomp sig (a, l, b) (b, none, b) = (a, l, b)
    by_cases h : a = b
    · subst h
      have := ((morOK_id (f := (a, l, a)) rfl).mp hf).1
      simp only at this; subst this; exact lcomp_idl a none _
    · exact lcomp_idr h l none
  assoc f g k hf hg hk h₁ h₂ := by
    obtain ⟨a, l₁, b⟩ := f; obtain ⟨b', l₂, c⟩ := g; obtain ⟨c', l₃, d⟩ := k
    change b = b' at h₁; change c = c' at h₂; subst h₁ h₂
    show lcomp sig (lcomp sig (a, l₁, b) (b, l₂, c)) (c, l₃, d) =
      lcomp sig (a, l₁, b) (lcomp sig (b, l₂, c) (c, l₃, d))
    by_cases ha : a = b
    · subst ha; rw [lcomp_idl, lcomp_idl]
    by_cases hb : b = c
    · subst hb
      have := ((morOK_id (f := (b, l₂, b)) rfl).mp hg).1
      simp only at this; subst this
      rw [lcomp_idr ha, lcomp_idl]
    by_cases hc : c = d
    · subst hc
      have := ((morOK_id (f := (c, l₃, c)) rfl).mp hk).1
      simp only at this; subst this
      rw [lcomp_idr hb]
      by_cases hac : a = c
      · subst hac; rw [lcomp_back ha, lcomp_idl]
      rw [lcomp_steps ha hb hac, lcomp_idr hac]
    have sf := (morOK_step (f := (a, l₁, b)) ha).mp hf
    have sg := (morOK_step (f := (b, l₂, c)) hb).mp hg
    have sk := (morOK_step (f := (c, l₃, d)) hc).mp hk
    by_cases hac : a = c
    · -- `a → b → a` are cancellation steps
      subst hac
      obtain ⟨k1, k2⟩ := stepOK_back sig sf sg
      obtain ⟨g1, -, rfl, -⟩ := isCancel_iff.mp k1
      obtain ⟨-, -, rfl, -⟩ := isCancel_iff.mp k2
      rw [lcomp_back ha, lcomp_idl]
      by_cases hbd : b = d
      · subst hbd
        obtain ⟨k3, -⟩ := stepOK_back sig sk sg
        obtain ⟨-, -, rfl, -⟩ := isCancel_iff.mp k3
        rw [lcomp_back hb, lcomp_idr ha]
      rw [lcomp_steps hb hc hbd]
      have n1 := hL.neutralL b a l₃ d sg (by rw [g1]) sk hbd
      rw [n1] at ⊢
      have sbd : stepOK sig b l₃ d := by have := labComp_ok hL sg sk hbd; rwa [n1] at this
      rw [lcomp_steps ha hbd hc, hL.neutralL a b l₃ d sf g1.symm sbd hc]
    by_cases hbd : b = d
    · -- `b → c → b` are cancellation steps
      subst hbd
      obtain ⟨k2, k3⟩ := stepOK_back sig sg sk
      obtain ⟨g2, -, rfl, -⟩ := isCancel_iff.mp k2
      obtain ⟨-, -, rfl, -⟩ := isCancel_iff.mp k3
      rw [lcomp_back hb, lcomp_idr ha, lcomp_steps ha hb hac]
      have n1 := hL.neutralR a l₁ b c sf sg g2.symm hac
      rw [n1]
      have sac : stepOK sig a l₁ c := by have := labComp_ok hL sf sg hac; rwa [n1] at this
      rw [lcomp_steps hac hc ha, hL.neutralR a l₁ c b sac sk g2 ha]
    rw [lcomp_steps ha hb hac, lcomp_steps hb hc hbd]
    by_cases had : a = d
    · subst had; rw [lcomp_back hac, lcomp_back ha]
    rw [lcomp_steps hac hc had, lcomp_steps ha hbd had,
      hL.assoc _ _ _ _ _ _ _ sf sg sk hac hbd had]

/-! ## Deciding lawfulness of a finite table -/

variable (sig)

/-- Every point that can be valid: each generator of the signature in each orientation. -/
def cells : List Cell0 :=
  sig.gens.flatMap fun e => [⟨e.gen, .neg⟩, ⟨e.gen, .zero⟩, ⟨e.gen, .pos⟩]

/-- Candidate frame labels on an incidence into `b`: none, or a port of `b`'s entry. -/
def labelsInto (b : Cell0) : List (Option FrameLabel) :=
  none :: ((sig.find? b.gen).map (fun e => e.ports.map (some ·.1))).getD []

/-- All valid incidences. -/
def steps : List LMor :=
  ((cells sig).flatMap fun a => (cells sig).flatMap fun b =>
    (labelsInto sig b).map fun l => (a, l, b)).filter fun m => decide (stepOK sig m.1 m.2.1 m.2.2)

variable {sig}

theorem find?_eq_some {g : Gen} {e : GenEntry} (h : sig.find? g = some e) : e ∈ sig.gens ∧ e.gen = g := by
  unfold Signature.find? at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  exact ⟨hm, hp⟩

theorem mem_cells {a : Cell0} (h : ptOK sig a) : a ∈ cells sig := by
  unfold ptOK at h
  simp only [ops0] at h
  rcases h1 : findGen sig a.gen with e | e
  · simp [h1, bind, Except.bind] at h
  unfold findGen at h1
  split at h1
  · rename_i e' he
    cases h1
    obtain ⟨hm, hg⟩ := find?_eq_some he
    simp only [cells, List.mem_flatMap]
    refine ⟨e, hm, ?_⟩
    rcases a with ⟨g, o⟩
    simp only at hg
    subst hg
    cases o <;> simp
  · simp [raise] at h1

theorem checkLabel_some {s g : Gen} {fl : FrameLabel}
    (h : checkLabel sig s g (some fl) = .ok ()) :
    ∃ e, sig.find? g = some e ∧ (fl, s) ∈ e.ports := by
  unfold checkLabel findGen at h
  cases hfind : sig.find? g with
  | none => simp [hfind, raise, bind, Except.bind] at h
  | some e =>
    refine ⟨e, rfl, ?_⟩
    simp only [hfind, bind, Except.bind] at h
    cases hfr : e.framed
    · simp [hfr, raise] at h
    · simp only [hfr, Bool.not_true, Bool.false_eq_true, ite_false] at h
      by_cases c1 : fl.path.depth + 1 > g.dim
      · simp [c1, raise] at h
      simp only [c1, ite_false] at h
      by_cases c2 : fl.coords.isEmpty = true
      · simp [c2, raise] at h
      simp only [c2, ite_false, Bool.false_eq_true] at h
      cases c3 : badArity? (g.dim - 1 - fl.path.depth) fl.coords
      · simp only [c3] at h
        by_cases c4 : strictlySorted fl.coords = true
        · simp only [c4, Bool.not_true, Bool.false_eq_true, ite_false] at h
          cases c5 : e.ports.find? (·.1 == fl) with
          | none => simp [c5, raise] at h
          | some p =>
            obtain ⟨fl', g'⟩ := p
            have hm := List.mem_of_find?_eq_some c5
            have hp := List.find?_some c5
            simp only [beq_iff_eq] at hp
            subst hp
            by_cases c6 : g' = s
            · subst c6; exact hm
            · simp [c5, c6, raise] at h
        · simp [c4, raise] at h
      · simp [c3, raise] at h

theorem mem_labelsInto {a b : Cell0} {l : Option FrameLabel}
    (h : checkLabel sig a.gen b.gen l = .ok ()) : l ∈ labelsInto sig b := by
  cases l with
  | none => simp [labelsInto]
  | some fl =>
    obtain ⟨e, he, hm⟩ := checkLabel_some h
    simp only [labelsInto, he, Option.map_some, Option.getD_some, List.mem_cons, reduceCtorEq,
      List.mem_map, Option.some.injEq, false_or]
    exact ⟨_, hm, rfl⟩

theorem mem_steps {a b : Cell0} {l : Option FrameLabel} (h : stepOK sig a l b) : (a, l, b) ∈ steps sig := by
  obtain ⟨pa, pb, k, -⟩ := (stepOK_iff' sig).mp h
  have hl : l ∈ labelsInto sig b := by
    rcases k with k | ⟨-, k⟩
    · obtain ⟨-, -, rfl, -⟩ := isCancel_iff.mp k; simp [labelsInto]
    · exact mem_labelsInto k
  simp only [steps, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
  exact ⟨⟨a, mem_cells pa, b, mem_cells pb, l, hl, rfl⟩, h⟩

variable (sig)

/-- Decide `LabelLawful` by checking all pairs and triples of valid incidences. -/
def labelLawful? : Bool :=
  (steps sig).all (fun f => (steps sig).all fun g =>
    if f.2.2 = g.1 ∧ f.1 ≠ g.2.2 then
      (match sig.compose? f.2.1 f.2.2.gen g.2.1 g.2.2.gen with
        | some l => decide (stepOK sig f.1 l g.2.2)
        | none => false) &&
      (!(f.2.1 = none ∧ f.1.gen = f.2.2.gen) || decide (labComp sig none g.1 g.2.1 g.2.2 = g.2.1)) &&
      (!(g.2.1 = none ∧ g.1.gen = g.2.2.gen) || decide (labComp sig f.2.1 f.2.2 none g.2.2 = f.2.1)) &&
      (steps sig).all fun k =>
        if g.2.2 = k.1 ∧ f.2.2 ≠ k.2.2 ∧ f.1 ≠ k.2.2 then
          decide (labComp sig (labComp sig f.2.1 f.2.2 g.2.1 g.2.2) g.2.2 k.2.1 k.2.2 =
            labComp sig f.2.1 f.2.2 (labComp sig g.2.1 g.2.2 k.2.1 k.2.2) k.2.2)
        else true
    else true)

variable {sig}

theorem labelLawful?_sound (h : labelLawful? sig = true) : LabelLawful sig := by
  unfold labelLawful? at h
  rw [List.all_eq_true] at h
  have H : ∀ {a l₁ b l₂ c}, stepOK sig a l₁ b → stepOK sig b l₂ c → a ≠ c → _ :=
    fun h₁ h₂ hac => by
      have := List.all_eq_true.mp (h _ (mem_steps h₁)) _ (mem_steps h₂)
      simp only [hac, ne_eq, not_false_eq_true, and_self, ite_true, Bool.and_eq_true] at this
      exact this
  constructor
  · intro a l₁ b l₂ c h₁ h₂ hac
    obtain ⟨⟨⟨hc, -⟩, -⟩, -⟩ := H h₁ h₂ hac
    split at hc
    · rename_i l hl; exact ⟨l, hl, of_decide_eq_true hc⟩
    · cases hc
  · intro a b l c h₁ hg h₂ hac
    obtain ⟨⟨⟨-, hn⟩, -⟩, -⟩ := H h₁ h₂ hac
    simpa [hg] using hn
  · intro a l b c h₁ h₂ hg hac
    obtain ⟨⟨-, hn⟩, -⟩ := H h₁ h₂ hac
    simpa [hg] using hn
  · intro a l₁ b l₂ c l₃ d h₁ h₂ h₃ hac hbd had
    obtain ⟨-, hk⟩ := H h₁ h₂ hac
    have := List.all_eq_true.mp hk _ (mem_steps h₃)
    simpa [hbd, had] using this

end Diagram.Typing
