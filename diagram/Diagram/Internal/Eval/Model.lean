module

public import Diagram.Internal.Cell
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Diagram.Internal.Eval.Model — stated models of a checked presentation (PLAN §7.1 K1)

A *stated model* of a checked presentation `P` in dimension `n ≤ 2` interprets the generators
of dimension `≤ n` as cells of a Lean structure, and proves every declaration of dimension
`n + 1` (cell or relation) and every relation of dimension `≤ n` as an **equation** between
the interpretations of its two sides.  Nothing is generated: a model is a Lean term, and a
model that omits a proof does not typecheck (`Tests/Internal/Eval.lean`).

* `Model0 P α` — `n = 0`, a set: points, and 1-dimensional declarations as equalities.
* `Model1 P C` — `n = 1`, a Mathlib category.  A 1-diagram is a *word* of letters (one per
  cospan), and its value is the unbiased composite `evalW` of the letters: one composite for
  each composable word, with `evalW_append` as the unbiased associativity law.
* `Model2 P B` — `n = 2`, a strict 2-category (`Bicategory` with `Bicategory.Strict`); a
  monoidal category is the one-object case (`MonoidalSingleObj`).  A 2-cell is evaluated
  through its *events* (one generator per singular height, `evalSeq`); 3-dimensional
  declarations are equations between event evaluations.

## Typing is syntactic and decided

A model assigns each generator a cell on the interpretation of its **declared** boundary
(`bd1`, `bd2`).  A letter of a word is typed when its cospan is `x → g ← y` with the source
and target ports of `g` and `g : x → y` declared (`letter?`).  An event `(k, i)` of a word
`w` is typed when the block of `w` at `k` is the declared source of the 2-generator `i`
(`evOK`).  These are Boolean checks on codes; evaluation is defined on their proofs, so a
value is never produced for an ill-typed code.  (That a checked, locally typed code passes
them is the resolution theorem; see `docs-notes/K1-eval.md`.)

The value of a word `w` from the object `a` to `b` is `evalW G a w b h`, a morphism
`G.obj a ⟶ G.obj b`.  Proofs `h` of typing are propositions, so values do not depend on them.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory Bicategory

universe w v u

/-- A word: the cospans of a 1-diagram (one letter per singular height). -/
abbrev Word := List (Cospan (Rew 0))

/-! ## Declared boundaries -/

section Bdry

variable (P : CheckedPres)

/-- The declared endpoints (generator ids) of a 1-dimensional declaration of kind `k`. -/
def bd1 (k : GenKind) (i : Nat) : Option (Nat × Nat) :=
  match P.pres.gens[i]? with
  | some { kind := k', bdry := some ⟨0, s, t⟩, .. } =>
    if k' = k then some ((show Cell0 from s).gen.id, (show Cell0 from t).gen.id) else none
  | _ => none

/-- The declared boundary 1-diagrams of a 2-dimensional declaration of kind `k`. -/
def bd2 (k : GenKind) (i : Nat) : Option (Diag 1 × Diag 1) :=
  match P.pres.gens[i]? with
  | some { kind := k', bdry := some ⟨1, s, t⟩, .. } => if k' = k then some (s, t) else none
  | _ => none

/-- The declared boundary 2-diagrams of a 3-dimensional declaration of kind `k`. -/
def bd3 (k : GenKind) (i : Nat) : Option (Diag 2 × Diag 2) :=
  match P.pres.gens[i]? with
  | some { kind := k', bdry := some ⟨2, s, t⟩, .. } => if k' = k then some (s, t) else none
  | _ => none

/-- The single cospan of the atomic double cone of the 2-generator `i`. -/
def atom2 (i : Nat) : Option (Cospan (Rew 1)) :=
  match P.cones[i]? with
  | some (some d) =>
    match asDim 2 d with
    | some (d : Diag 2) =>
      match (show DiagN (Diag 1) (Rew 1) from d).cospans with
      | [c] => some c
      | _ => none
    | none => none
  | _ => none

theorem bd1_none {k : GenKind} {i : Nat} (h : P.pres.gens.length ≤ i) : bd1 P k i = none := by
  simp [bd1, List.getElem?_eq_none h]

theorem bd2_none {k : GenKind} {i : Nat} (h : P.pres.gens.length ≤ i) : bd2 P k i = none := by
  simp [bd2, List.getElem?_eq_none h]

theorem bd3_none {k : GenKind} {i : Nat} (h : P.pres.gens.length ≤ i) : bd3 P k i = none := by
  simp [bd3, List.getElem?_eq_none h]

end Bdry

/-! ## Letters and words -/

/-- The source port of a 1-generator. -/
def srcPort : FrameLabel := ⟨⟨.source, 0⟩, [[]]⟩
/-- The target port of a 1-generator. -/
def tgtPort : FrameLabel := ⟨⟨.target, 0⟩, [[]]⟩

/-- A typed letter: a weak unit, or the 1-generator `i` ending at the point `b`. -/
inductive Letter where
  | unit
  | gen (i b : Nat)
  deriving DecidableEq, Repr

/-- The end point of a letter starting at `a`. -/
def Letter.tgt (a : Nat) : Letter → Nat
  | .unit => a
  | .gen _ b => b

section Words

variable (P : CheckedPres)

/-- Read a cospan as a letter starting at the point `a`: a weak unit `x → x ← x`
(identity legs), or `x → g ← y` through the source and target ports of a positively
oriented 1-generator `g : x → y` (as declared). -/
def letter? (a : Nat) (c : Cospan (Rew 0)) : Option Letter :=
  match (show Cospan Rew0 from c) with
  | ⟨.id, .id⟩ => some .unit
  | ⟨.step x g l, .step y g' l'⟩ =>
    if x.gen.id = a ∧ x.ori = .pos ∧ y.ori = .pos ∧ g = g' ∧ g.ori = .pos ∧ l = some srcPort ∧
        l' = some tgtPort ∧ bd1 P .cell g.gen.id = some (a, y.gen.id) then
      some (.gen g.gen.id y.gen.id)
    else none
  | _ => none

theorem letter?_gen {a i b : Nat} {c : Cospan (Rew 0)} (h : letter? P a c = some (.gen i b)) :
    bd1 P .cell i = some (a, b) := by
  unfold letter? at h
  split at h
  · simp at h
  · split_ifs at h with hc
    · simp only [Option.some.injEq, Letter.gen.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hc.2.2.2.2.2.2.2
  · simp at h

/-- The end point of a word from `a`, if every letter is typed. -/
def wEnd (a : Nat) : Word → Option Nat
  | [] => some a
  | c :: w => (letter? P a c).bind fun L => wEnd (L.tgt a) w

theorem wEnd_cons {a : Nat} {c : Cospan (Rew 0)} {w : Word} {L : Letter}
    (hl : letter? P a c = some L) : wEnd P a (c :: w) = wEnd P (L.tgt a) w := by
  simp [wEnd, hl]

theorem wEnd_append (a : Nat) (u v : Word) :
    wEnd P a (u ++ v) = (wEnd P a u).bind fun x => wEnd P x v := by
  induction u generalizing a with
  | nil => simp [wEnd]
  | cons c u ih =>
    simp only [List.cons_append, wEnd]
    cases letter? P a c with
    | none => rfl
    | some L => simp [ih]

theorem wEnd_append_of {a x : Nat} {u : Word} (v : Word) (hu : wEnd P a u = some x) :
    wEnd P a (u ++ v) = wEnd P x v := by
  rw [wEnd_append, hu]; rfl

end Words

/-! ## Generators in dimensions 0 and 1 -/

/-- Points and 1-generators, interpreted in a category structure: each 1-generator
`i : a → b` (as declared) is a morphism between the interpreted points. -/
structure Gens1 (P : CheckedPres) (C : Type u) [CategoryStruct.{v} C] where
  /-- Interpretation of points (by generator id). -/
  obj : Nat → C
  /-- Interpretation of 1-generators on their declared boundary. -/
  hom : (i a b : Nat) → bd1 P .cell i = some (a, b) → (obj a ⟶ obj b)

namespace Gens1

variable {P : CheckedPres} {C : Type u} [CategoryStruct.{v} C] (G : Gens1 P C)

/-- The value of a typed letter. -/
def evalL {a : Nat} {c : Cospan (Rew 0)} : (L : Letter) → letter? P a c = some L →
    (G.obj a ⟶ G.obj (L.tgt a))
  | .unit, _ => 𝟙 _
  | .gen i b, h => G.hom i a b (letter?_gen P h)

/-- The unbiased composite of a typed word from `a` to `b`. -/
def evalW : (a : Nat) → (w : Word) → (b : Nat) → wEnd P a w = some b → (G.obj a ⟶ G.obj b)
  | a, [], b, h => eqToHom (congrArg G.obj (Option.some.inj h))
  | a, c :: w, b, h =>
    match hl : letter? P a c with
    | some L => G.evalL L hl ≫ evalW (L.tgt a) w b (by rw [wEnd_cons P hl] at h; exact h)
    | none => absurd h (by simp [wEnd, hl])

theorem evalW_nil (a : Nat) (h : wEnd P a [] = some a) : G.evalW a [] a h = 𝟙 _ := rfl

theorem evalW_cons {a b : Nat} {c : Cospan (Rew 0)} {w : Word} {L : Letter}
    (hl : letter? P a c = some L) (h : wEnd P a (c :: w) = some b) :
    G.evalW a (c :: w) b h =
      G.evalL L hl ≫ G.evalW (L.tgt a) w b (by rw [wEnd_cons P hl] at h; exact h) := by
  conv_lhs => unfold evalW
  split
  · rename_i L' hl'
    have : L' = L := Option.some.inj (hl'.symm.trans hl)
    subst this
    rfl
  · rename_i hl'
    rw [hl] at hl'
    exact absurd hl' (by simp)

/-- `evalW` only depends on the word, not on how it is presented. -/
theorem evalW_congr {a b : Nat} {w w' : Word} (e : w = w') (h : wEnd P a w = some b)
    (h' : wEnd P a w' = some b) : G.evalW a w b h = G.evalW a w' b h' := by
  subst e; rfl

end Gens1

section Assoc

variable {P : CheckedPres} {C : Type u} [Category.{v} C] (G : Gens1 P C)

/-- Unbiased associativity: the value of a concatenation is the composite of the values. -/
theorem Gens1.evalW_append {a x b : Nat} (u v : Word) (hu : wEnd P a u = some x)
    (h : wEnd P a (u ++ v) = some b) :
    G.evalW a (u ++ v) b h =
      G.evalW a u x hu ≫ G.evalW x v b (by rw [wEnd_append_of P v hu] at h; exact h) := by
  induction u generalizing a with
  | nil =>
    have : a = x := Option.some.inj hu
    subst this
    simp [Gens1.evalW_nil]
  | cons c u ih =>
    have hc : (letter? P a c).isSome := by
      cases hl : letter? P a c <;> simp_all [wEnd]
    obtain ⟨L, hl⟩ := Option.isSome_iff_exists.mp hc
    rw [show G.evalW a (c :: u ++ v) b h = G.evalW a (c :: (u ++ v)) b h from rfl,
      G.evalW_cons hl, G.evalW_cons hl, ih (by rw [wEnd_cons P hl] at hu; exact hu),
      Category.assoc]

/-- The value of a word in three parts. -/
theorem Gens1.evalW_append₃ {a x y b : Nat} (u s v : Word) (hu : wEnd P a u = some x)
    (hs : wEnd P x s = some y) (hv : wEnd P y v = some b) (h : wEnd P a (u ++ s ++ v) = some b) :
    G.evalW a (u ++ s ++ v) b h = G.evalW a u x hu ≫ G.evalW x s y hs ≫ G.evalW y v b hv := by
  have hus : wEnd P a (u ++ s) = some y := by rw [wEnd_append_of P s hu]; exact hs
  rw [G.evalW_append (u ++ s) v hus, G.evalW_append u s hu, Category.assoc]

end Assoc

/-! ## Models in dimensions 0 and 1 -/

/-- A model in dimension 0: a set, with every 1-dimensional declaration (cell or
relation) between points holding as an equality. -/
structure Model0 (P : CheckedPres) (α : Type u) where
  /-- Interpretation of points. -/
  obj : Nat → α
  /-- 1-cells and 1-relations are equalities of points. -/
  eq1 : ∀ k i a b, bd1 P k i = some (a, b) → obj a = obj b

/-- A model in dimension 1: a category, with 2-dimensional declarations (cells or
relations) and 1-dimensional relations holding as equalities. -/
structure Model1 (P : CheckedPres) (C : Type u) [Category.{v} C] extends Gens1 P C where
  /-- 1-relations are equalities of points. -/
  rel1 : ∀ i a b, bd1 P .relation i = some (a, b) → obj a = obj b
  /-- 2-cells and 2-relations are equalities of composites. -/
  eq2 : ∀ k i (s t : Diag 1), bd2 P k i = some (s, t) → ∀ a b (hs : wEnd P a s.cospans = some b)
    (ht : wEnd P a t.cospans = some b), s.src.gen.id = a →
    toGens1.evalW a s.cospans b hs = toGens1.evalW a t.cospans b ht

/-! ## Events -/

section Events

variable (P : CheckedPres)

/-- An event: the 2-generator `e.2` applied at letter offset `e.1`. -/
abbrev Event := Nat × Nat

/-- Is the event `e` typed on the word `w` from `a` to `b`?  The block of `w` at `e.1` is the
declared source `s` of `e.2`, the prefix ends at the start point of `s`, both declared
boundaries are typed words between the same points, and the offset is within the word. -/
def evOK (a b : Nat) (w : Word) (e : Event) : Prop :=
  ∃ s t x y, bd2 P .cell e.2 = some (s, t) ∧ wEnd P a (w.take e.1) = some x ∧
    s.src.gen.id = x ∧ wEnd P x s.cospans = some y ∧ wEnd P x t.cospans = some y ∧
    (w.drop e.1).take s.cospans.length = s.cospans ∧
    wEnd P y (w.drop (e.1 + s.cospans.length)) = some b ∧ e.1 ≤ w.length

/-- The word after an event. -/
def evApply (w : Word) (e : Event) : Word :=
  match bd2 P .cell e.2 with
  | some (s, t) => w.take e.1 ++ t.cospans ++ w.drop (e.1 + s.cospans.length)
  | none => w

/-- Boolean form of `evOK`, used to decide it. -/
def evOKb (a b : Nat) (w : Word) (e : Event) : Bool :=
  match bd2 P .cell e.2, wEnd P a (w.take e.1) with
  | some (s, t), some x =>
    match wEnd P x s.cospans with
    | some y => decide (s.src.gen.id = x) && decide (wEnd P x t.cospans = some y) &&
        decide ((w.drop e.1).take s.cospans.length = s.cospans) &&
        decide (wEnd P y (w.drop (e.1 + s.cospans.length)) = some b) && decide (e.1 ≤ w.length)
    | none => false
  | _, _ => false

theorem evOKb_iff (a b : Nat) (w : Word) (e : Event) : evOKb P a b w e = true ↔ evOK P a b w e := by
  unfold evOKb evOK
  constructor
  · intro h
    split at h
    · rename_i s t x hst hx
      split at h
      · rename_i y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨s, t, x, y, hst, hx, h.1.1.1.1, hy, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · simp at h
    · simp at h
  · rintro ⟨s, t, x, y, hst, hx, h1, hy, h2, h3, h4, h5⟩
    rw [hst, hx]
    simp only [hy, h1, h2, h3, h4, h5, decide_true, Bool.and_self]

instance (a b : Nat) (w : Word) (e : Event) : Decidable (evOK P a b w e) :=
  decidable_of_iff _ (evOKb_iff P a b w e)

theorem evOK.split {a b : Nat} {w : Word} {e : Event} {s t : Diag 1}
    (hst : bd2 P .cell e.2 = some (s, t))
    (h : evOK P a b w e) : w = w.take e.1 ++ s.cospans ++ w.drop (e.1 + s.cospans.length) := by
  obtain ⟨s', t', x, y, hst', -, -, -, -, h3, -⟩ := h
  rw [hst] at hst'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
  calc w = w.take e.1 ++ w.drop e.1 := (List.take_append_drop _ _).symm
    _ = w.take e.1 ++ ((w.drop e.1).take s.cospans.length ++ (w.drop e.1).drop s.cospans.length) := by
        rw [List.take_append_drop s.cospans.length (w.drop e.1)]
    _ = _ := by rw [h3, List.drop_drop, List.append_assoc]

theorem evOK.src_end {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) :
    wEnd P a w = some b := by
  have h0 := h
  obtain ⟨s, t, x, y, hst, hx, -, hs, -, -, hv, -⟩ := h
  rw [evOK.split P hst h0, wEnd_append_of P _ (by rw [wEnd_append_of P _ hx]; exact hs), hv]

theorem evOK.tgt_end {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) :
    wEnd P a (evApply P w e) = some b := by
  obtain ⟨s, t, x, y, hst, hx, -, -, ht, -, hv, -⟩ := h
  simp only [evApply, hst]
  rw [wEnd_append_of P _ (by rw [wEnd_append_of P _ hx]; exact ht), hv]

/-- Is the event list `es` typed from the word `w` (all words from `a` to `b`)? -/
def seqOK (a b : Nat) : Word → List Event → Prop
  | w, [] => wEnd P a w = some b
  | w, e :: es => evOK P a b w e ∧ seqOK a b (evApply P w e) es

instance (a b : Nat) : (w : Word) → (es : List Event) → Decidable (seqOK P a b w es)
  | w, [] => inferInstanceAs (Decidable (wEnd P a w = some b))
  | w, e :: es =>
    have := (inferInstance : Decidable (evOK P a b w e))
    have := (instDecidableSeqOK a b (evApply P w e) es)
    inferInstanceAs (Decidable (_ ∧ _))

/-- The word after an event list. -/
def seqApply : Word → List Event → Word
  | w, [] => w
  | w, e :: es => seqApply (evApply P w e) es

theorem seqOK.src_end {a b : Nat} : {w : Word} → {es : List Event} → seqOK P a b w es →
    wEnd P a w = some b
  | _, [], h => h
  | _, _ :: _, h => h.1.src_end

theorem seqOK.tgt_end {a b : Nat} : {w : Word} → {es : List Event} → seqOK P a b w es →
    wEnd P a (seqApply P w es) = some b
  | _, [], h => h
  | w, e :: es, h => seqOK.tgt_end (w := evApply P w e) (es := es) h.2

theorem seqApply_append (w : Word) (es fs : List Event) :
    seqApply P w (es ++ fs) = seqApply P (seqApply P w es) fs := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih => exact ih _

theorem seqOK_append {a b : Nat} {w : Word} {es fs : List Event} :
    seqOK P a b w (es ++ fs) ↔ seqOK P a b w es ∧ seqOK P a b (seqApply P w es) fs := by
  induction es generalizing w with
  | nil => exact ⟨fun h => ⟨seqOK.src_end P h, h⟩, fun h => h.2⟩
  | cons e es ih =>
    simp only [List.cons_append, seqOK, seqApply, ih]
    tauto

/-- The code of an event: the atomic cospan of its generator, shifted to its offset. -/
def evCode (e : Event) : Option (Cospan (Rew 1)) :=
  (atom2 P e.2).map (Cospan.shift 1 [e.1])

/-- The code of an event list: the cospans of the 2-diagram it forms. -/
def seqCode (es : List Event) : Option (List (Cospan (Rew 1))) :=
  es.mapM (evCode P)

end Events

/-! ## Codes of heights

A cospan of a 2-diagram may hold several cones: disjoint events at one singular height. A
*height* is the list of its events, left to right, each at its offset in the source word of the
height (`Eval.Height`). Their codes are defined here, so that the 3-dimensional declarations of
`Model2` can be stated on heights. -/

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

/-- One event per height, as heights. -/
theorem flat_singletons (es : List Event) : flat (es.map ([·])) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

/-- Every event of a typed event list is declared. -/
theorem seqOK.bd2 (P : CheckedPres) {a b : Nat} : ∀ {w : Word} {es : List Event},
    seqOK P a b w es → ∀ e ∈ es, ∃ s t, bd2 P .cell e.2 = some (s, t)
  | _, [], _, _, he => absurd he List.not_mem_nil
  | _, e' :: es, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨s, t, -, -, hst, -⟩ := h.1
      exact ⟨s, t, hst⟩
    · exact seqOK.bd2 P h.2 e he

/-- **The code of one-event heights** is the code of the event list (each event declared). -/
theorem heightsCode_singletons (P : CheckedPres) :
    ∀ {es : List Event}, (∀ e ∈ es, ∃ s t, bd2 P .cell e.2 = some (s, t)) →
      heightsCode P (es.map ([·])) = seqCode P es
  | [], _ => rfl
  | e :: es, h => by
    obtain ⟨s, t, hst⟩ := h e List.mem_cons_self
    have ih := heightsCode_singletons P (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [heightsCode, seqCode, List.map_cons, List.mapM_cons] at ih ⊢
    rw [heightCode_single P hst, ih]


/-! ## Generators in dimension 2 -/

/-- Points, 1- and 2-generators in a bicategory: each 2-generator `i : s ⇒ t` (as declared)
is a 2-cell between the composites of its declared boundary words. -/
structure Gens2 (P : CheckedPres) (B : Type u) [Bicategory.{w, v} B] extends Gens1 P B where
  /-- Interpretation of 2-generators on their declared boundary. -/
  hom2 : (i : Nat) → (s t : Diag 1) → bd2 P .cell i = some (s, t) → (a b : Nat) →
    s.src.gen.id = a → (hs : wEnd P a s.cospans = some b) → (ht : wEnd P a t.cospans = some b) →
    (toGens1.evalW a s.cospans b hs ⟶ toGens1.evalW a t.cospans b ht)

namespace Gens2

variable {P : CheckedPres} {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- The value of a typed event: the generator, whiskered by the values of the prefix and the
suffix of the word, between the values of the words before and after. -/
def evalEv (a b : Nat) (w : Word) (e : Event) (h : evOK P a b w e) :
    G.evalW a w b h.src_end ⟶ G.evalW a (evApply P w e) b h.tgt_end :=
  match hst : bd2 P .cell e.2, hx : wEnd P a (w.take e.1) with
  | some (s, t), some x =>
    match hy : wEnd P x s.cospans with
    | some y =>
      have hsx : s.src.gen.id = x := by
        obtain ⟨s', t', x', y', hst', hx', h1, -⟩ := h
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        exact h1
      have ht : wEnd P x t.cospans = some y := by
        obtain ⟨s', t', x', y', hst', hx', -, hy', h2, -⟩ := h
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        rw [hy] at hy'; obtain rfl := Option.some.inj hy'
        exact h2
      have hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b := by
        obtain ⟨s', t', x', y', hst', hx', -, hy', -, -, h4, -⟩ := h
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        rw [hy] at hy'; obtain rfl := Option.some.inj hy'
        exact h4
      have hw := evOK.split P hst h
      have hw' : evApply P w e = w.take e.1 ++ t.cospans ++ w.drop (e.1 + s.cospans.length) := by
        simp only [evApply, hst]
      have E1 : G.evalW a w b h.src_end =
          (G.evalW a (w.take e.1) x hx ≫ G.evalW x s.cospans y hy) ≫ G.evalW y _ b hv := by
        rw [G.evalW_congr hw _ (by rw [← hw]; exact h.src_end), G.evalW_append₃ _ _ _ hx hy hv,
          Bicategory.Strict.assoc]
      have E2 : (G.evalW a (w.take e.1) x hx ≫ G.evalW x t.cospans y ht) ≫ G.evalW y _ b hv =
          G.evalW a (evApply P w e) b h.tgt_end := by
        rw [G.evalW_congr hw' _ (by rw [← hw']; exact h.tgt_end), G.evalW_append₃ _ _ _ hx ht hv,
          Bicategory.Strict.assoc]
      eqToHom E1 ≫ (G.evalW a _ x hx ◁ G.hom2 e.2 s t hst x y hsx hy ht) ▷ G.evalW y _ b hv ≫
        eqToHom E2
    | none => absurd h (by
        rintro ⟨s', t', x', y', hst', hx', -, hy', -⟩
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        rw [hy] at hy'; exact absurd hy' (by simp))
  | none, _ => absurd h (by
      rintro ⟨s', t', x', y', hst', -⟩
      rw [hst] at hst'; exact absurd hst' (by simp))
  | some _, none => absurd h (by
      rintro ⟨s', t', x', y', -, hx', -⟩
      rw [hx] at hx'; exact absurd hx' (by simp))

theorem evEq1 {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1} {x y : Nat}
    (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (hy : wEnd P x s.cospans = some y) (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b) :
    G.evalW a w b h.src_end =
      (G.evalW a (w.take e.1) x hx ≫ G.evalW x s.cospans y hy) ≫ G.evalW y _ b hv := by
  rw [G.evalW_congr (evOK.split P hst h) _ (by rw [← evOK.split P hst h]; exact h.src_end),
    G.evalW_append₃ _ _ _ hx hy hv, Bicategory.Strict.assoc]

theorem evEq2 {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1} {x y : Nat}
    (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (ht : wEnd P x t.cospans = some y) (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b) :
    (G.evalW a (w.take e.1) x hx ≫ G.evalW x t.cospans y ht) ≫ G.evalW y _ b hv =
      G.evalW a (evApply P w e) b h.tgt_end := by
  have hw' : evApply P w e = w.take e.1 ++ t.cospans ++ w.drop (e.1 + s.cospans.length) := by
    simp only [evApply, hst]
  rw [G.evalW_congr hw' _ (by rw [← hw']; exact h.tgt_end), G.evalW_append₃ _ _ _ hx ht hv,
    Bicategory.Strict.assoc]

/-- The value of an event, from its data. -/
theorem evalEv_eq {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1}
    {x y : Nat} (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (hy : wEnd P x s.cospans = some y) (hsx : s.src.gen.id = x) (ht : wEnd P x t.cospans = some y)
    (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b) :
    G.evalEv a b w e h = eqToHom (G.evEq1 h hst hx hy hv) ≫
      (G.evalW a _ x hx ◁ G.hom2 e.2 s t hst x y hsx hy ht) ▷ G.evalW y _ b hv ≫
      eqToHom (G.evEq2 h hst hx ht hv) := by
  unfold Gens2.evalEv
  split
  · rename_i s' t' x' hst' hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hst'.symm.trans hst))
    obtain rfl := Option.some.inj (hx'.symm.trans hx)
    split
    · rename_i y' hy'
      obtain rfl := Option.some.inj (hy'.symm.trans hy)
      rfl
    · rename_i hy'
      exact absurd (hy'.symm.trans hy) (by simp)
  · rename_i hst'
    exact absurd (hst'.symm.trans hst) (by simp)
  · rename_i _ hx'
    exact absurd (hx'.symm.trans hx) (by simp)

/-- The value of a typed event list: the vertical composite of its events. -/
def evalSeq (a b : Nat) : (w : Word) → (es : List Event) → (h : seqOK P a b w es) →
    (G.evalW a w b h.src_end ⟶ G.evalW a (seqApply P w es) b h.tgt_end)
  | _, [], _ => 𝟙 _
  | w, e :: es, h => G.evalEv a b w e h.1 ≫ evalSeq a b (evApply P w e) es h.2

end Gens2

/-! ## Models in dimension 2 -/

/-- A model in dimension 2: a strict 2-category, with 3-dimensional declarations (cells or
relations) and lower relations holding as equalities.  A 3-dimensional declaration `s ⇛ t`
asks that any two event lists forming `s` and `t` have equal values. -/
structure Model2 (P : CheckedPres) (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    extends Gens2 P B where
  /-- 1-relations are equalities of points. -/
  rel1 : ∀ i a b, bd1 P .relation i = some (a, b) → obj a = obj b
  /-- 2-relations are equalities of composites. -/
  rel2 : ∀ i (s t : Diag 1), bd2 P .relation i = some (s, t) → ∀ a b
    (hs : wEnd P a s.cospans = some b) (ht : wEnd P a t.cospans = some b), s.src.gen.id = a →
    toGens1.evalW a s.cospans b hs = toGens1.evalW a t.cospans b ht
  /-- 3-cells and 3-relations are equalities of 2-cells: for every resolution of the two sides
  into heights (several events per height, each height applied right to left, `flat`). -/
  eq3 : ∀ k i (s t : Diag 2), bd3 P k i = some (s, t) → ∀ a b (hs hs' : List (List Event))
    (h : seqOK P a b s.src.cospans (flat hs)) (h' : seqOK P a b s.src.cospans (flat hs')),
    s.src.src.gen.id = a → heightsCode P hs = some s.cospans → heightsCode P hs' = some t.cospans →
    (hw : seqApply P s.src.cospans (flat hs) = seqApply P s.src.cospans (flat hs')) →
    toGens2.evalSeq a b _ (flat hs) h ≫ eqToHom (toGens1.evalW_congr hw _ _) =
      toGens2.evalSeq a b _ (flat hs') h'

end Diagram.Internal.Eval
