module

public import Diagram.Core.Check

/-!
# Diagram.Core.Rules — typed label-composition tables

A row `(l₁, mid, l₂, tgt) ↦ l` of a label table composes an incidence `a → mid` labelled
`l₁` with `mid → tgt` labelled `l₂`.  The row does not mention `a`, but the composite
`a → tgt` must carry a port of `tgt` typed by `a`'s generator.  A hand-written table can get
this wrong, so `Signature.rulesTyped` checks every row against every possible source
generator, and `comp_checkR` proves that under it the level-zero composite of two checked
incidences is a checked incidence.  K1's computed tables satisfy it, and so does the K0
monoid table (`Tests/Core/Rules.lean`).
-/

@[expose] public section

namespace Diagram.Core

namespace Signature

/-- A leg `s → t` of a composite: a valid label, or an unlabelled cancellation step of an
invertible generator (`s = t`, decision 13).  For a directed signature this is `checkLabel`. -/
def legOK (sig : Signature) (s t : Gen) (l : Option FrameLabel) : Bool :=
  isOk (checkLabel sig s t l) || (l.isNone && s == t && isInvertible sig s)

/-- A row is typed: for every source generator `s` for which both legs check, the result
label checks on `s → tgt`. -/
def rowTyped (sig : Signature) (r : LabelRule) : Bool :=
  sig.gens.all fun e =>
    !(legOK sig e.gen r.mid r.first && legOK sig r.mid r.tgt r.second) ||
      isOk (checkLabel sig e.gen r.tgt r.result)

/-- Every row of the label table is typed. -/
def rulesTyped (sig : Signature) : Bool := sig.rules.all (rowTyped sig)

end Signature

variable {sig : Signature}

theorem isOk_unit {x : Except CoreError Unit} : isOk x = true ↔ x = .ok () := by
  cases x <;> simp [isOk]

theorem findGen_ok {g : Gen} {e : GenEntry} (h : findGen sig g = .ok e) :
    e ∈ sig.gens ∧ e.gen = g := by
  unfold findGen Signature.find? at h
  split at h
  · rename_i e' he
    cases h
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [beq_iff_eq] at hp
    exact ⟨hm, hp⟩
  · simp [raise] at h

/-! ### Invertible generators and cancellation steps (decision 13) -/

theorem isInvertible_directed (hd : directed sig = true) (g : Gen) : isInvertible sig g = false := by
  unfold isInvertible
  cases hf : sig.find? g with
  | none => rfl
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp hd e hm
    simpa using this

theorem isCancel_iff {a b : Cell0} {l : Option FrameLabel} :
    isCancel sig a b l = true ↔
      b = ⟨a.gen, .zero⟩ ∧ a.ori ≠ .zero ∧ l = none ∧ isInvertible sig a.gen = true ∧
        0 < a.gen.dim := by
  obtain ⟨ga, oa⟩ := a; obtain ⟨gb, ob⟩ := b
  unfold isCancel
  cases l <;> cases oa <;> cases ob <;> by_cases hg : gb = ga <;> simp [hg]

theorem isCancel_directed (hd : directed sig = true) (a b : Cell0) (l : Option FrameLabel) :
    isCancel sig a b l = false := by
  cases h : isCancel sig a b l
  · rfl
  · have := (isCancel_iff.mp h).2.2.2.1
    rw [isInvertible_directed hd] at this; cases this

theorem oriOK_directed (hd : directed sig = true) (c : Cell0) : oriOK sig c = true ↔ c.ori = .pos := by
  unfold oriOK; rw [isInvertible_directed hd]; cases c.ori <;> simp

set_option linter.unusedSimpArgs false in
/-- What the level-zero check of a point says. -/
theorem checkD0_iff {c : Cell0} :
    (ops0 sig).checkD c = .ok () ↔ (∃ e, findGen sig c.gen = .ok e) ∧ oriOK sig c = true := by
  simp only [ops0]
  rcases h1 : findGen sig c.gen with e | ea <;> rcases h2 : oriOK sig c with _ | _ <;>
    simp [h1, h2, bind, Except.bind, raise, pure, Except.pure]

set_option linter.unusedSimpArgs false in
/-- What the level-zero check of an incidence says: both ends are known and allowed points, and
the incidence is a cancellation step or strictly raises dimension with a valid label. -/
theorem checkR_step_iff' {a b c : Cell0} {l : Option FrameLabel} :
    (ops0 sig).checkR (.step a b l) c = .ok b ↔
      a = c ∧ (∃ e, findGen sig a.gen = .ok e) ∧ (∃ e, findGen sig b.gen = .ok e) ∧
        oriOK sig a = true ∧ oriOK sig b = true ∧
        (isCancel sig a b l = true ∨
          (a.gen.dim < b.gen.dim ∧ checkLabel sig a.gen b.gen l = .ok ())) := by
  simp only [ops0]
  by_cases h0 : a = c
  · subst h0
    rcases h1 : findGen sig a.gen with e | ea <;>
      rcases h2 : findGen sig b.gen with e' | eb <;>
      rcases h5 : oriOK sig a with _ | _ <;>
      rcases h6 : oriOK sig b with _ | _ <;>
      rcases h7 : isCancel sig a b l with _ | _ <;>
      by_cases h3 : a.gen.dim < b.gen.dim <;>
      rcases h4 : checkLabel sig a.gen b.gen l with e'' | _ <;>
      simp [h1, h2, h3, h4, h5, h6, h7, bind, Except.bind, raise, pure, Except.pure]
  · simp [h0, raise, bind, Except.bind]

/-- A checked incidence joins distinct points. -/
theorem checkR_step_ne {a b c : Cell0} {l : Option FrameLabel}
    (h : (ops0 sig).checkR (.step a b l) c = .ok b) : a ≠ b := by
  obtain ⟨-, -, -, -, -, hc | ⟨hd, -⟩⟩ := checkR_step_iff'.mp h
  · obtain ⟨rfl, ho, -⟩ := isCancel_iff.mp hc
    intro e; exact ho (congrArg Cell0.ori e)
  · intro e; subst e; omega

/-- A checked incidence that is not a cancellation step strictly raises dimension. -/
theorem checkR_step_of_not_cancel {a b c : Cell0} {l : Option FrameLabel}
    (h : (ops0 sig).checkR (.step a b l) c = .ok b) (hc : isCancel sig a b l = false) :
    a = c ∧ (∃ e, findGen sig a.gen = .ok e) ∧ (∃ e, findGen sig b.gen = .ok e) ∧
      a.gen.dim < b.gen.dim ∧ checkLabel sig a.gen b.gen l = .ok () := by
  obtain ⟨h1, h2, h3, -, -, h4 | h4⟩ := checkR_step_iff'.mp h
  · rw [hc] at h4; cases h4
  · exact ⟨h1, h2, h3, h4⟩

/-- What the level-zero check of an incidence says, for a directed signature (no generator is
invertible): exactly what it said before decision 13, with positive ends. -/
theorem checkR_step_iff (hd : directed sig = true) {a b c : Cell0} {l : Option FrameLabel} :
    (ops0 sig).checkR (.step a b l) c = .ok b ↔
      a = c ∧ (∃ e, findGen sig a.gen = .ok e) ∧ (∃ e, findGen sig b.gen = .ok e) ∧
        a.ori = .pos ∧ b.ori = .pos ∧
        a.gen.dim < b.gen.dim ∧ checkLabel sig a.gen b.gen l = .ok () := by
  rw [checkR_step_iff', oriOK_directed hd, oriOK_directed hd, isCancel_directed hd]
  simp

theorem compose?_mem {l₁ l₂ : Option FrameLabel} {mid tgt : Gen} {l : Option FrameLabel}
    (h : sig.compose? l₁ mid l₂ tgt = some l) :
    ∃ r ∈ sig.rules, r.first = l₁ ∧ r.mid = mid ∧ r.second = l₂ ∧ r.tgt = tgt ∧ r.result = l := by
  unfold Signature.compose? at h
  cases hf : sig.rules.find? (fun r => r.first == l₁ && r.mid == mid && r.second == l₂ &&
      r.tgt == tgt) with
  | none => simp [hf] at h
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨r, hm, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2, h⟩

/-- **Composites of checked incidences check** when the table is typed. -/
theorem comp_checkR (hT : sig.rulesTyped = true) {a b c : Cell0} {l₁ l₂ : Option FrameLabel}
    {t : Rew0} (h1 : (ops0 sig).checkR (.step a b l₁) a = .ok b)
    (h2 : (ops0 sig).checkR (.step b c l₂) b = .ok c)
    (h3 : (ops0 sig).comp a (.step a b l₁) (.step b c l₂) = .ok t) :
    ∃ l, t = .step a c l ∧ (ops0 sig).checkR t a = .ok c := by
  obtain ⟨-, ⟨ea, hea⟩, -, oa, -, k1⟩ := checkR_step_iff'.mp h1
  obtain ⟨-, -, ⟨ec, hec⟩, -, oc, k2⟩ := checkR_step_iff'.mp h2
  simp only [ops0, ne_eq, not_true_eq_false, ↓reduceIte] at h3
  cases hc : sig.compose? l₁ b.gen l₂ c.gen with
  | none => simp [hc, raise] at h3
  | some l =>
    simp only [hc, Except.ok.injEq] at h3
    subst h3
    refine ⟨l, rfl, ?_⟩
    obtain ⟨r, hr, e1, e2, e3, e4, e5⟩ := compose?_mem hc
    have hrow : sig.rowTyped r = true := List.all_eq_true.mp hT r hr
    obtain ⟨hm, hg⟩ := findGen_ok hea
    have := List.all_eq_true.mp hrow ea hm
    rw [hg, e1, e2, e3, e4, e5] at this
    -- each leg is a labelled incidence or a cancellation step
    have leg : ∀ {x y : Cell0} {l' : Option FrameLabel},
        (isCancel sig x y l' = true ∨ (x.gen.dim < y.gen.dim ∧ checkLabel sig x.gen y.gen l' = .ok ())) →
        Signature.legOK sig x.gen y.gen l' = true := by
      intro x y l' h
      rcases h with h | ⟨-, h⟩
      · obtain ⟨rfl, -, rfl, hi, -⟩ := isCancel_iff.mp h
        simp [Signature.legOK, hi]
      · simp [Signature.legOK, isOk_unit.mpr h]
    rw [leg k1, leg k2] at this
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at this
    refine checkR_step_iff'.mpr ⟨rfl, ⟨ea, hea⟩, ⟨ec, hec⟩, oa, oc, Or.inr ⟨?_, isOk_unit.mp this⟩⟩
    -- at most one leg is a cancellation step, and the other raises dimension
    rcases k1 with k1 | ⟨d1, -⟩ <;> rcases k2 with k2 | ⟨d2, -⟩
    · obtain ⟨rfl, -, -, -⟩ := isCancel_iff.mp k1
      exact absurd (isCancel_iff.mp k2).2.1 (by simp)
    · obtain ⟨rfl, -, -, -⟩ := isCancel_iff.mp k1; simpa using d2
    · obtain ⟨rfl, -, -, -⟩ := isCancel_iff.mp k2; simpa using d1
    · omega

end Diagram.Core
