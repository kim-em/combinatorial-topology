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

/-- A row is typed: for every source generator `s` for which both legs check, the result
label checks on `s → tgt`. -/
def rowTyped (sig : Signature) (r : LabelRule) : Bool :=
  sig.gens.all fun e =>
    !(isOk (checkLabel sig e.gen r.mid r.first) && isOk (checkLabel sig r.mid r.tgt r.second)) ||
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

set_option linter.unusedSimpArgs false in
/-- What the level-zero check of an incidence says. -/
theorem checkR_step_iff {a b c : Cell0} {l : Option FrameLabel} :
    (ops0 sig).checkR (.step a b l) c = .ok b ↔
      a = c ∧ (∃ e, findGen sig a.gen = .ok e) ∧ (∃ e, findGen sig b.gen = .ok e) ∧
        a.gen.dim < b.gen.dim ∧ checkLabel sig a.gen b.gen l = .ok () := by
  simp only [ops0]
  by_cases h0 : a = c
  · subst h0
    rcases h1 : findGen sig a.gen with e | ea <;>
      rcases h2 : findGen sig b.gen with e' | eb <;>
      by_cases h3 : a.gen.dim < b.gen.dim <;>
      rcases h4 : checkLabel sig a.gen b.gen l with e'' | _ <;>
      simp [h1, h2, h3, h4, bind, Except.bind, raise, pure, Except.pure]
  · simp [h0, raise, bind, Except.bind]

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
  obtain ⟨-, ⟨ea, hea⟩, -, d1, c1⟩ := checkR_step_iff.mp h1
  obtain ⟨-, -, ⟨ec, hec⟩, d2, c2⟩ := checkR_step_iff.mp h2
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
    rw [hg, e1, e2, e3, e4, e5, isOk_unit.mpr c1, isOk_unit.mpr c2] at this
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at this
    exact checkR_step_iff.mpr ⟨rfl, ⟨ea, hea⟩, ⟨ec, hec⟩, by omega, isOk_unit.mp this⟩

end Diagram.Core
