module

public import Diagram.Internal.Eval.Height
public import Diagram.Internal.Eval.Model3

/-!
# Diagram.Internal.Eval.Sides — the sides of 3-dimensional declarations resolve (PLAN §7.1 K1)

The obligation `Model2.eq3` (and `Model3.rel3`) of a 3-dimensional declaration quantifies over
the resolutions of its two sides into heights. It is vacuous for a declaration whose sides do not
resolve. `SidesResolve P` (decided by `sidesResolveB`) says that the sides of every
3-dimensional declaration resolve into heights, from the source word of the source, with the same
final word. Under it, every 3-dimensional declaration holds as an equation of 2-cells in every
model (`Model2.eq3_of_sides`, `Model3.rel3_of_sides`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory Bicategory

universe w₃ w₂ w v u

/-- The two sides of a 3-dimensional declaration `s ⇒ t` resolve into heights `hs`, `hs'` on the
source word of `s`, from `a` to `b`, with the same final word. -/
structure SidesRes (P : CheckedPres) (s t : Diag 2) where
  b : Nat
  hs : List (List Event)
  hs' : List (List Event)
  ok : seqOK P s.src.src.gen.id b s.src.cospans (flat hs)
  ok' : seqOK P s.src.src.gen.id b s.src.cospans (flat hs')
  code : heightsCode P hs = some s.cospans
  code' : heightsCode P hs' = some t.cospans
  tgt : seqApply P s.src.cospans (flat hs) = seqApply P s.src.cospans (flat hs')

/-- **The sides of every 3-dimensional declaration resolve into heights.** -/
def SidesResolve (P : CheckedPres) : Prop :=
  ∀ k i (s t : Diag 2), bd3 P k i = some (s, t) → Nonempty (SidesRes P s t)

/-- Decide that the sides of one declaration resolve. -/
def sidesResolve1 (P : CheckedPres) (s t : Diag 2) : Bool :=
  match wEnd P s.src.src.gen.id s.src.cospans with
  | some b =>
    match resolveH P s.src.src.gen.id b s.src.cospans s.cospans,
        resolveH P s.src.src.gen.id b s.src.cospans t.cospans with
    | some hs, some hs' =>
      decide (seqApply P s.src.cospans (flat hs) = seqApply P s.src.cospans (flat hs'))
    | _, _ => false
  | none => false

theorem sidesResolve1_sound {P : CheckedPres} {s t : Diag 2} (h : sidesResolve1 P s t = true) :
    Nonempty (SidesRes P s t) := by
  unfold sidesResolve1 at h
  split at h
  · rename_i b hb
    split at h
    · rename_i hs hs' h1 h2
      obtain ⟨ok, code⟩ := resolveH_sound P h1
      obtain ⟨ok', code'⟩ := resolveH_sound P h2
      exact ⟨⟨b, hs, hs', ok, ok', code, code', of_decide_eq_true h⟩⟩
    · cases h
  · cases h

/-- Decide `SidesResolve` (declarations beyond the list have no boundary). -/
def sidesResolveB (P : CheckedPres) : Bool :=
  (List.range P.pres.gens.length).all fun i =>
    [GenKind.cell, GenKind.relation].all fun k =>
      match bd3 P k i with
      | some (s, t) => sidesResolve1 P s t
      | none => true

theorem sidesResolve_of_sidesResolveB {P : CheckedPres} (h : sidesResolveB P = true) :
    SidesResolve P := by
  intro k i s t hst
  by_cases hi : i < P.pres.gens.length
  · have hk := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) k
      (by cases k <;> simp)
    rw [hst] at hk
    exact sidesResolve1_sound hk
  · rw [bd3_none P (by omega)] at hst
    cases hst

/-- **Every 3-dimensional declaration holds in every model in a strict 2-category**, as an
equation of the values of its resolved sides. -/
theorem Model2.eq3_of_sides {P : CheckedPres} {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] (M : Model2 P B) {k : GenKind} {i : Nat} {s t : Diag 2}
    (hst : bd3 P k i = some (s, t)) (r : SidesRes P s t) :
    M.toGens2.evalSeq _ r.b _ (flat r.hs) r.ok ≫ eqToHom (M.toGens1.evalW_congr r.tgt _ _) =
      M.toGens2.evalSeq _ r.b _ (flat r.hs') r.ok' :=
  M.eq3 k i s t hst _ r.b r.hs r.hs' r.ok r.ok' rfl r.code r.code' r.tgt

/-- Under `SidesResolve`, no 3-dimensional declaration has a vacuous obligation in `Model2`. -/
theorem Model2.eq3_nonvacuous {P : CheckedPres} (hS : SidesResolve P) {B : Type u}
    [Bicategory.{w, v} B] [Bicategory.Strict B] (M : Model2 P B) {k : GenKind} {i : Nat}
    {s t : Diag 2} (hst : bd3 P k i = some (s, t)) :
    ∃ r : SidesRes P s t,
      M.toGens2.evalSeq _ r.b _ (flat r.hs) r.ok ≫ eqToHom (M.toGens1.evalW_congr r.tgt _ _) =
        M.toGens2.evalSeq _ r.b _ (flat r.hs') r.ok' :=
  let ⟨r⟩ := hS k i s t hst
  ⟨r, M.eq3_of_sides hst r⟩

/-- **Every 3-relation holds in every Gray model**, as an equation of the values of its resolved
sides. -/
theorem Model3.rel3_of_sides {P : CheckedPres} {B : Type u} [Category.{v} B]
    [GrayCategory.{w₃, w₂, v} B] (M : Model3 P B) {i : Nat} {s t : Diag 2}
    (hst : bd3 P .relation i = some (s, t)) (r : SidesRes P s t) :
    M.toGens2G.evalSeqTo _ r.b _ _ (flat r.hs) r.ok rfl =
      M.toGens2G.evalSeqTo _ r.b _ _ (flat r.hs') r.ok' r.tgt.symm :=
  M.rel3 i s t hst _ r.b r.hs r.hs' r.ok r.ok' rfl r.code r.code' r.tgt.symm

end Diagram.Internal.Eval
