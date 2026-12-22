module

public import Diagram.Internal.Eval.Height
public import Diagram.Internal.Eval.Model3H

/-!
# Diagram.Internal.Eval.Sides — the sides of 3-dimensional declarations resolve (PLAN §7.1 K1)

The obligation `Model2.eq3` (and `Model3.rel3`) of a 3-dimensional declaration quantifies over
the resolutions of its two sides into heights. It is vacuous for a declaration whose sides do not
resolve. `SidesResolve P` (decided by `sidesResolveB`) says that the sides of every
3-dimensional declaration resolve into heights, from the source word of the source, with the same
final word. Under it, every 3-dimensional declaration holds as an equation of 2-cells in every
model (`Model2.eq3_of_sides`, `Model3.rel3_of_sides`). `SidesResolve4` (decided by
`sidesResolve4B`) does the same one dimension up, with resolutions into steps
(`Model3.eq4_of_sides`, `Model3.eq4_nonvacuous`).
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

/-! ## 4-dimensional declarations -/

/-- The two sides of a 4-dimensional declaration `S ⇛ T` resolve into steps `L`, `L'`, from heights
`hs` of the source of `S`, with the same final heights. -/
structure SidesRes4 (P : CheckedPres) (S T : Diag 3) where
  b : Nat
  hs : List (List Event)
  L : List MStep
  L' : List MStep
  okE : seqOK P S.src.src.src.gen.id b S.src.src.cospans (flat hs)
  codeE : heightsCode P hs = some S.src.cospans
  ok : Steps3OK P S.src.src.src.gen.id b S.src.src.cospans hs L
  ok' : Steps3OK P S.src.src.src.gen.id b S.src.src.cospans hs L'
  code : steps3Code P L = some S.cospans
  code' : steps3Code P L' = some T.cospans
  tgt : steps3Apply P hs L = steps3Apply P hs L'

/-- **The sides of every 4-dimensional declaration resolve into steps.** -/
def SidesResolve4 (P : CheckedPres) : Prop :=
  ∀ k i (S T : Diag 3), bd4 P k i = some (S, T) → Nonempty (SidesRes4 P S T)

/-- Decide that the sides of one 4-dimensional declaration resolve. -/
def sidesResolve41 (P : CheckedPres) (S T : Diag 3) : Bool :=
  match wEnd P S.src.src.src.gen.id S.src.src.cospans with
  | some b =>
    match resolveH P S.src.src.src.gen.id b S.src.src.cospans S.src.cospans with
    | some hs =>
      match resolve3H P S.src.src.src.gen.id b S.src.src.cospans hs S.cospans,
          resolve3H P S.src.src.src.gen.id b S.src.src.cospans hs T.cospans with
      | some L, some L' => decide (steps3Apply P hs L = steps3Apply P hs L')
      | _, _ => false
    | none => false
  | none => false

theorem sidesResolve41_sound {P : CheckedPres} {S T : Diag 3} (h : sidesResolve41 P S T = true) :
    Nonempty (SidesRes4 P S T) := by
  unfold sidesResolve41 at h
  split at h
  · rename_i b hb
    split at h
    · rename_i hs hhs
      obtain ⟨okE, codeE⟩ := resolveH_sound P hhs
      split at h
      · rename_i L L' h1 h2
        obtain ⟨-, ok, code⟩ := resolve3H_sound P h1
        obtain ⟨-, ok', code'⟩ := resolve3H_sound P h2
        exact ⟨⟨b, hs, L, L', okE, codeE, ok, ok', code, code', of_decide_eq_true h⟩⟩
      · cases h
    · cases h
  · cases h

/-- Decide `SidesResolve4` (declarations beyond the list have no boundary). -/
def sidesResolve4B (P : CheckedPres) : Bool :=
  (List.range P.pres.gens.length).all fun i =>
    [GenKind.cell, GenKind.relation].all fun k =>
      match bd4 P k i with
      | some (S, T) => sidesResolve41 P S T
      | none => true

theorem sidesResolve4_of_sidesResolve4B {P : CheckedPres} (h : sidesResolve4B P = true) :
    SidesResolve4 P := by
  intro k i S T hST
  by_cases hi : i < P.pres.gens.length
  · have hk := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) k
      (by cases k <;> simp)
    rw [hST] at hk
    exact sidesResolve41_sound hk
  · simp [bd4, List.getElem?_eq_none (show P.pres.gens.length ≤ i by omega)] at hST

/-- **Every 4-dimensional declaration holds in every Gray model**, as an equation of the values
of its resolved sides. -/
theorem Model3.eq4_of_sides {P : CheckedPres} {B : Type u} [Category.{v} B]
    [GrayCategory.{w₃, w₂, v} B] (M : Model3 P B) {k : GenKind} {i : Nat} {S T : Diag 3}
    (hST : bd4 P k i = some (S, T)) (r : SidesRes4 P S T) :
    M.toGens3.evalSteps r.hs r.okE rfl r.L r.ok ≫
        eqToHom (M.toGens2G.evalSeqTo_congr (congrArg flat r.tgt) _ _ _ _) =
      M.toGens3.evalSteps r.hs r.okE rfl r.L' r.ok' :=
  M.eq4 k i S T hST _ r.b r.hs r.L r.L' r.okE r.ok r.ok' rfl r.codeE r.code r.code' r.tgt

/-- Under `SidesResolve4`, no 4-dimensional declaration has a vacuous obligation in `Model3`. -/
theorem Model3.eq4_nonvacuous {P : CheckedPres} (hS : SidesResolve4 P) {B : Type u}
    [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (M : Model3 P B) {k : GenKind} {i : Nat}
    {S T : Diag 3} (hST : bd4 P k i = some (S, T)) :
    ∃ r : SidesRes4 P S T, M.toGens3.evalSteps r.hs r.okE rfl r.L r.ok ≫
        eqToHom (M.toGens2G.evalSeqTo_congr (congrArg flat r.tgt) _ _ _ _) =
      M.toGens3.evalSteps r.hs r.okE rfl r.L' r.ok' :=
  let ⟨r⟩ := hS k i S T hST
  ⟨r, M.eq4_of_sides hST r⟩

/-! ## Readable 3-generator boundaries -/

/-- **The boundary of every 3-generator with an atomic cone reads** (`bd3Ev?`, into heights),
K2's `hB3`. A 3-generator whose declared boundary does not resolve into heights fails it: its
value in a `Gens3` is not defined. -/
def Bd3Read (P : CheckedPres) : Prop := ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome

/-- Decide `Bd3Read` (atomic cones beyond the list are absent). -/
def bd3ReadB (P : CheckedPres) : Bool :=
  (List.range P.cones.length).all fun g => !(atom3 P g).isSome || (bd3Ev? P g).isSome

theorem bd3Read_of_bd3ReadB {P : CheckedPres} (h : bd3ReadB P = true) : Bd3Read P := by
  intro g hg
  by_cases hi : g < P.cones.length
  · have := List.all_eq_true.mp h g (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | h1
    · rw [h1] at hg; cases hg
    · exact h1
  · rw [atom3_none P (by omega)] at hg; cases hg

/-- Decide `Bd3Single` (generators beyond the list have no boundary). -/
def bd3SingleB (P : CheckedPres) : Bool :=
  (List.range P.pres.gens.length).all fun g =>
    match bd3Ev? P g with
    | some d => decide d.Single
    | none => true

theorem bd3Ev?_none {P : CheckedPres} {g : Nat} (h : P.pres.gens.length ≤ g) :
    bd3Ev? P g = none := by
  simp [bd3Ev?, bd3, List.getElem?_eq_none h]

theorem bd3Single_of_bd3SingleB {P : CheckedPres} (h : bd3SingleB P = true) : Bd3Single P := by
  intro g d hd
  by_cases hi : g < P.pres.gens.length
  · have := List.all_eq_true.mp h g (List.mem_range.mpr hi)
    simp only [hd, decide_eq_true_eq] at this
    exact this
  · rw [bd3Ev?_none (by omega)] at hd; cases hd

end Diagram.Internal.Eval
