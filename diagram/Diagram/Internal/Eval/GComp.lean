module

public import Diagram.Internal.Eval.Interchange
public import Diagram.Internal.Eval.Eval

/-!
# Diagram.Internal.Eval.GComp — formation trees and the whiskering coherence law (PLAN §7.1 K1)

Bottom-up generic composites in dimension 2 (Dorn, `anc.tex` 9366–9550): formation trees
built from 2-generators by vertical composition and whiskering by words on either side.

* `shiftEvs k es`: the events `es` moved `k` letters to the right.
* `evOK_whisker`, `evApply_whisker`, `seqOK_whisker`, `seqApply_whisker`: an event list typed on
  `w` stays typed on `u w v` when shifted by `|u|`, and acts inside the block `w`.
* `Gens2.evalSeq_whisker` (the **whiskering coherence law**): the value of the shifted events on
  `u w v` is the value on `w`, whiskered by the values of `u` and `v`.
* `FTree`: formation trees.  `FTree.events` flattens a tree to an event list (its code is
  `seqCode` of the events), and `FTree.evalSeq_*` state that the value of a tree's events is
  computed by structural recursion: generators, vertical composites (`evalSeq_append`) and
  whiskerings (`evalSeq_whisker`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory Bicategory

universe w v u

/-- Move events `k` letters to the right. -/
def shiftEvs (k : Nat) : List Event → List Event
  | [] => []
  | e :: es => (e.1 + k, e.2) :: shiftEvs k es

@[simp] theorem shiftEvs_nil (k : Nat) : shiftEvs k [] = [] := rfl
@[simp] theorem shiftEvs_cons (k : Nat) (e : Event) (es : List Event) :
    shiftEvs k (e :: es) = (e.1 + k, e.2) :: shiftEvs k es := rfl
theorem shiftEvs_append (k : Nat) (es fs : List Event) :
    shiftEvs k (es ++ fs) = shiftEvs k es ++ shiftEvs k fs := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]
@[simp] theorem shiftEvs_zero (es : List Event) : shiftEvs 0 es = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

/-! ## Lists -/

section Lists

variable {α : Type*} (u w v : List α)

theorem take_whisker {i : Nat} (hi : i ≤ w.length) : (u ++ w ++ v).take (i + u.length) = u ++ w.take i := by
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel,
    List.take_append_of_le_length hi]

theorem drop_whisker {i : Nat} (hi : i ≤ w.length) :
    (u ++ w ++ v).drop (i + u.length) = w.drop i ++ v := by
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel, List.drop_append_of_le_length hi]

end Lists

/-! ## Whiskered events -/

section Whisker

variable (P : CheckedPres)

theorem evOK.le {a b : Nat} {w : Word} {e : Event} {s t : Diag 1}
    (hst : bd2 P .cell e.2 = some (s, t)) (h : evOK P a b w e) :
    e.1 + s.cospans.length ≤ w.length := by
  obtain ⟨s', t', x, y, hst', -, -, -, -, h3, -, hle⟩ := h
  rw [hst] at hst'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
  have := congrArg List.length h3
  simp only [List.length_take, List.length_drop] at this
  omega

variable {u v : Word} {a x y b : Nat} (hu : wEnd P a u = some x) (hv : wEnd P y v = some b)
include hu hv

/-- A typed event stays typed when whiskered. -/
theorem evOK_whisker {w : Word} {e : Event} (h : evOK P x y w e) :
    evOK P a b (u ++ w ++ v) (e.1 + u.length, e.2) := by
  have h0 := h
  obtain ⟨s, t, x', y', hst, hx, hsx, hs, ht, h3, hv', hle⟩ := h
  have hle' := evOK.le P hst h0
  refine ⟨s, t, x', y', hst, ?_, hsx, hs, ht, ?_, ?_, ?_⟩
  · rw [take_whisker _ _ _ hle, wEnd_append_of P _ hu]; exact hx
  · rw [drop_whisker _ _ _ hle, List.take_append_of_le_length (by simp; omega), h3]
  · rw [show e.1 + u.length + s.cospans.length = (e.1 + s.cospans.length) + u.length by omega,
      drop_whisker _ _ _ hle', wEnd_append_of P _ hv', hv]
  · simp; omega

omit hu hv in
/-- A whiskered event acts inside its block. -/
theorem evApply_whisker {w : Word} {e : Event} (h : evOK P x y w e) :
    evApply P (u ++ w ++ v) (e.1 + u.length, e.2) = u ++ evApply P w e ++ v := by
  have h0 := h
  obtain ⟨s, t, x', y', hst, -, -, -, -, -, -, hle⟩ := h
  have hle' := evOK.le P hst h0
  simp only [evApply, hst]
  rw [take_whisker _ _ _ hle, show e.1 + u.length + s.cospans.length =
    (e.1 + s.cospans.length) + u.length by omega, drop_whisker _ _ _ hle']
  simp

/-- A typed event list stays typed when whiskered. -/
theorem seqOK_whisker : {w : Word} → {es : List Event} → seqOK P x y w es →
    seqOK P a b (u ++ w ++ v) (shiftEvs u.length es)
  | w, [], h => by
    show wEnd P a (u ++ w ++ v) = some b
    exact wEnd_append₃ P hu h hv
  | w, e :: es, h => by
    refine ⟨evOK_whisker P hu hv h.1, ?_⟩
    rw [evApply_whisker P h.1]
    exact seqOK_whisker h.2

omit hu hv in
theorem seqApply_whisker : {w : Word} → {es : List Event} → seqOK P x y w es →
    seqApply P (u ++ w ++ v) (shiftEvs u.length es) = u ++ seqApply P w es ++ v
  | _, [], _ => rfl
  | w, e :: es, h => by
    show seqApply P (evApply P (u ++ w ++ v) (e.1 + u.length, e.2)) (shiftEvs u.length es) = _
    rw [evApply_whisker P h.1]
    exact seqApply_whisker h.2

end Whisker

/-! ## The whiskering coherence law -/

section Strict

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Whiskering a whiskered 2-cell, in a strict 2-category. -/
theorem strictWhiskerWhisker {a x p q y b : B} (U : a ⟶ x) {X : x ⟶ p} {S T : p ⟶ q}
    (g : S ⟶ T) {Y : q ⟶ y} (V : y ⟶ b) {Z Z' : x ⟶ y} (e₁ : Z = (X ≫ S) ≫ Y)
    (e₂ : (X ≫ T) ≫ Y = Z') :
    (U ◁ (eqToHom e₁ ≫ (X ◁ g) ▷ Y ≫ eqToHom e₂)) ▷ V =
      eqToHom (by rw [e₁]; simp only [Strict.assoc]) ≫ ((U ≫ X) ◁ g) ▷ (Y ≫ V) ≫
        eqToHom (by rw [← e₂]; simp only [Strict.assoc]) := by
  subst e₁ e₂
  simp only [comp_whiskerLeft, whisker_assoc, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_refl, Category.id_comp, Category.comp_id,
    whiskerRight_comp]

end Strict

section Cat

variable {C : Type u} [Category.{v} C]

theorem id_eq_eqToHom_comp {X Y : C} (p : X = Y) (q : Y = X) : 𝟙 X = eqToHom p ≫ eqToHom q := by
  simp

theorem eqToHom_self_comp {X Y Z : C} (f : X ⟶ Y) (p : X = X) (q r : Y = Z) :
    eqToHom p ≫ f ≫ eqToHom q = f ≫ eqToHom r := by
  simp

/-- Rebracketing two morphisms with reassociations around them. -/
theorem eqToHom_reassoc₂ {X₀ X₁ X₂ X₃ X₄ X₅ Y₀ Y₁ Y₂ Y₃ : C} (A : X₁ ⟶ X₂) (B : X₃ ⟶ X₄)
    (p₁ : X₀ = X₁) (q₁ : X₂ = Y₁) (q₂ : Y₁ = Y₂) (q₃ : Y₂ = X₃) (r₁ : X₄ = Y₃) (r₂ : Y₃ = X₅)
    (p₂ : X₀ = Y₀) (p₃ : Y₀ = X₁) (q₄ : X₂ = X₃) (r₃ : X₄ = X₅) :
    (eqToHom p₁ ≫ A ≫ eqToHom q₁) ≫ eqToHom q₂ ≫ (eqToHom q₃ ≫ B ≫ eqToHom r₁) ≫ eqToHom r₂ =
      eqToHom p₂ ≫ ((eqToHom p₃ ≫ A ≫ eqToHom q₄) ≫ B) ≫ eqToHom r₃ := by
  simp

end Cat

namespace Gens2

variable {P : CheckedPres} {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- `evalSeq` on equal words. -/
theorem evalSeq_congrW {a b : Nat} {W W' : Word} (hW : W = W') {es : List Event}
    (h : seqOK P a b W es) (h' : seqOK P a b W' es) :
    G.evalSeq a b W es h = eqToHom (G.evalW_congr hW _ _) ≫ G.evalSeq a b W' es h' ≫
      eqToHom (G.evalW_congr (by rw [hW]) _ _) := by
  subst hW
  simp

variable {u v : Word} {a x y b : Nat} (hu : wEnd P a u = some x) (hv : wEnd P y v = some b)

/-- **The whiskering coherence law.**  The value of an event list on `w`, shifted into `u w v`,
is its value on `w` whiskered by the values of `u` and `v`. -/
theorem evalSeq_whisker : {w : Word} → {es : List Event} → (h : seqOK P x y w es) →
    (h' : seqOK P a b (u ++ w ++ v) (shiftEvs u.length es)) →
    G.evalSeq a b _ _ h' =
      eqToHom ((G.evalW_append₃ u w v hu (seqOK.src_end P h) hv _).trans
          (Strict.assoc _ _ _).symm) ≫
        (G.evalW a u x hu ◁ G.evalSeq x y w es h) ▷ G.evalW y v b hv ≫
        eqToHom ((Strict.assoc _ _ _).trans ((G.evalW_append₃ u _ v hu (seqOK.tgt_end P h) hv
          (wEnd_append₃ P hu (seqOK.tgt_end P h) hv)).symm.trans
          (G.evalW_congr (seqApply_whisker P (u := u) (v := v) h).symm _ _)))
  | w, [], h, h' => by
    change 𝟙 _ = eqToHom _ ≫ (G.evalW a u x hu ◁ 𝟙 _) ▷ G.evalW y v b hv ≫ eqToHom _
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp]
    exact id_eq_eqToHom_comp _ _
  | w, e :: es, h, h' => by
    obtain ⟨s, t, x', y', hst, hx, hsx, hs, ht, h3, hv', hle⟩ := h.1
    have hle' := evOK.le P hst h.1
    have hA := evApply_whisker P (u := u) (v := v) h.1
    change G.evalEv a b _ (e.1 + u.length, e.2) h'.1 ≫
      G.evalSeq a b _ (shiftEvs u.length es) h'.2 = _
    rw [G.evalSeq_congrW hA h'.2 (seqOK_whisker P hu hv h.2), evalSeq_whisker h.2,
      G.evalEv_split h'.1 hst
        (by rw [take_whisker _ _ _ hle, wEnd_append_of P _ hu]; exact hx) hs hsx ht
        (by rw [show e.1 + u.length + s.cospans.length = (e.1 + s.cospans.length) + u.length by omega,
          drop_whisker _ _ _ hle', wEnd_append_of P _ hv']; exact hv)
        ((G.evalW_congr (take_whisker _ _ _ hle) _ (by rw [wEnd_append_of P _ hu]; exact hx)).trans
          (G.evalW_append u _ hu _))
        ((G.evalW_congr (by rw [show e.1 + u.length + s.cospans.length =
            (e.1 + s.cospans.length) + u.length by omega, drop_whisker _ _ _ hle'])
            _ (by rw [wEnd_append_of P _ hv']; exact hv)).trans (G.evalW_append _ v hv' _))]
    change _ = _ ≫ (G.evalW a u x hu ◁ (G.evalEv x y w e h.1 ≫ G.evalSeq x y _ es h.2)) ▷ _ ≫ _
    rw [G.evalEv_eq h.1 hst hx hs hsx ht hv', whiskerLeft_comp, comp_whiskerRight,
      strictWhiskerWhisker]
    exact eqToHom_reassoc₂ _ _ _ _ _ _ _ _ _ _ _ _

end Gens2

/-! ## Formation trees -/

/-- A formation tree of a 2-cell: a generator, an identity on a word, a vertical composite, or
a whiskering `u ◁ T ▷ v` by words on both sides (one-sided whiskerings take `[]`). -/
inductive FTree where
  | gen (i : Nat)
  | id (w : Word)
  | comp (S T : FTree)
  | whisker (u : Word) (T : FTree) (v : Word)
  deriving DecidableEq, Repr

namespace FTree

/-- The bottom-up formation sequence of a tree: its events. -/
def events : FTree → List Event
  | gen i => [(0, i)]
  | id _ => []
  | comp S T => events S ++ events T
  | whisker u T _ => shiftEvs u.length (events T)

/-- The code of a tree: the cospans of its events. -/
def code (P : CheckedPres) (T : FTree) : Option (List (Cospan (Rew 1))) := seqCode P T.events

variable (P : CheckedPres)

/-- A typed tree from `a` to `b`, from the word `w₁` to the word `w₂`. -/
inductive OK : Nat → Nat → FTree → Word → Word → Prop
  | gen {i a b : Nat} {s t : Diag 1} : bd2 P .cell i = some (s, t) → s.src.gen.id = a →
      wEnd P a s.cospans = some b → wEnd P a t.cospans = some b →
      OK a b (gen i) s.cospans t.cospans
  | id {a b : Nat} {w : Word} : wEnd P a w = some b → OK a b (id w) w w
  | comp {a b : Nat} {S T : FTree} {w₁ w₂ w₃ : Word} : OK a b S w₁ w₂ → OK a b T w₂ w₃ →
      OK a b (comp S T) w₁ w₃
  | whisker {a x y b : Nat} {u v w₁ w₂ : Word} {T : FTree} : wEnd P a u = some x →
      wEnd P y v = some b → OK x y T w₁ w₂ → OK a b (whisker u T v) (u ++ w₁ ++ v) (u ++ w₂ ++ v)

variable {P}

/-- The events of a typed tree are typed, from its source word to its target word. -/
theorem OK.seqOK {a b : Nat} {T : FTree} {w₁ w₂ : Word} (h : OK P a b T w₁ w₂) :
    seqOK P a b w₁ T.events ∧ seqApply P w₁ T.events = w₂ := by
  induction h with
  | @gen i a b s t hst hsx hs ht =>
    have h₀ := evOK_of_split P (u := []) (v := []) hst rfl hsx hs ht rfl
    simp only [List.nil_append, List.append_nil, List.length_nil] at h₀
    have hA := evApply_split P (u := []) (v := []) hst
    simp only [List.nil_append, List.append_nil, List.length_nil] at hA
    refine ⟨⟨h₀, ?_⟩, ?_⟩
    · show wEnd P a (evApply P s.cospans (0, i)) = some b
      rw [hA]; exact ht
    · exact hA
  | id hw => exact ⟨hw, rfl⟩
  | comp _ _ ihS ihT =>
    refine ⟨(seqOK_append P).mpr ⟨ihS.1, ihS.2 ▸ ihT.1⟩, ?_⟩
    rw [events, seqApply_append, ihS.2, ihT.2]
  | whisker hu hv _ ih =>
    exact ⟨seqOK_whisker P hu hv ih.1, by rw [events, seqApply_whisker P ih.1, ih.2]⟩

/-- On a tagged presentation, the code of a typed tree resolves to the tree's events. -/
theorem OK.resolve (hT : Tagged P) {a b : Nat} {T : FTree} {w₁ w₂ : Word} (h : OK P a b T w₁ w₂)
    {cs : List (Cospan (Rew 1))} (hc : T.code P = some cs) :
    Eval.resolve P a b w₁ cs = some T.events :=
  resolve_complete hT h.seqOK.1 hc

end FTree

namespace Gens2

variable {P : CheckedPres} {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- The value of a generator as a one-event list. -/
theorem evalSeq_gen {a b i : Nat} {s t : Diag 1} (hst : bd2 P .cell i = some (s, t))
    (hsx : s.src.gen.id = a) (hs : wEnd P a s.cospans = some b) (ht : wEnd P a t.cospans = some b)
    (h : seqOK P a b s.cospans [(0, i)]) :
    G.evalSeq a b s.cospans [(0, i)] h =
      G.hom2 i s t hst a b hsx hs ht ≫ eqToHom (G.evalW_congr (by
        have := evApply_split P (u := []) (v := []) hst
        simp only [List.nil_append, List.append_nil, List.length_nil] at this
        exact this.symm) ht _) := by
  change G.evalEv a b _ _ h.1 ≫ 𝟙 _ = _
  rw [Category.comp_id, G.evalEv_split h.1 hst (x := a) (y := b) rfl hs hsx ht
    (by simp [wEnd]) (G.evalW_nil a rfl) ((G.evalW_congr (by simp) _ rfl).trans (G.evalW_nil b rfl))]
  simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact eqToHom_self_comp _ _ _ _

end Gens2

end Diagram.Internal.Eval
