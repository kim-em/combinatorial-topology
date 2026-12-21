module

public import Diagram.Internal.Eval.Model

/-!
# Diagram.Internal.Eval.Interchange — the binary interchanger (PLAN §7.1 K1)

The elementary homotopy of depth 0 in dimension 2: two events at disjoint blocks of a word
evaluate the same in either order.

* `strictInterchange`: in a strict 2-category, `η` whiskered into `U ≫ _ ≫ M ≫ S₂ ≫ V`
  followed by `θ` whiskered into `U ≫ T₁ ≫ M ≫ _ ≫ V` equals the other order (from
  `whisker_exchange`).  The `eqToHom`s are reassociations, which are equalities in a strict
  2-category.
* `Gens2.evalEv_split`: the value of an event, with the values of its prefix and suffix
  replaced by any equal 1-cells.
* `Gens2.evalSeq_interchange`: on a word `U s₁ M s₂ V`, the event `i₁` on `s₁` followed by
  `i₂` on `s₂` (shifted by the change of length of the first block) has the same value as `i₂`
  on `s₂` followed by `i₁` on `s₁`.  `interchange_ok₁`, `interchange_ok₂` and
  `interchange_tgt` show that both orders are typed and end at the same word.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory Bicategory

universe w v u

/-! ## The interchanger in a strict 2-category -/

section Strict

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The binary interchanger in a strict 2-category: disjoint whiskered 2-cells commute. -/
theorem strictInterchange {a x y z t b : B} (U : a ⟶ x) {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁)
    (M : y ⟶ z) {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) (V : t ⟶ b) :
    (U ◁ η) ▷ (M ≫ S₂ ≫ V) ≫ eqToHom (by simp only [Strict.assoc]) ≫
        ((U ≫ T₁ ≫ M) ◁ θ) ▷ V ≫ eqToHom (by simp only [Strict.assoc]) =
      eqToHom (by simp only [Strict.assoc]) ≫ ((U ≫ S₁ ≫ M) ◁ θ) ▷ V ≫
        eqToHom (by simp only [Strict.assoc]) ≫ (U ◁ η) ▷ (M ≫ T₂ ≫ V) := by
  simp only [comp_whiskerLeft, whisker_assoc, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_refl, Category.id_comp]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, whisker_exchange]

/-- The interchanger with arbitrary reassociations around and between the two 2-cells. -/
theorem strictInterchange' {a x y z t b : B} {U : a ⟶ x} {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁)
    {M : y ⟶ z} {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) {V : t ⟶ b} {X Y : a ⟶ b}
    (p : X = (U ≫ S₁) ≫ M ≫ S₂ ≫ V) (q : (U ≫ T₁) ≫ M ≫ S₂ ≫ V = ((U ≫ T₁ ≫ M) ≫ S₂) ≫ V)
    (r : ((U ≫ T₁ ≫ M) ≫ T₂) ≫ V = Y) (p' : X = ((U ≫ S₁ ≫ M) ≫ S₂) ≫ V)
    (q' : ((U ≫ S₁ ≫ M) ≫ T₂) ≫ V = (U ≫ S₁) ≫ M ≫ T₂ ≫ V)
    (r' : (U ≫ T₁) ≫ M ≫ T₂ ≫ V = Y) :
    eqToHom p ≫ (U ◁ η) ▷ (M ≫ S₂ ≫ V) ≫ eqToHom q ≫ ((U ≫ T₁ ≫ M) ◁ θ) ▷ V ≫ eqToHom r =
      eqToHom p' ≫ ((U ≫ S₁ ≫ M) ◁ θ) ▷ V ≫ eqToHom q' ≫ (U ◁ η) ▷ (M ≫ T₂ ≫ V) ≫
        eqToHom r' := by
  subst p r
  simp only [comp_whiskerLeft, whisker_assoc, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, whisker_exchange]

/-- `interchange'` with a further reassociation after the first composite. -/
theorem strictInterchange'' {a x y z t b : B} {U : a ⟶ x} {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁)
    {M : y ⟶ z} {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) {V : t ⟶ b} {X Y Y' : a ⟶ b}
    (p : X = (U ≫ S₁) ≫ M ≫ S₂ ≫ V) (q : (U ≫ T₁) ≫ M ≫ S₂ ≫ V = ((U ≫ T₁ ≫ M) ≫ S₂) ≫ V)
    (r : ((U ≫ T₁ ≫ M) ≫ T₂) ≫ V = Y') (r₂ : Y' = Y) (p' : X = ((U ≫ S₁ ≫ M) ≫ S₂) ≫ V)
    (q' : ((U ≫ S₁ ≫ M) ≫ T₂) ≫ V = (U ≫ S₁) ≫ M ≫ T₂ ≫ V)
    (r' : (U ≫ T₁) ≫ M ≫ T₂ ≫ V = Y) :
    (eqToHom p ≫ (U ◁ η) ▷ (M ≫ S₂ ≫ V) ≫ eqToHom q ≫ ((U ≫ T₁ ≫ M) ◁ θ) ▷ V ≫ eqToHom r) ≫
        eqToHom r₂ =
      eqToHom p' ≫ ((U ≫ S₁ ≫ M) ◁ θ) ▷ V ≫ eqToHom q' ≫ (U ◁ η) ▷ (M ≫ T₂ ≫ V) ≫
        eqToHom r' := by
  subst r₂
  simp only [eqToHom_refl, Category.comp_id]
  exact strictInterchange' η θ p q r p' q' r'

end Strict

/-! ## Words in five blocks -/

section Lists

variable {α : Type*} (A B C D E : List α)

theorem take₅_fst : (A ++ B ++ C ++ D ++ E).take A.length = A := by
  simp [List.append_assoc]

theorem drop₅_fst : (A ++ B ++ C ++ D ++ E).drop (A.length + B.length) = C ++ D ++ E := by
  simp [List.append_assoc, List.drop_append]

theorem take₅_snd : (A ++ B ++ C ++ D ++ E).take (A.length + B.length + C.length) = A ++ B ++ C := by
  rw [show A ++ B ++ C ++ D ++ E = (A ++ B ++ C) ++ (D ++ E) by simp]
  exact List.take_left' (by simp [Nat.add_assoc])

theorem drop₅_snd :
    (A ++ B ++ C ++ D ++ E).drop (A.length + B.length + C.length + D.length) = E := by
  exact List.drop_left' (by simp [Nat.add_assoc])

end Lists

section Words

variable (P : CheckedPres)

theorem wEnd_append₃ {a x y b : Nat} {u s v : Word} (hu : wEnd P a u = some x)
    (hs : wEnd P x s = some y) (hv : wEnd P y v = some b) : wEnd P a (u ++ s ++ v) = some b := by
  rw [wEnd_append_of P v (by rw [wEnd_append_of P s hu]; exact hs), hv]

/-- An event typed by a splitting of its word: the generator's declared source, between a
typed prefix and a typed suffix. -/
theorem evOK_of_split {a x y b i : Nat} {u v : Word} {s t : Diag 1}
    (hst : bd2 P .cell i = some (s, t)) (hu : wEnd P a u = some x) (hsx : s.src.gen.id = x)
    (hs : wEnd P x s.cospans = some y) (ht : wEnd P x t.cospans = some y)
    (hv : wEnd P y v = some b) : evOK P a b (u ++ s.cospans ++ v) (u.length, i) := by
  refine ⟨s, t, x, y, hst, ?_, hsx, hs, ht, ?_, ?_, ?_⟩
  · simpa [List.append_assoc] using hu
  · simp [List.append_assoc]
  · rwa [List.drop_left' (by simp)]
  · simp [Nat.add_assoc]

theorem evApply_split {i : Nat} {u v : Word} {s t : Diag 1} (hst : bd2 P .cell i = some (s, t)) :
    evApply P (u ++ s.cospans ++ v) (u.length, i) = u ++ t.cospans ++ v := by
  simp [evApply, hst, List.append_assoc, List.drop_append]

end Words

/-! ## The interchanger on events -/

namespace Gens2

variable {P : CheckedPres} {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- The value of an event, with the values of its prefix and suffix replaced by equal 1-cells. -/
theorem evalEv_split {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1}
    {x y : Nat} (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (hy : wEnd P x s.cospans = some y) (hsx : s.src.gen.id = x) (ht : wEnd P x t.cospans = some y)
    (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b)
    {X : G.obj a ⟶ G.obj x} {Y : G.obj y ⟶ G.obj b} (hX : G.evalW a _ x hx = X)
    (hY : G.evalW y _ b hv = Y) :
    G.evalEv a b w e h = eqToHom (by rw [← hX, ← hY]; exact G.evEq1 h hst hx hy hv) ≫
      (X ◁ G.hom2 e.2 s t hst x y hsx hy ht) ▷ Y ≫
      eqToHom (by rw [← hX, ← hY]; exact G.evEq2 h hst hx ht hv) := by
  subst hX hY
  exact G.evalEv_eq h hst hx hy hsx ht hv

/-- The value of two events. -/
theorem evalSeq_pair {a b : Nat} {w : Word} {e f : Event} (h : seqOK P a b w [e, f]) :
    G.evalSeq a b w [e, f] h = G.evalEv a b w e h.1 ≫ G.evalEv a b (evApply P w e) f h.2.1 :=
  congrArg (G.evalEv a b w e h.1 ≫ ·) (Category.comp_id _)

/-- The value of a word presented in three typed parts. -/
theorem evalW_eq₃ {a x y b : Nat} {w u s v : Word} (hw : w = u ++ s ++ v) (h : wEnd P a w = some b)
    (hu : wEnd P a u = some x) (hs : wEnd P x s = some y) (hv : wEnd P y v = some b) :
    G.evalW a w b h = G.evalW a u x hu ≫ G.evalW x s y hs ≫ G.evalW y v b hv :=
  (G.evalW_congr hw _ (wEnd_append₃ P hu hs hv)).trans (G.evalW_append₃ _ _ _ hu hs hv _)

variable {U M V : Word} {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}

section Apply

variable (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
include hst₁

theorem evApply₅_fst :
    evApply P (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V) (U.length, i₁) =
      U ++ t₁.cospans ++ M ++ s₂.cospans ++ V := by
  have := evApply_split P (u := U) (v := M ++ s₂.cospans ++ V) hst₁
  simpa only [List.append_assoc] using this

include hst₂

omit hst₁ in
theorem evApply₅_snd :
    evApply P (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V)
        (U.length + s₁.cospans.length + M.length, i₂) =
      U ++ s₁.cospans ++ M ++ t₂.cospans ++ V := by
  have := evApply_split P (u := U ++ s₁.cospans ++ M) (v := V) hst₂
  simpa only [List.length_append] using this

omit hst₁ in
theorem evApply₅_snd' :
    evApply P (U ++ t₁.cospans ++ M ++ s₂.cospans ++ V)
        (U.length + t₁.cospans.length + M.length, i₂) =
      U ++ t₁.cospans ++ M ++ t₂.cospans ++ V := by
  have := evApply_split P (u := U ++ t₁.cospans ++ M) (v := V) hst₂
  simpa only [List.length_append] using this

/-- Both orders of two disjoint events end at the same word. -/
theorem interchange_tgt :
    seqApply P (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V)
        [(U.length, i₁), (U.length + t₁.cospans.length + M.length, i₂)] =
      seqApply P (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V)
        [(U.length + s₁.cospans.length + M.length, i₂), (U.length, i₁)] := by
  simp only [seqApply]
  rw [evApply₅_fst hst₁, evApply₅_snd' hst₂, evApply₅_snd hst₂, evApply₅_fst hst₁]

end Apply

variable {a x y z t b : Nat}
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
  (hU : wEnd P a U = some x) (hsx₁ : s₁.src.gen.id = x) (hs₁ : wEnd P x s₁.cospans = some y)
  (ht₁ : wEnd P x t₁.cospans = some y) (hM : wEnd P y M = some z) (hsx₂ : s₂.src.gen.id = z)
  (hs₂ : wEnd P z s₂.cospans = some t) (ht₂ : wEnd P z t₂.cospans = some t)
  (hV : wEnd P t V = some b)
include hst₁ hst₂ hU hsx₁ hs₁ ht₁ hM hsx₂ hs₂ ht₂ hV

/-- `i₁` on `s₁`, then `i₂` on `s₂`, is typed on `U s₁ M s₂ V`. -/
theorem interchange_ok₁ :
    seqOK P a b (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V)
      [(U.length, i₁), (U.length + t₁.cospans.length + M.length, i₂)] := by
  refine ⟨?_, ?_⟩
  · simpa only [List.append_assoc] using
      evOK_of_split P (v := M ++ s₂.cospans ++ V) hst₁ hU hsx₁ hs₁ ht₁ (wEnd_append₃ P hM hs₂ hV)
  · have := evApply_split P (u := U) (v := M ++ s₂.cospans ++ V) hst₁
    simp only [List.append_assoc] at this ⊢
    rw [this]
    have := evOK_of_split P (u := U ++ t₁.cospans ++ M) (v := V) hst₂ (wEnd_append₃ P hU ht₁ hM)
      hsx₂ hs₂ ht₂ hV
    simp only [List.append_assoc, List.length_append, Nat.add_assoc] at this ⊢
    exact ⟨this, this.tgt_end⟩

/-- `i₂` on `s₂`, then `i₁` on `s₁`, is typed on `U s₁ M s₂ V`. -/
theorem interchange_ok₂ :
    seqOK P a b (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V)
      [(U.length + s₁.cospans.length + M.length, i₂), (U.length, i₁)] := by
  refine ⟨?_, ?_⟩
  · have := evOK_of_split P (u := U ++ s₁.cospans ++ M) (v := V) hst₂ (wEnd_append₃ P hU hs₁ hM)
      hsx₂ hs₂ ht₂ hV
    simpa only [List.length_append] using this
  · rw [evApply₅_snd hst₂]
    have := evOK_of_split P (u := U) (v := M ++ t₂.cospans ++ V) hst₁ hU hsx₁ hs₁ ht₁
      (wEnd_append₃ P hM ht₂ hV)
    simp only [List.append_assoc] at this ⊢
    exact ⟨this, this.tgt_end⟩

/-- **The interchanger on events.**  On the word `U s₁ M s₂ V`, the event `i₁` on `s₁`
followed by `i₂` on `s₂` has the value of `i₂` on `s₂` followed by `i₁` on `s₁`. -/
theorem evalSeq_interchange
    (h₁ : seqOK P a b (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V)
      [(U.length, i₁), (U.length + t₁.cospans.length + M.length, i₂)])
    (h₂ : seqOK P a b (U ++ s₁.cospans ++ M ++ s₂.cospans ++ V)
      [(U.length + s₁.cospans.length + M.length, i₂), (U.length, i₁)]) :
    G.evalSeq a b _ _ h₁ ≫ eqToHom (G.evalW_congr (interchange_tgt hst₁ hst₂) _ _) =
      G.evalSeq a b _ _ h₂ := by
  have A₁ := evApply₅_fst (U := U) (M := M) (V := V) (s₂ := s₂) hst₁
  have A₂ := evApply₅_snd (U := U) (s₁ := s₁) (M := M) (V := V) hst₂
  rw [evalSeq_pair, evalSeq_pair, G.evalEv_split h₁.1 hst₁ (by rw [take₅_fst]; exact hU) hs₁ hsx₁ ht₁
      (by rw [drop₅_fst]; exact wEnd_append₃ P hM hs₂ hV) (G.evalW_congr (take₅_fst ..) _ hU)
      (G.evalW_eq₃ (drop₅_fst ..) _ hM hs₂ hV),
    G.evalEv_split h₁.2.1 hst₂ (by rw [A₁, take₅_snd]; exact wEnd_append₃ P hU ht₁ hM) hs₂ hsx₂ ht₂
      (by rw [A₁, drop₅_snd]; exact hV) (G.evalW_eq₃ (by rw [A₁, take₅_snd]) _ hU ht₁ hM)
      (G.evalW_congr (by rw [A₁, drop₅_snd]) _ hV),
    G.evalEv_split h₂.1 hst₂ (by rw [take₅_snd]; exact wEnd_append₃ P hU hs₁ hM) hs₂ hsx₂ ht₂
      (by rw [drop₅_snd]; exact hV) (G.evalW_eq₃ (take₅_snd ..) _ hU hs₁ hM)
      (G.evalW_congr (drop₅_snd ..) _ hV),
    G.evalEv_split h₂.2.1 hst₁ (by rw [A₂, take₅_fst]; exact hU) hs₁ hsx₁ ht₁
      (by rw [A₂, drop₅_fst]; exact wEnd_append₃ P hM ht₂ hV) (G.evalW_congr (by rw [A₂, take₅_fst]) _ hU)
      (G.evalW_eq₃ (by rw [A₂, drop₅_fst]) _ hM ht₂ hV)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact strictInterchange'' (B := B) _ _ _ _ _ _ _ _ _

end Gens2

end Diagram.Internal.Eval
