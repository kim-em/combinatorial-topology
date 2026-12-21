module

public import Diagram.Internal.Eval.Unit4

/-!
# Diagram.Internal.Eval.Unit5 — deleting a weak unit from a resolved cell (PLAN §7.1 K1, §7.2 N4)

A resolved 2-cell whose source word has a weak unit gives a resolved cell with the unit strand
deleted (`Cell.dropUnit`): the same value, and decodings with the same normal form.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing CategoryTheory

universe w v u

variable {P : CheckedPres}

/-- The 1-diagram `s` with its word replaced by `w`. -/
def withWord (s : Diag 1) (w : Word) : Diag 1 := (⟨s.src, w⟩ : DiagN Cell0 Rew0)

theorem heightsCode_avoid (hU : BdUnitFree P) (hA : AtomBdry P) (hC : AtomCone P) :
    ∀ {hs : List (List Event)} {cs : List (Cospan (Rew 1))}, heightsCode P hs = some cs → AvoidD cs
  | [], cs, h => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; intro c hc; simp at hc
  | es :: hs, cs, h => by
    obtain ⟨c, cs', hc1, hc2, rfl⟩ := heightsCode_cons h
    obtain ⟨⟨F, B⟩, hFB, rfl⟩ := Option.map_eq_some_iff.mp hc1
    obtain ⟨hAf, hAb⟩ := heightAux_avoid hU hA hC hFB
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hAf, hAb⟩
    · exact heightsCode_avoid hU hA hC hc2 x hx

theorem heq_eqToHom {C : Type u} [Category.{v} C] {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    (e : X = Y) (e' : X' = Y') : HEq (eqToHom e) (eqToHom e') := by
  subst hX hY; rfl

/-! ## No weak unit in the source: no weak unit anywhere -/

section NoUnit

variable {D R : Type} (o : LevelOps D R) (x : Cospan R)

theorem spliceFwd_nomem : ∀ (ks : List (Cone R)) (pos : Nat) (cs out : List (Cospan R)),
    (∀ k ∈ ks, k.body.target ≠ x) → x ∉ cs → spliceFwd o pos ks cs = .ok out → x ∉ out
  | [], _, cs, out, _, hx, h => by
    simp only [spliceFwd, Except.ok.injEq] at h; subst h; exact hx
  | c :: ks, pos, cs, out, hk, hx, h => by
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp only [h1, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp only [h2, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp only [h3, ne_eq, not_false_eq_true, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h3, ↓reduceIte] at h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have ih := spliceFwd_nomem ks _ _ _ (fun k hk' => hk k (List.mem_cons_of_mem _ hk'))
      (fun hm => hx (List.mem_of_mem_drop (List.mem_of_mem_drop hm))) htl
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨fun hm => hx (List.mem_of_mem_take hm), fun e => hk c List.mem_cons_self e.symm, ih⟩

theorem spliceBwd_nomem : ∀ (ks : List (Cone R)) (pos : Nat) (cs out : List (Cospan R)),
    (∀ k ∈ ks, x ∉ k.body.source) → x ∉ cs → spliceBwd o pos ks cs = .ok out → x ∉ out
  | [], _, cs, out, _, hx, h => by
    simp only [spliceBwd, Except.ok.injEq] at h; subst h; exact hx
  | c :: ks, pos, cs, out, hk, hx, h => by
    simp only [spliceBwd] at h
    by_cases h1 : c.index < pos
    · simp only [h1, ↓reduceIte, raise, reduceCtorEq] at h
    simp only [h1, ↓reduceIte] at h
    rcases hdr : cs.drop (c.index - pos) with _ | ⟨t, rest⟩
    · simp only [hdr, raise, reduceCtorEq] at h
    simp only [hdr] at h
    split at h
    · simp [raise] at h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hrest : x ∉ rest := fun hm =>
      hx (List.mem_of_mem_drop (hdr ▸ List.mem_cons_of_mem t hm))
    have ih := spliceBwd_nomem ks _ _ _ (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) hrest htl
    simp only [List.mem_append, not_or]
    exact ⟨⟨fun hm => hx (List.mem_of_mem_take hm), hk c List.mem_cons_self⟩, ih⟩

end NoUnit

theorem slices_nomem [Inhabited (Diag 1)] {sig : Signature} : ∀ (cs : List (Cospan (Rew 1)))
    (r : Diag 1) (sl : List (Diag 1)), AvoidD cs → u0 ∉ (show DiagN Cell0 Rew0 from r).cospans →
    slicesAux (ops sig 1) r cs = .ok sl → ∀ x ∈ sl, u0 ∉ (show DiagN Cell0 Rew0 from x).cospans
  | [], r, sl, _, hr, h => by
    simp only [slicesAux, Except.ok.injEq] at h; subst h
    intro x hx; rw [List.mem_singleton.mp hx]; exact hr
  | c :: cs, r, sl, hA, hr, h => by
    obtain ⟨⟨hAf, hAb⟩, hA⟩ := avoidD_cons hA
    simp only [slicesAux] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hs' : u0 ∉ (show DiagN Cell0 Rew0 from s).cospans := by
      change (spliceFwd (ops sig 0) 0 (cf c) (show DiagN Cell0 Rew0 from r).cospans >>= fun cs =>
        pure (⟨(show DiagN Cell0 Rew0 from r).source, cs⟩ : DiagN Cell0 Rew0)) = .ok s at hs
      obtain ⟨o, ho, e⟩ := bind_ok.mp hs
      have e' := Except.ok.inj e
      subst e'
      exact spliceFwd_nomem _ _ _ _ _ _ (fun k hk => (hAf k hk).2) hr ho
    have hr'' : u0 ∉ (show DiagN Cell0 Rew0 from r').cospans := by
      change (spliceBwd (ops sig 0) 0 (cb c) (show DiagN Cell0 Rew0 from s).cospans >>= fun cs =>
        pure (⟨(show DiagN Cell0 Rew0 from s).source, cs⟩ : DiagN Cell0 Rew0)) = .ok r' at hr'
      obtain ⟨o, ho, e⟩ := bind_ok.mp hr'
      have e' := Except.ok.inj e
      subst e'
      exact spliceBwd_nomem _ _ _ _ _ _ (fun k hk => (hAb k hk).1) hs' ho
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs'
    exact slices_nomem cs r' tl hA hr'' htl x hx

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- **Deleting a weak unit from a resolved cell.** If no declared boundary of a 2-generator
contains the weak unit, a resolved cell whose source word has a weak unit gives a resolved
cell with the unit strand deleted, with the same value and decodings with the same normal form.
In the target the deleted unit is the first one if it is the first one in the source. -/
theorem Cell.dropUnit (hU : BdUnitFree P) (hA : AtomBdry P) (hC : AtomCone P)
    (hL : LabelLawful P.sig) {s t : Diag 1} {c : Cell P 2 s t} (r : ResolutionH c)
    {a b : Word} (hs : s.cospans = a ++ u0 :: b) :
    ∃ (u' v' : Word) (c₀ : Cell P 2 (withWord s (a ++ b)) (withWord t (u' ++ v')))
      (r₀ : ResolutionH c₀), t.cospans = u' ++ u0 :: v' ∧ (u0 ∉ a → u0 ∉ u') ∧
      HEq (evalCellH G r) (evalCellH G r₀) ∧
      ∀ D D₀, decD P.sig 2 c.code = some D → decD P.sig 2 c₀.code = some D₀ →
        nf P.sig 2 D = nf P.sig 2 D₀ := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  let _ := Diagram.Internal.instInhabitedDiag 0
  have hb := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hb
  have es : (show DiagN Cell0 Rew0 from s) = ⟨s.src, a ++ u0 :: b⟩ := by
    rw [← hs]; rfl
  have ec : c.code = Diag.mk (n := 1) (⟨s.src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) c.code.cospans := by
    have e1 : c.code = Diag.mk (n := 1) c.code.src c.code.cospans := rfl
    rw [e1, hb.1]
    exact congrArg (fun x => Diag.mk (n := 1) x c.code.cospans) es
  have hd : (Diag.mk (n := 1) (⟨s.src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) c.code.cospans : Diag 2).check
      P.sig = .ok () := by rw [← ec]; exact (isOk_unit_iff _).mp c.ok
  have hAv := heightsCode_avoid hU hA hC r.code
  have hd₀ := check_erase2 hAv hd
  have hw : walkEnd (ops P.sig 1) (⟨s.src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) c.code.cospans =
      .ok t := by
    have := hb.2
    rw [Diag.tgt_eq_walkEnd, ec] at this
    exact this
  obtain ⟨t₀, hw₀, ⟨tsrc, a'', b'', et, et₀, hl''⟩⟩ := walkEnd_erase2 _ _ _ _ _ hAv hw
  have hd' := hd
  change ((ops P.sig 1).checkD (⟨s.src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) >>= fun _ =>
    walkCheck (ops P.sig 1) 0 (⟨s.src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) c.code.cospans) =
      Except.ok () at hd'
  obtain ⟨u1, -, hwalk⟩ := bind_ok.mp hd'
  cases u1
  obtain ⟨H1, H2, H3⟩ := heights_erase2 hU hA hC _ 0 s.src a b r.hs hwalk r.code
  have rok : seqOK P s.src.gen.id r.b (a ++ u0 :: b) (flat r.hs) := hs ▸ r.ok
  obtain ⟨ok₀, u', v', f1, f2, fl, fnu⟩ := seqOK_unit hU (flat r.hs) rok
  have ht : t.cospans = u' ++ u0 :: v' := by rw [← r.tgt, hs]; exact f1
  -- the target of the erased code
  have et' : (show DiagN Cell0 Rew0 from t).cospans = a'' ++ u0 :: b'' := by rw [et]
  have hlen : a''.length = u'.length := by rw [hl'', fl, ← H3]
  obtain ⟨rfl, e2⟩ := List.append_inj (et'.symm.trans ht) hlen
  obtain rfl := (List.cons.inj e2).2
  have et₀' : t₀ = withWord t (a'' ++ b'') := by
    change (show DiagN Cell0 Rew0 from t₀) = ⟨(show DiagN Cell0 Rew0 from t).source, _⟩
    rw [et₀, et]
  subst et₀'
  have hb₀ : Cell.hasBdry P.sig 2
      (Diag.mk (n := 1) (⟨s.src, a ++ b⟩ : DiagN Cell0 Rew0) (erase2 a.length c.code.cospans))
      (withWord s (a ++ b)) (withWord t (a'' ++ b'')) = true := by
    simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, by rw [Diag.tgt_eq_walkEnd]; exact hw₀⟩
  let c₀ : Cell P 2 (withWord s (a ++ b)) (withWord t (a'' ++ b'')) :=
    ⟨Diag.mk (n := 1) (⟨s.src, a ++ b⟩ : DiagN Cell0 Rew0) (erase2 a.length c.code.cospans),
      (isOk_unit_iff _).mpr hd₀, hb₀⟩
  have ok₀' : seqOK P s.src.gen.id r.b (a ++ b) (flat (erH P a.length r.hs)) := by
    rw [← H2]; exact ok₀
  have tg₀ : seqApply P (a ++ b) (flat (erH P a.length r.hs)) = a'' ++ b'' := by
    rw [← H2]; exact f2
  let r₀ : ResolutionH c₀ := ⟨r.b, erH P a.length r.hs, ok₀', H1, tg₀⟩
  refine ⟨a'', b'', c₀, r₀, ht, fnu, ?_, ?_⟩
  · show HEq (G.evalSeq _ _ _ _ r.ok ≫ eqToHom _) (G.evalSeq _ _ _ _ ok₀' ≫ eqToHom _)
    refine heq_comp (G.evalW_unit_of hs rfl _ _)
      (G.evalW_unit_of (by rw [hs]; exact f1) tg₀ _ _) (G.evalW_unit_of ht rfl _ _) ?_
      (heq_eqToHom (G.evalW_unit_of (by rw [hs]; exact f1) tg₀ _ _)
        (G.evalW_unit_of ht rfl _ _) _ _)
    exact (G.evalSeq_heq_congr hs rfl _ rok).trans ((G.evalSeq_unit hU _ rok ok₀).trans
      (G.evalSeq_heq_congr rfl H2 _ _))
  · intro D D₀ hD hD₀
    rw [ec] at hD
    exact nf_erase2 hL hAv hd hD hD₀

end Diagram.Internal.Eval
