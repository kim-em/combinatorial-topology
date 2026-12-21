module

public import Diagram.Internal.Eval.Unit4

/-!
# Diagram.Internal.Eval.Unit5 — deleting a weak unit from a resolved cell (PLAN §7.1 K1, §7.2 N4)

A resolved 2-cell whose source word has a weak unit gives a resolved cell with the unit strand
deleted (`Cell.dropUnit`): the same value, and decodings with the same normal form.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Decide Diagram.Theory.Shape CategoryTheory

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

/-- No weak unit in the source word of a resolved cell: no weak unit in any slice. -/
theorem unitFree_of_resolved (hU : BdUnitFree P) (hA : AtomBdry P) (hC : AtomCone P)
    {s t : Diag 1} {c : Cell P 2 s t} (r : ResolutionH c) (hs : u0 ∉ s.cospans) :
    unitFree P.sig c.code = true := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  have hb := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hAv := heightsCode_avoid hU hA hC r.code
  unfold unitFree
  split
  · rename_i sl hsl
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro x hx y hy hyu
    have hsrc : u0 ∉ (show DiagN Cell0 Rew0 from c.code.src).cospans := by rw [hb.1]; exact hs
    subst hyu
    exact slices_nomem (sig := P.sig) _ _ sl hAv hsrc hsl x hx hy
  · rfl

theorem exists_first {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ l →
    ∃ a b, l = a ++ x :: b ∧ x ∉ a
  | y :: l, h => by
    by_cases hy : y = x
    · exact ⟨[], l, by rw [hy]; rfl, by simp⟩
    · obtain ⟨a, b, rfl, ha⟩ := exists_first (List.mem_of_ne_of_mem (Ne.symm hy) h)
      exact ⟨y :: a, b, rfl, by simp [Ne.symm hy, ha]⟩

theorem first_unique {α : Type} {x : α} : ∀ {a a' b b' : List α}, a ++ x :: b = a' ++ x :: b' →
    x ∉ a → x ∉ a' → a = a' ∧ b = b'
  | [], [], _, _, h, _, _ => ⟨rfl, (List.cons.inj h).2⟩
  | [], y :: a', _, _, h, _, h' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | y :: a, [], _, _, h, ha, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  | y :: a, z :: a', _, _, h, ha, ha' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e1, e2⟩ := first_unique h.2 (fun hm => ha (List.mem_cons_of_mem _ hm))
      (fun hm => ha' (List.mem_cons_of_mem _ hm))
    exact ⟨by rw [h.1, e1], e2⟩

/-- N4 equivalence implies equal evaluation, through equal normal forms, on unit-free cells. -/
theorem evalCellH_heq_of_nf_unitFree (hT : Tagged P) (hL : LabelLawful P.sig)
    {s t : Diag 1} {c c' : Cell P 2 s t} (r : ResolutionH c) (r' : ResolutionH c')
    (hU : unitFree P.sig c.code = true) (hU' : unitFree P.sig c'.code = true)
    (hN : ∀ D D', decD P.sig 2 c.code = some D → decD P.sig 2 c'.code = some D' →
      nf P.sig 2 D = nf P.sig 2 D') :
    HEq (evalCellH G r) (evalCellH G r') := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  obtain ⟨c₀, r₀, hI₀, hU₀, he, hn⟩ := Cell.dropLevels G hT hL _ r rfl hU
  obtain ⟨c₀', r₀', hI₀', hU₀', he', hn'⟩ := Cell.dropLevels G hT hL _ r' rfl hU'
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  have hd' : c'.code.check P.sig = .ok () := (isOk_unit_iff _).mp c'.ok
  have hd₀ : c₀.code.check P.sig = .ok () := (isOk_unit_iff _).mp c₀.ok
  have hd₀' : c₀'.code.check P.sig = .ok () := (isOk_unit_iff _).mp c₀'.ok
  obtain ⟨D, hD, -⟩ := (sound_ops hL 2).obj _ hd
  obtain ⟨D', hD', -⟩ := (sound_ops hL 2).obj _ hd'
  obtain ⟨D₀, hD₀, ok₀⟩ := (sound_ops hL 2).obj _ hd₀
  obtain ⟨D₀', hD₀', ok₀'⟩ := (sound_ops hL 2).obj _ hd₀'
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd₀
  obtain ⟨sl', hsl', -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd₀'
  have n₀ := nf_of_uf hL 2 ok₀
    (uf2_dec hL hd₀ hsl (unitFree_sound hU₀ hsl) (levelFree_sound hI₀) hD₀)
  have n₀' := nf_of_uf hL 2 ok₀'
    (uf2_dec hL hd₀' hsl' (unitFree_sound hU₀' hsl') (levelFree_sound hI₀') hD₀')
  have e2 : D₀ = D₀' := by
    rw [← n₀, ← n₀', ← hn _ _ hD hD₀, ← hn' _ _ hD' hD₀', hN _ _ hD hD']
  subst e2
  obtain rfl := Cell.ext_code ((sound_ops hL 2).injO c₀.code c₀'.code D₀ hd₀ hd₀' hD₀ hD₀')
  exact he.trans ((evalCellH_unique G hT r₀ r₀').trans he'.symm)

/-- Equal normal forms imply equal evaluation, for resolved cells with weak units. -/
theorem evalCellH_heq_of_nf (hT : Tagged P) (hL : LabelLawful P.sig) (hU : BdUnitFree P)
    (hA : AtomBdry P) (hC : AtomCone P) : ∀ (n : Nat) {s t : Diag 1} {c c' : Cell P 2 s t}
    (r : ResolutionH c) (r' : ResolutionH c'), s.cospans.count u0 = n →
    (∀ D D', decD P.sig 2 c.code = some D → decD P.sig 2 c'.code = some D' →
      nf P.sig 2 D = nf P.sig 2 D') →
    HEq (evalCellH G r) (evalCellH G r')
  | 0, s, t, c, c', r, r', hn, hN => by
    have hs : u0 ∉ s.cospans := List.count_eq_zero.mp hn
    exact evalCellH_heq_of_nf_unitFree G hT hL r r' (unitFree_of_resolved hU hA hC r hs)
      (unitFree_of_resolved hU hA hC r' hs) hN
  | n + 1, s, t, c, c', r, r', hn, hN => by
    have hm : u0 ∈ s.cospans := List.count_pos_iff.mp (by omega)
    obtain ⟨a, b, hsab, hna⟩ := exists_first hm
    obtain ⟨u₁, v₁, c₀, r₀, ht₁, hnu₁, he₁, hn₁⟩ := Cell.dropUnit G hU hA hC hL r hsab
    obtain ⟨u₂, v₂, c₀', r₀', ht₂, hnu₂, he₂, hn₂⟩ := Cell.dropUnit G hU hA hC hL r' hsab
    obtain ⟨rfl, rfl⟩ := first_unique (ht₁.symm.trans ht₂) (hnu₁ hna) (hnu₂ hna)
    have hcount : (withWord s (a ++ b)).cospans.count u0 = n := by
      have : (a ++ u0 :: b).count u0 = n + 1 := by rw [← hsab]; exact hn
      simp only [List.count_append, List.count_cons_self] at this
      show (a ++ b).count u0 = n
      simp only [List.count_append]; omega
    have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
    have hd' : c'.code.check P.sig = .ok () := (isOk_unit_iff _).mp c'.ok
    obtain ⟨D, hD, -⟩ := (sound_ops hL 2).obj _ hd
    obtain ⟨D', hD', -⟩ := (sound_ops hL 2).obj _ hd'
    have ih := evalCellH_heq_of_nf hT hL hU hA hC n r₀ r₀' hcount (fun D₀ D₀' hD₀ hD₀' =>
      (hn₁ D D₀ hD hD₀).symm.trans ((hN D D' hD hD').trans (hn₂ D' D₀' hD' hD₀')))
    exact he₁.trans (ih.trans he₂.symm)

/-- **N4 equivalence implies equal evaluation for resolved cells with weak units in their
slices**, over a tagged presentation whose declared 2-boundaries contain no weak unit, in every
strict 2-category model. -/
theorem evalCellH_eq_of_equivalent_units (hT : Tagged P) (hL : LabelLawful P.sig)
    (hU : BdUnitFree P) (hA : AtomBdry P) (hC : AtomCone P) {s t : Diag 1} {c c' : Cell P 2 s t}
    (r : ResolutionH c) (r' : ResolutionH c') {X Y : VDiag (labLevel P.sig) 1}
    (hX : decV? P.sig 1 c.code = some X) (hY : decV? P.sig 1 c'.code = some Y)
    (h : Equivalent (labLevel P.sig) 1 X Y) :
    HEq (evalCellH G r) (evalCellH G r') := by
  have e1 := Equivalent.nfZ_eq (lawful_labLevel hL) h
  rw [nfZ_eq_nf hL, nfZ_eq_nf hL] at e1
  refine evalCellH_heq_of_nf G hT hL hU hA hC _ r r' rfl fun D D' hD hD' => ?_
  rw [← Option.some.inj ((decD_of_decV hX).symm.trans hD),
    ← Option.some.inj ((decD_of_decV hY).symm.trans hD'), e1]

end Diagram.Internal.Eval
