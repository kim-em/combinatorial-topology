module

public import Diagram.Internal.Eval.NfGlob

/-!
# Diagram.Internal.Eval.EncodeCheck — encoded dense diagrams pass the core check (PLAN §7.1 K1)

The encodings of `Eval.Encode*` are checked codes:

* a valid label-level morphism encodes to a 0-rewrite that checks from its source
  (`checkR0_enc0`), and encoded composites are the composites of the encodings
  (`comp0_enc0`, over a lawful label table);
* a valid zigzag encodes to a checked 1-code (`checkD1_enc1`);
* a valid globular map encodes to a checked 1-rewrite out of the encoded source, with the
  encoded target as codomain (`checkR1_encM1`). Each cone of `encM1 F` is a non-identity
  dense body at its cut point (`mem_conesOf_compress`). Its witnesses form a `Chain`
  (`chain_of_fun`): the fibre of the singular map is the block (`sing_of_cut`), and the HRV
  conditions `left`, `inner` and `right`, with identity regular components, are the cone
  equations; `empty` makes the two target legs equal over an empty fibre;
* a valid 2-diagram with globular legs encodes to a checked 2-code (`check_enc2`). In
  particular the encoded normal form of a checked 2-code is checked (`check_enc2_nf`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

/-! ## Generic: walks and chains from indexed data -/

section Generic

variable {D R : Type} (o : LevelOps D R)

theorem walkCheck_ilv : ∀ (i : ℕ) (r s : ℕ → D) (cs : List (Cospan R)),
    (∀ j (h : j < cs.length), o.checkR cs[j].fwd (r j) = .ok (s j) ∧
      o.bwd cs[j].bwd (s j) = .ok (r (j + 1)) ∧ o.checkD (r (j + 1)) = .ok () ∧
      o.checkR cs[j].bwd (r (j + 1)) = .ok (s j)) →
    walkCheck o i (r 0) cs = .ok ()
  | _, r, s, [], _ => rfl
  | i, r, s, c :: cs, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := walkCheck_ilv (i + 1) (fun i => r (i + 1)) (fun i => s (i + 1)) cs (fun j hj => by
      have := h (j + 1) (by simp only [List.length_cons]; omega)
      rw [List.getElem_cons_succ] at this
      exact this)
    let _ := o.decD
    simp only [walkCheck, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, withCtx, bind, Except.bind,
      ne_eq, not_true_eq_false, ↓reduceIte]
    exact ih

variable [Inhabited D]

/-- A `Chain` from indexed data: cospans `cN`, singular witnesses `sN` and regular witnesses
`ρN`, relative to the start `a` of the block. -/
theorem chain_of_fun (sl : List D) (ts : D) : ∀ (m a : ℕ) (cN : ℕ → Cospan R) (sN ρN : ℕ → R),
    2 * (a + m) < sl.length →
    (∀ u ≤ m, o.checkR (ρN u) (sl.getD (2 * (a + u)) default) = .ok ts) →
    (∀ u < m, o.checkR (sN u) (sl.getD (2 * (a + u) + 1) default) = .ok ts) →
    (∀ u < m, o.comp (sl.getD (2 * (a + u)) default) (cN u).fwd (sN u) = .ok (ρN u)) →
    (∀ u < m, o.comp (sl.getD (2 * (a + u + 1)) default) (cN u).bwd (sN u) = .ok (ρN (u + 1))) →
    Chain o sl ts a ((List.range m).map cN) ((List.range m).map sN) ((List.range (m + 1)).map ρN)
  | 0, a, cN, sN, ρN, hl, hρ, _, _, _ => by
    have := hρ 0 (le_refl _)
    simp only [Nat.add_zero] at this hl
    simpa using Chain.nil (o := o) (sl := sl) (ts := ts) a (ρN 0) hl this
  | m + 1, a, cN, sN, ρN, hl, hρ, hs, hf, hb => by
    have ih := chain_of_fun sl ts m (a + 1) (fun u => cN (u + 1)) (fun u => sN (u + 1))
      (fun u => ρN (u + 1)) (by omega)
      (fun u hu => by simpa [Nat.add_assoc, Nat.add_comm 1] using hρ (u + 1) (by omega))
      (fun u hu => by simpa [Nat.add_assoc, Nat.add_comm 1] using hs (u + 1) (by omega))
      (fun u hu => by simpa [Nat.add_assoc, Nat.add_comm 1] using hf (u + 1) (by omega))
      (fun u hu => by simpa [Nat.add_assoc, Nat.add_comm 1] using hb (u + 1) (by omega))
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map] at ih ⊢
    exact Chain.cons a (cN 0) _ (sN 0) _ (ρN 0) (ρN 1) _ (by omega)
      (by simpa using hρ 0 (by omega)) (by simpa using hs 0 (by omega))
      (by simpa using hf 0 (by omega)) (by simpa using hb 0 (by omega)) ih

end Generic

/-! ## Cones of a dense rewrite -/

section Cones

variable {R : Type} [DecidableEq R] (idR : R)

theorem mem_conesOf_compress : ∀ (bs : List (ConeBody R)) (pos : ℕ) (c : Cone R),
    c ∈ conesOf pos (compressBodies idR bs) → ∃ k, ∃ hk : k < bs.length,
      c = ⟨pos + ((bs.take k).flatMap ConeBody.source).length, bs[k]⟩ ∧
      isIdBody idR bs[k] = false
  | [], _, c, h => by simp [compressBodies, conesOf] at h
  | b :: bs, pos, c, h => by
    simp only [compressBodies, List.map_cons] at h
    by_cases hb : isIdBody idR b = true
    · rw [ite_of_pos hb, conesOf] at h
      obtain ⟨k, hk, rfl, hid⟩ := mem_conesOf_compress bs (pos + 1) c h
      simp only [isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hb
      refine ⟨k + 1, by simp; omega, ?_, by simpa using hid⟩
      simp [hb.1]; omega
    · rw [ite_of_neg hb, conesOf, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by simp, by simp, by simpa using hb⟩
      · obtain ⟨k, hk, rfl, hid⟩ := mem_conesOf_compress bs _ c h
        refine ⟨k + 1, by simp; omega, ?_, by simpa using hid⟩
        simp; omega

end Cones

variable {sig : Signature}

/-! ## Dimension zero -/

theorem checkR0_enc0 {m : LMor} (hm : (labLevel sig).MorOK m) :
    (ops0 sig).checkR (enc0 m) m.1 = .ok m.2.2 := by
  obtain ⟨a, l, b⟩ := m
  unfold enc0
  dsimp only
  split
  · rename_i h; subst h; rfl
  · rename_i h
    exact ((morOK_step (sig := sig) (f := (a, l, b)) h).mp hm).1

theorem comp0_enc0 (hL : LabelLawful sig) {f g : LMor} (hf : (labLevel sig).MorOK f)
    (hg : (labLevel sig).MorOK g) (h : f.2.2 = g.1) (c : Cell0) :
    (ops0 sig).comp c (enc0 f) (enc0 g) = .ok (enc0 (lcomp sig f g)) := by
  obtain ⟨a, l, b⟩ := f
  obtain ⟨b', l', d⟩ := g
  dsimp only at h
  subst h
  by_cases h1 : a = b
  · subst h1
    rw [lcomp_idl]
    simp [enc0, ops0]
  · by_cases h2 : b = d
    · subst h2
      rw [lcomp_idr h1]
      simp [enc0, ops0, h1]
    · have s1 := (morOK_step (sig := sig) (f := (a, l, b)) h1).mp hf
      have s2 := (morOK_step (sig := sig) (f := (b, l', d)) h2).mp hg
      have had : a ≠ d := by
        have d1 := stepOK_rank sig s1
        have d2 := stepOK_rank sig s2
        dsimp only at d1 d2
        intro e; subst e; omega
      obtain ⟨l₀, hl, -, -⟩ := hL.closed a l b l' d s1 s2
      rw [lcomp_steps h1 h2]
      simp [enc0, ops0, h1, h2, had, hl, labComp]

/-! ## Dimension one -/

theorem checkD1_enc1 {X : Zigzag (labLevel sig)} (hX : X.OK) :
    (ops sig 1).checkD (enc1 X) = .ok () := by
  show (do (ops0 sig).checkD (X.reg 0); walkCheck (ops0 sig) 0 (X.reg 0) (encCs X)) = _
  have h0 : (ops0 sig).checkD (X.reg 0) = .ok () := hX.reg_ok 0
  rw [h0]
  show walkCheck (ops0 sig) 0 (X.reg 0) (encCs X) = _
  have e0 : regN X 0 = X.reg 0 := by simp [regN]
  rw [← e0]
  refine walkCheck_ilv (ops0 sig) 0 (regN X) (singN X) (encCs X) (fun j hj => ?_)
  have hj' : j < X.len := by simpa [encCs_length] using hj
  let J : Fin X.len := ⟨j, hj'⟩
  rw [encCs_getElem]
  have h1 : regN X j = (X.fwd J).1 :=
    (regN_fin X J.castSucc).trans (hX.fwd_src J).symm
  have h2 : singN X j = (X.fwd J).2.2 := (singN_fin X J).trans (hX.fwd_tgt J).symm
  have h3 : singN X j = (X.bwd J).2.2 := (singN_fin X J).trans (hX.bwd_tgt J).symm
  have h4 : regN X (j + 1) = (X.bwd J).1 :=
    (regN_fin X J.succ).trans (hX.bwd_src J).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (ops0 sig).checkR (enc0 (X.fwd J)) _ = _
    rw [h1, h2]; exact checkR0_enc0 (hX.fwd_ok J)
  · show (ops0 sig).bwd (enc0 (X.bwd J)) _ = _
    rw [h3, h4]; exact bwd_enc0 _
  · rw [show regN X (j + 1) = X.reg J.succ from regN_fin X J.succ]; exact hX.reg_ok _
  · show (ops0 sig).checkR (enc0 (X.bwd J)) _ = _
    rw [h3, h4]; exact checkR0_enc0 (hX.bwd_ok J)

/-! ## Fibres of a monotone map -/

theorem lt_countP_iff_sorted (i : ℕ) : ∀ (L : List ℕ), L.Pairwise (· ≤ ·) → ∀ k (hk : k < L.length),
    L[k] < i ↔ k < L.countP (fun x => decide (x < i))
  | [], _, k, hk => absurd hk (by simp)
  | x :: L, hs, k, hk => by
    have hs' := hs.of_cons
    by_cases hx : x < i
    · rw [List.countP_cons_of_pos (by simpa using hx)]
      cases k with
      | zero => simp [hx]
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [lt_countP_iff_sorted i L hs' k (by simpa using hk)]
        omega
    · rw [List.countP_cons_of_neg (by simpa using hx)]
      have h0 : L.countP (fun x => decide (x < i)) = 0 :=
        List.countP_eq_zero.mpr (fun y hy => by
          have := List.rel_of_pairwise_cons hs hy
          simp only [decide_eq_true_eq]; omega)
      rw [h0]
      cases k with
      | zero => simpa using hx
      | succ k =>
        simp only [List.getElem_cons_succ]
        have := List.rel_of_pairwise_cons hs (List.getElem_mem (l := L) (n := k) (by simpa using hk))
        simp only [Nat.not_lt_zero, iff_false, not_lt]; omega

theorem lt_cut_iff {F : ZMap (labLevel sig)} (hF : F.OK) (j : Fin F.dom.len) (i : ℕ) :
    (F.sing j).val < i ↔ j.val < cut F i := by
  have := lt_countP_iff_sorted i (List.ofFn fun j => (F.sing j).val)
    (List.pairwise_ofFn.mpr (fun a b hab => hF.mono (le_of_lt hab))) j.val (by simp)
  simpa [cut] using this

theorem sing_of_cut {F : ZMap (labLevel sig)} (hF : F.OK) (j : Fin F.dom.len) (i : ℕ)
    (h1 : cut F i ≤ j.val) (h2 : j.val < cut F (i + 1)) : (F.sing j).val = i := by
  have a := (lt_cut_iff hF j i).not.mpr (by omega)
  have b := (lt_cut_iff hF j (i + 1)).mpr h2
  omega

/-! ## Dimension one: rewrites -/

section Proj

variable {X : Zigzag (labLevel sig)} (hX : X.OK) (j : Fin X.len)
include hX

theorem zfwd_src : (X.fwd j).1 = X.reg j.castSucc := hX.fwd_src j
theorem zfwd_tgt : (X.fwd j).2.2 = X.sing j := hX.fwd_tgt j
theorem zbwd_src : (X.bwd j).1 = X.reg j.succ := hX.bwd_src j
theorem zbwd_tgt : (X.bwd j).2.2 = X.sing j := hX.bwd_tgt j

end Proj

theorem msingC_src {F : ZMap (labLevel sig)} (hF : F.OK) (j : Fin F.dom.len) :
    (F.singC j).1 = F.dom.sing j := hF.singC_src j

theorem msingC_tgt {F : ZMap (labLevel sig)} (hF : F.OK) (j : Fin F.dom.len) :
    (F.singC j).2.2 = F.cod.sing (F.sing j) := hF.singC_tgt j

theorem lcomp_fst (hL : LabelLawful sig) {f g : LMor} (h : f.2.2 = g.1) : (lcomp sig f g).1 = f.1 :=
  (lawful_labLevel hL).src_comp f g h

theorem lcomp_snd (hL : LabelLawful sig) {f g : LMor} (h : f.2.2 = g.1) :
    (lcomp sig f g).2.2 = g.2.2 :=
  (lawful_labLevel hL).tgt_comp f g h

theorem cut_castSucc (F : ZMap (labLevel sig)) (hF : F.OK) (i : Fin F.cod.len) :
    (F.reg i.castSucc).val = cut F i.val := by
  rw [hF.reg_eq, regDual_cut]; rfl

theorem cut_succ' (F : ZMap (labLevel sig)) (hF : F.OK) (i : Fin F.cod.len) :
    (F.reg i.succ).val = cut F (i.val + 1) := by
  rw [hF.reg_eq, regDual_cut]; rfl

theorem regN_dom_cut {F : ZMap (labLevel sig)} (hG : F.Globular) (i : Fin (F.cod.len + 1)) :
    regN F.dom (F.reg i).val = F.cod.reg i := by
  rw [regN_fin, (hG i).1]

theorem fwdN_fin (X : Zigzag (labLevel sig)) (j : Fin X.len) : fwdN X j.val = X.fwd j := by
  simp [fwdN, j.isLt]

theorem singCN_fin (F : ZMap (labLevel sig)) (j : Fin F.dom.len) : singCN F j.val = F.singC j := by
  simp [singCN, j.isLt]

theorem blk_eq_map {α : Type} (F : ZMap (labLevel sig)) (l : List α) (hl : l.length = F.dom.len)
    (d : α) (i : ℕ) : blk F l i =
      (List.range (cut F (i + 1) - cut F i)).map (fun u => l.getD (cut F i + u) d) := by
  apply List.ext_getElem
  · simp [blk_length F l hl]
  · intro n h₁ h₂
    have := cut_le F (i + 1)
    simp only [blk, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      simp only [List.length_map, List.length_range] at h₂; omega)]
    rfl

theorem bodyReg_eq_map (F : ZMap (labLevel sig)) (i : ℕ) (t : Cospan Rew0) (m : ℕ) :
    bodyReg F i t m = (List.range (m + 1)).map (fun u =>
      if u = 0 then t.fwd else if u = m then t.bwd else
        enc0 (lcomp sig (fwdN F.dom (cut F i + u)) (singCN F (cut F i + u)))) := by
  cases m with
  | zero => simp [bodyReg]
  | succ m =>
    apply List.ext_getElem
    · simp [bodyReg]
    · intro n h₁ h₂
      simp only [List.length_map, List.length_range] at h₂
      simp only [bodyReg, List.getElem_map, List.getElem_range]
      rcases Nat.lt_or_ge n 1 with hn | hn
      · obtain rfl : n = 0 := by omega
        simp
      · rcases Nat.lt_or_ge n (m + 1) with hn' | hn'
        · obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
          rw [List.getElem_append_left (by simp; omega), List.getElem_cons_succ]
          simp [show r ≠ m by omega, Nat.add_assoc]
        · obtain rfl : n = m + 1 := by omega
          rw [List.getElem_append_right (by simp)]
          simp

/-- **Each cone of an encoded map checks.** -/
theorem checkCone_body (hL : LabelLawful sig) {F : ZMap (labLevel sig)} (hF : F.OK)
    (hG : F.Globular) (i : ℕ) (hi : i < F.cod.len) (hid : isIdBody Rew0.id (body F i) = false) :
    checkCone (ops0 sig) (ilv (regN F.dom) (singN F.dom) F.dom.len) ⟨cut F i, body F i⟩ = .ok () := by
  have hLL := lawful_labLevel hL
  let I : Fin F.cod.len := ⟨i, hi⟩
  have hcs : (F.reg I.castSucc).val = cut F i := cut_castSucc F hF I
  have hcs' : (F.reg I.succ).val = cut F (i + 1) := cut_succ' F hF I
  set a := cut F i with ha
  set m := cut F (i + 1) - cut F i with hm
  have hle : cut F i ≤ cut F (i + 1) := cut_mono F (by omega)
  have hle' : cut F (i + 1) ≤ F.dom.len := cut_le F (i + 1)
  have hsrc : (body F i).source.length = m := blk_length F _ (encCs_length _) i
  have htgt : (body F i).target = ⟨enc0 (F.cod.fwd I), enc0 (F.cod.bwd I)⟩ := by
    simp only [body, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (encCs F.cod).length by rw [encCs_length]; exact hi)]
    rw [Option.getD_some, encCs_getElem]
  have hreg0 : regN F.dom a = (F.cod.fwd I).1 := by
    rw [zfwd_src hF.cod_ok I, ← regN_dom_cut hG, hcs]
  have hregm : regN F.dom (a + m) = (F.cod.bwd I).1 := by
    rw [zbwd_src hF.cod_ok I, ← regN_dom_cut hG, hcs']; congr 1; omega
  -- the fibre
  have hfib : ∀ u < m, ∃ J : Fin F.dom.len, J.val = a + u ∧ F.sing J = I := fun u hu =>
    ⟨⟨a + u, by omega⟩, rfl, Fin.ext (sing_of_cut hF _ i (by show cut F i ≤ a + u; omega)
      (by show a + u < cut F (i + 1); omega))⟩
  have hsl : ∀ u ≤ m, (ilv (regN F.dom) (singN F.dom) F.dom.len).getD (2 * (a + u)) default =
      regN F.dom (a + u) := fun u hu => ilv_getD_even _ _ _ _ _ (by omega)
  have hsl1 : ∀ u < m, (ilv (regN F.dom) (singN F.dom) F.dom.len).getD (2 * (a + u) + 1) default =
      singN F.dom (a + u) := fun u hu => ilv_getD_odd _ _ _ _ _ (by omega)
  have hsl2 : ∀ u < m, (ilv (regN F.dom) (singN F.dom) F.dom.len).getD (2 * (a + u + 1)) default =
      regN F.dom (a + u + 1) := fun u hu => ilv_getD_even _ _ _ _ _ (by omega)
  let ρN : ℕ → Rew0 := fun u =>
    if u = 0 then (body F i).target.fwd else if u = m then (body F i).target.bwd else
      enc0 (lcomp sig (fwdN F.dom (a + u)) (singCN F (a + u)))
  -- the regular witness at `u` is the encoding of a valid morphism `regN (a + u) → sing I`
  have hρ : ∀ u ≤ m, ∃ g : LMor, ρN u = enc0 g ∧ (labLevel sig).MorOK g ∧
      g.1 = regN F.dom (a + u) ∧ g.2.2 = F.cod.sing I := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0
      refine ⟨F.cod.fwd I, by simp [ρN, htgt], hF.cod_ok.fwd_ok I, hreg0.symm,
        hF.cod_ok.fwd_tgt I⟩
    by_cases hmu : u = m
    · subst hmu
      refine ⟨F.cod.bwd I, by simp [ρN, htgt, h0], hF.cod_ok.bwd_ok I, hregm.symm,
        hF.cod_ok.bwd_tgt I⟩
    obtain ⟨J, hJ, hJI⟩ := hfib u (by omega)
    have e1 : fwdN F.dom (a + u) = F.dom.fwd J := by rw [← hJ, fwdN_fin]
    have e2 : singCN F (a + u) = F.singC J := by rw [← hJ, singCN_fin]
    have hcomp : (F.dom.fwd J).2.2 = (F.singC J).1 := by
      rw [show (F.dom.fwd J).2.2 = F.dom.sing J from hF.dom_ok.fwd_tgt J,
        show (F.singC J).1 = F.dom.sing J from hF.singC_src J]
    refine ⟨lcomp sig (F.dom.fwd J) (F.singC J), by simp [ρN, h0, hmu, e1, e2],
      hLL.comp_ok _ _ (hF.dom_ok.fwd_ok J) (hF.singC_ok J) hcomp, ?_, ?_⟩
    · rw [lcomp_fst hL hcomp, zfwd_src hF.dom_ok J, ← hJ]
      exact (regN_fin F.dom J.castSucc).symm
    · rw [lcomp_snd hL hcomp, msingC_tgt hF J, hJI]
  rw [checkCone_iff]
  refine ⟨hid, F.cod.sing I, ?_, ?_, ?_, ?_, ?_⟩
  · show (ops0 sig).checkR _ (List.getD _ (2 * a) default) = _
    rw [ilv_getD_even _ _ _ _ _ (by omega), htgt, hreg0]
    rw [← hF.cod_ok.fwd_tgt I]; exact checkR0_enc0 (hF.cod_ok.fwd_ok I)
  · show (ops0 sig).checkR _ (List.getD _ (2 * (a + (body F i).source.length)) default) = _
    rw [hsrc, ilv_getD_even _ _ _ _ _ (by omega), htgt, hregm]
    rw [← hF.cod_ok.bwd_tgt I]; exact checkR0_enc0 (hF.cod_ok.bwd_ok I)
  · show (bodyReg F i _ _).head? = _
    cases (blk F (encCs F.dom) i).length <;> rfl
  · show (bodyReg F i _ _).getLast? = _
    rw [show (blk F (encCs F.dom) i).length = m from hsrc]
    cases hm0 : m with
    | zero =>
      simp only [bodyReg, List.getLast?_singleton, Option.some.injEq]
      -- an empty fibre: the two target legs agree
      have hemp : F.reg I.castSucc = F.reg I.succ := by
        apply Fin.ext; rw [hcs, hcs']; omega
      have e := hF.empty I hemp
      rw [(hG _).2, (hG _).2] at e
      simp only [labLevel] at e
      rw [lcomp_idl, lcomp_idl] at e
      show ((encCs F.cod).getD i default).fwd = ((encCs F.cod).getD i default).bwd
      have := htgt
      simp only [body] at this
      rw [this, e]
    | succ m' =>
      show (_ :: _ ++ [_]).getLast? = _
      rw [List.getLast?_append]
      rfl
  · -- the chain of witnesses
    have hsrcE : (body F i).source = (List.range m).map
        (fun u => (encCs F.dom).getD (a + u) default) := blk_eq_map F _ (encCs_length _) _ i
    have hsingE : (body F i).sing = (List.range m).map
        (fun u => (singCs F).getD (a + u) Rew0.id) := blk_eq_map F _ (by simp [singCs]) _ i
    have hregE : (body F i).reg = (List.range (m + 1)).map ρN := by
      show bodyReg F i _ _ = _
      rw [show (blk F (encCs F.dom) i).length = m from hsrc, bodyReg_eq_map]
      rfl
    rw [hsrcE, hsingE, hregE]
    refine chain_of_fun (ops0 sig) _ _ m a _ _ ρN (by rw [ilv_length]; omega)
      (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    · obtain ⟨g, hg, hgo, hg1, hg2⟩ := hρ u hu
      rw [hsl u hu, hg, ← hg1, ← hg2]; exact checkR0_enc0 hgo
    · obtain ⟨J, hJ, hJI⟩ := hfib u hu
      rw [hsl1 u hu, ← hJ, singN_fin, show (singCs F).getD J.val Rew0.id = enc0 (F.singC J) from
        singCs_getD F J, ← hF.singC_src J, ← hJI, ← hF.singC_tgt J]
      exact checkR0_enc0 (hF.singC_ok J)
    · obtain ⟨J, hJ, hJI⟩ := hfib u hu
      rw [← hJ, show (encCs F.dom).getD J.val default = (encCs F.dom)[J.val]'(by
          rw [encCs_length]; exact J.isLt) from by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl,
        encCs_getElem, show (singCs F).getD J.val Rew0.id = enc0 (F.singC J) from singCs_getD F J]
      show (ops0 sig).comp _ (enc0 (F.dom.fwd J)) (enc0 (F.singC J)) = _
      have hcomp : (F.dom.fwd J).2.2 = (F.singC J).1 := by
        rw [show (F.dom.fwd J).2.2 = F.dom.sing J from hF.dom_ok.fwd_tgt J,
          show (F.singC J).1 = F.dom.sing J from hF.singC_src J]
      rw [comp0_enc0 hL (hF.dom_ok.fwd_ok J) (hF.singC_ok J) hcomp]
      congr 1
      by_cases h0 : u = 0
      · subst h0
        -- first element of the fibre: `left`
        have hl := hF.left I J (by apply Fin.ext; rw [hcs]; simp only [Fin.val_castSucc, hJ]; omega) hJI
        rw [(hG _).2] at hl
        simp only [labLevel] at hl
        rw [lcomp_idl] at hl
        simp only [ρN, ↓reduceIte, htgt]
        rw [hl]
      · have hmu : u ≠ m := by omega
        simp only [ρN, h0, hmu, ↓reduceIte, ← hJ, fwdN_fin, singCN_fin]
    · obtain ⟨J, hJ, hJI⟩ := hfib u hu
      rw [← hJ, show (encCs F.dom).getD J.val default = (encCs F.dom)[J.val]'(by
          rw [encCs_length]; exact J.isLt) from by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl,
        encCs_getElem, show (singCs F).getD J.val Rew0.id = enc0 (F.singC J) from singCs_getD F J]
      show (ops0 sig).comp _ (enc0 (F.dom.bwd J)) (enc0 (F.singC J)) = _
      have hcomp : (F.dom.bwd J).2.2 = (F.singC J).1 := by
        rw [show (F.dom.bwd J).2.2 = F.dom.sing J from hF.dom_ok.bwd_tgt J,
          show (F.singC J).1 = F.dom.sing J from hF.singC_src J]
      rw [comp0_enc0 hL (hF.dom_ok.bwd_ok J) (hF.singC_ok J) hcomp]
      congr 1
      by_cases hmu : u + 1 = m
      · -- last element of the fibre: `right`
        have hr := hF.right I J (by apply Fin.ext; rw [hcs']; simp only [Fin.val_succ, hJ]; omega) hJI
        rw [(hG _).2] at hr
        simp only [labLevel] at hr
        rw [lcomp_idl] at hr
        have hm0 : m ≠ 0 := by omega
        simp only [ρN, hmu, hm0, ↓reduceIte, htgt]
        rw [hr]
      · -- inside the fibre: `inner`
        obtain ⟨J', hJ', hJI'⟩ := hfib (u + 1) (by omega)
        have hin := hF.inner J J' (by omega) (by rw [hJI, hJI'])
        simp only [ρN, show u + 1 ≠ 0 by omega, hmu, ↓reduceIte]
        rw [show a + (u + 1) = J'.val by omega, fwdN_fin, singCN_fin]
        exact congrArg enc0 hin

/-- **An encoded valid globular map is a checked rewrite** out of the encoded source, with
the encoded target as codomain. -/
theorem checkR1_encM1 (hL : LabelLawful sig) {F : ZMap (labLevel sig)} (hF : F.OK)
    (hG : F.Globular) : (ops sig 1).checkR (encM1 F) (enc1 F.dom) = .ok (enc1 F.cod) := by
  have hcones : ∀ c ∈ encM1 F, checkCone (ops0 sig) (ilv (regN F.dom) (singN F.dom) F.dom.len) c =
      .ok () := by
    intro c hc
    obtain ⟨k, hk, rfl, hid⟩ := mem_conesOf_compress Rew0.id (bodies F) 0 c hc
    have hk' : k < F.cod.len := by rwa [bodies_length] at hk
    have e1 : (bodies F)[k] = body F k := by simp [bodies]
    have e2 : ((bodies F).take k).flatMap ConeBody.source = (encCs F.dom).take (cut F k) := by
      rw [bodies, ← List.map_take, List.take_range, List.flatMap_map,
        show min k F.cod.len = k by omega]
      exact flatMap_blk F _ k
    have e3 : ((encCs F.dom).take (cut F k)).length = cut F k := by
      simp [encCs_length, cut_le]
    simp only [e1, e2, e3, Nat.zero_add] at hid ⊢
    exact checkCone_body hL hF hG k hk' hid
  show (do
    let sl ← slicesAux (ops0 sig) (F.dom.reg 0) (encCs F.dom)
    let cs ← spliceFwd (ops0 sig) 0 (encM1 F) (encCs F.dom)
    checkCones (ops0 sig) sl 0 (encM1 F)
    pure ({ source := F.dom.reg 0, cospans := cs } : DiagN Cell0 Rew0)) = _
  rw [slices_enc1 hF.dom_ok, spliceFwd_encM1]
  simp only [bind, Except.bind]
  rw [checkCones_of_mem (o := ops0 sig) hcones]
  simp only [pure, Except.pure]
  rw [reg0_of_globular hF hG]
  rfl

/-! ## Dimension two -/

/-- **An encoded valid 2-diagram with globular legs is a checked code.** -/
theorem check_enc2 (hL : LabelLawful sig) {X : Zigzag (LL sig 1)} (hX : X.OK)
    (hG : LegsGlobular X) : (enc2 X).check sig = .ok () := by
  show (do (ops sig 1).checkD (enc1 (X.reg 0))
           walkCheck (ops sig 1) 0 (enc1 (X.reg 0)) (encCs2 X)) = _
  rw [checkD1_enc1 (hX.reg_ok 0)]
  show walkCheck (ops sig 1) 0 (enc1 (X.reg 0)) (encCs2 X) = _
  have e0 : reg2N X 0 = enc1 (X.reg 0) := by simp [reg2N]
  rw [← e0]
  refine walkCheck_ilv (ops sig 1) 0 (reg2N X) (sing2N X) (encCs2 X) (fun j hj => ?_)
  have hj' : j < X.len := by simpa [encCs2_length] using hj
  let J : Fin X.len := ⟨j, hj'⟩
  rw [encCs2_getElem]
  have hf : (X.fwd J).OK := hX.fwd_ok J
  have hb : (X.bwd J).OK := hX.bwd_ok J
  have h1 : reg2N X j = enc1 (X.fwd J).dom := by
    rw [show (X.fwd J).dom = X.reg J.castSucc from hX.fwd_src J,
      show j = (J.castSucc : Fin (X.len + 1)).val from rfl, reg2N_fin]
  have h2 : sing2N X j = enc1 (X.fwd J).cod := by
    rw [show (X.fwd J).cod = X.sing J from hX.fwd_tgt J, show j = J.val from rfl, sing2N_fin]
  have h3 : sing2N X j = enc1 (X.bwd J).cod := by
    rw [show (X.bwd J).cod = X.sing J from hX.bwd_tgt J, show j = J.val from rfl, sing2N_fin]
  have h4 : reg2N X (j + 1) = enc1 (X.bwd J).dom := by
    rw [show (X.bwd J).dom = X.reg J.succ from hX.bwd_src J,
      show j + 1 = (J.succ : Fin (X.len + 1)).val from rfl, reg2N_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h2]; exact checkR1_encM1 hL hf (hG J).1
  · rw [h3, h4]; exact bwd_encM1 hb (hG J).2
  · rw [h4]; exact checkD1_enc1 hb.dom_ok
  · rw [h3, h4]; exact checkR1_encM1 hL hb (hG J).2

/-- **The encoded normal form of a checked 2-code is checked.** -/
theorem check_enc2_nf (hL : LabelLawful sig) {d : Diag 2} {X : Zigzag (LL sig 1)}
    (h : decD sig 2 d = some X) (hX : X.OK) : (enc2 (nf sig 2 X)).check sig = .ok () :=
  check_enc2 hL (nf_objOK hL (n := 2) hX) (nf_legsGlobular hL h hX)

end Diagram.Internal.Eval
