module

public import Diagram.Internal.NormalizeEncode
public import Diagram.Typing.SoundAll
public import Diagram.Internal.Eval.EncodeCheck

/-!
# Diagram.Internal.NormalizeCheck — encoded valid globular data is checked, every dimension

`encAll` (`Diagram.Internal.Normalize`) encodes dense diagrams and maps of the label level as
codes.  On valid data that is globular in HRV's sense (`labGlob sig n`) the encodings pass the
core checker of `Diagram.Core.Check`, in every dimension:

* `checkD_encO`: an encoded valid globular `n`-diagram is a checked code;
* `checkR_encM`: an encoded valid globular map is a checked rewrite out of the encoded source,
  with the encoded target as codomain;
* `comp_encM`: the sparse composite of two encoded composable maps is the encoding of their
  dense composite.

The proof is one induction (`checkSpec`).  Composites one level down are computed through the
decoder (`Diagram.Typing.SoundAll`): the sparse composite exists and is checked (`CompOK`), it
decodes to the dense composite (`DecComp`), so does the encoded dense composite (`decR_encM`),
and checked rewrites out of one code with the same decoding are equal (`DecInjM`).  One level
up, a diagram is checked by walking its encoded legs (`walkCheck_ilv`), and each cone of an
encoded map is checked from HRV's conditions `left`, `right`, `inner` and `empty`
(`checkCone_bodyG`), as in dimension two (`Eval.EncodeCheck`).

`check_nfCode?`: the encoded normal form of a code that decodes to a valid dense diagram is a
checked code, so `normalize internal` needs no check of its output.
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core Diagram.Typing Diagram.Theory.Shape Diagram.Theory.Normalize.Relative
  Diagram.Internal.Eval

/-! ## Cut points of a monotone map -/

section Cut

variable {L : Level}

theorem regDual_cutN (F : ZMap L) (i : Fin (F.cod.len + 1)) :
    (regDual F.sing i).val = cutN F i.val := by
  simp only [regDual, cutN]
  have h2 : (List.ofFn fun j => (F.sing j).val) = (List.ofFn F.sing).map Fin.val := by
    rw [List.map_ofFn]; rfl
  rw [h2, List.countP_map]; rfl

theorem lt_cutN_iff {F : ZMap L} (hF : F.OK) (j : Fin F.dom.len) (i : ℕ) :
    (F.sing j).val < i ↔ j.val < cutN F i := by
  have := lt_countP_iff_sorted i (List.ofFn fun j => (F.sing j).val)
    (List.pairwise_ofFn.mpr (fun a b hab => hF.mono (le_of_lt hab))) j.val (by simp)
  simpa [cutN] using this

theorem sing_of_cutN {F : ZMap L} (hF : F.OK) (j : Fin F.dom.len) (i : ℕ)
    (h1 : cutN F i ≤ j.val) (h2 : j.val < cutN F (i + 1)) : (F.sing j).val = i := by
  have a := (lt_cutN_iff hF j i).not.mpr (by omega)
  have b := (lt_cutN_iff hF j (i + 1)).mpr h2
  omega

theorem cutN_castSucc {F : ZMap L} (hF : F.OK) (i : Fin F.cod.len) :
    (F.reg i.castSucc).val = cutN F i.val := by
  rw [hF.reg_eq, regDual_cutN]; rfl

theorem cutN_succ' {F : ZMap L} (hF : F.OK) (i : Fin F.cod.len) :
    (F.reg i.succ).val = cutN F (i.val + 1) := by
  rw [hF.reg_eq, regDual_cutN]; rfl

theorem blkN_eq_map {α : Type} (F : ZMap L) (l : List α) (hl : l.length = F.dom.len)
    (d : α) (i : ℕ) : blkN F l i =
      (List.range (cutN F (i + 1) - cutN F i)).map (fun u => l.getD (cutN F i + u) d) := by
  apply List.ext_getElem
  · simp [blkN_length F l hl]
  · intro n h₁ h₂
    have := cutN_le F (i + 1)
    simp only [blkN, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      simp only [List.length_map, List.length_range] at h₂; omega)]
    rfl

end Cut

/-! ## The regular witnesses of an encoded cone body -/

section Body

variable {L : Level} {R : Type} (em : L.Mor → R) (idR : R)

/-- The `u`-th regular witness of `bodyG em idR F i`, for a body of `m` source cospans. -/
def bodyRegG (F : ZMap L) (i m u : ℕ) : R :=
  if u = 0 then ((encCsG em F.cod).getD i ⟨idR, idR⟩).fwd
  else if u = m then ((encCsG em F.cod).getD i ⟨idR, idR⟩).bwd
  else if h : cutN F i + u < F.dom.len then
    em (L.comp (F.dom.fwd ⟨cutN F i + u, h⟩) (F.singC ⟨cutN F i + u, h⟩))
  else idR

theorem bodyG_reg (F : ZMap L) (i : ℕ) :
    (bodyG em idR F i).reg = (List.range ((bodyG em idR F i).source.length + 1)).map
      (bodyRegG em idR F i (bodyG em idR F i).source.length) := by
  simp only [bodyG]
  generalize (blkN F (encCsG em F.dom) i).length = m
  cases m with
  | zero => simp [bodyRegG]
  | succ m =>
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp only [List.length_map, List.length_range] at h₂
      simp only [List.getElem_map, List.getElem_range]
      rcases Nat.lt_or_ge n 1 with hn | hn
      · obtain rfl : n = 0 := by omega
        simp [bodyRegG]
      · rcases Nat.lt_or_ge n (m + 1) with hn' | hn'
        · obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
          rw [List.getElem_append_left (by simp; omega), List.getElem_cons_succ]
          simp [bodyRegG, show r ≠ m by omega, Nat.add_assoc]
        · obtain rfl : n = m + 1 := by omega
          rw [List.getElem_append_right (by simp)]
          simp [bodyRegG]

end Body

/-! ## The induction -/

variable {sig : Signature}

variable (sig) in
/-- Encoded valid globular diagrams and maps of dimension `n` are checked. -/
def CheckSpec (n : Nat) : Prop :=
  (∀ X : (LL sig n).Obj, (LL sig n).ObjOK X → (labGlob sig n).GObj X →
      (ops sig n).checkD (encO sig n X) = .ok ()) ∧
  (∀ f : (LL sig n).Mor, (LL sig n).MorOK f → (labGlob sig n).GMor f →
      (labGlob sig n).GObj ((LL sig n).src f) → (labGlob sig n).GObj ((LL sig n).tgt f) →
      (ops sig n).checkR (encM sig n f) (encO sig n ((LL sig n).src f)) =
        .ok (encO sig n ((LL sig n).tgt f)))

/-- **Composites of encoded maps.**  The sparse composite of the encodings of two composable
valid globular maps is the encoding of their dense composite, which is checked. -/
theorem comp_encM (hL : LabelLawful sig) {n : Nat} (ih : CheckSpec sig n)
    {f g : (LL sig n).Mor} (hf : (LL sig n).MorOK f) (hg : (LL sig n).MorOK g)
    (hfg : (LL sig n).tgt f = (LL sig n).src g)
    (hGf : (labGlob sig n).GMor f) (hGg : (labGlob sig n).GMor g)
    (hs : (labGlob sig n).GObj ((LL sig n).src f)) (hm : (labGlob sig n).GObj ((LL sig n).tgt f))
    (ht : (labGlob sig n).GObj ((LL sig n).tgt g)) :
    (ops sig n).comp (encO sig n ((LL sig n).src f)) (encM sig n f) (encM sig n g) =
        .ok (encM sig n ((LL sig n).comp f g)) ∧
      (ops sig n).checkR (encM sig n ((LL sig n).comp f g)) (encO sig n ((LL sig n).src f)) =
        .ok (encO sig n ((LL sig n).tgt g)) := by
  have S := sound_ops hL n
  have hLL : Lawful (LL sig n) := (lawful_labLevel hL).iter n
  have ha := ih.1 _ (hLL.src_ok f hf) hs
  have h1 := ih.2 f hf hGf hs hm
  have hm' : (labGlob sig n).GObj ((LL sig n).src g) := hfg ▸ hm
  have h2 := ih.2 g hg hGg hm' ht
  rw [← hfg] at h2
  obtain ⟨h, hc, hhc⟩ := S.compOK _ _ _ _ _ ha h1 h2
  have dF := decR_encM hL hf hGf hs hm
  have dG := decR_encM hL hg hGg hm' ht
  rw [← hfg] at dG
  have dH := S.decComp _ _ _ _ _ _ _ _ ha h1 h2 hc dF dG
  have hok := hLL.comp_ok f g hf hg hfg
  have hsrc := hLL.src_comp f g hfg
  have htgt := hLL.tgt_comp f g hfg
  have hGfg : (labGlob sig n).GMor ((LL sig n).comp f g) := (glob_of_dec hL n).2 _ _ _ dH
  have hE := ih.2 _ hok hGfg (by rw [hsrc]; exact hs) (by rw [htgt]; exact ht)
  have dE := decR_encM hL hok hGfg (by rw [hsrc]; exact hs) (by rw [htgt]; exact ht)
  rw [hsrc, htgt] at hE
  rw [hsrc] at dE
  obtain rfl := S.injM _ h _ _ _ _ ha hhc hE dH dE
  exact ⟨hc, hhc⟩

section Succ

variable {n : Nat}

/-- **Each cone of an encoded map checks**, one level up. -/
theorem checkCone_bodyG (hL : LabelLawful sig) (ih : CheckSpec sig n)
    {F : ZMap (LL sig n)} (hF : F.OK) (hG : (labGlob sig (n + 1)).GMor F)
    (hGd : (labGlob sig (n + 1)).GObj F.dom) (hGc : (labGlob sig (n + 1)).GObj F.cod)
    (i : ℕ) (hi : i < F.cod.len)
    (hid : isIdentityBody (ops sig n) (bodyG (encM sig n) (Rew.id n) F i) = false) :
    letI := instInhabitedDiag n
    checkCone (ops sig n) (ilv (regG (encO sig n) F.dom) (singG (encO sig n) F.dom) F.dom.len)
      ⟨cutN F i, bodyG (encM sig n) (Rew.id n) F i⟩ = .ok () := by
  let _ := instInhabitedDiag n
  have hLL : Lawful (LL sig n) := (lawful_labLevel hL).iter n
  have hGl : F.Globular := (regC_id_iff_globular hLL hF).mp hG.1
  set eo := encO sig n
  set em := encM sig n
  let I : Fin F.cod.len := ⟨i, hi⟩
  have hcs : (F.reg I.castSucc).val = cutN F i := cutN_castSucc hF I
  have hcs' : (F.reg I.succ).val = cutN F (i + 1) := cutN_succ' hF I
  set a := cutN F i with ha
  set m := cutN F (i + 1) - cutN F i with hm
  have hle : cutN F i ≤ cutN F (i + 1) := cutN_mono F (by omega)
  have hle' : cutN F (i + 1) ≤ F.dom.len := cutN_le F (i + 1)
  set B := bodyG em (Rew.id n) F i with hB
  have hsrc : B.source.length = m := blkN_length F _ (encCsG_length _ _) i
  have hgetD : (encCsG em F.cod).getD i ⟨Rew.id n, Rew.id n⟩ =
      ⟨em (F.cod.fwd I), em (F.cod.bwd I)⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (encCsG em F.cod).length by
        rw [encCsG_length]; exact hi), Option.getD_some, encCsG_getElem]
  have htgt : B.target = ⟨em (F.cod.fwd I), em (F.cod.bwd I)⟩ := hgetD
  -- the slices of the encoded source
  set sl := ilv (regG eo F.dom) (singG eo F.dom) F.dom.len with hsl_def
  have hslr : ∀ (k : ℕ) (hk : k < F.dom.len + 1), sl.getD (2 * k) default = eo (F.dom.reg ⟨k, hk⟩) :=
    fun k hk => by
      rw [hsl_def, ilv_getD_even _ _ _ _ _ (by omega)]
      exact regG_fin eo F.dom ⟨k, hk⟩
  have hsls : ∀ (k : ℕ) (hk : k < F.dom.len), sl.getD (2 * k + 1) default = eo (F.dom.sing ⟨k, hk⟩) :=
    fun k hk => by
      rw [hsl_def, ilv_getD_odd _ _ _ _ _ hk]
      exact singG_fin eo F.dom ⟨k, hk⟩
  -- the regular slices at the ends of the block
  have hreg0 : F.dom.reg ⟨a, by omega⟩ = (LL sig n).src (F.cod.fwd I) := by
    rw [hF.cod_ok.fwd_src I, (hGl _).1]; congr 1; exact Fin.ext hcs.symm
  have hregm : F.dom.reg ⟨a + m, by omega⟩ = (LL sig n).src (F.cod.bwd I) := by
    rw [hF.cod_ok.bwd_src I, (hGl _).1]; congr 1; apply Fin.ext; show a + m = _; rw [hcs']; omega
  -- the fibre
  have hfib : ∀ u (hu : u < m), F.sing ⟨a + u, by omega⟩ = I := fun u hu =>
    Fin.ext (sing_of_cutN hF _ i (by show cutN F i ≤ a + u; omega)
      (by show a + u < cutN F (i + 1); omega))
  -- globularity of the pieces
  have gReg : ∀ k, (labGlob sig n).GObj (F.dom.reg k) := hGd.1
  have gSing : ∀ j, (labGlob sig n).GObj (F.dom.sing j) := fun j => (hGd.2 j).1
  have gCs : ∀ j, (labGlob sig n).GObj (F.cod.sing j) := fun j => (hGc.2 j).1
  -- the identity regular components
  have hidc : ∀ k, F.regC k = (LL sig n).id ((LL sig n).src (F.regC k)) := hG.1
  have idl : ∀ (k : Fin (F.cod.len + 1)) (g : (LL sig n).Mor), (LL sig n).MorOK g → (LL sig n).src g = F.cod.reg k →
      (LL sig n).comp (F.regC k) g = g := by
    intro k g hg hsg
    rw [hidc k, hF.regC_src k, ← (hGl k).1, ← hsg]
    exact hLL.id_comp g hg
  -- composites `dom.fwd J ≫ singC J` and `dom.bwd J ≫ singC J`
  have cF : ∀ J : Fin F.dom.len,
      (ops sig n).comp (eo ((LL sig n).src (F.dom.fwd J))) (em (F.dom.fwd J)) (em (F.singC J)) =
          .ok (em ((LL sig n).comp (F.dom.fwd J) (F.singC J))) ∧
        (ops sig n).checkR (em ((LL sig n).comp (F.dom.fwd J) (F.singC J))) (eo ((LL sig n).src (F.dom.fwd J))) =
          .ok (eo ((LL sig n).tgt (F.singC J))) := fun J =>
    comp_encM hL ih (hF.dom_ok.fwd_ok J) (hF.singC_ok J)
      (by rw [hF.dom_ok.fwd_tgt, hF.singC_src]) (hGd.2 J).2.1 (hG.2 J)
      (by rw [hF.dom_ok.fwd_src]; exact gReg _) (by rw [hF.dom_ok.fwd_tgt]; exact gSing _)
      (by rw [hF.singC_tgt]; exact gCs _)
  have cB : ∀ J : Fin F.dom.len,
      (ops sig n).comp (eo ((LL sig n).src (F.dom.bwd J))) (em (F.dom.bwd J)) (em (F.singC J)) =
          .ok (em ((LL sig n).comp (F.dom.bwd J) (F.singC J))) := fun J =>
    (comp_encM hL ih (hF.dom_ok.bwd_ok J) (hF.singC_ok J)
      (by rw [hF.dom_ok.bwd_tgt, hF.singC_src]) (hGd.2 J).2.2 (hG.2 J)
      (by rw [hF.dom_ok.bwd_src]; exact gReg _) (by rw [hF.dom_ok.bwd_tgt]; exact gSing _)
      (by rw [hF.singC_tgt]; exact gCs _)).1
  -- the target legs check into the target singular slice
  have tF : (ops sig n).checkR (em (F.cod.fwd I)) (eo ((LL sig n).src (F.cod.fwd I))) =
      .ok (eo (F.cod.sing I)) := by
    have := ih.2 _ (hF.cod_ok.fwd_ok I) (hGc.2 I).2.1
      (by rw [hF.cod_ok.fwd_src]; exact hGc.1 _) (by rw [hF.cod_ok.fwd_tgt]; exact gCs _)
    rwa [hF.cod_ok.fwd_tgt] at this
  have tB : (ops sig n).checkR (em (F.cod.bwd I)) (eo ((LL sig n).src (F.cod.bwd I))) =
      .ok (eo (F.cod.sing I)) := by
    have := ih.2 _ (hF.cod_ok.bwd_ok I) (hGc.2 I).2.2
      (by rw [hF.cod_ok.bwd_src]; exact hGc.1 _) (by rw [hF.cod_ok.bwd_tgt]; exact gCs _)
    rwa [hF.cod_ok.bwd_tgt] at this
  let ρN : ℕ → Rew n := bodyRegG em (Rew.id n) F i m
  have hρ0 : ρN 0 = em (F.cod.fwd I) := by
    simp only [ρN, bodyRegG, ↓reduceIte, hgetD]
  have hρm : m ≠ 0 → ρN m = em (F.cod.bwd I) := by
    intro h0
    simp only [ρN, bodyRegG, h0, ↓reduceIte, hgetD]
  have hρu : ∀ u (h0 : u ≠ 0) (hu : u < m), ρN u = em ((LL sig n).comp
      (F.dom.fwd ⟨a + u, by omega⟩) (F.singC ⟨a + u, by omega⟩)) := by
    intro u h0 hu
    simp only [ρN, bodyRegG, h0, show u ≠ m by omega, ↓reduceIte,
      dite_eq_left (show cutN F i + u < F.dom.len by omega)]
    rfl
  have hregE : B.reg = (List.range (m + 1)).map ρN := by
    rw [hB, bodyG_reg, ← hB, hsrc]
  have hJc : ∀ (J : Fin F.dom.len), (J.castSucc : Fin (F.dom.len + 1)) = ⟨J.val, by omega⟩ :=
    fun J => rfl
  rw [checkCone_iff]
  refine ⟨hid, eo (F.cod.sing I), ?_, ?_, ?_, ?_, ?_⟩
  · show (ops sig n).checkR B.target.fwd (sl.getD (2 * a) default) = _
    rw [htgt, hslr a (by omega), hreg0]; exact tF
  · show (ops sig n).checkR B.target.bwd (sl.getD (2 * (a + B.source.length)) default) = _
    rw [htgt, hsrc, hslr (a + m) (by omega), hregm]; exact tB
  · show B.reg.head? = some B.target.fwd
    rw [hregE, List.range_succ_eq_map, List.map_cons, List.head?_cons, hρ0, htgt]
  · show B.reg.getLast? = some B.target.bwd
    rw [hregE, List.range_succ, List.map_append, List.map_singleton, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, htgt]
    by_cases hm0 : m = 0
    · -- an empty fibre: the two target legs agree
      rw [hm0, hρ0]
      have hemp : F.reg I.castSucc = F.reg I.succ := by
        apply Fin.ext; rw [hcs, hcs']; omega
      have e := hF.empty I hemp
      rw [idl _ _ (hF.cod_ok.fwd_ok I) (hF.cod_ok.fwd_src I),
        idl _ _ (hF.cod_ok.bwd_ok I) (hF.cod_ok.bwd_src I)] at e
      rw [e]
    · rw [hρm hm0]
  · -- the chain of witnesses
    have hsrcE : B.source = (List.range m).map
        (fun u => (encCsG em F.dom).getD (a + u) ⟨Rew.id n, Rew.id n⟩) :=
      blkN_eq_map F _ (encCsG_length _ _) _ i
    have hsingE : B.sing = (List.range m).map
        (fun u => (List.ofFn fun j => em (F.singC j)).getD (a + u) (Rew.id n)) :=
      blkN_eq_map F _ (by simp) _ i
    have hcN : ∀ u (hu : u < m), (encCsG em F.dom).getD (a + u) ⟨Rew.id n, Rew.id n⟩ =
        ⟨em (F.dom.fwd ⟨a + u, by omega⟩), em (F.dom.bwd ⟨a + u, by omega⟩)⟩ := by
      intro u hu
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [encCsG_length]; omega),
        Option.getD_some, encCsG_getElem]
    have hsN : ∀ u (hu : u < m), (List.ofFn fun j => em (F.singC j)).getD (a + u) (Rew.id n) =
        em (F.singC ⟨a + u, by omega⟩) := by
      intro u hu
      simp [List.getD_eq_getElem?_getD, show a + u < F.dom.len by omega]
    rw [hsrcE, hsingE, hregE]
    refine chain_of_fun (ops sig n) _ _ m a _ _ ρN (by rw [hsl_def, Eval.ilv_length]; omega)
      (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    · by_cases h0 : u = 0
      · subst h0
        rw [hρ0, Nat.add_zero, hslr a (by omega), hreg0]; exact tF
      by_cases hmu : u = m
      · have hm0 : m ≠ 0 := by omega
        rw [hmu, hρm hm0, hslr (a + m) (by omega), hregm]; exact tB
      have := (cF ⟨a + u, by omega⟩).2
      rw [hF.dom_ok.fwd_src, hF.singC_tgt, hfib u (by omega)] at this
      rw [hρu u h0 (by omega), hslr (a + u) (by omega)]
      exact this
    · rw [hsN u hu, hsls (a + u) (by omega)]
      have := ih.2 _ (hF.singC_ok ⟨a + u, by omega⟩) (hG.2 _) (by rw [hF.singC_src]; exact gSing _)
        (by rw [hF.singC_tgt]; exact gCs _)
      rw [hF.singC_src, hF.singC_tgt, hfib u hu] at this
      exact this
    · rw [hcN u hu, hsN u hu, hslr (a + u) (by omega)]
      have := (cF ⟨a + u, by omega⟩).1
      rw [hF.dom_ok.fwd_src] at this
      rw [show (⟨a + u, _⟩ : Fin (F.dom.len + 1)) = (⟨a + u, by omega⟩ : Fin F.dom.len).castSucc
        from rfl]
      show (ops sig n).comp _ _ _ = _
      rw [this]
      congr 1
      by_cases h0 : u = 0
      · subst h0
        -- first element of the fibre: `left`
        have hl := hF.left I ⟨a + 0, by omega⟩ (by apply Fin.ext; rw [hcs]; rfl) (hfib 0 hu)
        rw [idl _ _ (hF.cod_ok.fwd_ok I) (hF.cod_ok.fwd_src I)] at hl
        rw [hρ0, hl]
      · rw [hρu u h0 hu]
    · rw [hcN u hu, hsN u hu, hslr (a + u + 1) (by omega)]
      have := cB ⟨a + u, by omega⟩
      rw [hF.dom_ok.bwd_src] at this
      rw [show (⟨a + u + 1, _⟩ : Fin (F.dom.len + 1)) = (⟨a + u, by omega⟩ : Fin F.dom.len).succ
        from rfl]
      show (ops sig n).comp _ _ _ = _
      rw [this]
      congr 1
      by_cases hmu : u + 1 = m
      · -- last element of the fibre: `right`
        have hr := hF.right I ⟨a + u, by omega⟩
          (by apply Fin.ext; rw [hcs']; simp only [Fin.val_succ]; omega) (hfib u hu)
        rw [idl _ _ (hF.cod_ok.bwd_ok I) (hF.cod_ok.bwd_src I)] at hr
        rw [hmu, hρm (by omega), hr]
      · -- inside the fibre: `inner`
        have hin := hF.inner ⟨a + u, by omega⟩ ⟨a + (u + 1), by omega⟩ (by simp only; omega)
          (by rw [hfib u hu, hfib (u + 1) (by omega)])
        rw [hρu (u + 1) (by omega) (by omega), hin]

/-- **An encoded map is checked**, one level up: a valid globular map between globular
zigzags encodes to a checked rewrite out of the encoded source, with the encoded target as
codomain. -/
theorem checkR_encZMG (hL : LabelLawful sig) (ih : CheckSpec sig n)
    {F : ZMap (LL sig n)} (hF : F.OK) (hG : (labGlob sig (n + 1)).GMor F)
    (hGd : (labGlob sig (n + 1)).GObj F.dom) (hGc : (labGlob sig (n + 1)).GObj F.cod) :
    (ops sig (n + 1)).checkR (encM sig (n + 1) F) (encO sig (n + 1) F.dom) =
      .ok (encO sig (n + 1) F.cod) := by
  let _ := instInhabitedDiag n
  have hLL : Lawful (LL sig n) := (lawful_labLevel hL).iter n
  have hGl : F.Globular := (regC_id_iff_globular hLL hF).mp hG.1
  have es := encAll_spec hL n
  have hcones : ∀ c ∈ encZMG (encM sig n) (Rew.id n) F,
      checkCone (ops sig n) (ilv (regG (encO sig n) F.dom) (singG (encO sig n) F.dom) F.dom.len) c
        = .ok () := by
    intro c hc
    obtain ⟨k, hk, rfl, hid⟩ :=
      mem_conesOf_compress (Rew.id n) (bodiesG (encM sig n) (Rew.id n) F) 0 c hc
    have hk' : k < F.cod.len := by rwa [bodiesG_length] at hk
    have e1 : (bodiesG (encM sig n) (Rew.id n) F)[k] = bodyG (encM sig n) (Rew.id n) F k := by
      simp [bodiesG]
    have e2 : ((bodiesG (encM sig n) (Rew.id n) F).take k).flatMap ConeBody.source =
        (encCsG (encM sig n) F.dom).take (cutN F k) := by
      rw [bodiesG, ← List.map_take, List.take_range, List.flatMap_map,
        show min k F.cod.len = k by omega]
      exact flatMap_blkN F _ k
    have e3 : ((encCsG (encM sig n) F.dom).take (cutN F k)).length = cutN F k := by
      simp [encCsG_length, cutN_le]
    simp only [e1, e2, e3, Nat.zero_add] at hid ⊢
    refine checkCone_bodyG hL ih hF hG hGd hGc k hk' ?_
    unfold isIdentityBody
    convert hid using 2
    exact ops_idR sig n
  show (do
    let sl ← slicesAux (ops sig n) (encO sig n (F.dom.reg 0)) (encCsG (encM sig n) F.dom)
    let cs ← spliceFwd (ops sig n) 0 (encZMG (encM sig n) (Rew.id n) F) (encCsG (encM sig n) F.dom)
    checkCones (ops sig n) sl 0 (encZMG (encM sig n) (Rew.id n) F)
    pure ({ source := encO sig n (F.dom.reg 0), cospans := cs } : DiagN (Diag n) (Rew n))) = _
  rw [slices_encO es hF.dom_ok hGd,
    spliceFwd_encZMG (encM sig n) (Rew.id n) (ops sig n) (ops_idR sig n)]
  simp only [bind, Except.bind]
  rw [checkCones_of_mem hcones]
  simp only [pure, Except.pure]
  rw [reg0_of_globularG hF hGl]
  rfl

/-- **An encoded diagram is checked**, one level up. -/
theorem checkD_encZG (hL : LabelLawful sig) (ih : CheckSpec sig n)
    {X : Zigzag (LL sig n)} (hX : X.OK) (hG : (labGlob sig (n + 1)).GObj X) :
    (ops sig (n + 1)).checkD (encO sig (n + 1) X) = .ok () := by
  let _ := instInhabitedDiag n
  have es := encAll_spec hL n
  show (do (ops sig n).checkD (encO sig n (X.reg 0))
           walkCheck (ops sig n) 0 (encO sig n (X.reg 0)) (encCsG (encM sig n) X)) = _
  rw [ih.1 _ (hX.reg_ok 0) (hG.1 0)]
  show walkCheck (ops sig n) 0 (encO sig n (X.reg 0)) (encCsG (encM sig n) X) = _
  rw [← regG_fin (encO sig n) X 0]
  refine walkCheck_ilv (ops sig n) 0 (regG (encO sig n) X) (singG (encO sig n) X)
    (encCsG (encM sig n) X) (fun j hj => ?_)
  have hj' : j < X.len := by simpa [encCsG_length] using hj
  let J : Fin X.len := ⟨j, hj'⟩
  rw [encCsG_getElem]
  have h1 : regG (encO sig n) X j = encO sig n ((LL sig n).src (X.fwd J)) := by
    rw [hX.fwd_src]; exact regG_fin _ X J.castSucc
  have h2 : singG (encO sig n) X j = encO sig n ((LL sig n).tgt (X.fwd J)) := by
    rw [hX.fwd_tgt]; exact singG_fin _ X J
  have h3 : singG (encO sig n) X j = encO sig n ((LL sig n).tgt (X.bwd J)) := by
    rw [hX.bwd_tgt]; exact singG_fin _ X J
  have h4 : regG (encO sig n) X (j + 1) = encO sig n ((LL sig n).src (X.bwd J)) := by
    rw [hX.bwd_src]; exact regG_fin _ X J.succ
  have gf := (hG.2 J).2.1
  have gb := (hG.2 J).2.2
  have gs : (labGlob sig n).GObj (X.sing J) := (hG.2 J).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h2]
    exact ih.2 _ (hX.fwd_ok J) gf (by rw [hX.fwd_src]; exact hG.1 _)
      (by rw [hX.fwd_tgt]; exact gs)
  · rw [h3, h4]; exact es.2.2.2 _ (hX.bwd_ok J) gb
  · rw [h4, hX.bwd_src]; exact ih.1 _ (hX.reg_ok _) (hG.1 _)
  · rw [h3, h4]
    exact ih.2 _ (hX.bwd_ok J) gb (by rw [hX.bwd_src]; exact hG.1 _)
      (by rw [hX.bwd_tgt]; exact gs)

end Succ

/-- **Encoded valid globular data is checked**, in every dimension. -/
theorem checkSpec (hL : LabelLawful sig) : ∀ n, CheckSpec sig n
  | 0 => ⟨fun _ hX _ => hX, fun _ hf _ _ _ => checkR0_enc0 hf⟩
  | n + 1 =>
    have ih := checkSpec hL n
    ⟨fun _ hX hG => checkD_encZG hL ih hX hG,
      fun _ hF hG hGd hGc => checkR_encZMG hL ih hF hG hGd hGc⟩

/-- **An encoded valid globular diagram is a checked code.** -/
theorem checkD_encO (hL : LabelLawful sig) {n : Nat} {X : (LL sig n).Obj}
    (hX : (LL sig n).ObjOK X) (hG : (labGlob sig n).GObj X) :
    Diag.check sig (encO sig n X) = .ok () :=
  (checkSpec hL n).1 X hX hG

/-- **An encoded valid globular map is a checked rewrite** out of the encoded source, with the
encoded target as codomain. -/
theorem checkR_encM (hL : LabelLawful sig) {n : Nat} {f : (LL sig n).Mor}
    (hf : (LL sig n).MorOK f) (hG : (labGlob sig n).GMor f)
    (hs : (labGlob sig n).GObj ((LL sig n).src f)) (ht : (labGlob sig n).GObj ((LL sig n).tgt f)) :
    Rew.check sig (encM sig n f) (encO sig n ((LL sig n).src f)) =
      .ok (encO sig n ((LL sig n).tgt f)) :=
  (checkSpec hL n).2 f hf hG hs ht

/-- **The encoded normal form of a decoded valid code is a checked code**, every dimension. -/
theorem check_encO_nf (hL : LabelLawful sig) {n : Nat} {d : Diag n} {X : (LL sig n).Obj}
    (h : decD sig n d = some X) (hX : (LL sig n).ObjOK X) :
    Diag.check sig (encO sig n (nf sig n X)) = .ok () :=
  checkD_encO hL (nf_objOK hL hX) (nf_glob hL hX (glob_of_decD hL h))

/-- **The output of `normalize internal` is a checked code.**  If `d` decodes to a valid dense
diagram, its encoded normal form `nfCode? d` passes `Diag.check`. -/
theorem check_nfCode? {P : CheckedPres} (hL : labelLawful? P.sig = true) {n : Nat}
    {d e : Diag (n + 1)} (hv : validCodeB P.sig n d = true)
    (hc : nfCode? P.sig (n + 1) d = some e) : e.check P.sig = .ok () := by
  unfold validCodeB at hv
  split at hv
  · rename_i X hX
    obtain ⟨hXok, hdv⟩ := decV?_of hX hv
    have hd := decD_of_decV? hdv
    unfold nfCode? at hc
    rw [hX] at hc
    obtain rfl := Option.some.inj hc
    show Diag.check P.sig (encO P.sig (n + 1) (nfF P.sig (n + 1) X)) = _
    rw [show nfF P.sig (n + 1) X = nf P.sig (n + 1) X from congrFun (nfF_eq P.sig (n + 1)) _]
    exact check_encO_nf (labelLawful?_sound hL) hd hXok
  · cases hv


end Diagram.Internal
