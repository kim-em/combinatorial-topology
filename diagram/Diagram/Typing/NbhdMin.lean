module

public import Diagram.Typing.NbhdOrder

/-!
# Diagram.Typing.NbhdMin — `nbhd` is Dorn's minimal neighbourhood

For a valid dense diagram `X` over any level and a point `p` of `X`, `nbhd X p` succeeds, its
image is exactly the over-poset `𝒢ⁿ(X)//p = {q | q → p}` (`le`, `Diagram.Typing.NbhdOrder`),
and the restriction to it succeeds (`nbhd_spec`).  Hence it is contained in every
downward-closed embedding containing `p` (`nbhd_minimal`): this is Dorn's
`claim:minimal_subfamily_is_minimal` (`anc.tex:5924`) together with
`claim:minimal_endpoints_delimit_neighbourhoods` (`anc.tex:5832`).

The proof is an induction over the levels (`NbBnd.zz`) of three facts about good embeddings
(`goodZ`): restriction succeeds, pullback along a valid map succeeds with image the
relational preimage `Pre (rel f)` and is good again, and the neighbourhood of a point is
good with image its down-set.  The preimage computation (`pre_*`, `contrib_*`) uses the
functoriality of the realisation (`PtBnd.F`): all the paths along which `pullbackZ` pulls a
regular height back give the same preimage, by the commutativity conditions of `ZMap.OK` and
the tightness of good embeddings.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {L : Level} {P : PtOps L}

/-! ## Preimages -/

/-- The fibre of a window tree at an interleaved index. -/
def fib (ss : List Emb) (y : Nat) (c : List Height) : Prop := ∃ e, ss[y]? = some e ∧ inImg c e

theorem fib_lt {ss : List Emb} {y : Nat} {c : List Height} (h : fib ss y c) : y < ss.length := by
  obtain ⟨e, he, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp he).1

theorem fib_of_eq {ss : List Emb} {y : Nat} {e : Emb} (he : ss[y]? = some e) (c : List Height) :
    fib ss y c ↔ inImg c e := by
  simp [fib, he]

theorem Pre_congr {R : List Height → List Height → Prop} {U V : List Height → Prop}
    (h : ∀ c, U c ↔ V c) (a : List Height) : Pre R U a ↔ Pre R V a := by
  simp only [Pre, h]

section F

variable (hP : PtBnd P)
include hP

theorem Pre_comp {A B : L.Mor} (hA : L.MorOK A) (hB : L.MorOK B) (hAB : L.tgt A = L.src B)
    (U : List Height → Prop) (a : List Height) :
    Pre (P.rel A) (Pre (P.rel B) U) a ↔ Pre (P.rel (L.comp A B)) U a := by
  simp only [Pre, hP.F A B hA hB hAB]
  constructor
  · rintro ⟨b, ⟨c, hc, h2⟩, h1⟩; exact ⟨c, hc, b, h1, h2⟩
  · rintro ⟨c, hc, b, h1, h2⟩; exact ⟨b, ⟨c, hc, h2⟩, h1⟩

theorem Pre_comp_congr {A B A' B' : L.Mor} (hA : L.MorOK A) (hB : L.MorOK B) (hA' : L.MorOK A')
    (hB' : L.MorOK B') (hAB : L.tgt A = L.src B) (hAB' : L.tgt A' = L.src B')
    (he : L.comp A B = L.comp A' B') (U : List Height → Prop) (a : List Height) :
    Pre (P.rel A) (Pre (P.rel B) U) a ↔ Pre (P.rel A') (Pre (P.rel B') U) a := by
  rw [Pre_comp hP hA hB hAB, Pre_comp hP hA' hB' hAB', he]

end F

/-! ## Preimages of good embeddings under a zigzag map -/

section Sem

variable (hP : PtBnd P) {f : ZMap L} (hf : f.OK) {lo hi : Nat} {ss : List Emb}
  (hg : goodZ P f.cod (.win lo hi ss))
include hf hg

omit hf in
theorem good_bounds : lo ≤ hi ∧ hi ≤ f.cod.len ∧ ss.length = 2 * (hi - lo) + 1 :=
  ⟨hg.1, hg.2.1, hg.2.2.1⟩

omit hf in
/-- Tightness of a good embedding, with absolute heights. -/
theorem good_tight (t : Nat) (h1 : lo ≤ t) (h2 : t < hi) :
    (∀ a, fib ss (2 * t - 2 * lo) a ↔
      Pre (P.rel (f.cod.fwd ⟨t, by have := hg.2.1; omega⟩)) (fib ss (2 * t + 1 - 2 * lo)) a) ∧
    (∀ a, fib ss (2 * t + 2 - 2 * lo) a ↔
      Pre (P.rel (f.cod.bwd ⟨t, by have := hg.2.1; omega⟩)) (fib ss (2 * t + 1 - 2 * lo)) a) := by
  obtain ⟨-, hhi, hlen, -, hS⟩ := hg
  have hlt : ∀ y, y < 2 * (hi - lo) + 1 → ∃ e, ss[y]? = some e := fun y hy =>
    ⟨ss[y]'(by omega), List.getElem?_eq_getElem _⟩
  obtain ⟨e, he⟩ := hlt (2 * (t - lo) + 1) (by omega)
  obtain ⟨e₀, he₀⟩ := hlt (2 * (t - lo)) (by omega)
  obtain ⟨e₁, he₁⟩ := hlt (2 * (t - lo) + 2) (by omega)
  obtain ⟨-, hF, hB⟩ := hS (t - lo) e he (by omega)
  have i1 : 2 * t + 1 - 2 * lo = 2 * (t - lo) + 1 := by omega
  have i0 : 2 * t - 2 * lo = 2 * (t - lo) := by omega
  have i2 : 2 * t + 2 - 2 * lo = 2 * (t - lo) + 2 := by omega
  have ef : f.cod.fwd ⟨lo + (t - lo), by omega⟩ = f.cod.fwd ⟨t, by omega⟩ :=
    congrArg _ (Fin.ext (by simp only; omega))
  have eb : f.cod.bwd ⟨lo + (t - lo), by omega⟩ = f.cod.bwd ⟨t, by omega⟩ :=
    congrArg _ (Fin.ext (by simp only; omega))
  rw [i0, i1, i2]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [fib_of_eq he₀, hF e₀ he₀ a, ef]
    exact Pre_congr (fun c => (fib_of_eq he c).symm) a
  · rw [fib_of_eq he₁, hB e₁ he₁ a, eb]
    exact Pre_congr (fun c => (fib_of_eq he c).symm) a

omit hf hg in
theorem inImg_reg {k : Nat} {c : List Height} :
    inImg (.regular k :: c) (.win lo hi ss) ↔ lo ≤ k ∧ fib ss (2 * k - 2 * lo) c := by
  show (2 * lo ≤ 2 * k ∧ fib ss (2 * k - 2 * lo) c) ↔ _
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

omit hf hg in
theorem inImg_sing {t : Nat} {c : List Height} :
    inImg (.singular t :: c) (.win lo hi ss) ↔ lo ≤ t ∧ fib ss (2 * t + 1 - 2 * lo) c := by
  show (2 * lo ≤ 2 * t + 1 ∧ fib ss (2 * t + 1 - 2 * lo) c) ↔ _
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

omit hf in
theorem fib_reg_le {k : Nat} {c : List Height} (h : fib ss (2 * k - 2 * lo) c) (hk : lo ≤ k) :
    k ≤ hi := by
  have := fib_lt h; have := hg.2.2.1; have := hg.1; omega

omit hf in
theorem fib_sing_lt {t : Nat} {c : List Height} (h : fib ss (2 * t + 1 - 2 * lo) c) (ht : lo ≤ t) :
    t < hi := by
  have := fib_lt h; have := hg.2.2.1; have := hg.1; omega

include hP

/-- Across empty fibres of `f`, the regular preimages agree. -/
theorem walk_hits (k : Nat) (hk : k < f.cod.len + 1) (hlo : lo ≤ k) :
    ∀ d k' (hk' : k' < f.cod.len + 1), k' = k + d → k' ≤ hi →
      (f.reg ⟨k, hk⟩).val = (f.reg ⟨k', hk'⟩).val → ∀ a,
      (Pre (P.rel (f.regC ⟨k, hk⟩)) (fib ss (2 * k - 2 * lo)) a ↔
        Pre (P.rel (f.regC ⟨k', hk'⟩)) (fib ss (2 * k' - 2 * lo)) a) := by
  intro d
  induction d with
  | zero => intro k' hk' hkk _ _ a; subst hkk; exact Iff.rfl
  | succ d ih =>
    intro k' hk' hkk hhi he a
    subst hkk
    have hm : k + d < f.cod.len := by have := hg.2.1; omega
    have m1 := reg_mono hf (i := ⟨k, hk⟩) (i' := ⟨k + d, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
    have m2 := reg_mono hf (i := ⟨k + d, by omega⟩) (i' := ⟨k + (d + 1), hk'⟩)
      (Fin.mk_le_mk.mpr (by omega))
    rw [ih (k + d) (by omega) rfl (by omega) (by omega) a]
    have e := hf.empty ⟨k + d, hm⟩ (Fin.ext (by
      show (f.reg ⟨k + d, by omega⟩).val = (f.reg ⟨k + (d + 1), hk'⟩).val
      omega))
    obtain ⟨t1, t2⟩ := good_tight hg (k + d) (by omega) (by omega)
    rw [Pre_congr t1, show 2 * (k + (d + 1)) - 2 * lo = 2 * (k + d) + 2 - 2 * lo by omega,
      Pre_congr t2]
    exact Pre_comp_congr hP (hf.regC_ok _) (hf.cod_ok.fwd_ok _) (hf.regC_ok _)
      (hf.cod_ok.bwd_ok _) (by rw [hf.regC_tgt, hf.cod_ok.fwd_src])
      (by rw [hf.regC_tgt, hf.cod_ok.bwd_src]) e _ a

theorem walk_hits' (k k' : Nat) (hk : k < f.cod.len + 1) (hk' : k' < f.cod.len + 1)
    (h1 : lo ≤ k) (h2 : k ≤ hi) (h1' : lo ≤ k') (h2' : k' ≤ hi)
    (he : (f.reg ⟨k, hk⟩).val = (f.reg ⟨k', hk'⟩).val) (a : List Height) :
    Pre (P.rel (f.regC ⟨k, hk⟩)) (fib ss (2 * k - 2 * lo)) a ↔
      Pre (P.rel (f.regC ⟨k', hk'⟩)) (fib ss (2 * k' - 2 * lo)) a := by
  rcases le_total k k' with h | h
  · exact walk_hits hP hf hg k hk h1 (k' - k) k' hk' (by omega) h2' he a
  · exact (walk_hits hP hf hg k' hk' h1' (k - k') k hk (by omega) h2 he.symm a).symm

/-- A regular height hit by a regular height `k` of the window: the preimage is the pullback
along `regC k`. -/
theorem contrib_rr {p : Nat} (k : Nat) (hk : k < f.cod.len + 1) (h1 : lo ≤ k) (h2 : k ≤ hi)
    (hkp : (f.reg ⟨k, hk⟩).val = p) (a : List Height) :
    Pre (P.rel (f.regC ⟨k, hk⟩)) (fib ss (2 * k - 2 * lo)) a ↔
      Pre (relZ P f) (inImg · (.win lo hi ss)) (.regular p :: a) := by
  constructor
  · rintro ⟨c, hc, hr⟩
    exact ⟨.regular k :: c, inImg_reg.2 ⟨h1, hc⟩, hk, hkp, hr⟩
  · rintro ⟨c, hU, hrel⟩
    rcases c with _ | ⟨_ | t, c⟩
    · exact False.elim hrel
    · rename_i k'
      obtain ⟨hlo', hc⟩ := inImg_reg.1 hU
      obtain ⟨hk', hkp', hr⟩ := hrel
      exact (walk_hits' hP hf hg k k' hk hk' h1 h2 hlo' (fib_reg_le hg hc hlo') (by omega) a).2
        ⟨c, hc, hr⟩
    · obtain ⟨hlo', hc⟩ := inImg_sing.1 hU
      have hthi := fib_sing_lt hg hc hlo'
      obtain ⟨ht, hrs⟩ := hrel
      obtain ⟨b1, b2⟩ := relRS_bounds hf hrs
      obtain ⟨t1, t2⟩ := good_tight hg t hlo' hthi
      rcases le_or_gt k t with hkt | hkt
      · have m := reg_mono hf (i := ⟨k, hk⟩) (i' := Fin.castSucc ⟨t, ht⟩)
          (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
        obtain ⟨b, hb1, hb2⟩ := (relRS_c hP hf ht (by omega)).1 hrs
        refine (walk_hits' hP hf hg k t hk (by omega) h1 h2 hlo' (by omega) ?_ a).2
          ⟨b, (t1 b).2 ⟨c, hc, hb2⟩, hb1⟩
        show _ = (f.reg (Fin.castSucc ⟨t, ht⟩)).val
        omega
      · have m := reg_mono hf (i := Fin.succ ⟨t, ht⟩) (i' := ⟨k, hk⟩)
          (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega))
        obtain ⟨b, hb1, hb2⟩ := (relRS_d hP hf ht (by omega)).1 hrs
        have e2 : 2 * t + 2 - 2 * lo = 2 * (t + 1) - 2 * lo := by omega
        refine (walk_hits' hP hf hg k (t + 1) hk (by omega) h1 h2 (by omega) (by omega) ?_ a).2
          ⟨b, e2 ▸ (t2 b).2 ⟨c, hc, hb2⟩, hb1⟩
        show _ = (f.reg (Fin.succ ⟨t, ht⟩)).val
        omega

/-- A regular height below a singular height `p` of the domain: the preimage is the pullback
along `fwd p ≫ singC p`. -/
theorem contrib_a {p t : Nat} (hp : p < f.dom.len) (hs : (f.sing ⟨p, hp⟩).val = t)
    (ht1 : lo ≤ t) (ht2 : t < hi) (a : List Height) :
    Pre (P.rel (f.dom.fwd ⟨p, hp⟩)) (Pre (P.rel (f.singC ⟨p, hp⟩)) (fib ss (2 * t + 1 - 2 * lo))) a ↔
      Pre (relZ P f) (inImg · (.win lo hi ss)) (.regular p :: a) := by
  have htc : t < f.cod.len := hs ▸ (f.sing ⟨p, hp⟩).isLt
  constructor
  · rintro ⟨b, ⟨c, hc, h2⟩, h1⟩
    exact ⟨.singular t :: c, inImg_sing.2 ⟨ht1, hc⟩, htc, Or.inl ⟨hp, hs, b, h1, h2⟩⟩
  · intro hpre
    by_cases hit : ∃ k, ∃ hk : k < f.cod.len + 1, lo ≤ k ∧ k ≤ hi ∧ (f.reg ⟨k, hk⟩).val = p
    · obtain ⟨k, hk, hk1, hk2, hkp⟩ := hit
      have l1 := lt_reg_iff hf ⟨p, hp⟩ ⟨k, hk⟩
      have l2 := lt_reg_iff hf ⟨p, hp⟩ (Fin.castSucc ⟨t, htc⟩)
      simp only [Fin.val_castSucc] at l1 l2
      have m := reg_mono hf (i := ⟨k, hk⟩) (i' := Fin.castSucc ⟨t, htc⟩)
        (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
      have htp : (f.reg (Fin.castSucc ⟨t, htc⟩)).val = p := by omega
      rw [← contrib_rr hP hf hg t (by omega) ht1 (by omega) htp] at hpre
      have left := hf.left ⟨t, htc⟩ ⟨p, hp⟩ (Fin.ext htp) (Fin.ext hs)
      obtain ⟨t1, -⟩ := good_tight hg t ht1 ht2
      rw [Pre_congr t1] at hpre
      exact (Pre_comp_congr hP (hf.dom_ok.fwd_ok _) (hf.singC_ok _) (hf.regC_ok _)
        (hf.cod_ok.fwd_ok _) (by rw [hf.dom_ok.fwd_tgt, hf.singC_src])
        (by rw [hf.regC_tgt, hf.cod_ok.fwd_src]) left _ a).2 hpre
    · obtain ⟨c, hU, hrel⟩ := hpre
      rcases c with _ | ⟨_ | t', c⟩
      · exact False.elim hrel
      · rename_i k
        obtain ⟨hlo', hc⟩ := inImg_reg.1 hU
        obtain ⟨hk', hkp', -⟩ := hrel
        exact absurd ⟨k, hk', hlo', fib_reg_le hg hc hlo', hkp'⟩ hit
      · obtain ⟨hlo', hc⟩ := inImg_sing.1 hU
        have hthi := fib_sing_lt hg hc hlo'
        obtain ⟨ht', hrs⟩ := hrel
        obtain ⟨b1, b2⟩ := relRS_bounds hf hrs
        have n1 : (f.reg (Fin.castSucc ⟨t', ht'⟩)).val ≠ p := fun e =>
          hit ⟨t', by omega, hlo', by omega, e⟩
        have n2 : (f.reg (Fin.succ ⟨t', ht'⟩)).val ≠ p := fun e =>
          hit ⟨t' + 1, by omega, by omega, by omega, e⟩
        have l1 := lt_reg_iff hf ⟨p, hp⟩ (Fin.castSucc ⟨t', ht'⟩)
        have l2 := lt_reg_iff hf ⟨p, hp⟩ (Fin.succ ⟨t', ht'⟩)
        simp only [Fin.val_castSucc, Fin.val_succ] at l1 l2
        obtain rfl : t' = t := by omega
        obtain ⟨b, h1, h2⟩ := (relRS_a hP hf ht' hp hs).1 hrs
        exact ⟨b, ⟨c, hc, h2⟩, h1⟩

/-- A regular height above a singular height `j` of the domain: the preimage is the pullback
along `bwd j ≫ singC j`. -/
theorem contrib_b {j t : Nat} (hj : j < f.dom.len) (hs : (f.sing ⟨j, hj⟩).val = t)
    (ht1 : lo ≤ t) (ht2 : t < hi) (a : List Height) :
    Pre (P.rel (f.dom.bwd ⟨j, hj⟩)) (Pre (P.rel (f.singC ⟨j, hj⟩)) (fib ss (2 * t + 1 - 2 * lo))) a ↔
      Pre (relZ P f) (inImg · (.win lo hi ss)) (.regular (j + 1) :: a) := by
  have htc : t < f.cod.len := hs ▸ (f.sing ⟨j, hj⟩).isLt
  constructor
  · rintro ⟨b, ⟨c, hc, h2⟩, h1⟩
    exact ⟨.singular t :: c, inImg_sing.2 ⟨ht1, hc⟩, htc, Or.inr (Or.inl ⟨j, hj, rfl, hs, b, h1, h2⟩)⟩
  · intro hpre
    by_cases hit : ∃ k, ∃ hk : k < f.cod.len + 1, lo ≤ k ∧ k ≤ hi ∧ (f.reg ⟨k, hk⟩).val = j + 1
    · obtain ⟨k, hk, hk1, hk2, hkp⟩ := hit
      have l1 := lt_reg_iff hf ⟨j, hj⟩ ⟨k, hk⟩
      have l2 := lt_reg_iff hf ⟨j, hj⟩ (Fin.succ ⟨t, htc⟩)
      simp only [Fin.val_succ] at l1 l2
      have m := reg_mono hf (i := Fin.succ ⟨t, htc⟩) (i' := ⟨k, hk⟩)
        (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega))
      have htp : (f.reg (Fin.succ ⟨t, htc⟩)).val = j + 1 := by omega
      rw [← contrib_rr hP hf hg (t + 1) (by omega) (by omega) (by omega) htp] at hpre
      have right := hf.right ⟨t, htc⟩ ⟨j, hj⟩ (Fin.ext htp) (Fin.ext hs)
      obtain ⟨-, t2⟩ := good_tight hg t ht1 ht2
      rw [show 2 * (t + 1) - 2 * lo = 2 * t + 2 - 2 * lo by omega, Pre_congr t2] at hpre
      exact (Pre_comp_congr hP (hf.dom_ok.bwd_ok _) (hf.singC_ok _) (hf.regC_ok _)
        (hf.cod_ok.bwd_ok _) (by rw [hf.dom_ok.bwd_tgt, hf.singC_src])
        (by rw [hf.regC_tgt, hf.cod_ok.bwd_src]) right _ a).2 hpre
    · obtain ⟨c, hU, hrel⟩ := hpre
      rcases c with _ | ⟨_ | t', c⟩
      · exact False.elim hrel
      · rename_i k
        obtain ⟨hlo', hc⟩ := inImg_reg.1 hU
        obtain ⟨hk', hkp', -⟩ := hrel
        exact absurd ⟨k, hk', hlo', fib_reg_le hg hc hlo', hkp'⟩ hit
      · obtain ⟨hlo', hc⟩ := inImg_sing.1 hU
        have hthi := fib_sing_lt hg hc hlo'
        obtain ⟨ht', hrs⟩ := hrel
        obtain ⟨b1, b2⟩ := relRS_bounds hf hrs
        have n1 : (f.reg (Fin.castSucc ⟨t', ht'⟩)).val ≠ j + 1 := fun e =>
          hit ⟨t', by omega, hlo', by omega, e⟩
        have n2 : (f.reg (Fin.succ ⟨t', ht'⟩)).val ≠ j + 1 := fun e =>
          hit ⟨t' + 1, by omega, by omega, by omega, e⟩
        have l1 := lt_reg_iff hf ⟨j, hj⟩ (Fin.castSucc ⟨t', ht'⟩)
        have l2 := lt_reg_iff hf ⟨j, hj⟩ (Fin.succ ⟨t', ht'⟩)
        simp only [Fin.val_castSucc, Fin.val_succ] at l1 l2
        obtain rfl : t' = t := by omega
        obtain ⟨b, h1, h2⟩ := (relRS_b hP hf ht' hj rfl hs).1 hrs
        exact ⟨b, ⟨c, hc, h2⟩, h1⟩

omit hP hf hg in
/-- Singular heights: the preimage is the pullback along `singC`. -/
theorem pre_sing {p : Nat} (a : List Height) :
    Pre (relZ P f) (inImg · (.win lo hi ss)) (.singular p :: a) ↔
      ∃ hp : p < f.dom.len, lo ≤ (f.sing ⟨p, hp⟩).val ∧
        Pre (P.rel (f.singC ⟨p, hp⟩)) (fib ss (2 * (f.sing ⟨p, hp⟩).val + 1 - 2 * lo)) a := by
  constructor
  · rintro ⟨c, hU, hrel⟩
    rcases c with _ | ⟨_ | t, c⟩
    · exact False.elim hrel
    · exact False.elim hrel
    · obtain ⟨hlo', hc⟩ := inImg_sing.1 hU
      obtain ⟨hp, rfl, hr⟩ := hrel
      exact ⟨hp, hlo', c, hc, hr⟩
  · rintro ⟨hp, hlo', c, hc, hr⟩
    exact ⟨.singular (f.sing ⟨p, hp⟩).val :: c, inImg_sing.2 ⟨hlo', hc⟩, hp, rfl, hr⟩

omit hP in
/-- The preimage lies over the window `[reg lo, reg hi]`. -/
theorem pre_window {x : Height} {a : List Height}
    (h : Pre (relZ P f) (inImg · (.win lo hi ss)) (x :: a)) :
    2 * (f.reg ⟨lo, by have := hg.1; have := hg.2.1; omega⟩).val ≤ x.toNat ∧
      x.toNat ≤ 2 * (f.reg ⟨hi, by have := hg.2.1; omega⟩).val := by
  have hlh := hg.1
  have hhc := hg.2.1
  obtain ⟨c, hU, hrel⟩ := h
  rcases x with p | p <;> rcases c with _ | ⟨_ | t, c⟩ <;> try exact False.elim hrel
  · rename_i k
    obtain ⟨hlo', hc⟩ := inImg_reg.1 hU
    have hk := fib_reg_le hg hc hlo'
    obtain ⟨hk', hkp, -⟩ := hrel
    have m1 := reg_mono hf (i := ⟨lo, by omega⟩) (i' := ⟨k, hk'⟩) (Fin.mk_le_mk.mpr hlo')
    have m2 := reg_mono hf (i := ⟨k, hk'⟩) (i' := ⟨hi, by omega⟩) (Fin.mk_le_mk.mpr hk)
    simp only [Height.toNat]; omega
  · obtain ⟨hlo', hc⟩ := inImg_sing.1 hU
    have hthi := fib_sing_lt hg hc hlo'
    obtain ⟨ht, hrs⟩ := hrel
    obtain ⟨b1, b2⟩ := relRS_bounds hf hrs
    have m1 := reg_mono hf (i := ⟨lo, by omega⟩) (i' := Fin.castSucc ⟨t, ht⟩)
      (Fin.mk_le_mk.mpr hlo')
    have m2 := reg_mono hf (i := Fin.succ ⟨t, ht⟩) (i' := ⟨hi, by omega⟩)
      (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega))
    simp only [Height.toNat]; omega
  · obtain ⟨hlo', hc⟩ := inImg_sing.1 hU
    have hthi := fib_sing_lt hg hc hlo'
    obtain ⟨hp, hs, -⟩ := hrel
    have l1 := lt_reg_iff hf ⟨p, hp⟩ ⟨lo, by omega⟩
    have l2 := lt_reg_iff hf ⟨p, hp⟩ ⟨hi, by omega⟩
    simp only at l1 l2
    simp only [Height.toNat]; omega

end Sem

/-! ## Evaluating the neighbourhood code -/

theorem mapM_range_some {α : Type} {g : Nat → Option α} :
    ∀ n, (∀ i < n, ∃ y, g i = some y) →
      ∃ l, (List.range n).mapM g = some l ∧ l.length = n ∧ ∀ i (hi : i < l.length), g i = some l[i]
  | 0, _ => ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨l, hl, hlen, hget⟩ := mapM_range_some n (fun i hi => h i (by omega))
    obtain ⟨y, hy⟩ := h n (by omega)
    refine ⟨l ++ [y], ?_, by simp [hlen], fun i hi => ?_⟩
    · rw [List.range_succ, List.mapM_append, hl]
      simp [hy]
    · rw [List.getElem_append]
      split
      · exact hget i _
      · simp only [List.length_append, List.length_singleton] at hi
        obtain rfl : i = n := by omega
        simpa [hlen] using hy

theorem mapM_range_eq {α : Type} {g : Nat → Option α} {n : Nat}
    (h : ∀ i, i < n → (g i).isSome = true) :
    (List.range n).mapM g = some (List.ofFn fun i : Fin n => (g i).get (h i i.2)) := by
  obtain ⟨l, hl, hlen, hget⟩ := mapM_range_some (g := g) n
    (fun i hi => ⟨(g i).get (h i hi), by simp⟩)
  rw [hl]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_ofFn]
  have := hget i h1
  simp [this]

section Restrict

variable (O : NbOps L)

theorem restrictZ_some (X : Zigzag L) (lo hi : Nat) (ss : List Emb) (hlh : lo ≤ hi)
    (hhi : hi ≤ X.len) (hlen : ss.length = 2 * (hi - lo) + 1)
    (hR : ∀ i e, ss[2 * i]? = some e → ∀ h : lo + i < X.len + 1,
      ∃ N, O.restrict (X.reg ⟨lo + i, h⟩) e = some N)
    (hS : ∀ j e, ss[2 * j + 1]? = some e → ∀ h : lo + j < X.len,
      (∃ N, O.restrict (X.sing ⟨lo + j, h⟩) e = some N) ∧
      (∃ r, O.pullback (X.fwd ⟨lo + j, h⟩) e = some r) ∧
      (∃ r, O.pullback (X.bwd ⟨lo + j, h⟩) e = some r)) :
    ∃ N, restrictZ O X (.win lo hi ss) = some N ∧ N.len = hi - lo := by
  have gi : ∀ y, y < ss.length → ∃ e, ss[y]? = some e := fun y hy =>
    ⟨ss[y], List.getElem?_eq_getElem hy⟩
  unfold restrictZ
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [mapM_range_eq, mapM_range_eq, mapM_range_eq, mapM_range_eq]
  · simp only [Option.bind_eq_bind, Option.bind_some]
    rw [dite_eq_left_of_eq_true (eq_true (by simp))]
    exact ⟨_, rfl, rfl⟩
  · intro j hj
    obtain ⟨e, he⟩ := gi (2 * j + 1) (by omega)
    obtain ⟨-, -, ⟨r, hr⟩⟩ := hS j e he (by omega)
    simp [nthO, he, hr, show lo + j < X.len by omega]
  · intro j hj
    obtain ⟨e, he⟩ := gi (2 * j + 1) (by omega)
    obtain ⟨-, ⟨r, hr⟩, -⟩ := hS j e he (by omega)
    simp [nthO, he, hr, show lo + j < X.len by omega]
  · intro j hj
    obtain ⟨e, he⟩ := gi (2 * j + 1) (by omega)
    obtain ⟨⟨N, hN⟩, -, -⟩ := hS j e he (by omega)
    simp [nthO, he, hN, show lo + j < X.len by omega]
  · intro i hi
    obtain ⟨e, he⟩ := gi (2 * i) (by omega)
    obtain ⟨N, hN⟩ := hR i e he (by omega)
    simp [nthO, he, hN, show lo + i < X.len + 1 by omega]

end Restrict

/-- `mapM` over a range, followed by a continuation, goal-directed. -/
theorem mapM_bind_some {α β : Type} {g : Nat → Option α} {k : List α → Option β} {n : Nat}
    (Q : Nat → α → Prop) (S : β → Prop) (hg : ∀ i < n, ∃ y, g i = some y ∧ Q i y)
    (hk : ∀ l : List α, l.length = n → (∀ i (hi : i < l.length), Q i l[i]) →
      ∃ r, k l = some r ∧ S r) :
    ∃ r, ((List.range n).mapM g).bind k = some r ∧ S r := by
  obtain ⟨l, hl, hlen, hget⟩ := mapM_range_some (g := g) n (fun i hi => (hg i hi).imp fun _ h => h.1)
  obtain ⟨r, hr, hS⟩ := hk l hlen (fun i hi => by
    obtain ⟨y, hy, hQ⟩ := hg i (hlen ▸ hi)
    rw [hget i hi] at hy
    cases hy; exact hQ)
  exact ⟨r, by rw [hl]; exact hr, hS⟩

theorem bind_exists {α β : Type} {x : Option α} {k : α → Option β} (Q : α → Prop) (S : β → Prop)
    (hx : ∃ a, x = some a ∧ Q a) (hk : ∀ a, Q a → ∃ r, k a = some r ∧ S r) :
    ∃ r, x.bind k = some r ∧ S r := by
  obtain ⟨a, rfl, hQ⟩ := hx
  exact hk a hQ

theorem filterMap_all_some {α β : Type} (F : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, (F x).isSome = true) →
      (l.filterMap F).length = l.length ∧ ∀ i (hi : i < l.length), (l.filterMap F)[i]? = F l[i]
  | [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨h1, h2⟩ := filterMap_all_some F l (fun z hz => h z (by simp [hz]))
    rw [List.filterMap_cons, hy]
    refine ⟨by simp [h1], fun i hi => ?_⟩
    rcases i with _ | i
    · simp [hy]
    · simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
      exact h2 i (by simpa using hi)

/-- The interleaved list of embeddings of a pulled-back window. -/
theorem interleave_spec {β : Type} (RE : List Emb) (SP : List (Nat × Emb × β)) (n : Nat)
    (h1 : RE.length = n + 1) (h2 : SP.length = n) :
    let D := (List.range (2 * n + 1)).filterMap fun x =>
      if x % 2 = 0 then nthO RE (x / 2) else (nthO SP (x / 2)).map (·.2.1)
    D.length = 2 * n + 1 ∧ (∀ i (hi : i < n + 1), D[2 * i]? = some (RE[i]'(by omega))) ∧
      (∀ j (hj : j < n), D[2 * j + 1]? = some (SP[j]'(by omega)).2.1) := by
  intro D
  obtain ⟨l1, l2⟩ := filterMap_all_some (fun x =>
      if x % 2 = 0 then nthO RE (x / 2) else (nthO SP (x / 2)).map (·.2.1)) (List.range (2 * n + 1))
    (by
      intro x hx
      have := List.mem_range.mp hx
      split
      · simp [nthO, List.getElem?_eq_getElem (show x / 2 < RE.length by omega)]
      · simp [nthO, List.getElem?_eq_getElem (show x / 2 < SP.length by omega)])
  refine ⟨by simpa using l1, fun i hi => ?_, fun j hj => ?_⟩
  · rw [l2 (2 * i) (by simp; omega)]
    simp [nthO, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega]
  · rw [l2 (2 * j + 1) (by simp; omega)]
    simp [nthO, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
      List.getElem?_eq_getElem (show j < SP.length by omega)]

/-- The order and neighbourhood facts of one level. -/
structure NbBnd (O : NbOps L) (P : PtOps L) : Prop where
  R : ∀ X e, L.ObjOK X → P.good X e → ∃ N, O.restrict X e = some N
  PB : ∀ f e, L.MorOK f → P.good (L.tgt f) e → ∃ e' g, O.pullback f e = some (e', g) ∧
    P.good (L.src f) e' ∧ ∀ a, inImg a e' ↔ Pre (P.rel f) (inImg · e) a
  N : ∀ X p, L.ObjOK X → P.le X p p → ∃ e, O.nbhd X p = some e ∧ P.good X e ∧
    ∀ q, inImg q e ↔ P.le X q p

section Pullback

variable {O : NbOps L} (hP : PtBnd P) (hN : NbBnd O P) {f : ZMap L} (hf : f.OK) {lo hi : Nat}
  {ss : List Emb} (hg : goodZ P f.cod (.win lo hi ss))
include hP hN hf hg

omit hP hf hg in
theorem goodZ_restrict {X : Zigzag L} (hX : X.OK) {lo hi : Nat} {ss : List Emb}
    (hg : goodZ P X (.win lo hi ss)) :
    ∃ N, restrictZ O X (.win lo hi ss) = some N ∧ N.len = hi - lo := by
  refine restrictZ_some O X lo hi ss hg.1 hg.2.1 hg.2.2.1
    (fun i e he h => hN.R _ e (hX.reg_ok _) (hg.2.2.2.1 i e he h)) (fun j e he h => ?_)
  have hgood := (hg.2.2.2.2 j e he h).1
  refine ⟨hN.R _ e (hX.sing_ok _) hgood, ?_, ?_⟩
  · obtain ⟨e', g, hpb, -⟩ := hN.PB _ e (hX.fwd_ok _) (by rw [hX.fwd_tgt]; exact hgood)
    exact ⟨_, hpb⟩
  · obtain ⟨e', g, hpb, -⟩ := hN.PB _ e (hX.bwd_ok _) (by rw [hX.bwd_tgt]; exact hgood)
    exact ⟨_, hpb⟩

omit hN in
/-- The pulled-back window is good, with image the preimage. -/
theorem pulled_good (hlo : lo < f.cod.len + 1) (hhi : hi < f.cod.len + 1) {lo' hi' : Nat}
    (hlo' : (f.reg ⟨lo, hlo⟩).val = lo') (hhi' : (f.reg ⟨hi, hhi⟩).val = hi') (D : List Emb)
    (hDlen : D.length = 2 * (hi' - lo') + 1)
    (hDR : ∀ i, i ≤ hi' - lo' → ∃ e, D[2 * i]? = some e ∧
      (∃ h : lo' + i < f.dom.len + 1, P.good (f.dom.reg ⟨lo' + i, h⟩) e) ∧
      ∀ a, inImg a e ↔ Pre (relZ P f) (inImg · (.win lo hi ss)) (.regular (lo' + i) :: a))
    (hDS : ∀ j, j < hi' - lo' → ∃ e, D[2 * j + 1]? = some e ∧
      (∃ h : lo' + j < f.dom.len, P.good (f.dom.sing ⟨lo' + j, h⟩) e) ∧
      ∀ a, inImg a e ↔ Pre (relZ P f) (inImg · (.win lo hi ss)) (.singular (lo' + j) :: a)) :
    goodZ P f.dom (.win lo' hi' D) ∧
      ∀ a, inImg a (.win lo' hi' D) ↔ Pre (relZ P f) (inImg · (.win lo hi ss)) a := by
  have hlh := hg.1
  have hmono := reg_mono hf (i := ⟨lo, hlo⟩) (i' := ⟨hi, hhi⟩) (Fin.le_def.mpr (by simpa using hlh))
  have hhid : hi' ≤ f.dom.len := hhi' ▸ Nat.lt_succ_iff.mp (f.reg ⟨hi, hhi⟩).isLt
  rw [hlo', hhi'] at hmono
  -- the image of a singular height of the window under `f`
  have tb : ∀ j (h : lo' + j < f.dom.len), j < hi' - lo' →
      lo ≤ (f.sing ⟨lo' + j, h⟩).val ∧ (f.sing ⟨lo' + j, h⟩).val < hi := by
    intro j h hj
    have l1 := lt_reg_iff hf ⟨lo' + j, h⟩ ⟨lo, hlo⟩
    have l2 := lt_reg_iff hf ⟨lo' + j, h⟩ ⟨hi, hhi⟩
    simp only [hlo', hhi'] at l1 l2
    omega
  -- the singular fibres are pullbacks along `singC`
  have sfib : ∀ j (h : lo' + j < f.dom.len), j < hi' - lo' → ∀ e, D[2 * j + 1]? = some e →
      ∀ c, inImg c e ↔ Pre (P.rel (f.singC ⟨lo' + j, h⟩))
        (fib ss (2 * (f.sing ⟨lo' + j, h⟩).val + 1 - 2 * lo)) c := by
    intro j h hj e he c
    obtain ⟨e', he', -, himg⟩ := hDS j hj
    rw [he] at he'; cases he'
    rw [himg c, pre_sing]
    exact ⟨fun ⟨_, _, h'⟩ => h', fun h' => ⟨h, (tb j h hj).1, h'⟩⟩
  refine ⟨⟨by omega, hhid, hDlen, ?_, ?_⟩, ?_⟩
  · intro i e he h
    have hi : i ≤ hi' - lo' := by
      have := (List.getElem?_eq_some_iff.mp he).1; omega
    obtain ⟨e', he', ⟨h', hgood⟩, -⟩ := hDR i hi
    rw [he] at he'; cases he'
    exact hgood
  · intro j e he h
    have hj : j < hi' - lo' := by
      have := (List.getElem?_eq_some_iff.mp he).1; omega
    obtain ⟨e', he', ⟨h', hgood⟩, -⟩ := hDS j hj
    rw [he] at he'; cases he'
    obtain ⟨ht1, ht2⟩ := tb j h hj
    refine ⟨hgood, fun e₀ he₀ a => ?_, fun e₁ he₁ a => ?_⟩
    · obtain ⟨e₀', he₀', -, himg⟩ := hDR j (by omega)
      rw [he₀] at he₀'; cases he₀'
      rw [himg a, ← contrib_a hP hf hg h rfl ht1 ht2 a]
      exact Pre_congr (fun c => (sfib j h hj e he c).symm) a
    · obtain ⟨e₁', he₁', -, himg⟩ := hDR (j + 1) (by omega)
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, he₁] at he₁'; cases he₁'
      rw [himg a]
      refine Iff.trans (contrib_b hP hf hg h rfl ht1 ht2 a).symm ?_
      exact Pre_congr (fun c => (sfib j h hj e he c).symm) a
  · intro a
    rcases a with _ | ⟨x, a⟩
    · exact ⟨fun h => False.elim h, fun ⟨_, _, h⟩ => False.elim h⟩
    rcases x with p | p
    · rw [inImg_reg]
      by_cases hpw : lo' ≤ p ∧ p ≤ hi'
      · obtain ⟨e, he, -, himg⟩ := hDR (p - lo') (by omega)
        rw [show lo' + (p - lo') = p by omega] at himg
        rw [show 2 * p - 2 * lo' = 2 * (p - lo') by omega, fib_of_eq he, himg a]
        exact ⟨fun h => h.2, fun h => ⟨hpw.1, h⟩⟩
      · constructor
        · rintro ⟨h1, h2⟩
          have := fib_lt h2; omega
        · intro h
          have := pre_window hf hg h
          simp only [Height.toNat, hlo', hhi'] at this
          omega
    · rw [inImg_sing]
      by_cases hpw : lo' ≤ p ∧ p < hi'
      · obtain ⟨e, he, -, himg⟩ := hDS (p - lo') (by omega)
        rw [show lo' + (p - lo') = p by omega] at himg
        rw [show 2 * p + 1 - 2 * lo' = 2 * (p - lo') + 1 by omega, fib_of_eq he, himg a]
        exact ⟨fun h => h.2, fun h => ⟨hpw.1, h⟩⟩
      · constructor
        · rintro ⟨h1, h2⟩
          have := fib_lt h2; omega
        · intro h
          have := pre_window hf hg h
          simp only [Height.toNat, hlo', hhi'] at this
          omega

/-- **Pullback of a good window** along a valid zigzag map: it succeeds, is good, and has the
relational preimage as image. -/
theorem pullbackZ_spec : ∃ r, pullbackZ O f (.win lo hi ss) = some r ∧
    (goodZ P f.dom r.1 ∧ ∀ a, inImg a r.1 ↔ Pre (relZ P f) (inImg · (.win lo hi ss)) a) := by
  have hg' := hg
  obtain ⟨hlh, hhc, hlen, hgR, hgS⟩ := hg'
  have hlo : lo < f.cod.len + 1 := by omega
  have hhi : hi < f.cod.len + 1 := by omega
  have hmono := reg_mono hf (i := ⟨lo, hlo⟩) (i' := ⟨hi, hhi⟩) (Fin.le_def.mpr (by simpa using hlh))
  have hhid : (f.reg ⟨hi, hhi⟩).val ≤ f.dom.len := Nat.lt_succ_iff.mp (f.reg _).isLt
  have gi : ∀ y, y < ss.length → ∃ e, ss[y]? = some e := fun y hy =>
    ⟨ss[y], List.getElem?_eq_getElem hy⟩
  unfold pullbackZ
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp only [hlo, hhi, dite_true, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  generalize hlo' : (f.reg ⟨lo, hlo⟩).val = lo' at hmono ⊢
  generalize hhi' : (f.reg ⟨hi, hhi⟩).val = hi' at hmono hhid ⊢
  have tb : ∀ j (h : lo' + j < f.dom.len), j < hi' - lo' →
      lo ≤ (f.sing ⟨lo' + j, h⟩).val ∧ (f.sing ⟨lo' + j, h⟩).val < hi := by
    intro j h hj
    have l1 := lt_reg_iff hf ⟨lo' + j, h⟩ ⟨lo, hlo⟩
    have l2 := lt_reg_iff hf ⟨lo' + j, h⟩ ⟨hi, hhi⟩
    simp only [hlo', hhi'] at l1 l2
    omega
  refine mapM_bind_some (fun j (y : Nat × Emb × L.Mor) => ∃ hp : lo' + j < f.dom.len,
      y.1 = (f.sing ⟨lo' + j, hp⟩).val - lo ∧ P.good (f.dom.sing ⟨lo' + j, hp⟩) y.2.1 ∧
      ∀ a, inImg a y.2.1 ↔ Pre (relZ P f) (inImg · (.win lo hi ss)) (.singular (lo' + j) :: a))
    _ ?_ ?_
  · -- the singular heights of the window
    intro j hj
    have hp : lo' + j < f.dom.len := by omega
    obtain ⟨ht1, ht2⟩ := tb j hp hj
    obtain ⟨e₀, he₀⟩ := gi (2 * ((f.sing ⟨lo' + j, hp⟩).val - lo) + 1) (by omega)
    have hgood₀ := (hgS _ e₀ he₀ (by omega)).1
    have hgood₀' : P.good (L.tgt (f.singC ⟨lo' + j, hp⟩)) e₀ := by
      have e : f.sing ⟨lo' + j, hp⟩ = ⟨lo + ((f.sing ⟨lo' + j, hp⟩).val - lo), by omega⟩ :=
        Fin.ext (show (f.sing ⟨lo' + j, hp⟩).val = lo + ((f.sing ⟨lo' + j, hp⟩).val - lo) by omega)
      rw [hf.singC_tgt, e]; exact hgood₀
    obtain ⟨e', g', hpb, hgood', himg⟩ := hN.PB _ e₀ (hf.singC_ok _) hgood₀'
    refine ⟨((f.sing ⟨lo' + j, hp⟩).val - lo, e', g'), ?_, hp, rfl, ?_, fun a => ?_⟩
    · simp [hp, nthO, he₀, hpb, show ¬ (f.sing ⟨lo' + j, hp⟩).val < lo by omega,
        show ¬ hi ≤ (f.sing ⟨lo' + j, hp⟩).val by omega]
    · rw [hf.singC_src] at hgood'; exact hgood'
    · rw [himg a, pre_sing]
      have he₀' : ss[2 * (f.sing ⟨lo' + j, hp⟩).val + 1 - 2 * lo]? = some e₀ := by
        rw [show 2 * (f.sing ⟨lo' + j, hp⟩).val + 1 - 2 * lo =
          2 * ((f.sing ⟨lo' + j, hp⟩).val - lo) + 1 by omega]
        exact he₀
      exact ⟨fun h => ⟨hp, ht1, (Pre_congr (fun c => fib_of_eq he₀' c) a).2 h⟩,
        fun ⟨_, _, h⟩ => (Pre_congr (fun c => fib_of_eq he₀' c) a).1 h⟩
  intro SP hSPlen hSP
  refine mapM_bind_some (fun i (y : Emb) => (∃ h : lo' + i < f.dom.len + 1,
      P.good (f.dom.reg ⟨lo' + i, h⟩) y) ∧
      ∀ a, inImg a y ↔ Pre (relZ P f) (inImg · (.win lo hi ss)) (.regular (lo' + i) :: a))
    _ ?_ ?_
  · -- the regular heights of the window
    intro i hiI
    split
    · -- hit by the regular height `lo + k` of the codomain window
      rename_i k tail heq
      have hk : k ∈ (List.range (hi - lo + 1)).filter (fun k =>
          (if h : lo + k < f.cod.len + 1 then some (f.reg ⟨lo + k, h⟩).val else none) ==
            some (lo' + i)) := by rw [heq]; exact List.mem_cons_self
      rw [List.mem_filter, List.mem_range] at hk
      obtain ⟨hk1, hk2⟩ := hk
      have hk3 : lo + k < f.cod.len + 1 := by omega
      simp only [hk3, dite_true, beq_iff_eq, Option.some.injEq] at hk2
      obtain ⟨e₀, he₀⟩ := gi (2 * k) (by omega)
      have hgood₀ := hgR k e₀ he₀ hk3
      obtain ⟨e', g', hpb, hgood', himg⟩ := hN.PB _ e₀ (hf.regC_ok _)
        (by rw [hf.regC_tgt]; exact hgood₀)
      refine ⟨e', by simp [hk3, nthO, he₀, hpb], ⟨by omega, ?_⟩, fun a => ?_⟩
      · rw [hf.regC_src] at hgood'
        have e : f.reg ⟨lo + k, hk3⟩ = ⟨lo' + i, by omega⟩ := Fin.ext hk2
        rw [e] at hgood'; exact hgood'
      · rw [himg a, ← contrib_rr hP hf hg (lo + k) hk3 (by omega) (by omega) hk2 a,
          show 2 * (lo + k) - 2 * lo = 2 * k by omega]
        exact Pre_congr (fun c => (fib_of_eq he₀ c).symm) a
    · -- not hit: inside the fibre of the singular height `lo' + i`
      rename_i heq
      have hun : ∀ k' (hk' : k' < f.cod.len + 1), lo ≤ k' → k' ≤ hi →
          (f.reg ⟨k', hk'⟩).val ≠ lo' + i := by
        intro k' hk' h1 h2 he
        have hmem : k' - lo ∈ (List.range (hi - lo + 1)).filter (fun k =>
            (if h : lo + k < f.cod.len + 1 then some (f.reg ⟨lo + k, h⟩).val else none) ==
              some (lo' + i)) := by
          rw [List.mem_filter, List.mem_range]
          refine ⟨by omega, ?_⟩
          have e1 : lo + (k' - lo) = k' := by omega
          simp only [e1, hk', dite_true, he, beq_self_eq_true]
        rw [heq] at hmem
        exact List.not_mem_nil hmem
      have hin : i < hi' - lo' := by
        have := hun hi hhi hlh le_rfl; rw [hhi'] at this; omega
      have hp : lo' + i < f.dom.len := by omega
      obtain ⟨hp', -, hgoodS, himgS⟩ := hSP i (by omega)
      obtain ⟨ht1, ht2⟩ := tb i hp hin
      obtain ⟨e', g', hpb, hgood', himg⟩ := hN.PB _ (SP[i]'(by omega)).2.1 (hf.dom_ok.fwd_ok ⟨lo' + i, hp⟩)
        (by rw [hf.dom_ok.fwd_tgt]; exact hgoodS)
      refine ⟨e', by simp [hp, nthO, List.getElem?_eq_getElem (show i < SP.length by omega), hpb],
        ⟨by omega, ?_⟩, fun a => ?_⟩
      · rw [hf.dom_ok.fwd_src] at hgood'; exact hgood'
      · rw [himg a, ← contrib_a hP hf hg hp rfl ht1 ht2 a]
        refine Pre_congr (fun c => ?_) a
        rw [himgS c, pre_sing]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hp, ht1, h⟩⟩
  intro RE hRElen hRE
  refine mapM_bind_some (fun _ _ => True) _ ?_ ?_
  · intro k hk
    obtain ⟨e₀, he₀⟩ := gi (2 * k) (by omega)
    have hk3 : lo + k < f.cod.len + 1 := by omega
    obtain ⟨e', g', hpb, -⟩ := hN.PB _ e₀ (hf.regC_ok ⟨lo + k, hk3⟩)
      (by rw [hf.regC_tgt]; exact hgR k e₀ he₀ hk3)
    exact ⟨g', by simp [hk3, nthO, he₀, hpb], trivial⟩
  intro RC hRClen _
  obtain ⟨hDlen, hD0, hD1⟩ := interleave_spec RE SP (hi' - lo') hRElen hSPlen
  obtain ⟨hgE, himgE⟩ := pulled_good hP hf hg hlo hhi hlo' hhi' _ hDlen
    (fun i hi => ⟨_, hD0 i (by omega), (hRE i (by omega)).1, (hRE i (by omega)).2⟩)
    (fun j hj => ⟨_, hD1 j hj, ⟨(hSP j (by omega)).1, (hSP j (by omega)).2.2.1⟩,
      (hSP j (by omega)).2.2.2⟩)
  refine bind_exists (fun X' => X'.len = hi' - lo') _ (goodZ_restrict hN hf.dom_ok hgE) ?_
  intro X' hX'
  refine bind_exists (fun Y' => Y'.len = hi - lo) _ (goodZ_restrict hN hf.cod_ok hg) ?_
  intro Y' hY'
  rw [dite_eq_left_of_eq_true (eq_true ⟨hX', hY', hSPlen, hRClen, fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨hp, h1, -⟩ := hSP j hj
    have := tb j hp (by omega)
    rw [h1, hY']
    omega⟩)]
  exact ⟨_, rfl, hgE, himgE⟩

end Pullback

/-! ## The induction over levels -/

theorem inImg_pt (a : List Height) : inImg a .pt ↔ a = [] := by
  rcases a with _ | ⟨x, a⟩
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · exact ⟨fun h => False.elim h, fun h => List.cons_ne_nil _ _ h |>.elim⟩

theorem NbBnd.base (L : Level) : NbBnd (NbOps.base L) (PtOps.base L) where
  R X e _ he := by subst he; exact ⟨X, rfl⟩
  PB f e _ he := by
    subst he
    refine ⟨.pt, f, rfl, rfl, fun a => ?_⟩
    rw [inImg_pt]
    exact ⟨fun h => ⟨[], (inImg_pt _).2 rfl, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  N X p _ hp := by
    obtain ⟨rfl, -⟩ := hp
    refine ⟨.pt, rfl, rfl, fun q => ?_⟩
    rw [inImg_pt]
    exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

section ZZ

variable {O : NbOps L} (hP : PtBnd P) (hN : NbBnd O P)
include hP hN

omit hN in
theorem pre_le {m : L.Mor} (hm : L.MorOK m) {q : List Height} (hq : P.le (L.tgt m) q q)
    (a : List Height) : Pre (P.rel m) (fun c => P.le (L.tgt m) c q) a ↔ P.rel m a q :=
  ⟨fun ⟨_, hc, hr⟩ => hP.U _ _ _ _ hm hr hc, fun h => ⟨q, hq, h⟩⟩

/-- The neighbourhood of a point of a zigzag is good, with image its down-set. -/
theorem nbhdZ_spec {X : Zigzag L} (hX : X.OK) {p : List Height} (hp : leZ P X p p) :
    ∃ e, nbhdZ O X p = some e ∧ goodZ P X e ∧ ∀ q, inImg q e ↔ leZ P X q p := by
  rcases p with _ | ⟨_ | j, q⟩
  · exact False.elim hp
  · rename_i i
    obtain ⟨-, hi, hq⟩ := hp
    obtain ⟨e, he, hgood, himg⟩ := hN.N _ q (hX.reg_ok _) hq
    refine ⟨.win i i [e], by simp [nbhdZ, hi, he], ⟨le_rfl, by omega, by simp, ?_, ?_⟩, ?_⟩
    · intro i' e' he' h
      obtain rfl : i' = 0 := by
        have := (List.getElem?_eq_some_iff.mp he').1; simp at this; omega
      simp at he'; subst he'; exact hgood
    · intro j' e' he'
      have := (List.getElem?_eq_some_iff.mp he').1; simp at this
    · intro a
      rcases a with _ | ⟨x, a⟩
      · exact ⟨fun h => False.elim h, fun h => False.elim h⟩
      rcases x with i' | j'
      · rw [inImg_reg]
        show _ ↔ i' = i ∧ ∃ h : i' < X.len + 1, P.le (X.reg ⟨i', h⟩) a q
        constructor
        · rintro ⟨h1, h2⟩
          have := fib_lt h2; simp at this
          have e1 : i' = i := by omega
          subst i'
          simp [fib] at h2
          exact ⟨rfl, hi, (himg a).1 h2⟩
        · rintro ⟨e1, _, h⟩
          subst i'
          exact ⟨le_rfl, by simp [fib, (himg a).2 h]⟩
      · rw [inImg_sing]
        exact ⟨fun ⟨_, h2⟩ => by have := fib_lt h2; simp at this; omega, fun h => False.elim h⟩
  · obtain ⟨-, hj, hq⟩ := hp
    obtain ⟨e, he, hgood, himg⟩ := hN.N _ q (hX.sing_ok _) hq
    obtain ⟨eA, gA, hA, hgA, himA⟩ := hN.PB (X.fwd ⟨j, hj⟩) e (hX.fwd_ok _)
      (by rw [hX.fwd_tgt]; exact hgood)
    obtain ⟨eB, gB, hB, hgB, himB⟩ := hN.PB (X.bwd ⟨j, hj⟩) e (hX.bwd_ok _)
      (by rw [hX.bwd_tgt]; exact hgood)
    rw [hX.fwd_src] at hgA
    rw [hX.bwd_src] at hgB
    have hq' : P.le (L.tgt (X.fwd ⟨j, hj⟩)) q q := by rw [hX.fwd_tgt]; exact hq
    have hq'' : P.le (L.tgt (X.bwd ⟨j, hj⟩)) q q := by rw [hX.bwd_tgt]; exact hq
    have imA : ∀ a, inImg a eA ↔ P.rel (X.fwd ⟨j, hj⟩) a q := fun a => by
      rw [himA a, ← pre_le hP (hX.fwd_ok _) hq' a]
      exact Pre_congr (fun c => by rw [himg c, hX.fwd_tgt]) a
    have imB : ∀ a, inImg a eB ↔ P.rel (X.bwd ⟨j, hj⟩) a q := fun a => by
      rw [himB a, ← pre_le hP (hX.bwd_ok _) hq'' a]
      exact Pre_congr (fun c => by rw [himg c, hX.bwd_tgt]) a
    refine ⟨.win j (j + 1) [eA, e, eB], by simp [nbhdZ, hj, he, hA, hB],
      ⟨by omega, by omega, by simp, ?_, ?_⟩, ?_⟩
    · intro i' e' he' h
      have hlt := (List.getElem?_eq_some_iff.mp he').1; simp at hlt
      rcases (show i' = 0 ∨ i' = 1 by omega) with rfl | rfl
      · simp at he'; subst he'; exact hgA
      · simp at he'; subst he'; exact hgB
    · intro j' e' he' h
      have hlt := (List.getElem?_eq_some_iff.mp he').1; simp at hlt
      obtain rfl : j' = 0 := by omega
      simp at he'; subst he'
      refine ⟨hgood, fun e₀ he₀ a => ?_, fun e₁ he₁ a => ?_⟩
      · simp at he₀; subst he₀
        exact himA a
      · simp at he₁; subst he₁
        exact himB a
    · intro a
      rcases a with _ | ⟨x, a⟩
      · exact ⟨fun h => False.elim h, fun h => False.elim h⟩
      rcases x with i' | j'
      · rw [inImg_reg]
        show _ ↔ ∃ h : j < X.len, (i' = j ∧ P.rel (X.fwd ⟨j, h⟩) a q) ∨
          (i' = j + 1 ∧ P.rel (X.bwd ⟨j, h⟩) a q)
        constructor
        · rintro ⟨h1, h2⟩
          have := fib_lt h2; simp at this
          rcases (show i' = j ∨ i' = j + 1 by omega) with e1 | e1 <;> subst i'
          · simp [fib] at h2
            exact ⟨hj, Or.inl ⟨rfl, (imA a).1 h2⟩⟩
          · simp [fib, show 2 * (j + 1) - 2 * j = 2 by omega] at h2
            exact ⟨hj, Or.inr ⟨rfl, (imB a).1 h2⟩⟩
        · rintro ⟨_, ⟨e1, h⟩ | ⟨e1, h⟩⟩ <;> subst i'
          · exact ⟨le_rfl, by simp [fib, (imA a).2 h]⟩
          · exact ⟨by omega, by simp [fib, show 2 * (j + 1) - 2 * j = 2 by omega, (imB a).2 h]⟩
      · rw [inImg_sing]
        show _ ↔ j' = j ∧ ∃ h : j' < X.len, P.le (X.sing ⟨j', h⟩) a q
        constructor
        · rintro ⟨h1, h2⟩
          have := fib_lt h2; simp at this
          have e1 : j' = j := by omega
          subst j'
          simp [fib, show 2 * j + 1 - 2 * j = 1 by omega] at h2
          exact ⟨rfl, hj, (himg a).1 h2⟩
        · rintro ⟨e1, _, h⟩
          subst j'
          exact ⟨by omega, by simp [fib, show 2 * j + 1 - 2 * j = 1 by omega, (himg a).2 h]⟩

/-- The neighbourhood facts one level up. -/
theorem NbBnd.zz : NbBnd O.zz P.zz where
  R X e hX he := by
    rcases e with _ | ⟨lo, hi, ss⟩
    · exact False.elim he
    · obtain ⟨N, hN', -⟩ := goodZ_restrict hN hX he
      exact ⟨N, hN'⟩
  PB f e hf he := by
    rcases e with _ | ⟨lo, hi, ss⟩
    · exact False.elim he
    · obtain ⟨r, hr, hgood, himg⟩ := pullbackZ_spec hP hN hf he
      exact ⟨r.1, r.2, hr, hgood, himg⟩
  N X p hX hp := nbhdZ_spec hP hN hX hp

end ZZ

/-- The neighbourhood facts in every dimension. -/
theorem NbBnd.iter (L : Level) : (n : Nat) → NbBnd (NbOps.iter L n) (PtOps.iter L n)
  | 0 => NbBnd.base L
  | n + 1 => (NbBnd.iter L n).zz (PtBnd.iter L n)

/-! ## Main theorems -/

/-- **`nbhd` is the minimal neighbourhood.**  For a valid dense `n`-diagram `X` over any level
and a point `p` of `X`, `nbhd X p` succeeds, the restriction of `X` to it succeeds, and its
image is exactly the down-set `{q | q → p}` of `p` in `𝒢ⁿ(X)`.  (Dorn, `anc.tex:5832` and
`anc.tex:5924(i)`.) -/
theorem nbhd_spec (L : Level) (n : Nat) {X : (L.iter n).Obj} (hX : (L.iter n).ObjOK X)
    {p : List Height} (hp : (PtOps.iter L n).le X p p) :
    ∃ e, (NbOps.iter L n).nbhd X p = some e ∧ (∃ N, (NbOps.iter L n).restrict X e = some N) ∧
      ∀ q, inImg q e ↔ (PtOps.iter L n).le X q p := by
  obtain ⟨e, he, hg, himg⟩ := (NbBnd.iter L n).N X p hX hp
  exact ⟨e, he, (NbBnd.iter L n).R X e hX hg, himg⟩

/-- **Minimality** (Dorn, `anc.tex:5924(ii)`): the neighbourhood of `p` is contained in every
embedding whose image is downward closed and contains `p`. -/
theorem nbhd_minimal (L : Level) (n : Nat) {X : (L.iter n).Obj} (hX : (L.iter n).ObjOK X)
    {p : List Height} (hp : (PtOps.iter L n).le X p p) {e e' : Emb}
    (he : (NbOps.iter L n).nbhd X p = some e)
    (hdown : ∀ q q', (PtOps.iter L n).le X q q' → inImg q' e' → inImg q e')
    (hpe : inImg p e') : ∀ q, inImg q e → inImg q e' := by
  obtain ⟨e₀, he₀, -, himg⟩ := nbhd_spec L n hX hp
  rw [he] at he₀; cases he₀
  exact fun q hq => hdown q p ((himg q).1 hq) hpe

/-- The image of the neighbourhood is downward closed and contains `p`: together with
`nbhd_minimal`, it is the least such embedding image. -/
theorem nbhd_downClosed (L : Level) (n : Nat) {X : (L.iter n).Obj} (hX : (L.iter n).ObjOK X)
    {p : List Height} (hp : (PtOps.iter L n).le X p p) {e : Emb}
    (he : (NbOps.iter L n).nbhd X p = some e) :
    inImg p e ∧ ∀ q q', (PtOps.iter L n).le X q q' → inImg q' e → inImg q e := by
  obtain ⟨e₀, he₀, -, himg⟩ := nbhd_spec L n hX hp
  rw [he] at he₀; cases he₀
  exact ⟨(himg p).2 hp, fun q q' hqq' hq' =>
    (himg q).2 ((PtBnd.iter L n).T X q q' p hX hqq' ((himg q').1 hq'))⟩

end Diagram.Typing
