module

public import Diagram.Typing.Pullback

/-!
# Diagram.Typing.DegInv — local typing is invariant under every degeneracy

The permitted degeneracies are N3's, `((labOps sig).iter n).Deg` (Dorn's collapses, see
`Diagram.Typing.Degen`).  At every depth:

* `PbDeg`: the pullback of a degeneracy along a good embedding is a degeneracy (the map-level
  half of Dorn's `thm:restriction_of_collapse`, `anc.tex:1269`);
* `DegImg`: the points of the two ends of a degeneracy `δ : X → Y` correspond.  For every
  point `c` of `Y` there is a point `a` of `X` with the same label whose down-set is the
  preimage of the down-set of `c` (`Pre (rel δ) (↓c) = ↓a`), and every point `a` of `X`
  arises so;
* `localTypedD_deg`: hence `LocalTypedD (tgt δ) ↔ LocalTypedD (src δ)`: the neighbourhood of
  `a` is the pullback of the neighbourhood of `c` (a good embedding is determined by its
  image), and the restricted map is a degeneracy, so the normal forms agree.

Corollaries: `localTypedD_nf` (`D` is typed iff its normal form is) and `localTyped_nf` for
codes.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

variable {L : Level} {P : PtOps L}

/-! ## Pullback preserves degeneracies -/

/-- The pullback of a `Dg`-map along a good embedding is a `Dg`-map. -/
def PbDeg (O : NbOps L) (P : PtOps L) (Dg : L.Mor → Prop) : Prop :=
  ∀ f e e' g, Dg f → P.good (L.tgt f) e → O.pullback f e = some (e', g) → Dg g

theorem pbDeg_base (L : Level) (isId : L.Mor → Bool) :
    PbDeg (NbOps.base L) (PtOps.base L) (NormOps.rigidBase L isId).Deg := by
  intro f e e' g hf he h
  subst he
  simp only [NbOps.base, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hf

theorem PbDeg.zz {O : NbOps L} (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P) (hL : Lawful L)
    {Dg : L.Mor → Prop} (hD : PbDeg O P Dg) :
    PbDeg O.zz P.zz (NormOps.DegZ Dg) := by
  intro f E E' g hf hg h
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  have hfo := hf.ok
  obtain ⟨hgo, -, hY'⟩ := pullbackZ_ok hP hN hB hfo hg h
  obtain ⟨hlo, hhi, D, -, -, -, -, -, hdN, hcN, -, -, hS, hR⟩ :=
    pullbackZ_sem hP hN hB.uniq hfo hg h
  obtain ⟨-, -, cS⟩ := restrictZ_sem hN hB.uniq hfo.cod_ok hg hY'
  have hlh := hg.1
  generalize hlo' : (f.reg ⟨lo, hlo⟩).val = lo' at *
  generalize hhi' : (f.reg ⟨hi, hhi⟩).val = hi' at *
  have gS : ∀ t e, ss[2 * t + 1]? = some e → ∀ x : Fin f.cod.len, x.val = lo + t →
      P.good (f.cod.sing x) e := by
    intro t e he x hx
    have hxe : x = ⟨lo + t, by have := x.isLt; omega⟩ := Fin.ext hx
    rw [hxe]; exact (hg.2.2.2.2 t e he _).1
  have gR : ∀ k e, ss[2 * k]? = some e → ∀ x : Fin (f.cod.len + 1), x.val = lo + k →
      P.good (f.cod.reg x) e := by
    intro k e he x hx
    have hxe : x = ⟨lo + k, by have := x.isLt; omega⟩ := Fin.ext hx
    rw [hxe]; exact hg.2.2.2.1 k e he _
  refine ⟨hgo, fun j j' hjj => ?_, fun j => ?_, fun k => ?_, fun t ht => ?_⟩
  · obtain ⟨hp, -, -, h1, -⟩ := hS j
    obtain ⟨hp', -, -, h1', -⟩ := hS j'
    have := hf.strict (show (⟨lo' + j.val, hp⟩ : Fin f.dom.len) < ⟨lo' + j'.val, hp'⟩ from
      Fin.mk_lt_mk.mpr (by have : j.val < j'.val := hjj; omega))
    have : (f.sing ⟨lo' + j.val, hp⟩).val < (f.sing ⟨lo' + j'.val, hp'⟩).val := this
    change (g.sing j).val < (g.sing j').val
    omega
  · obtain ⟨hp, e₀, e₁, h1, he₀, -, hpb⟩ := hS j
    exact hD _ _ _ _ (hf.singC _) (by rw [hfo.singC_tgt]; exact gS _ _ he₀ _ h1) hpb
  · obtain ⟨hk, e₀, e₁, -, he₀, -, hpb⟩ := hR k
    exact hD _ _ _ _ (hf.regC _) (by rw [hfo.regC_tgt]; exact gR _ _ he₀ _ rfl) hpb
  · -- an unhit height of the restriction is unhit in `f`
    obtain ⟨hx, c, c₀, -, hc, hc₀, -, -, hcf, -⟩ := cS t.val t.isLt
    obtain ⟨hk, r₀, r₁, -, hr₀, -, hrpb⟩ := hR t.castSucc
    simp only [Fin.val_castSucc] at hr₀ hrpb
    rw [hr₀] at hc₀; cases hc₀
    have hun : ∀ k, f.sing k ≠ ⟨lo + t.val, hx⟩ := by
      intro k hk'
      have l1 := lt_reg_iff hfo k ⟨lo, hlo⟩
      have l2 := lt_reg_iff hfo k ⟨hi, hhi⟩
      rw [hk'] at l1 l2
      simp only [hlo', hhi'] at l1 l2
      have htl := t.isLt
      obtain ⟨hp, -, -, h1, -⟩ := hS ⟨k.val - lo', by omega⟩
      have : f.sing ⟨lo' + (k.val - lo'), hp⟩ = f.sing k := congrArg _ (Fin.ext (by simp; omega))
      rw [this, hk'] at h1
      exact ht ⟨k.val - lo', by omega⟩ (Fin.ext (by simp at h1 ⊢; omega))
    have hdeg := hf.unhit ⟨lo + t.val, hx⟩ hun
    have hfw := hfo.cod_ok.fwd_ok ⟨lo + t.val, hx⟩
    have hgood : P.good (L.tgt (f.cod.fwd ⟨lo + t.val, hx⟩)) c := by
      rw [hfo.cod_ok.fwd_tgt]; exact gS _ _ hc _ rfl
    have pf := hB.PF _ _ _ _ _ _ _ (hfo.regC_ok _) hfw
      (by rw [hfo.regC_tgt, hfo.cod_ok.fwd_src]; rfl) hgood hcf hrpb
    refine hD _ _ _ _ hdeg ?_ pf
    rw [hL.tgt_comp _ _ (by rw [hfo.regC_tgt, hfo.cod_ok.fwd_src])]
    exact hgood

/-- Pullback preserves N3's degeneracies, in every dimension. -/
theorem pbDeg_iter {L : Level} (hL : Lawful L) {O : NormOps L}
    (h0 : PbDeg (NbOps.base L) (PtOps.base L) O.Deg) :
    ∀ n, PbDeg (NbOps.iter L n) (PtOps.iter L n) (O.iter n).Deg
  | 0 => h0
  | n + 1 => (pbDeg_iter hL h0 n).zz (PtBnd.iter L n) (NbBnd.iter L n) (PbBnd.iter hL n)
      (hL.iter n)

/-! ## Points of the two ends of a degeneracy -/

section Cases

variable (hP : PtBnd P) {δ : ZMap L} (hδ : δ.OK)
include hP hδ

omit hP hδ in
/-- A regular height of the target: its preimage is the down-set of the regular height below. -/
theorem relZ_reg_iff (k : Fin (δ.cod.len + 1)) {q a₀ : List Height}
    (hq : ∀ y, P.rel (δ.regC k) y q ↔ P.le (δ.dom.reg (δ.reg k)) y a₀) :
    ∀ x, relZ P δ x (.regular k.val :: q) ↔ leZ P δ.dom x (.regular (δ.reg k).val :: a₀) := by
  intro x
  rcases x with _ | ⟨_ | j, y⟩
  · exact ⟨fun h => False.elim h, fun h => False.elim h⟩
  · rename_i i
    show (∃ h : k.val < δ.cod.len + 1, (δ.reg ⟨k.val, h⟩).val = i ∧ P.rel (δ.regC ⟨k.val, h⟩) y q) ↔
      (i = (δ.reg k).val ∧ ∃ h : i < δ.dom.len + 1, P.le (δ.dom.reg ⟨i, h⟩) y a₀)
    constructor
    · rintro ⟨_, rfl, hr⟩; exact ⟨rfl, (δ.reg k).isLt, (hq y).1 hr⟩
    · rintro ⟨rfl, _, hl⟩; exact ⟨k.isLt, rfl, (hq y).2 hl⟩
  · exact ⟨fun h => False.elim h, fun h => False.elim h⟩

/-- A hit singular height of the target: its preimage is the down-set of the singular height
over it. -/
theorem relZ_hit_iff (hs : StrictMono δ.sing) (j : Fin δ.dom.len) {q a₀ : List Height}
    (hq : ∀ y, P.rel (δ.singC j) y q ↔ P.le (δ.dom.sing j) y a₀)
    (ha : P.le (δ.dom.sing j) a₀ a₀) :
    ∀ x, relZ P δ x (.singular (δ.sing j).val :: q) ↔ leZ P δ.dom x (.singular j.val :: a₀) := by
  intro x
  rcases x with _ | ⟨_ | j', y⟩
  · exact ⟨fun h => False.elim h, fun h => False.elim h⟩
  · rename_i i
    show (∃ ht : (δ.sing j).val < δ.cod.len, relRS P δ i _ ht y q) ↔
      ∃ h : j.val < δ.dom.len, (i = j.val ∧ P.rel (δ.dom.fwd ⟨j.val, h⟩) y a₀) ∨
        (i = j.val + 1 ∧ P.rel (δ.dom.bwd ⟨j.val, h⟩) y a₀)
    have hc : δ.reg (Fin.castSucc (δ.sing j)) = j.castSucc := by
      rw [hδ.reg_eq]; exact regDual_castSucc_hit hs j
    have hu : δ.reg (Fin.succ (δ.sing j)) = j.succ := by
      rw [hδ.reg_eq]; exact regDual_succ_hit hs j
    have hU : ∀ (m : L.Mor), L.MorOK m → L.tgt m = δ.dom.sing j → ∀ b,
        P.rel m y b → P.rel (δ.singC j) b q → P.rel m y a₀ := fun m hm ht b h1 h2 =>
      hP.U _ _ _ _ hm h1 (by rw [ht]; exact (hq b).1 h2)
    constructor
    · rintro ⟨ht, hrs⟩
      obtain ⟨b1, b2⟩ := relRS_bounds hδ hrs
      rw [show (⟨(δ.sing j).val, ht⟩ : Fin δ.cod.len) = δ.sing j from rfl, hc] at b1
      rw [show (⟨(δ.sing j).val, ht⟩ : Fin δ.cod.len) = δ.sing j from rfl, hu] at b2
      simp only [Fin.val_castSucc, Fin.val_succ] at b1 b2
      refine ⟨j.isLt, ?_⟩
      rcases (show i = j.val ∨ i = j.val + 1 by omega) with rfl | rfl
      · obtain ⟨b, h1, h2⟩ := (relRS_a hP hδ ht j.isLt rfl).1 hrs
        exact Or.inl ⟨rfl, hU _ (hδ.dom_ok.fwd_ok _) (hδ.dom_ok.fwd_tgt _) b h1 h2⟩
      · obtain ⟨b, h1, h2⟩ := (relRS_b hP hδ ht j.isLt rfl rfl).1 hrs
        exact Or.inr ⟨rfl, hU _ (hδ.dom_ok.bwd_ok _) (hδ.dom_ok.bwd_tgt _) b h1 h2⟩
    · rintro ⟨_, ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩
      · exact ⟨(δ.sing j).isLt, (relRS_a hP hδ _ j.isLt rfl).2 ⟨a₀, hr, (hq a₀).2 ha⟩⟩
      · exact ⟨(δ.sing j).isLt, (relRS_b hP hδ _ j.isLt rfl rfl).2 ⟨a₀, hr, (hq a₀).2 ha⟩⟩
  · show (∃ h : j' < δ.dom.len, (δ.sing ⟨j', h⟩).val = (δ.sing j).val ∧
        P.rel (δ.singC ⟨j', h⟩) y q) ↔
      (j' = j.val ∧ ∃ h : j' < δ.dom.len, P.le (δ.dom.sing ⟨j', h⟩) y a₀)
    constructor
    · rintro ⟨h, he, hr⟩
      obtain rfl : (⟨j', h⟩ : Fin δ.dom.len) = j := hs.injective (Fin.ext he)
      exact ⟨rfl, h, (hq y).1 hr⟩
    · rintro ⟨rfl, h, hl⟩
      exact ⟨h, rfl, (hq y).2 hl⟩

/-- An unhit singular height of the target: its preimage is the down-set of the regular height
under its (empty) fibre. -/
theorem relZ_unhit_iff (t : Fin δ.cod.len) (ht : ∀ k, δ.sing k ≠ t) {q a₀ : List Height}
    (hq : ∀ y, P.rel (L.comp (δ.regC t.castSucc) (δ.cod.fwd t)) y q ↔
      P.le (δ.dom.reg (δ.reg t.castSucc)) y a₀) :
    ∀ x, relZ P δ x (.singular t.val :: q) ↔
      leZ P δ.dom x (.regular (δ.reg t.castSucc).val :: a₀) := by
  intro x
  rcases x with _ | ⟨_ | j', y⟩
  · exact ⟨fun h => False.elim h, fun h => False.elim h⟩
  · rename_i i
    show (∃ ht' : t.val < δ.cod.len, relRS P δ i _ ht' y q) ↔
      (i = (δ.reg t.castSucc).val ∧ ∃ h : i < δ.dom.len + 1, P.le (δ.dom.reg ⟨i, h⟩) y a₀)
    have he : δ.reg t.castSucc = δ.reg t.succ := by
      rw [hδ.reg_eq]; exact regDual_unhit hδ.mono t ht
    have hF := hP.F _ _ (hδ.regC_ok t.castSucc) (hδ.cod_ok.fwd_ok t)
      (by rw [hδ.regC_tgt, hδ.cod_ok.fwd_src])
    constructor
    · rintro ⟨ht', hrs⟩
      obtain ⟨b1, b2⟩ := relRS_bounds hδ hrs
      rw [show (⟨t.val, ht'⟩ : Fin δ.cod.len) = t from rfl] at b1 b2
      rw [← he] at b2
      obtain rfl : i = (δ.reg t.castSucc).val := by omega
      refine ⟨rfl, (δ.reg _).isLt, ?_⟩
      exact (hq y).1 ((hF y q).2 ((relRS_c hP hδ ht' rfl).1 hrs))
    · rintro ⟨rfl, _, hl⟩
      exact ⟨t.isLt, (relRS_c hP hδ t.isLt rfl).2 ((hF y q).1 ((hq y).2 hl))⟩
  · refine ⟨fun ⟨h, he, _⟩ => absurd (Fin.ext he) (ht ⟨j', h⟩), fun h => False.elim h⟩

end Cases

/-! ## The point correspondence, at every depth -/

section Img

variable {sig : Signature}

theorem labD_reg_eq {n : Nat} (Z : Zigzag (LL sig n)) (i : Fin (Z.len + 1)) (q : List Height) :
    labD sig (n + 1) Z (.regular i.val :: q) = labD sig n (Z.reg i) q := by
  simp [labD]

theorem labD_sing_eq {n : Nat} (Z : Zigzag (LL sig n)) (j : Fin Z.len) (q : List Height) :
    labD sig (n + 1) Z (.singular j.val :: q) = labD sig n (Z.sing j) q := by
  simp [labD]

variable (sig) in
/-- The points of the two ends of a degeneracy correspond, preserving labels: every point `c`
of the target has a point `a` of the source with `rel δ · c = ↓a` (equivalently
`Pre (rel δ) (↓c) = ↓a`), and every point of the source arises so. -/
def DegImg (n : Nat) : Prop :=
  ∀ δ, ((labOps sig).iter n).Deg δ →
    (∀ c, (PtOps.iter (labLevel sig) n).le ((LL sig n).tgt δ) c c →
      ∃ a, (PtOps.iter (labLevel sig) n).le ((LL sig n).src δ) a a ∧
        (∀ x, (PtOps.iter (labLevel sig) n).rel δ x c ↔
          (PtOps.iter (labLevel sig) n).le ((LL sig n).src δ) x a) ∧
        labD sig n ((LL sig n).src δ) a = labD sig n ((LL sig n).tgt δ) c) ∧
    (∀ a, (PtOps.iter (labLevel sig) n).le ((LL sig n).src δ) a a →
      ∃ c, (PtOps.iter (labLevel sig) n).le ((LL sig n).tgt δ) c c ∧
        (∀ x, (PtOps.iter (labLevel sig) n).rel δ x c ↔
          (PtOps.iter (labLevel sig) n).le ((LL sig n).src δ) x a) ∧
        labD sig n ((LL sig n).src δ) a = labD sig n ((LL sig n).tgt δ) c)

theorem degImg_zero (hL : LabelLawful sig) : DegImg sig 0 := by
  intro δ ⟨_, hδ⟩
  have ht : (LL sig 0).tgt δ = (LL sig 0).src δ := by
    rw [hδ]; exact (lawful_labLevel hL).tgt_id _
  refine ⟨fun c hc => ⟨[], ⟨rfl, rfl⟩, fun x => ?_, ?_⟩, fun a ha => ⟨[], ⟨rfl, rfl⟩, fun x => ?_, ?_⟩⟩
  · obtain ⟨rfl, -⟩ := hc
    exact ⟨fun h => ⟨h.1, rfl⟩, fun h => ⟨h.1, rfl⟩⟩
  · obtain ⟨rfl, -⟩ := hc
    simp only [labD, ht]
  · obtain ⟨rfl, -⟩ := ha
    exact ⟨fun h => ⟨h.1, rfl⟩, fun h => ⟨h.1, rfl⟩⟩
  · obtain ⟨rfl, -⟩ := ha
    simp only [labD, ht]

theorem degImg_succ (hL : LabelLawful sig) (n : Nat) (ih : DegImg sig n) : DegImg sig (n + 1) := by
  have hLw := (lawful_labLevel hL).iter n
  have hP := PtBnd.iter (labLevel sig) n
  intro δ hδ
  change NormOps.DegZ ((labOps sig).iter n).Deg δ at hδ
  have hδo := hδ.ok
  change (∀ c, leZ _ δ.cod c c → ∃ a, leZ _ δ.dom a a ∧ (∀ x, relZ _ δ x c ↔ leZ _ δ.dom x a) ∧
      labD sig (n + 1) δ.dom a = labD sig (n + 1) δ.cod c) ∧
    (∀ a, leZ _ δ.dom a a → ∃ c, leZ _ δ.cod c c ∧ (∀ x, relZ _ δ x c ↔ leZ _ δ.dom x a) ∧
      labD sig (n + 1) δ.dom a = labD sig (n + 1) δ.cod c)
  refine ⟨fun c hc => ?_, fun a ha => ?_⟩
  · rcases c with _ | ⟨_ | t, q⟩
    · exact False.elim hc
    · rename_i k
      obtain ⟨-, hk, hq⟩ := hc
      obtain ⟨a₀, ha₀, hr, hl⟩ := (ih _ (hδ.regC ⟨k, hk⟩)).1 q
        (le_of_eq' (hδo.regC_tgt _).symm hq)
      rw [hδo.regC_src] at ha₀ hr hl
      rw [hδo.regC_tgt] at hl
      refine ⟨.regular (δ.reg ⟨k, hk⟩).val :: a₀, ⟨rfl, (δ.reg _).isLt, ha₀⟩,
        relZ_reg_iff ⟨k, hk⟩ hr, ?_⟩
      rw [labD_reg_eq, labD_reg_eq δ.cod ⟨k, hk⟩, hl]
    · obtain ⟨-, ht, hq⟩ := hc
      by_cases hit : ∃ j, δ.sing j = ⟨t, ht⟩
      · obtain ⟨j, hj⟩ := hit
        have hq' : (PtOps.iter (labLevel sig) n).le ((LL sig n).tgt (δ.singC j)) q q := by
          rw [hδo.singC_tgt, hj]; exact hq
        obtain ⟨a₀, ha₀, hr, hl⟩ := (ih _ (hδ.singC j)).1 q hq'
        rw [hδo.singC_src] at ha₀ hr hl
        rw [hδo.singC_tgt] at hl
        have e := relZ_hit_iff hP hδo hδ.strict j hr ha₀
        rw [hj] at e
        refine ⟨.singular j.val :: a₀, ⟨rfl, j.isLt, ha₀⟩, e, ?_⟩
        rw [labD_sing_eq, show t = (δ.sing j).val by rw [hj], labD_sing_eq, hl]
      · push Not at hit
        have hcomp : (LL sig n).tgt (δ.regC (Fin.castSucc ⟨t, ht⟩)) =
            (LL sig n).src (δ.cod.fwd ⟨t, ht⟩) := by
          rw [hδo.regC_tgt, hδo.cod_ok.fwd_src]
        have hsrc := hLw.src_comp _ _ hcomp
        have htgt := hLw.tgt_comp _ _ hcomp
        rw [hδo.regC_src] at hsrc
        rw [hδo.cod_ok.fwd_tgt] at htgt
        obtain ⟨a₀, ha₀, hr, hl⟩ := (ih _ (hδ.unhit ⟨t, ht⟩ hit)).1 q (le_of_eq' htgt.symm hq)
        rw [hsrc] at ha₀ hr hl
        rw [htgt] at hl
        refine ⟨.regular (δ.reg (Fin.castSucc ⟨t, ht⟩)).val :: a₀, ⟨rfl, (δ.reg _).isLt, ha₀⟩,
          relZ_unhit_iff hP hδo ⟨t, ht⟩ hit hr, ?_⟩
        rw [labD_reg_eq, labD_sing_eq δ.cod ⟨t, ht⟩, hl]
  · rcases a with _ | ⟨_ | j, a₀⟩
    · exact False.elim ha
    · rename_i i
      obtain ⟨-, hi, ha₀⟩ := ha
      obtain ⟨K, hK⟩ := regDual_surj hδ.strict (⟨i, hi⟩ : Fin (δ.dom.len + 1))
      rw [← hδo.reg_eq] at hK
      obtain ⟨c₀, hc₀, hr, hl⟩ := (ih _ (hδ.regC K)).2 a₀
        (le_of_eq' (by rw [hδo.regC_src, hK]) ha₀)
      rw [hδo.regC_src] at hr hl
      rw [hδo.regC_tgt] at hc₀ hl
      have e := relZ_reg_iff K hr
      rw [hK] at e
      refine ⟨.regular K.val :: c₀, ⟨rfl, K.isLt, hc₀⟩, e, ?_⟩
      rw [labD_reg_eq δ.cod K, ← hl, show i = (δ.reg K).val by rw [hK], labD_reg_eq]
    · obtain ⟨-, hj, ha₀⟩ := ha
      obtain ⟨c₀, hc₀, hr, hl⟩ := (ih _ (hδ.singC ⟨j, hj⟩)).2 a₀
        (le_of_eq' (hδo.singC_src _).symm ha₀)
      rw [hδo.singC_src] at hr hl
      rw [hδo.singC_tgt] at hc₀ hl
      refine ⟨.singular (δ.sing ⟨j, hj⟩).val :: c₀, ⟨rfl, (δ.sing _).isLt, hc₀⟩,
        relZ_hit_iff hP hδo hδ.strict ⟨j, hj⟩ hr ha₀, ?_⟩
      rw [labD_sing_eq δ.dom ⟨j, hj⟩, labD_sing_eq, hl]

theorem degImg (hL : LabelLawful sig) : ∀ n, DegImg sig n
  | 0 => degImg_zero hL
  | n + 1 => degImg_succ hL n (degImg hL n)

end Img

/-! ## Invariance of local typing -/

section Main

variable (Q : CheckedPres)

/-- At corresponding points of the two ends of a degeneracy, the restricted neighbourhoods are
the two ends of a degeneracy: the pullback of the target's neighbourhood. -/
theorem nbRes_deg (hL : LabelLawful Q.sig) (n : Nat) {δ : (LL Q.sig n).Mor}
    (hδ : ((labOps Q.sig).iter n).Deg δ) {c a : List Height}
    (hc : (PtOps.iter (labLevel Q.sig) n).le ((LL Q.sig n).tgt δ) c c)
    (ha : (PtOps.iter (labLevel Q.sig) n).le ((LL Q.sig n).src δ) a a)
    (hr : ∀ x, (PtOps.iter (labLevel Q.sig) n).rel δ x c ↔
      (PtOps.iter (labLevel Q.sig) n).le ((LL Q.sig n).src δ) x a) :
    ∃ δ', ((labOps Q.sig).iter n).Deg δ' ∧
      nbRes Q n ((LL Q.sig n).tgt δ) c = some ((LL Q.sig n).tgt δ') ∧
      nbRes Q n ((LL Q.sig n).src δ) a = some ((LL Q.sig n).src δ') := by
  have hLw := (lawful_labLevel hL).iter n
  have hO := labOps_correct hL n
  have hδok := hO.deg_ok δ hδ
  have hN := NbBnd.iter (labLevel Q.sig) n
  have hB := PbBnd.iter (lawful_labLevel hL) n
  obtain ⟨eY, heY, hgY, himY⟩ := hN.N _ c (hLw.tgt_ok δ hδok) hc
  obtain ⟨e', δ', hpb, hg', him'⟩ := hN.PB δ eY hδok hgY
  obtain ⟨eX, heX, hgX, himX⟩ := hN.N _ a (hLw.src_ok δ hδok) ha
  have he : e' = eX := hB.uniq _ _ _ hg' hgX (fun x => by
    rw [him' x, himX x, Pre_congr himY x, pre_le (PtBnd.iter _ n) hδok hc x, hr x])
  subst he
  obtain ⟨-, hsrc, htgt⟩ := hB.PV δ eY e' δ' hδok hgY hpb
  have hdeg := pbDeg_iter (lawful_labLevel hL)
    (pbDeg_base (labLevel Q.sig) (fun f => decide ((f : LMor).1 = (f : LMor).2.2))) n
    δ eY e' δ' hδ hgY hpb
  refine ⟨δ', hdeg, ?_, ?_⟩
  · simp only [nbRes, heY, Option.bind_some, htgt]
  · simp only [nbRes, heX, Option.bind_some, hsrc]

/-- **Local typing is invariant under every degeneracy** (N3's, at every depth): the two ends
of a degeneracy are typed together. -/
theorem localTypedD_deg (hL : LabelLawful Q.sig) (n : Nat) {δ : (LL Q.sig n).Mor}
    (hδ : ((labOps Q.sig).iter n).Deg δ) :
    LocalTypedD Q n ((LL Q.sig n).tgt δ) ↔ LocalTypedD Q n ((LL Q.sig n).src δ) := by
  have key : ∀ c a, (PtOps.iter (labLevel Q.sig) n).le ((LL Q.sig n).tgt δ) c c →
      (PtOps.iter (labLevel Q.sig) n).le ((LL Q.sig n).src δ) a a →
      (∀ x, (PtOps.iter (labLevel Q.sig) n).rel δ x c ↔
        (PtOps.iter (labLevel Q.sig) n).le ((LL Q.sig n).src δ) x a) →
      labD Q.sig n ((LL Q.sig n).src δ) a = labD Q.sig n ((LL Q.sig n).tgt δ) c →
      (PointTypedD Q n ((LL Q.sig n).tgt δ) c ↔ PointTypedD Q n ((LL Q.sig n).src δ) a) := by
    intro c a hc ha hr hl
    obtain ⟨δ', hδ', h1, h2⟩ := nbRes_deg Q hL n hδ hc ha hr
    refine pointTypedD_congr Q hl.symm (fun G => ?_)
    rw [h1, h2]
    simp only [Option.some.injEq, exists_eq_left', nf_deg hL n hδ']
  constructor
  · intro hY a ha
    obtain ⟨c, hc, hr, hl⟩ := (degImg hL n δ hδ).2 a ha
    exact (key c a hc ha hr hl).1 (hY c hc)
  · intro hX c hc
    obtain ⟨a, ha, hr, hl⟩ := (degImg hL n δ hδ).1 c hc
    exact (key c a hc ha hr hl).2 (hX a ha)

/-- **A valid diagram is typed iff its normal form is.** -/
theorem localTypedD_nf (hL : LabelLawful Q.sig) (n : Nat) {D : (LL Q.sig n).Obj}
    (hD : (LL Q.sig n).ObjOK D) : LocalTypedD Q n D ↔ LocalTypedD Q n (nf Q.sig n D) := by
  have hO := labOps_correct hL n
  have hS : SinkOK (LL Q.sig n) D [] := fun f hf => by cases hf
  have e := localTypedD_deg Q hL n (hO.norm_deg D [] hD hS)
  rw [hO.norm_tgt D [] hD hS] at e
  exact e

/-- **For codes**: codes decoding to the two ends of a degeneracy are typed together. -/
theorem localTyped_deg (hL : LabelLawful Q.sig) (n : Nat) {δ : (LL Q.sig n).Mor}
    (hδ : ((labOps Q.sig).iter n).Deg δ) {d d' : Diag n}
    (hd : decD Q.sig n d = some ((LL Q.sig n).tgt δ))
    (hd' : decD Q.sig n d' = some ((LL Q.sig n).src δ)) :
    LocalTyped Q n d ↔ LocalTyped Q n d' := by
  rw [localTyped_iff_D Q n hd, localTyped_iff_D Q n hd']
  exact localTypedD_deg Q hL n hδ

/-- **For codes**: a checked code is typed iff its normal form is. -/
theorem localTyped_nf (hL : LabelLawful Q.sig) (n : Nat) {d : Diag n}
    (hd : (ops Q.sig n).checkD d = .ok ()) :
    ∃ D, decD Q.sig n d = some D ∧ (LocalTyped Q n d ↔ LocalTypedD Q n (nf Q.sig n D)) := by
  obtain ⟨D, hD, hok⟩ := decD_sound hL n hd
  exact ⟨D, hD, (localTyped_iff_D Q n hD).trans (localTypedD_nf Q hL n hok)⟩

/-- **For codes**: a checked code and any code of its normal form are typed together. -/
theorem localTyped_iff_nf (hL : LabelLawful Q.sig) (n : Nat) {d d' : Diag n}
    (hd : (ops Q.sig n).checkD d = .ok ()) {D : (LL Q.sig n).Obj}
    (hD : decD Q.sig n d = some D) (hd' : decD Q.sig n d' = some (nf Q.sig n D)) :
    LocalTyped Q n d ↔ LocalTyped Q n d' := by
  obtain ⟨D₀, hD₀, h⟩ := localTyped_nf Q hL n hd
  rw [hD, Option.some.injEq] at hD₀
  subst hD₀
  rw [h, localTyped_iff_D Q n hd']

end Main

end Diagram.Typing
