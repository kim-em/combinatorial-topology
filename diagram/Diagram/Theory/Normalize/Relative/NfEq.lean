module

public import Diagram.Theory.Normalize.Relative.AgreeN2

/-!
# HRV normalisation in dimension 1 as a labelled coarsening

Over a lawful level with decidable equality and identity-based degeneracies:

* for any retained set `R` whose deleted singulars are trivially labelled, the
  canonical coarsening `ofBits R` lands in positions of the restriction `RN P R`, and
  the labels of `P` are pulled back from it (`pull_cR`), giving the labelled
  coarsening `coarseningR` with `ret = R`.  Counting retained singulars is the Wraith
  dual of the enumeration `enumR R` (`cnt_regDual_enum`, `cR_rPos`, `cR_sPos_hit`);
* the relative normal form of `T` for any sink `S` is the target of the coarsening
  `hrvCoarsening` retaining `keep T S = nonTriv ∨ hitBy S` (`keep_rigid`,
  `hrvCoarsening_tgt`);
* for the empty sink this coarsening is terminal, so the HRV normal form is N2's
  `nf` (`normZ_rigid_eq_nf`; `absNorm_eq_nf` for thin labels).  General sinks are in
  `Relative/Direction.lean`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape Diagram.Theory.Normalize

/-- The canonical coarsening `ofBits b`, with its target size transported. -/
def castBits {k m : ℕ} (b : Fin k → Bool) (hm : numRet b = m) (p : Pos k) : Pos m :=
  Fin.cast (by rw [hm]) (ofBits b p)

@[simp] theorem castBits_val {k m : ℕ} (b : Fin k → Bool) (hm : numRet b = m) (p : Pos k) :
    (castBits b hm p).val = cnt (ext b) p.val := rfl

theorem isCoarsening_castBits {k m : ℕ} (b : Fin k → Bool) (hm : numRet b = m) :
    IsCoarsening (castBits b hm) :=
  (isCoarsening_ofBits b).of_val_eq hm fun _ => rfl

theorem ret_castBits {k m : ℕ} (b : Fin k → Bool) (hm : numRet b = m) : ret (castBits b hm) = b :=
  ret_ofBits b

theorem pos_cases {k : ℕ} (p : Pos k) : (∃ i : Fin (k + 1), p = rPos i) ∨ ∃ j : Fin k, p = sPos j := by
  rcases Nat.mod_two_eq_zero_or_one p.val with ha | ha
  · exact Or.inl ⟨⟨p.val / 2, by omega⟩, Fin.ext (by simp only [rPos_val]; omega)⟩
  · exact Or.inr ⟨⟨p.val / 2, by have := p.isLt; omega⟩, Fin.ext (by simp only [sPos_val]; omega)⟩

set_option linter.unusedSectionVars false

/-! ## Enumerating a retained set -/

/-- The increasing enumeration of the heights in a retained set `R`. -/
def enumR {n : ℕ} (R : Fin n → Bool) : Fin ((List.finRange n).filter R).length → Fin n :=
  ((List.finRange n).filter R).get

theorem enumR_strictMono {n : ℕ} (R : Fin n → Bool) : StrictMono (enumR R) :=
  (List.Pairwise.sortedLT ((List.pairwise_lt_finRange n).filter _)).strictMono_get

theorem mem_range_enumR {n : ℕ} (R : Fin n → Bool) (h : Fin n) : (∃ k, enumR R k = h) ↔ R h = true := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (List.mem_filter.mp (List.get_mem _ k)).2
  · intro hk
    have hm : h ∈ (List.finRange n).filter R := List.mem_filter.mpr ⟨List.mem_finRange h, hk⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
    exact ⟨k, hk⟩

/-- Counting retained singulars is the Wraith dual of the retained enumeration. -/
theorem cnt_regDual_enum {n : ℕ} (R : Fin n → Bool) (j : ℕ) (hj : j ≤ n) :
    cnt (ext R) (2 * j) = 2 * (regDual (enumR R) (⟨j, by omega⟩ : Fin (n + 1))).val := by
  have hσ := enumR_strictMono R
  induction j with
  | zero =>
    rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, regDual_zero]; rfl
  | succ j ih =>
    have hj' : j < n := by omega
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, cnt_two_mul, ih (by omega)]
    have e1 : (⟨j, by omega⟩ : Fin (n + 1)) = (⟨j, hj'⟩ : Fin n).castSucc := rfl
    have e2 : (⟨j + 1, by omega⟩ : Fin (n + 1)) = (⟨j, hj'⟩ : Fin n).succ := rfl
    have hext : ext R j = R ⟨j, hj'⟩ := by simp [ext, hj']
    rw [e1, e2, hext]
    cases hk : R ⟨j, hj'⟩
    · have hh : ∀ k, enumR R k ≠ ⟨j, hj'⟩ := fun k hk' =>
        absurd ((mem_range_enumR R _).mp ⟨k, hk'⟩) (by rw [hk]; decide)
      rw [regDual_unhit hσ.monotone _ hh]; simp
    · obtain ⟨k, hk'⟩ := (mem_range_enumR R _).mpr hk
      rw [← hk', regDual_castSucc_hit hσ, regDual_succ_hit hσ]
      simp only [Fin.val_castSucc, Fin.val_succ, ite_true]; omega

theorem cnt_regDual_enum' {n : ℕ} (R : Fin n → Bool) (i : Fin (n + 1)) :
    cnt (ext R) (2 * i.val) = 2 * (regDual (enumR R) i).val :=
  cnt_regDual_enum R i.val (by omega)

theorem numRet_enum {n : ℕ} (R : Fin n → Bool) : numRet R = ((List.finRange n).filter R).length := by
  unfold numRet
  rw [cnt_regDual_enum R n le_rfl,
    show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last _ from rfl, regDual_last]
  simp only [Fin.val_last]
  omega

/-- The coarsening `ofBits R`, landing in positions of the enumerated restriction. -/
abbrev cR {n : ℕ} (R : Fin n → Bool) : Pos n → Pos ((List.finRange n).filter R).length :=
  castBits R (numRet_enum R)

/-- **Transport, regular positions**: on regular positions the coarsening retaining
`R` is the regular map (Wraith dual) of the degeneracy enumerating `R`. -/
theorem cR_rPos {n : ℕ} (R : Fin n → Bool) (i : Fin (n + 1)) :
    cR R (rPos i) = rPos (regDual (enumR R) i) :=
  Fin.ext (by rw [castBits_val, rPos_val, cnt_regDual_enum' R, rPos_val])

/-- **Transport, singular positions**: the coarsening retaining `R` is a retraction
of the singular map of the degeneracy enumerating `R`. -/
theorem cR_sPos_hit {n : ℕ} (R : Fin n → Bool) (k : Fin ((List.finRange n).filter R).length) :
    cR R (sPos (enumR R k)) = sPos k := by
  have hσ := enumR_strictMono R
  apply Fin.ext
  have hc := cnt_regDual_enum' R ((enumR R k).castSucc)
  simp only [Fin.val_castSucc] at hc
  rw [castBits_val, sPos_val, cnt_odd, hc, regDual_castSucc_hit hσ]
  have hk : R (enumR R k) = true := (mem_range_enumR R _).mp ⟨k, rfl⟩
  have hext : ext R (enumR R k).val = true := by
    simp only [ext, (enumR R k).isLt, dite_true]; exact hk
  rw [hext]; simp

theorem cR_sPos_unhit {n : ℕ} (R : Fin n → Bool) (h : Fin n) (hk : R h = false) :
    cR R (sPos h) = rPos (regDual (enumR R) h.castSucc) := by
  apply Fin.ext
  have hc := cnt_regDual_enum' R h.castSucc
  simp only [Fin.val_castSucc] at hc
  rw [castBits_val, sPos_val, cnt_odd, hc]
  have hext : ext R h.val = false := by
    simp only [ext, h.isLt, dite_true]; exact hk
  rw [hext]; simp

/-! ## Trivial cospans are cospans of identities -/

section Triv

variable {L : Level} (hL : Lawful L) {P : Zigzag L} (hP : P.OK)
include hL hP

theorem triv_iff_ids (h : Fin P.len) :
    (LInt.ofZigzag P).Triv h ↔
      P.fwd h = L.id (L.src (P.fwd h)) ∧ P.bwd h = L.id (L.src (P.bwd h)) := by
  unfold LInt.Triv
  rw [ofZigzag_obj_rPos, ofZigzag_obj_rPos, ofZigzag_obj_sPos]
  change P.reg h.castSucc = P.sing h ∧ P.reg h.succ = P.sing h ∧ P.fwd h = L.id (P.sing h) ∧
    P.bwd h = L.id (P.sing h) ↔ _
  rw [hP.fwd_src, hP.bwd_src]
  constructor
  · rintro ⟨s1, s2, e1, e2⟩
    exact ⟨by rw [e1, s1], by rw [e2, s2]⟩
  · rintro ⟨e1, e2⟩
    have s1 : P.reg h.castSucc = P.sing h := by rw [← hP.fwd_tgt h, e1, hL.tgt_id]
    have s2 : P.reg h.succ = P.sing h := by rw [← hP.bwd_tgt h, e2, hL.tgt_id]
    exact ⟨s1, s2, by rw [e1, s1], by rw [e2, s2]⟩

end Triv

/-! ## The restriction to a retained set is the target of a labelled coarsening -/

section Core

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f))) {P : Zigzag L} (hP : P.OK)
  (R : Fin P.len → Bool) (hR : ∀ h, R h = false → (LInt.ofZigzag P).Triv h)
include hL hid hP hR

local notation "O₀" => NormOps.rigidBase L isId

omit [DecidableEq L.Obj] [DecidableEq L.Mor] hL hid hP hR in
/-- The restriction of `P` to the retained set `R` (the source of the degeneracy). -/
abbrev RN (isId : L.Mor → Bool) (P : Zigzag L) (R : Fin P.len → Bool) : Zigzag L :=
  P.restrict (enumR R) (NormOps.rigidBase L isId).inv

theorem core_hU : ∀ h : Fin P.len, (∀ k, enumR R k ≠ h) →
    (O₀).IsUnit (P.fwd h) ∧ (O₀).IsUnit (P.bwd h) := by
  intro h hh
  have hk : R h = false := by
    by_contra hc
    obtain ⟨k, hk⟩ := (mem_range_enumR R h).mpr (by simpa using hc)
    exact hh k hk
  obtain ⟨e1, e2⟩ := (triv_iff_ids hL hP h).mp (hR h hk)
  exact ⟨⟨hP.fwd_ok h, (hid _ (hP.fwd_ok h)).mpr e1⟩, ⟨hP.bwd_ok h, (hid _ (hP.bwd_ok h)).mpr e2⟩⟩

/-- Rigid re-insertion composites are identities, so `P` is constant along each
run of deleted heights. -/
theorem chain_rigid (i : Fin (P.len + 1)) :
    chain P (enumR R) (O₀).inv i = L.id (P.reg i) ∧
      P.reg (rep (enumR R) (regDual (enumR R) i)) = P.reg i := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hU : (O₀).UnitsTrivial := fun f hf => (hid f hf.1).mp hf.2
  have cs := chain_spec hL hO hP (enumR_strictMono R) (core_hU hL isId hid hP R hR) i
  have e := hU _ cs.1
  have t := congrArg L.tgt e
  rw [hL.tgt_id, cs.2.2] at t
  exact ⟨e.trans (by rw [← t]), cs.2.1.symm.trans t.symm⟩

theorem RN_reg (i : Fin (P.len + 1)) : (RN isId P R).reg (regDual (enumR R) i) = P.reg i :=
  (chain_rigid hL isId hid hP R hR i).2

theorem RN_fwd (k : Fin (RN isId P R).len) : (RN isId P R).fwd k = P.fwd (enumR R k) := by
  change L.comp (chain P (enumR R) (O₀).inv (enumR R k).castSucc) (P.fwd (enumR R k)) = _
  rw [(chain_rigid hL isId hid hP R hR _).1, ← hP.fwd_src, hL.id_comp _ (hP.fwd_ok _)]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] hL hid hP hR in
theorem RN_bwd (k : Fin (RN isId P R).len) : (RN isId P R).bwd k = P.bwd (enumR R k) := rfl

theorem pull_obj_eq (p : Pos P.len) :
    (LInt.ofZigzag (RN isId P R)).obj (cR R p) = (LInt.ofZigzag P).obj p := by
  rcases pos_cases p with ⟨i, rfl⟩ | ⟨h, rfl⟩
  · rw [cR_rPos, ofZigzag_obj_rPos, ofZigzag_obj_rPos, RN_reg hL isId hid hP R hR]
  · cases hk : R h
    · rw [cR_sPos_unhit R h hk, ofZigzag_obj_rPos, RN_reg hL isId hid hP R hR]
      have := (hR h hk).1
      rw [ofZigzag_obj_rPos] at this
      exact this
    · obtain ⟨k, rfl⟩ := (mem_range_enumR R _).mpr hk
      rw [cR_sPos_hit, ofZigzag_obj_sPos, ofZigzag_obj_sPos]

theorem pull_cR : LInt.pull (cR R) (LInt.ofZigzag (RN isId P R)) = LInt.ofZigzag P := by
  apply LInt.ext
  · funext p; exact pull_obj_eq hL isId hid hP R hR p
  · funext h
    show (if hh : (cR R (sPos h)).val % 2 = 1 then _ else _) = P.fwd h
    cases hk : R h
    · rw [dif_neg (by rw [cR_sPos_unhit R h hk, rPos_val]; omega), pull_obj_eq hL isId hid hP R hR]
      exact ((hR h hk).2.2.1).symm
    · obtain ⟨k, rfl⟩ := (mem_range_enumR R _).mpr hk
      have e := cR_sPos_hit R k
      rw [dif_pos (by rw [e, sPos_val]; omega)]
      have key : ∀ (q : Pos (RN isId P R).len) (hq : q.val % 2 = 1), q = sPos k →
          (LInt.ofZigzag (RN isId P R)).fwd (sIdx q hq) = P.fwd (enumR R k) := by
        intro q hq hqe
        subst hqe
        rw [sIdx_sPos]
        exact RN_fwd hL isId hid hP R hR k
      exact key _ _ e
  · funext h
    show (if hh : (cR R (sPos h)).val % 2 = 1 then _ else _) = P.bwd h
    cases hk : R h
    · rw [dif_neg (by rw [cR_sPos_unhit R h hk, rPos_val]; omega), pull_obj_eq hL isId hid hP R hR]
      exact ((hR h hk).2.2.2).symm
    · obtain ⟨k, rfl⟩ := (mem_range_enumR R _).mpr hk
      have e := cR_sPos_hit R k
      rw [dif_pos (by rw [e, sPos_val]; omega)]
      have key : ∀ (q : Pos (RN isId P R).len) (hq : q.val % 2 = 1), q = sPos k →
          (LInt.ofZigzag (RN isId P R)).bwd (sIdx q hq) = P.bwd (enumR R k) := by
        intro q hq hqe
        subst hqe
        rw [sIdx_sPos]
        rfl
      exact key _ _ e

/-- **The labelled coarsening retaining `R`**, with target the restriction of `P`
to `R`: the source of the degeneracy that enumerates `R`. -/
def coarseningR : LCoarsening (LInt.ofZigzag P) :=
  ⟨_, cR R, LInt.ofZigzag (RN isId P R), isCoarsening_castBits _ _, pull_cR hL isId hid hP R hR⟩

theorem ret_coarseningR : ret (coarseningR hL isId hid hP R hR).map = R := ret_castBits _ (numRet_enum R)

end Core

/-! ## HRV normalisation in dimension 1 is the coarsening retaining `keep` -/

section Rigid

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f))) {T : Zigzag L} (hT : T.OK)
  {S : List (ZMap L)} (hS : ZSinkOK T S)
include hL hid hT hS

local notation "O₀" => NormOps.rigidBase L isId

theorem keep_false_triv (h : Fin T.len) (hk : (O₀).keep T S h = false) :
    (LInt.ofZigzag ((O₀).P T S)).Triv h := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hP := P_ok hL hO hT hS
  obtain ⟨u1, u2, -⟩ := keep_false hL hO hT hS h hk
  exact (triv_iff_ids hL hP h).mpr ⟨(hid _ u1.1).mp u1.2, (hid _ u2.1).mp u2.2⟩

omit [DecidableEq L.Obj] [DecidableEq L.Mor] hid hS in
/-- In dimension 1 the rigid `P` is `T`. -/
theorem ofZigzag_P_rigid : LInt.ofZigzag ((O₀).P T S) = LInt.ofZigzag T := by
  apply LInt.ext
  · funext p
    rcases pos_cases p with ⟨i, rfl⟩ | ⟨h, rfl⟩
    · rw [ofZigzag_obj_rPos, ofZigzag_obj_rPos]; exact hL.src_id _
    · rw [ofZigzag_obj_sPos, ofZigzag_obj_sPos]; exact hL.src_id _
  · funext h; exact rigid_P_fwd hL isId hT h
  · funext h; exact rigid_P_bwd hL isId hT h

/-- The source of the relative normalisation is the restriction to `keep`. -/
theorem normZ_dom_rigid : ((O₀).normZ T S).dom = RN isId ((O₀).P T S) ((O₀).keep T S) := by
  rw [NormOps.normZ, ZMap.comp_dom]
  rfl

/-- **The HRV relative normal form as a labelled coarsening of `T`**: it retains
exactly `keep`, and its target is the source of `normZ T S`. -/
def hrvCoarsening : LCoarsening (LInt.ofZigzag T) :=
  ⟨_, cR ((O₀).keep T S), LInt.ofZigzag (RN isId ((O₀).P T S) ((O₀).keep T S)),
    isCoarsening_castBits _ _, by
      rw [← ofZigzag_P_rigid hL isId hT (S := S)]
      exact pull_cR hL isId hid (P_ok hL (NormOps.rigidBase_correct hL isId hid) hT hS) _
        (keep_false_triv hL isId hid hT hS)⟩

theorem ret_hrvCoarsening : ret (hrvCoarsening hL isId hid hT hS).map = (O₀).keep T S :=
  ret_castBits _ (numRet_enum _)

theorem hrvCoarsening_tgt : (hrvCoarsening hL isId hid hT hS).tgt.toZigzag = ((O₀).normZ T S).dom := by
  rw [normZ_dom_rigid hL isId hid hT hS]
  exact LInt.toZigzag_ofZigzag _

/-- The rigid retained set: non-trivial or hit by the sink. -/
theorem keep_rigid (h : Fin T.len) :
    (O₀).keep T S h = (nonTriv (LInt.ofZigzag T) h || hitBy S h.val) := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hP := P_ok hL hO hT hS
  have key : (isId (((O₀).P T S).fwd h) && isId (((O₀).P T S).bwd h)) =
      decide ((LInt.ofZigzag ((O₀).P T S)).Triv h) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, triv_iff_ids hL hP h,
      hid _ (hP.fwd_ok h), hid _ (hP.bwd_ok h)]
  unfold NormOps.keep nonTriv
  rw [← ofZigzag_P_rigid hL isId hT (S := S), ← key]
  rfl

end Rigid

/-- **Absolute HRV normalisation is N2's normal form** (dimension 1, lawful labels). -/
theorem normZ_rigid_eq_nf {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L)
    (isId : L.Mor → Bool) (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f)))
    {T : Zigzag L} (hT : T.OK) : ((NormOps.rigidBase L isId).normZ T []).dom = nf T := by
  have hS : ZSinkOK T ([] : List (ZMap L)) := fun _ hf => by cases hf
  have hq : (hrvCoarsening hL isId hid hT hS).IsTerminal := by
    rw [isTerminal_iff, ret_hrvCoarsening]
    funext h
    rw [keep_rigid hL isId hid hT hS]
    simp [hitBy]
  have := (terminal_unique hq (normalize_universal _)).2.2
  rw [hrvCoarsening_tgt] at this
  exact this

instance (P : Type) [Preorder P] [DecidableEq P] : DecidableEq (Level.ofPreorder P).Obj :=
  inferInstanceAs (DecidableEq P)
instance (P : Type) [Preorder P] [DecidableEq P] : DecidableEq (Level.ofPreorder P).Mor :=
  inferInstanceAs (DecidableEq (P × P))

/-- **Agreement with N2 for thin labels**: the absolute HRV normal form of a valid
`P`-labelled 1-diagram is N2's `nf`. -/
theorem absNorm_eq_nf (P : Type) [PartialOrder P] [DecidableEq P] {T : Zigzag (Level.ofPreorder P)}
    (hT : T.OK) : ((absNorm P 1 T : ZMap (Level.ofPreorder P))).dom = nf T :=
  normZ_rigid_eq_nf (Lawful.ofPartialOrder P) _ (thin_isId_iff P) hT

end Diagram.Theory.Normalize.Relative
