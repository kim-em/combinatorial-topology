module

public import Diagram.Theory.Normalize.Relative.AgreeN2

/-!
# Absolute HRV normalisation equals N2's `nf` in dimension 1

Over a lawful level with decidable equality, the absolute (empty-sink) HRV
normal form of a valid 1-diagram is N2's normal form:
`((NormOps.rigidBase L isId).normZ T []).dom = nf T` (`normZ_rigid_eq_nf`), and for
thin labels `(absNorm P 1 T).dom = nf T` (`absNorm_eq_nf`).

Proof: the retained heights agree (`keep_rigid_eq_nonTriv`), so the canonical
coarsening `ofBits (nonTriv T)` lands in positions of the HRV normal form `N`
(`cnt_regDual`: counting retained singulars is the Wraith dual of the retained
enumeration `σ`); labels of `T` are the pull-back of those of `N`, giving a labelled
coarsening `T → N` that retains exactly the non-trivial singulars; it is terminal
by N2's `isTerminal_iff`, so N2's `terminal_unique` identifies `N` with `nf T`.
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

section

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f))) {T : Zigzag L} (hT : T.OK)
include hL hid hT

local notation "O₀" => NormOps.rigidBase L isId

omit [DecidableEq L.Obj] [DecidableEq L.Mor] hL hid hT in
/-- The HRV normal form for the empty sink, before transport along `normZ`. -/
abbrev NN (isId : L.Mor → Bool) (T : Zigzag L) : Zigzag L :=
  ((NormOps.rigidBase L isId).P T []).restrict ((NormOps.rigidBase L isId).σ T [])
    (NormOps.rigidBase L isId).inv

omit hL hid hT in
private theorem nil_sink (T : Zigzag L) : ZSinkOK T ([] : List (ZMap L)) := fun _ hf => by cases hf

/-- Rigid re-insertion composites are identities, so `P` is constant along each
run of deleted heights. -/
theorem chain_rigid (i : Fin (T.len + 1)) :
    chain ((O₀).P T []) ((O₀).σ T []) (O₀).inv i = L.id (((O₀).P T []).reg i) ∧
      ((O₀).P T []).reg (rep ((O₀).σ T []) (regDual ((O₀).σ T []) i)) = ((O₀).P T []).reg i := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hU : (O₀).UnitsTrivial := fun f hf => (hid f hf.1).mp hf.2
  have cs := chain_spec hL hO (P_ok hL hO hT (nil_sink T)) σ_strictMono
    (ins_hid hL hO hT (nil_sink T)) i
  have e := hU _ cs.1
  have t := congrArg L.tgt e
  rw [hL.tgt_id, cs.2.2] at t
  exact ⟨e.trans (by rw [← t]), cs.2.1.symm.trans t.symm⟩

theorem nonTriv_eq_keep (h : Fin T.len) : nonTriv (LInt.ofZigzag T) h = (O₀).keep T [] h :=
  (keep_rigid_eq_nonTriv hL isId hid hT h).symm

/-- Counting retained singulars is the Wraith dual of the retained enumeration. -/
theorem cnt_regDual (n : ℕ) (hn : n ≤ T.len) :
    cnt (ext (nonTriv (LInt.ofZigzag T))) (2 * n) =
      2 * (regDual ((O₀).σ T []) (⟨n, by omega⟩ : Fin (T.len + 1))).val := by
  have hσ : StrictMono ((O₀).σ T []) := σ_strictMono
  induction n with
  | zero =>
    rw [show (⟨0, by omega⟩ : Fin (T.len + 1)) = 0 from rfl, regDual_zero]; rfl
  | succ n ih =>
    have hn' : n < T.len := by omega
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, cnt_two_mul, ih (by omega)]
    have e1 : (⟨n, by omega⟩ : Fin (T.len + 1)) = (⟨n, hn'⟩ : Fin T.len).castSucc := rfl
    have e2 : (⟨n + 1, by omega⟩ : Fin (T.len + 1)) = (⟨n, hn'⟩ : Fin T.len).succ := rfl
    have hext : ext (nonTriv (LInt.ofZigzag T)) n = nonTriv (LInt.ofZigzag T) ⟨n, hn'⟩ := by
      simp [ext, hn']
    rw [e1, e2, hext, nonTriv_eq_keep hL isId hid hT]
    cases hk : (O₀).keep T [] ⟨n, hn'⟩
    · have hh : ∀ k, (O₀).σ T [] k ≠ ⟨n, hn'⟩ := fun k hk' =>
        absurd ((mem_range_σ _).mp ⟨k, hk'⟩) (by rw [hk]; decide)
      rw [regDual_unhit hσ.monotone _ hh]; simp
    · obtain ⟨k, hk'⟩ := (mem_range_σ _).mpr hk
      rw [← hk', regDual_castSucc_hit hσ, regDual_succ_hit hσ]
      simp only [Fin.val_castSucc, Fin.val_succ, ite_true]; omega

theorem cnt_regDual' (i : Fin (T.len + 1)) :
    cnt (ext (nonTriv (LInt.ofZigzag T))) (2 * i.val) = 2 * (regDual ((O₀).σ T []) i).val :=
  cnt_regDual hL isId hid hT i.val (by omega)

theorem numRet_eq : numRet (nonTriv (LInt.ofZigzag T)) = (NN isId T).len := by
  unfold numRet
  rw [cnt_regDual hL isId hid hT T.len le_rfl,
    show (⟨T.len, by omega⟩ : Fin (T.len + 1)) = Fin.last _ from rfl, regDual_last]
  simp only [Fin.val_last]
  show 2 * (NN isId T).len / 2 = (NN isId T).len
  omega

/-! ### The labelled coarsening `T → N` -/

/-- The coarsening map. -/
abbrev cN : Pos T.len → Pos (NN isId T).len :=
  castBits (nonTriv (LInt.ofZigzag T)) (numRet_eq hL isId hid hT)

theorem cN_rPos (i : Fin (T.len + 1)) :
    cN hL isId hid hT (rPos i) = rPos (regDual ((O₀).σ T []) i) :=
  Fin.ext (by rw [castBits_val, rPos_val, cnt_regDual' hL isId hid hT, rPos_val])

theorem cN_sPos_hit (k : Fin (NN isId T).len) :
    cN hL isId hid hT (sPos ((O₀).σ T [] k)) = sPos k := by
  have hσ : StrictMono ((O₀).σ T []) := σ_strictMono
  apply Fin.ext
  have hc := cnt_regDual' hL isId hid hT (((O₀).σ T [] k).castSucc)
  simp only [Fin.val_castSucc] at hc
  rw [castBits_val, sPos_val, cnt_odd, hc, regDual_castSucc_hit hσ]
  have hk : (O₀).keep T [] ((O₀).σ T [] k) = true := (mem_range_σ _).mp ⟨k, rfl⟩
  have hext : ext (nonTriv (LInt.ofZigzag T)) ((O₀).σ T [] k).val = true := by
    simp only [ext, ((O₀).σ T [] k).isLt, dite_true]
    rw [nonTriv_eq_keep hL isId hid hT]; exact hk
  rw [hext]; simp

theorem cN_sPos_unhit (h : Fin T.len) (hk : (O₀).keep T [] h = false) :
    cN hL isId hid hT (sPos h) = rPos (regDual ((O₀).σ T []) h.castSucc) := by
  apply Fin.ext
  have hc := cnt_regDual' hL isId hid hT h.castSucc
  simp only [Fin.val_castSucc] at hc
  rw [castBits_val, sPos_val, cnt_odd, hc]
  have hext : ext (nonTriv (LInt.ofZigzag T)) h.val = false := by
    simp only [ext, h.isLt, dite_true]
    rw [nonTriv_eq_keep hL isId hid hT]; exact hk
  rw [hext]; simp

theorem triv_of_unhit (h : Fin T.len) (hk : (O₀).keep T [] h = false) :
    (LInt.ofZigzag T).Triv h := by
  rw [← nonTriv_eq_keep hL isId hid hT] at hk
  exact nonTriv_eq_false.mp hk

/-- The regular slices of `N` are those of `T` at the representative heights. -/
theorem N_reg (i : Fin (T.len + 1)) :
    (NN isId T).reg (regDual ((O₀).σ T []) i) = T.reg i := by
  change ((O₀).P T []).reg (rep ((O₀).σ T []) (regDual ((O₀).σ T []) i)) = T.reg i
  rw [(chain_rigid hL isId hid hT i).2]
  exact hL.src_id _

theorem NN_fwd (k : Fin (NN isId T).len) : (NN isId T).fwd k = T.fwd ((O₀).σ T [] k) := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hP := P_ok hL hO hT (nil_sink T)
  change L.comp (chain ((O₀).P T []) ((O₀).σ T []) (O₀).inv ((O₀).σ T [] k).castSucc)
    (((O₀).P T []).fwd ((O₀).σ T [] k)) = _
  rw [(chain_rigid hL isId hid hT _).1, ← hP.fwd_src, hL.id_comp _ (hP.fwd_ok _)]
  exact rigid_P_fwd hL isId hT _

theorem NN_bwd (k : Fin (NN isId T).len) : (NN isId T).bwd k = T.bwd ((O₀).σ T [] k) :=
  rigid_P_bwd hL isId hT _

theorem pull_obj_eq (p : Pos T.len) :
    (LInt.ofZigzag (NN isId T)).obj (cN hL isId hid hT p) = (LInt.ofZigzag T).obj p := by
  rcases pos_cases p with ⟨i, rfl⟩ | ⟨h, rfl⟩
  · rw [cN_rPos, ofZigzag_obj_rPos, ofZigzag_obj_rPos, N_reg hL isId hid hT]
  · cases hk : (O₀).keep T [] h
    · rw [cN_sPos_unhit hL isId hid hT h hk, ofZigzag_obj_rPos, N_reg hL isId hid hT]
      have := (triv_of_unhit hL isId hid hT h hk).1
      rw [ofZigzag_obj_rPos] at this
      exact this
    · obtain ⟨k, rfl⟩ := (mem_range_σ _).mpr hk
      rw [cN_sPos_hit, ofZigzag_obj_sPos, ofZigzag_obj_sPos]
      exact hL.src_id _

theorem pull_cN : LInt.pull (cN hL isId hid hT) (LInt.ofZigzag (NN isId T)) = LInt.ofZigzag T := by
  have hc := isCoarsening_castBits (nonTriv (LInt.ofZigzag T)) (numRet_eq hL isId hid hT)
  apply LInt.ext
  · funext p; exact pull_obj_eq hL isId hid hT p
  · funext h
    show (if hh : (cN hL isId hid hT (sPos h)).val % 2 = 1 then _ else _) = T.fwd h
    cases hk : (O₀).keep T [] h
    · rw [dif_neg (by rw [cN_sPos_unhit hL isId hid hT h hk, rPos_val]; omega),
        pull_obj_eq hL isId hid hT]
      exact ((triv_of_unhit hL isId hid hT h hk).2.2.1).symm
    · obtain ⟨k, rfl⟩ := (mem_range_σ _).mpr hk
      have e := cN_sPos_hit hL isId hid hT k
      rw [dif_pos (by rw [e, sPos_val]; omega)]
      have key : ∀ (q : Pos (NN isId T).len) (hq : q.val % 2 = 1), q = sPos k →
          (LInt.ofZigzag (NN isId T)).fwd (sIdx q hq) = T.fwd ((O₀).σ T [] k) := by
        intro q hq hqe
        subst hqe
        rw [sIdx_sPos]
        exact NN_fwd hL isId hid hT k
      exact key _ _ e
  · funext h
    show (if hh : (cN hL isId hid hT (sPos h)).val % 2 = 1 then _ else _) = T.bwd h
    cases hk : (O₀).keep T [] h
    · rw [dif_neg (by rw [cN_sPos_unhit hL isId hid hT h hk, rPos_val]; omega),
        pull_obj_eq hL isId hid hT]
      exact ((triv_of_unhit hL isId hid hT h hk).2.2.2).symm
    · obtain ⟨k, rfl⟩ := (mem_range_σ _).mpr hk
      have e := cN_sPos_hit hL isId hid hT k
      rw [dif_pos (by rw [e, sPos_val]; omega)]
      have key : ∀ (q : Pos (NN isId T).len) (hq : q.val % 2 = 1), q = sPos k →
          (LInt.ofZigzag (NN isId T)).bwd (sIdx q hq) = T.bwd ((O₀).σ T [] k) := by
        intro q hq hqe
        subst hqe
        rw [sIdx_sPos]
        exact NN_bwd hL isId hid hT k
      exact key _ _ e

/-- **Absolute HRV normalisation is N2's normal form** (dimension 1, lawful labels). -/
theorem normZ_rigid_eq_nf : ((O₀).normZ T []).dom = nf T := by
  rw [NormOps.normZ, ZMap.comp_dom]
  let q : LCoarsening (LInt.ofZigzag T) :=
    ⟨_, cN hL isId hid hT, LInt.ofZigzag (NN isId T),
      isCoarsening_castBits _ _, pull_cN hL isId hid hT⟩
  have hq : q.IsTerminal := (isTerminal_iff q).mpr (ret_castBits _ (numRet_eq hL isId hid hT))
  have := (terminal_unique hq (normalize_universal _)).2.2
  rw [LInt.toZigzag_ofZigzag] at this
  exact this

end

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
