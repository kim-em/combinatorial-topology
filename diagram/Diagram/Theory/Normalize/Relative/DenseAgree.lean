module

public import Diagram.Theory.Normalize.Relative.DenseCmp
public import Diagram.Theory.Normalize.DenseLawful
public import Diagram.Theory.Normalize.Relative.Direction

/-!
# HRV normalisation equals N2's lawful dense normal form in dimension 2

The dimension-2 case of the comparison of HRV normalisation with top-first dense
normalisation, for identity-based degeneracies (`rigidBase`) over a lawful level,
with no hypothesis on `D` beyond validity.

* `hrvP_eq_nfOf`: HRV's parallel stage `(rigidBase L isId).zz.P D []` is, as a dense
  2-diagram, the coarsening of `D` by N2's lawful (unpinned) stage 1,
  `nfOf (normalizeDL D _)`.  Slices, singular and regular maps, and components all agree.
  The slices are `normZ_dom_eq_czOf`, from the retained-set agreement
  `hrv_reg_eq_stage1`/`hrv_sing_eq_stage1` (`Relative/DenseCmp.lean`).  The legs are
  `facZ_leg_eq_coarseMapOf`.
* `normZ_rigid_two_eq_nfFullL`: hence the absolute HRV normal form of a valid dense
  2-diagram is N2's lawful dense normal form `nfFullL`.  HRV's top stage is the
  terminal coarsening of `P` (`normZ_eq_normalizeRel_top`), and N2's stage 2 is the
  terminal coarsening of the base reclassified by stage 1, which is `P`.
* `absNorm_two_eq_nfFullL`: the instance for thin labels, e.g. HRV's `Z²(ℕ)`.

The combinatorial bridge (`sec_eq_of_min`, `rIdx_ofBits_enumR`, `sec_ofBits_sPos`,
`sec_ofBits_rPos`) says that for the coarsening `ofBits R` retaining `R`, N2's section
and retained-index maps are HRV's enumeration `enumR R` and representative heights
`rep`.  The pinned stage 1 `normalizeD` can retain more than this
(`hrv_ne_normalizeD`); that is a property of the pinned encoding, not a difference
between the two normal forms.
-/
@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.Dense LInt

set_option linter.unusedSectionVars false

/-! ## Sections and retained indices of `ofBits R` -/

section Bridge

variable {k m : ℕ}

/-- The section picks the least preimage. -/
theorem sec_eq_of_min {c : Pos k → Pos m} {y : Pos m} {x0 : Pos k} (hc : Function.Surjective c)
    (h0 : c x0 = y) (hmin : ∀ x, x < x0 → c x ≠ y) : sec c y = x0 := by
  have hs := sec_spec hc y
  rcases lt_trichotomy (sec c y) x0 with hlt | heq | hgt
  · exact absurd hs (hmin _ hlt)
  · exact heq
  · exfalso
    have hfind : (List.finRange (2 * k + 1)).find? (fun x => decide (c x = y)) = some (sec c y) := by
      unfold sec
      cases hf : (List.finRange (2 * k + 1)).find? (fun x => decide (c x = y)) with
      | none => exact absurd (List.find?_eq_none.mp hf x0 (List.mem_finRange x0)) (by simp [h0])
      | some z => rfl
    obtain ⟨-, i, hi, hia, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hiv : i = (sec c y).val := by
      have := congrArg Fin.val hia
      simpa using this
    have := hbefore x0.val (by rw [hiv]; exact hgt)
    simp [h0] at this

theorem ofBits_val (R : Fin k → Bool) (p : Pos k) : (ofBits R p).val = (cR R p).val := rfl

/-- The retained index of the `t`-th retained singular is `t`. -/
theorem rIdx_ofBits_enumR (R : Fin k → Bool) (t : Fin ((List.finRange k).filter R).length)
    (h : ret (ofBits R) (enumR R t) = true) : (rIdx (ofBits R) (enumR R t) h).val = t.val := by
  simp only [rIdx, sIdx_val]
  rw [ofBits_val, cR_sPos_hit, sPos_val]
  omega

/-- The section of a coarse singular is the corresponding retained singular. -/
theorem sec_ofBits_sPos (R : Fin k → Bool) (j' : Fin (numRet R)) :
    (sec (ofBits R) (sPos j')).val = (sPos (enumR R (Fin.cast (numRet_enum R) j'))).val := by
  have hc := isCoarsening_ofBits R
  have e : ofBits R (sPos (enumR R (Fin.cast (numRet_enum R) j'))) = sPos j' :=
    Fin.ext (by rw [ofBits_val, cR_sPos_hit]; simp [sPos_val])
  refine congrArg Fin.val (sec_eq_of_min hc.surj e fun x hx hxe => ?_)
  -- the only preimage of an odd position is a singular position, and it is unique
  have hodd : (ofBits R x).val % 2 = 1 := by rw [hxe]; simp [sPos_val]
  have ho := hc.odd_preimage (x := x) hodd
  have hx' : x = sPos (sIdx x ho) := (sPos_sIdx x ho).symm
  have hinj := hc.sing_inj (j := sIdx x ho) (j' := enumR R (Fin.cast (numRet_enum R) j'))
    (ret_iff.mpr (by rw [← hx']; exact hodd)) (by rw [← hx', hxe, e])
  rw [hx', hinj] at hx
  exact lt_irrefl _ hx

/-- The section of a coarse regular is the representative regular height. -/
theorem sec_ofBits_rPos (R : Fin k → Bool) (p : Fin (numRet R + 1)) :
    (sec (ofBits R) (rPos p)).val =
      (rPos (rep (enumR R) (Fin.cast (by rw [numRet_enum]) p))).val := by
  have hc := isCoarsening_ofBits R
  have hσ := enumR_strictMono R
  set p' : Fin (((List.finRange k).filter R).length + 1) := Fin.cast (by rw [numRet_enum]) p
  have e : ofBits R (rPos (rep (enumR R) p')) = rPos p :=
    Fin.ext (by rw [ofBits_val, cR_rPos, regDual_rep hσ, rPos_val, rPos_val]; rfl)
  refine congrArg Fin.val (sec_eq_of_min hc.surj e fun x hx hxe => ?_)
  by_cases hp : p.val = 0
  · have : (rPos (rep (enumR R) p')).val = 0 := by
      have hp0 : p' = 0 := Fin.ext (by simp [p', hp])
      rw [hp0, rep_zero]; rfl
    have := Fin.lt_def.mp hx
    omega
  · -- below the representative lies the singular `enumR R (p' - 1)`, sent to `sPos (p' - 1)`
    have hq : p'.val - 1 < ((List.finRange k).filter R).length := by
      have := p'.isLt; simp [p'] at this ⊢; omega
    set q : Fin ((List.finRange k).filter R).length := ⟨p'.val - 1, hq⟩
    have hrep : rep (enumR R) p' = (enumR R q).succ := by
      have : p' = q.succ := Fin.ext (by simp [q, p']; omega)
      rw [this, rep_succ]
    have hle : x ≤ sPos (enumR R q) := by
      rw [hrep] at hx
      have := Fin.lt_def.mp hx
      rw [Fin.le_def]; simp only [rPos_val, Fin.val_succ, sPos_val] at this ⊢; omega
    have := hc.mono hle
    rw [hxe] at this
    have h2 : (ofBits R (sPos (enumR R q))).val = 2 * q.val + 1 := by
      rw [ofBits_val, cR_sPos_hit, sPos_val]
    have := Fin.le_def.mp this
    rw [h2, rPos_val] at this
    simp [q, p'] at this
    omega

/-- Enumerations of retained sets agreeing on values agree on values. -/
theorem enumR_congr {k k' : ℕ} (hk : k = k') {R : Fin k → Bool} {R' : Fin k' → Bool}
    (hR : ∀ j j', j.val = j'.val → R j = R' j') :
    ((List.finRange k).filter R).length = ((List.finRange k').filter R').length ∧
      ∀ t t', t.val = t'.val → (enumR R t).val = (enumR R' t').val := by
  subst hk
  have : R = R' := funext fun j => hR j j rfl
  subst this
  exact ⟨rfl, fun t t' e => by rw [Fin.ext e]⟩

/-- Representative heights of value-equal maps agree on values. -/
theorem rep_val_congr {n m n' m' : ℕ} (σ : Fin n → Fin m) (σ' : Fin n' → Fin m') (hn : n = n')
    (hσ : ∀ t t', t.val = t'.val → (σ t).val = (σ' t').val) (p : Fin (n + 1)) (p' : Fin (n' + 1))
    (hp : p.val = p'.val) : (rep σ p).val = (rep σ' p').val := by
  unfold rep
  by_cases h0 : p.val = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true (hp ▸ h0))]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false (hp ▸ h0))]
    simp only [Fin.val_succ]
    rw [hσ _ ⟨p'.val - 1, by omega⟩ (by simp [hp])]

end Bridge

/-! ## Components of rigid relative normalisation in dimension 1 -/

section Rigid1

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f)))

local notation "O₀" => NormOps.rigidBase L isId

include hL hid in
/-- The rigid relative normalisation `normZ T S` is the inclusion of the retained
heights `σ`, with identity components. -/
theorem normZ_rigid_comp {T : Zigzag L} (hT : T.OK) {S : List (ZMap L)} (hS : ZSinkOK T S) :
    (∀ k k', k.val = k'.val → (((O₀).normZ T S).sing k).val = ((O₀).σ T S k').val) ∧
    (∀ k k' (j : Fin T.len), k.val = k'.val → ((O₀).σ T S k').val = j.val →
      ((O₀).normZ T S).singC k = L.id (T.sing j)) ∧
    (∀ i (i' : Fin (T.len + 1)), i.val = i'.val → ((O₀).normZ T S).regC i = L.id (T.reg i')) ∧
    ((O₀).normZ T S).dom.len = ((O₀).kept T S).length ∧ ((O₀).normZ T S).cod = T := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hP := P_ok hL hO hT hS
  rw [normZ_eq]
  refine ⟨fun k k' e => ?_, fun k k' j e e' => ?_, fun i i' e => ?_, rfl, rfl⟩
  · have ek : (⟨k.val, k.isLt⟩ : Fin ((O₀).kept T S).length) = k' := Fin.ext e
    rw [← ek]
  · have ek : (⟨k.val, k.isLt⟩ : Fin ((O₀).kept T S).length) = k' := Fin.ext e
    have ej : (O₀).σ T S k = j := by rw [← Fin.ext e']; exact congrArg _ ek
    show L.comp (L.id (L.src (L.id (T.sing ((O₀).σ T S k))))) (L.id (T.sing ((O₀).σ T S k))) = _
    rw [hL.src_id, hL.id_id _ (hT.sing_ok _), ej]
  · have ei : i = i' := Fin.ext e
    subst ei
    have cr := (chain_rigid hL hO (rigidBase_units isId hid) hP ((O₀).keep T S)
      (keep_false_triv' hL hO (rigidBase_units isId hid) hT hS) i).1
    show L.comp (chain ((O₀).P T S) (enumR ((O₀).keep T S)) (O₀).inv i) (L.id (T.reg i)) = _
    rw [cr]
    show L.comp (L.id (L.src (L.id (T.reg i)))) (L.id (T.reg i)) = _
    rw [hL.src_id, hL.id_id _ (hT.reg_ok _)]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
include hL in
/-- Precomposing with a map with identity components. -/
theorem comp_idC (f g : ZMap L) (hg : g.OK) (hc : f.cod = g.dom)
    (hsc : ∀ k (j : Fin g.dom.len), (f.sing k).val = j.val → f.singC k = L.id (g.dom.sing j))
    (hrc : ∀ i (i' : Fin (g.dom.len + 1)), i.val = i'.val → f.regC i = L.id (g.dom.reg i')) :
    (∀ t (t' : Fin f.dom.len), t.val = t'.val →
      ((ZMap.comp f g).sing t).val = singN g (f.sing t').val) ∧
    (∀ t (t' : Fin f.dom.len) (j : Fin g.dom.len), t.val = t'.val → (f.sing t').val = j.val →
      (ZMap.comp f g).singC t = g.singC j) ∧
    (∀ i (i' : Fin (g.cod.len + 1)), i.val = i'.val → (ZMap.comp f g).regC i = g.regC i') := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at hc; subst hc
  rw [ZMap.comp_mk]
  refine ⟨fun t t' e => ?_, fun t t' j e ej => ?_, fun i i' e => ?_⟩
  · obtain rfl : t = t' := Fin.ext e
    exact (singN_val (ZMap.mk Y Z s' r' sc' rc') (s t)).symm
  · obtain rfl : t = t' := Fin.ext e
    obtain rfl : s t = j := Fin.ext ej
    show L.comp (sc t) (sc' (s t)) = sc' (s t)
    rw [show sc t = L.id (Y.sing (s t)) from hsc t (s t) rfl, ← hg.singC_src (s t)]
    exact hL.id_comp _ (hg.singC_ok _)
  · obtain rfl : i = i' := Fin.ext e
    show L.comp (rc (r' i)) (rc' i) = rc' i
    rw [show rc (r' i) = L.id (Y.reg (r' i)) from hrc (r' i) (r' i) rfl, ← hg.regC_src i]
    exact hL.id_comp _ (hg.regC_ok _)

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
/-- `facZ` in the factorable case, for the rigid base (`fac _ f = f`). -/
theorem facZ_rigid_eq (d f : ZMap L) (h : ∀ t : Fin f.dom.len, (d.pre (f.sing t).val).isSome) :
    (O₀).facZ d f =
      { dom := f.dom
        cod := d.dom
        sing := fun t => (d.pre (f.sing t).val).get (h t)
        reg := regDual fun t => (d.pre (f.sing t).val).get (h t)
        singC := fun t => f.singC t
        regC := fun p => f.regCN (rep d.sing p).val } := by
  unfold NormOps.facZ
  exact dite_eq_left_of_eq_true (eq_true h)

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem pre_get (d : ZMap L) (x : ℕ) (h : (d.pre x).isSome) : (d.sing ((d.pre x).get h)).val = x := by
  have hs : d.pre x = some ((d.pre x).get h) := Option.eq_some_of_isSome h
  have := List.find?_some hs
  simpa using this

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem pre_get_eq {d : ZMap L} (hd : Function.Injective d.sing) (k : Fin d.dom.len) {x : ℕ}
    (hx : (d.sing k).val = x) (h : (d.pre x).isSome) : (d.pre x).get h = k := by
  subst hx; simp [pre_sing hd k]

end Rigid1

/-! ## Lawful stage 1 is `ofBits` of the forward closure -/

section Stage1

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] {D : D2 L} (hT : Typed D)

/-- The singulars retained by lawful stage 1 over `p`. -/
abbrev stage1Fam (hT : Typed D) (p : Pos D.len) : Fin ((toTower2 D hT).len p) → Bool :=
  (toTower2 D hT).bundle.closureFam (toTower2 D hT).X p

theorem normalizeDL_map (p : Pos D.len) : ((normalizeDL D hT).fib p).map = ofBits (stage1Fam hT p) :=
  rfl

theorem ret_normalizeDL (p : Pos D.len) : ret ((normalizeDL D hT).fib p).map = stage1Fam hT p :=
  ret_ofBits _

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem sPos_div2 {k : ℕ} (x : Fin k) : (sPos x).val / 2 = x.val := by rw [sPos_val]; omega

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem rPos_div2 {k : ℕ} (x : Fin (k + 1)) : (rPos x).val / 2 = x.val := by rw [rPos_val]; omega

/-- The pulled-back singular of a coarse singular is the corresponding retained one. -/
theorem back_normalizeDL (p : Pos D.len) (j' : Fin ((normalizeDL D hT).fib p).m) :
    ((normalizeDL D hT).back p j').val = (enumR (stage1Fam hT p) (Fin.cast (numRet_enum _) j')).val := by
  show (sec (ofBits (stage1Fam hT p)) (sPos j')).val / 2 = _
  exact (congrArg (· / 2) (sec_ofBits_sPos _ j')).trans (sPos_div2 _)

/-- The retained index of a retained singular enumerates it. -/
theorem enumR_rIdx_normalizeDL (p : Pos D.len) (j : Fin ((toTower2 D hT).len p))
    (hj : ret ((normalizeDL D hT).fib p).map j = true) :
    (enumR (stage1Fam hT p) (Fin.cast (numRet_enum _) (rIdx _ j hj))).val = j.val := by
  have hR : stage1Fam hT p j = true := by rw [← ret_normalizeDL hT p]; exact hj
  obtain ⟨t, rfl⟩ := (mem_range_enumR _ j).mpr hR
  have e := rIdx_ofBits_enumR (stage1Fam hT p) t hj
  have : Fin.cast (numRet_enum (stage1Fam hT p)) (rIdx ((normalizeDL D hT).fib p).map
      (enumR (stage1Fam hT p) t) hj) = t := Fin.ext (by rw [Fin.val_cast]; exact e)
  exact congrArg (fun x => (enumR (stage1Fam hT p) x).val) this

/-- The section of a coarse regular of lawful stage 1 is the representative regular. -/
theorem sec_normalizeDL_rPos (p : Pos D.len) (i : Fin (((normalizeDL D hT).fib p).m + 1)) :
    (sec ((normalizeDL D hT).fib p).map (rPos i)).val / 2 =
      (rep (enumR (stage1Fam hT p)) (Fin.cast (congrArg (· + 1) (numRet_enum _)) i)).val := by
  show (sec (ofBits (stage1Fam hT p)) (rPos i)).val / 2 = _
  exact (congrArg (· / 2) (sec_ofBits_rPos _ i)).trans (rPos_div2 _)

end Stage1

/-- With no retention constraint, N2's relative normal form is the absolute one. -/
theorem normalizeRel_false {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] {k : ℕ} (X : LInt L k)
    (M : Fin k → Bool) (hM : ∀ j, M j = false) :
    (normalizeRel X M).tgt.toZigzag = (normalize X).tgt.toZigzag :=
  (terminal_unique ((isTerminal_iff _).mpr (by
    show ret (ofBits _) = _
    rw [ret_ofBits]; funext j; rw [hM j, Bool.or_false])) (normalize_universal X)).2.2

/-! ## Slices -/

section Slices

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- Coarsenings of equal intervals retaining the same singulars have equal targets. -/
theorem tgt_toZigzag_congr {Z Z' : Zigzag L} (e : Z = Z') (q : LCoarsening (ofZigzag Z))
    (q' : LCoarsening (ofZigzag Z')) (h : ∀ j j', j.val = j'.val → ret q.map j = ret q'.map j') :
    q.tgt.toZigzag = q'.tgt.toZigzag := by
  subst e
  rw [LCoarsening.eq_of_ret q q' (funext fun j => h j j rfl)]

variable (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f)))

local notation "O₀" => NormOps.rigidBase L isId

include hL hid in
/-- An HRV slice retaining what lawful stage 1 retains over `p` is the stage-1 slice. -/
theorem normZ_dom_eq_czOf {D : D2 L} (hT : Typed D) (p : Pos D.len) {Z : Zigzag L} (hZ : Z.OK)
    {S : List (ZMap L)} (hS : ZSinkOK Z S) (e : fib D p = Z)
    (hk : ∀ j j', j.val = j'.val → (O₀).keep Z S j = ret ((normalizeDL D hT).fib p).map j') :
    ((O₀).normZ Z S).dom = czOf (normalizeDL D hT) p := by
  rw [← hrvCoarsening_tgt hL isId hid hZ hS]
  exact tgt_toZigzag_congr e.symm _ ((normalizeDL D hT).fib p) fun j j' ej => by
    rw [ret_hrvCoarsening]; exact hk j j' ej

end Slices

/-! ## Legs -/

section Legs

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f)))

local notation "O₀" => NormOps.rigidBase L isId

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem zsing_congr {Z Z' : Zigzag L} (e : Z = Z') (j : Fin Z.len) (j' : Fin Z'.len)
    (hj : j.val = j'.val) : Z.sing j = Z'.sing j' := by
  subst e; rw [Fin.ext hj]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem zreg_congr {Z Z' : Zigzag L} (e : Z = Z') (i : Fin (Z.len + 1)) (i' : Fin (Z'.len + 1))
    (hi : i.val = i'.val) : Z.reg i = Z'.reg i' := by
  subst e; rw [Fin.ext hi]

/-- Value-level agreement of the enumerations of HRV's and lawful stage 1's retained sets. -/
theorem enum_agree {D : D2 L} (hT : Typed D) (p : Pos D.len) {Z : Zigzag L} {S : List (ZMap L)}
    (e : fib D p = Z)
    (hk : ∀ j j', j.val = j'.val → (O₀).keep Z S j = ret ((normalizeDL D hT).fib p).map j') :
    ((O₀).kept Z S).length = ((List.finRange _).filter (stage1Fam hT p)).length ∧
    ∀ t t', t.val = t'.val → ((O₀).σ Z S t).val = (enumR (stage1Fam hT p) t').val :=
  enumR_congr (congrArg Zigzag.len e).symm fun j j' ej => by
    rw [hk j j' ej, ret_normalizeDL]

include hL hid

/-- **A leg of HRV's parallel stage is the coarse leg of lawful stage 1.**  The HRV
leg `facZ dS (dR ≫ g)` from the regular slice `X` to the singular slice `Y` over the
arrow `a`, given that both slices retain what lawful stage 1 retains. -/
theorem facZ_leg_eq_coarseMapOf {D : D2 L} (hT : Typed D) (a : Fin (2 * D.len)) {X Y : Zigzag L}
    (hX : X.OK) (hY : Y.OK) {SY : List (ZMap L)} (hSY : ZSinkOK Y SY)
    (eX : fib D (arrSrc a) = X) (eY : fib D (arrTgt a) = Y)
    (kX : ∀ j j', j.val = j'.val → (O₀).keep X [] j = ret ((normalizeDL D hT).fib (arrSrc a)).map j')
    (kY : ∀ j j', j.val = j'.val → (O₀).keep Y SY j = ret ((normalizeDL D hT).fib (arrTgt a)).map j')
    {g : ZMap L} (hga : arrMap D a = g) (hg : g.OK) (hmem : ZMap.comp ((O₀).normZ X []) g ∈ SY) :
    (O₀).facZ ((O₀).normZ Y SY) (ZMap.comp ((O₀).normZ X []) g) =
      coarseMapOf (normalizeDL D hT) a := by
  subst hga
  have hS0 : ZSinkOK X ([] : List (ZMap L)) := fun _ hf => by cases hf
  have gd : (arrMap D a).dom = X := (arrMap_dom hT a).trans eX
  have gc : (arrMap D a).cod = Y := (arrMap_cod hT a).trans eY
  obtain ⟨nX1, nX2, nX3, lX, cX⟩ := normZ_rigid_comp hL isId hid hX hS0
  obtain ⟨nY1, -, -, lY, cY⟩ := normZ_rigid_comp hL isId hid hY hSY
  obtain ⟨aX1, aX2⟩ := enum_agree isId hT (arrSrc a) eX kX
  obtain ⟨aY1, aY2⟩ := enum_agree isId hT (arrTgt a) eY kY
  have nXc : ((O₀).normZ X []).cod = (arrMap D a).dom := cX.trans gd.symm
  obtain ⟨cm1, cm2, cm3⟩ := comp_idC hL ((O₀).normZ X []) (arrMap D a) hg nXc
    (fun k j ej => by
      rw [nX2 k (Fin.cast lX k) (Fin.cast (congrArg Zigzag.len gd) j) rfl
        ((nX1 k _ rfl).symm.trans ej)]
      exact congrArg L.id (zsing_congr gd.symm _ _ rfl))
    (fun i i' ei => by
      rw [nX3 i (Fin.cast (congrArg (· + 1) (congrArg Zigzag.len gd)) i') ei]
      exact congrArg L.id (zreg_congr gd.symm _ _ rfl))
  set f := ZMap.comp ((O₀).normZ X []) (arrMap D a) with hf
  set d := (O₀).normZ Y SY with hd
  have fc : f.cod = Y := (ZMap.comp_cod _ _ nXc).trans gc
  have fdom : f.dom = ((O₀).normZ X []).dom := ZMap.comp_dom _ _
  -- every singular height hit by the leg is retained in `Y`, so the leg factors
  have hpre : ∀ t : Fin f.dom.len, (d.pre (f.sing t).val).isSome := by
    intro t
    have hx : (f.sing t).val < Y.len := by
      have := (f.sing t).isLt; have := congrArg Zigzag.len fc; omega
    have hk : (O₀).keep Y SY ⟨_, hx⟩ = true := by
      unfold NormOps.keep
      exact Bool.or_eq_true_iff.mpr (Or.inr (hitBy_iff.mpr ⟨f, hmem, t, rfl⟩))
    obtain ⟨k, hk'⟩ := (mem_range_enumR _ _).mpr hk
    exact pre_isSome ⟨Fin.cast lY.symm k, (nY1 _ k rfl).trans (congrArg Fin.val hk')⟩
  rw [facZ_rigid_eq isId d f hpre]
  have hdX : f.dom = czOf (normalizeDL D hT) (arrSrc a) :=
    fdom.trans (normZ_dom_eq_czOf hL isId hid hT (arrSrc a) hX hS0 eX kX)
  have hdY : d.dom = czOf (normalizeDL D hT) (arrTgt a) :=
    normZ_dom_eq_czOf hL isId hid hT (arrTgt a) hY hSY eY kY
  have L1 : f.dom.len = ((O₀).normZ X []).dom.len := congrArg Zigzag.len fdom
  have nS := numRet_enum (stage1Fam hT (arrSrc a))
  have nT := numRet_enum (stage1Fam hT (arrTgt a))
  -- the HRV source singular `j` is lawful stage 1's retained singular `back j`
  have hback : ∀ (j : Fin f.dom.len) (j'' : Fin ((normalizeDL D hT).fib (arrSrc a)).m),
      j.val = j''.val → (((O₀).normZ X []).sing (Fin.cast L1 j)).val =
        ((normalizeDL D hT).back (arrSrc a) j'').val := fun j j'' e => by
    refine (nX1 _ (Fin.cast (L1.trans lX) j) rfl).trans (Eq.trans ?_
      (back_normalizeDL hT (arrSrc a) j'').symm)
    exact aX2 _ _ (by simp only [Fin.val_cast]; exact e)
  -- the singular maps agree: both send `j` to the index of its image among the retained
  have hsing : ∀ (j : Fin f.dom.len) (j'' : Fin ((normalizeDL D hT).fib (arrSrc a)).m),
      j.val = j''.val →
      ((d.pre (f.sing j).val).get (hpre j)).val = ((normalizeDL D hT).coarseSing a j'').val := by
    intro j j'' e
    have hJ := (normalizeDL D hT).closed a _ ((normalizeDL D hT).ret_back _ j'')
    have eJ : ((toTower2 D hT).bundle.sing a ((normalizeDL D hT).back _ j'')).val = (f.sing j).val := by
      refine Eq.trans ?_ (cm1 j (Fin.cast L1 j) rfl).symm
      refine Eq.trans ?_ (congrArg (singN (arrMap D a)) (hback j j'' e).symm)
      exact (singN_val (arrMap D a) _).symm
    have e3 := enumR_rIdx_normalizeDL hT (arrTgt a) _ hJ
    have e4 := pre_get d _ (hpre j)
    have e5 := nY1 ((d.pre (f.sing j).val).get (hpre j))
      (Fin.cast lY ((d.pre (f.sing j).val).get (hpre j))) rfl
    have e6 := aY2 (Fin.cast lY ((d.pre (f.sing j).val).get (hpre j)))
      (Fin.cast (lY.trans aY1) ((d.pre (f.sing j).val).get (hpre j))) rfl
    have inj := (enumR_strictMono (stage1Fam hT (arrTgt a))).injective
      (Fin.ext (e3.trans (eJ.trans (e4.symm.trans (e5.trans e6)))))
    have := congrArg Fin.val inj
    simp only [Fin.val_cast] at this
    exact this.symm
  refine ZMap.ext' hdX hdY (fun j => ?_) (fun i => ?_) (fun j => ?_) (fun i => ?_)
  · exact hsing j _ rfl
  · exact regDual_val_congr _ _ (congrArg Zigzag.len hdX) (fun j => hsing j _ rfl) _ _ rfl
  · -- singular components
    show (f.singC j) = (arrMap D a).singC (Fin.cast _ ((normalizeDL D hT).back _ _))
    refine cm2 j (Fin.cast L1 j) _ rfl ((hback j _ rfl).trans rfl)
  · -- regular components: both read the leg at the representative regular height
    show f.regC _ = (arrMap D a).regC _
    refine cm3 _ _ ?_
    have hmin : min (rep d.sing i).val f.cod.len = (rep d.sing i).val := Nat.min_eq_left (by
      have := (rep d.sing i).isLt; have := congrArg Zigzag.len cY; have := congrArg Zigzag.len fc
      omega)
    refine hmin.trans (Eq.trans ?_ (sec_normalizeDL_rPos hT (arrTgt a) _).symm)
    exact rep_val_congr _ _ (lY.trans aY1) (fun t t' et =>
      (nY1 t (Fin.cast lY t) rfl).trans (aY2 _ t' (by simp only [Fin.val_cast]; exact et))) _ _ rfl

end Legs

/-! ## HRV's parallel stage is lawful stage 1 -/

section Agree

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f))) {D : D2 L} (hD : D.OK)
include hL hid hD

local notation "O₀" => NormOps.rigidBase L isId

/-- **HRV's parallel stage is N2's lawful stage 1** (dimension 2, identity-based
degeneracies, lawful labels): the zigzag `P` of normalised slices of a valid dense
2-diagram `D` is the coarsening of `D` by `normalizeDL`, slices, singular and regular
maps and components included. -/
theorem hrvP_eq_nfOf : (O₀).zz.P D [] = nfOf (normalizeDL D (Typed.of_ok hD)) := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hS0 : ∀ (X : Zigzag L), ZSinkOK X ([] : List (ZMap L)) := fun _ _ hf => by cases hf
  have hS : ∀ h, ZSinkOK (singZ D h) (sSinkZ isId D h) := fun h =>
    sSink_ok hL.zz (hO.zz hL) hD (fun _ hf => by cases hf) h
  have kR : ∀ (i : Fin (D.len + 1)) (p : Pos D.len) (hp : p = rPos i) j j', j.val = j'.val →
      (O₀).keep (regZ D i) [] j = ret ((normalizeDL D (Typed.of_ok hD)).fib p).map j' :=
    fun i p hp j j' e => (hrv_reg_eq_stage1 hL isId hid hD i j _ (by simp only [Fin.val_cast]; exact e)).trans
      (fam_cast (normalizeDL D (Typed.of_ok hD)).ret hp j').symm
  have kS : ∀ (h : Fin D.len) (p : Pos D.len) (hp : p = sPos h) j j', j.val = j'.val →
      (O₀).keep (singZ D h) (sSinkZ isId D h) j = ret ((normalizeDL D (Typed.of_ok hD)).fib p).map j' :=
    fun h p hp j j' e => (hrv_sing_eq_stage1 hL isId hid hD h j _ (by simp only [Fin.val_cast]; exact e)).trans
      (fam_cast (normalizeDL D (Typed.of_ok hD)).ret hp j').symm
  refine Zigzag.ext' rfl (fun i => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · exact normZ_dom_eq_czOf hL isId hid (Typed.of_ok hD) (rPos i) (hD.reg_ok i) (hS0 _) (dense_fib_rPos D i)
      (kR i _ rfl)
  · exact normZ_dom_eq_czOf hL isId hid (Typed.of_ok hD) (sPos h) (hD.sing_ok h) (hS h) (dense_fib_sPos D h)
      (kS h _ rfl)
  · exact facZ_leg_eq_coarseMapOf hL isId hid (Typed.of_ok hD) (fwdA h) (hD.reg_ok _) (hD.sing_ok h) (hS h)
      ((congrArg (fib D) (arrSrc_fwd' h)).trans (dense_fib_rPos D h.castSucc))
      ((congrArg (fib D) (arrTgt_fwd' h)).trans (dense_fib_sPos D h))
      (kR h.castSucc _ (arrSrc_fwd' h)) (kS h _ (arrTgt_fwd' h))
      (dense_arrMap_fwd D h) (hD.fwd_ok h) List.mem_cons_self
  · exact facZ_leg_eq_coarseMapOf hL isId hid (Typed.of_ok hD) (bwdA h) (hD.reg_ok _) (hD.sing_ok h) (hS h)
      ((congrArg (fib D) (arrSrc_bwd' h)).trans (dense_fib_rPos D h.succ))
      ((congrArg (fib D) (arrTgt_bwd' h)).trans (dense_fib_sPos D h))
      (kR h.succ _ (arrSrc_bwd' h)) (kS h _ (arrTgt_bwd' h))
      (dense_arrMap_bwd D h) (hD.bwd_ok h) (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **The absolute HRV normal form of a valid dense 2-diagram is N2's lawful dense
normal form** (identity-based degeneracies, lawful labels).  HRV's top stage is the
terminal coarsening of `P` (`normZ_eq_normalizeRel_top`; the empty sink imposes no
retention), N2's stage 2 is the terminal coarsening of the base reclassified by lawful
stage 1, and the two bases agree (`hrvP_eq_nfOf`). -/
theorem normZ_rigid_two_eq_nfFullL :
    ((O₀).zz.normZ D []).dom = nfFullL D (Typed.of_ok hD) := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hS : ZSinkOK (L := L.zz) D ([] : List (ZMap L.zz)) := fun _ hf => by cases hf
  refine (normZ_eq_normalizeRel_top hL.zz (hO.zz hL) ((rigidBase_units isId hid).zz hL) hD hS).trans
    ((normalizeRel_false _ _ fun _ => rfl).trans ?_)
  exact congrArg (fun Z => (normalize (LInt.ofZigzag Z)).tgt.toZigzag) (hrvP_eq_nfOf hL isId hid hD)

end Agree

/-- **Agreement with N2 for thin labels, dimension 2**: the absolute HRV normal form of
a valid `P`-labelled dense 2-diagram (HRV's `Z²(ℕ)` for `P = ℕ`) is N2's lawful dense
normal form `nfFullL`. -/
theorem absNorm_two_eq_nfFullL (P : Type) [PartialOrder P] [DecidableEq P]
    {D : D2 (Level.ofPreorder P)} (hD : D.OK) :
    ((absNorm P 2 D : ZMap ((Level.ofPreorder P).iter 1))).dom = nfFullL D (Typed.of_ok hD) :=
  normZ_rigid_two_eq_nfFullL (Lawful.ofPartialOrder P) _ (thin_isId_iff P) hD

/-- On the separating diagram `sepD`, lawful stage 1 deletes the singular that the
pinned stage 1 keeps (`hrv_ne_normalizeD`), as HRV does. -/
theorem normalizeDL_sepD :
    (normalizeDL sepD (Typed.of_ok sepD_ok)).ret (rPos 0) ⟨0, by decide⟩ = false :=
  (hrv_reg_eq_stage1 (Lawful.ofPartialOrder ℕ) _ (thin_isId_iff ℕ) sepD_ok 0 ⟨0, by decide⟩
    ⟨0, by decide⟩ rfl).symm.trans hrv_ne_normalizeD.1

end Diagram.Theory.Normalize.Relative
