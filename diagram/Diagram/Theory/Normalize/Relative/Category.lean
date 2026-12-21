module

public import Diagram.Theory.Normalize.Relative.Lawful
public import Diagram.Theory.Normalize.Relative.Iso

/-!
# `L.zz` is lawful when `L` is

The substantial part is `comp_ok`: the composite of valid dense zigzag maps is
valid.  The HRV commutativity conditions of `f ≫ g` are obtained by walking along
a fibre of `g` across the regular heights of the middle zigzag over which `f` has
empty fibres ("chains"), alternating `f`'s empty-fibre triangles with `g`'s inner
triangles.  Relative rigidity of `L.zz` (`zz_rigid_of`) uses that a monotone
bijection `Fin n → Fin n` is the identity.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level}

section CompOK

variable (hL : Lawful L) {X Y Z : Zigzag L}
  {F : Fin X.len → Fin Y.len} {Fr : Fin (Y.len + 1) → Fin (X.len + 1)}
  {Fs : Fin X.len → L.Mor} {Frc : Fin (Y.len + 1) → L.Mor}
  {G : Fin Y.len → Fin Z.len} {Gr : Fin (Z.len + 1) → Fin (Y.len + 1)}
  {Gs : Fin Y.len → L.Mor} {Grc : Fin (Z.len + 1) → L.Mor}
  (hf : (ZMap.mk X Y F Fr Fs Frc).OK) (hg : (ZMap.mk Y Z G Gr Gs Grc).OK)

include hL hf hg

set_option linter.unusedSectionVars false

/-- Cross an empty `f`-fibre at `a`, keeping the `g`-singular component. -/
theorem chain_cross (a : Fin Y.len) (ha : Fr a.castSucc = Fr a.succ) :
    L.comp (Frc a.castSucc) (L.comp (Y.fwd a) (Gs a)) =
      L.comp (Frc a.succ) (L.comp (Y.bwd a) (Gs a)) := by
  have hY : Y.OK := hf.cod_ok
  have e := hf.empty a ha
  dsimp only at e
  rw [← hL.assoc _ _ _ (hf.regC_ok _) (hY.fwd_ok a) (hg.singC_ok a) (by rw [hf.regC_tgt, hY.fwd_src])
      (by rw [hY.fwd_tgt, hg.singC_src]), e,
    hL.assoc _ _ _ (hf.regC_ok _) (hY.bwd_ok a) (hg.singC_ok a) (by rw [hf.regC_tgt, hY.bwd_src])
      (by rw [hY.bwd_tgt, hg.singC_src])]

theorem g_inner (a b : Fin Y.len) (hab : b.val = a.val + 1) (hG : G a = G b) :
    L.comp (Y.bwd a) (Gs a) = L.comp (Y.fwd b) (Gs b) := hg.inner a b hab hG

theorem succ_eq_castSucc (a b : Fin Y.len) (hab : b.val = a.val + 1) : a.succ = b.castSucc :=
  Fin.ext (by simp [hab])

theorem chain_fwd_step (a b : Fin Y.len) (hab : b.val = a.val + 1) (hG : G a = G b)
    (ha : Fr a.castSucc = Fr a.succ) :
    L.comp (Frc a.castSucc) (L.comp (Y.fwd a) (Gs a)) =
      L.comp (Frc b.castSucc) (L.comp (Y.fwd b) (Gs b)) := by
  rw [chain_cross hL hf hg a ha, g_inner hL hf hg a b hab hG, succ_eq_castSucc hL hf hg a b hab]

theorem chain_bwd_step (a b : Fin Y.len) (hab : b.val = a.val + 1) (hG : G a = G b)
    (hb : Fr b.castSucc = Fr b.succ) :
    L.comp (Frc a.succ) (L.comp (Y.bwd a) (Gs a)) =
      L.comp (Frc b.succ) (L.comp (Y.bwd b) (Gs b)) := by
  rw [g_inner hL hf hg a b hab hG, succ_eq_castSucc hL hf hg a b hab, chain_cross hL hf hg b hb]

theorem G_mono : Monotone G := hg.mono

theorem chain_fwd (a b : Fin Y.len) (hab : a ≤ b) (hG : G a = G b)
    (hc : ∀ y : Fin Y.len, a ≤ y → y < b → Fr y.castSucc = Fr y.succ) :
    L.comp (Frc a.castSucc) (L.comp (Y.fwd a) (Gs a)) =
      L.comp (Frc b.castSucc) (L.comp (Y.fwd b) (Gs b)) := by
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by have : a.val ≤ b.val := hab; omega⟩
  induction d generalizing a with
  | zero => obtain rfl : a = b := Fin.ext (by omega); rfl
  | succ d ih =>
    have hb : a.val + 1 < Y.len := by omega
    let a' : Fin Y.len := ⟨a.val + 1, hb⟩
    have h1 : a ≤ a' := Fin.le_def.mpr (by show a.val ≤ a.val + 1; omega)
    have h2 : a' ≤ b := Fin.le_def.mpr (by show a.val + 1 ≤ b.val; omega)
    have h3 : a < a' := Fin.lt_def.mpr (by show a.val < a.val + 1; omega)
    have hGa : G a = G a' := le_antisymm (hg.mono h1) (hG ▸ hg.mono h2)
    rw [chain_fwd_step hL hf hg a a' rfl hGa (hc a le_rfl (Fin.lt_def.mpr (by omega)))]
    exact ih a' h2 (hGa ▸ hG) (fun y hy hy' => hc y (le_trans h1 hy) hy') (by show b.val = a.val + 1 + d; omega)

theorem chain_bwd (a b : Fin Y.len) (hab : a ≤ b) (hG : G a = G b)
    (hc : ∀ y : Fin Y.len, a < y → y ≤ b → Fr y.castSucc = Fr y.succ) :
    L.comp (Frc a.succ) (L.comp (Y.bwd a) (Gs a)) =
      L.comp (Frc b.succ) (L.comp (Y.bwd b) (Gs b)) := by
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by have : a.val ≤ b.val := hab; omega⟩
  induction d generalizing a with
  | zero => obtain rfl : a = b := Fin.ext (by omega); rfl
  | succ d ih =>
    have hb : a.val + 1 < Y.len := by omega
    let a' : Fin Y.len := ⟨a.val + 1, hb⟩
    have h1 : a ≤ a' := Fin.le_def.mpr (by show a.val ≤ a.val + 1; omega)
    have h2 : a' ≤ b := Fin.le_def.mpr (by show a.val + 1 ≤ b.val; omega)
    have h3 : a < a' := Fin.lt_def.mpr (by show a.val < a.val + 1; omega)
    have hGa : G a = G a' := le_antisymm (hg.mono h1) (hG ▸ hg.mono h2)
    rw [chain_bwd_step hL hf hg a a' rfl hGa (hc a' h3 h2)]
    exact ih a' h2 (hGa ▸ hG) (fun y hy hy' => hc y (lt_trans h3 hy) hy')
      (by show b.val = a.val + 1 + d; omega)

/-- `Fr` is constant on an interval with equal endpoint values. -/
theorem Fr_const (lo hi : Fin (Y.len + 1)) (h : Fr lo = Fr hi) (y : Fin Y.len)
    (h1 : lo ≤ y.castSucc) (h2 : y.succ ≤ hi) : Fr y.castSucc = Fr y.succ := by
  have hFr : Fr = regDual F := hf.reg_eq
  have hm : Monotone Fr := hFr ▸ regDual_mono F
  have e1 := hm h1
  have e2 := hm (Fin.castSucc_le_succ y)
  have e3 := hm h2
  exact le_antisymm e2 (e3.trans (h ▸ e1))


/-- Restated validity facts in clean (projection-free) form. -/
theorem ok_facts :
    Monotone F ∧ Fr = regDual F ∧ Monotone G ∧ Gr = regDual G := ⟨hf.mono, hf.reg_eq, hg.mono, hg.reg_eq⟩

theorem ltF (x : Fin X.len) (y : Fin (Y.len + 1)) : x.val < (Fr y).val ↔ (F x).val < y.val := by
  have hFr : Fr = regDual F := hf.reg_eq
  rw [hFr]; exact lt_regDual_iff hf.mono x y

theorem ltG (y : Fin Y.len) (z : Fin (Z.len + 1)) : y.val < (Gr z).val ↔ (G y).val < z.val := by
  have hGr : Gr = regDual G := hg.reg_eq
  rw [hGr]; exact lt_regDual_iff hg.mono y z

theorem Fr_eq (y : Fin (Y.len + 1)) (p : Fin (X.len + 1))
    (h : ∀ x : Fin X.len, x.val < p.val ↔ (F x).val < y.val) : Fr y = p := by
  have hFr : Fr = regDual F := hf.reg_eq
  rw [hFr]; exact regDual_ext hf.mono y p h

set_option hygiene false in
/-- Discharge typing side conditions `L.tgt a = L.src b`. -/
local macro "ty" : tactic => `(tactic| (simp only [Fst, Fss, Frt, Frs, Gst, Gss, Grt, Grs, Xft, Xfs, Xbt, Xbs,
  Yft, Yfs, Ybt, Ybs, Zft, Zfs, Zbt, Zbs]; done))

set_option hygiene false in
local macro "facts" : tactic => `(tactic| (
  have hX : X.OK := hf.dom_ok
  have hY : Y.OK := hf.cod_ok
  have hZ : Z.OK := hg.cod_ok
  have Fst : ∀ j, L.tgt (Fs j) = Y.sing (F j) := hf.singC_tgt
  have Fss : ∀ j, L.src (Fs j) = X.sing j := hf.singC_src
  have Frt : ∀ y, L.tgt (Frc y) = Y.reg y := hf.regC_tgt
  have Frs : ∀ y, L.src (Frc y) = X.reg (Fr y) := hf.regC_src
  have Gst : ∀ j, L.tgt (Gs j) = Z.sing (G j) := hg.singC_tgt
  have Gss : ∀ j, L.src (Gs j) = Y.sing j := hg.singC_src
  have Grt : ∀ y, L.tgt (Grc y) = Z.reg y := hg.regC_tgt
  have Grs : ∀ y, L.src (Grc y) = Y.reg (Gr y) := hg.regC_src
  have Fso : ∀ j, L.MorOK (Fs j) := hf.singC_ok
  have Fro : ∀ j, L.MorOK (Frc j) := hf.regC_ok
  have Gso : ∀ j, L.MorOK (Gs j) := hg.singC_ok
  have Gro : ∀ j, L.MorOK (Grc j) := hg.regC_ok
  have Xft := hX.fwd_tgt
  have Xfs := hX.fwd_src
  have Xbt := hX.bwd_tgt
  have Xbs := hX.bwd_src
  have Yft := hY.fwd_tgt
  have Yfs := hY.fwd_src
  have Ybt := hY.bwd_tgt
  have Ybs := hY.bwd_src
  have Zft := hZ.fwd_tgt
  have Zfs := hZ.fwd_src
  have Zbt := hZ.bwd_tgt
  have Zbs := hZ.bwd_src))

theorem comp_left (i : Fin Z.len) (j : Fin X.len) (h1 : Fr (Gr i.castSucc) = j.castSucc)
    (h2 : G (F j) = i) :
    L.comp (X.fwd j) (L.comp (Fs j) (Gs (F j))) =
      L.comp (L.comp (Frc (Gr i.castSucc)) (Grc i.castSucc)) (Z.fwd i) := by
  facts
  have hlF : ∀ x : Fin X.len, x.val < j.val ↔ (F x).val < (Gr i.castSucc).val := by
    intro x; have := ltF hL hf hg x (Gr i.castSucc); rw [h1] at this; simpa using this
  have hlG : ∀ y : Fin Y.len, y.val < (Gr i.castSucc).val ↔ (G y).val < i.val := by
    intro y; have := ltG hL hf hg y i.castSucc; simpa using this
  have hmb : (Gr i.castSucc).val ≤ (F j).val := by
    by_contra hc
    have := (hlG (F j)).mp (by omega)
    rw [h2] at this; omega
  let a : Fin Y.len := ⟨(Gr i.castSucc).val, by have := (F j).isLt; omega⟩
  have hab : a ≤ F j := Fin.le_def.mpr hmb
  have hGa : G a = i := by
    apply le_antisymm (h2 ▸ hg.mono hab)
    have := (hlG a).not.mp (by simp [a])
    exact Fin.le_def.mpr (by omega)
  have hacs : Gr i.castSucc = a.castSucc := Fin.ext rfl
  have hgl := hg.left i a hacs hGa
  dsimp only at hgl
  have hFb : Fr (F j).castSucc = j.castSucc := by
    apply Fr_eq hL hf hg
    intro x
    simp only [Fin.val_castSucc]
    constructor
    · intro hx; have := (hlF x).mp hx; omega
    · intro hx; by_contra hc
      have : (F j).val ≤ (F x).val := hf.mono (Fin.le_def.mpr (by omega))
      omega
  have hfl := hf.left (F j) j hFb rfl
  dsimp only at hfl
  have hch := chain_fwd hL hf hg a (F j) hab (hGa.trans h2.symm) (fun y hy hy' =>
    Fr_const hL hf hg (Gr i.castSucc) (F j).castSucc (h1.trans hFb.symm) y
      (by rw [hacs]; exact Fin.castSucc_le_castSucc_iff.mpr hy)
      (Fin.le_def.mpr (by simp; exact Fin.lt_def.mp hy')))
  rw [← hL.assoc _ _ _ (hX.fwd_ok j) (Fso j) (Gso _) (by ty) (by ty), hfl,
    hL.assoc _ _ _ (Fro _) (hY.fwd_ok _) (Gso _) (by ty) (by ty), ← hch, hacs, hgl,
    ← hacs, hL.assoc _ _ _ (Fro _) (Gro _) (hZ.fwd_ok _) (by ty) (by ty)]

theorem comp_right (i : Fin Z.len) (j : Fin X.len) (h1 : Fr (Gr i.succ) = j.succ)
    (h2 : G (F j) = i) :
    L.comp (X.bwd j) (L.comp (Fs j) (Gs (F j))) =
      L.comp (L.comp (Frc (Gr i.succ)) (Grc i.succ)) (Z.bwd i) := by
  facts
  have hlF : ∀ x : Fin X.len, x.val < j.val + 1 ↔ (F x).val < (Gr i.succ).val := by
    intro x; have := ltF hL hf hg x (Gr i.succ); rw [h1] at this; simpa using this
  have hlG : ∀ y : Fin Y.len, y.val < (Gr i.succ).val ↔ (G y).val < i.val + 1 := by
    intro y; have := ltG hL hf hg y i.succ; simpa using this
  have hbm : (F j).val < (Gr i.succ).val := (hlG (F j)).mpr (by rw [h2]; omega)
  let e : Fin Y.len := ⟨(Gr i.succ).val - 1, by have := (Gr i.succ).isLt; omega⟩
  have hbe : F j ≤ e := Fin.le_def.mpr (by show (F j).val ≤ (Gr i.succ).val - 1; omega)
  have hGe : G e = i := by
    apply le_antisymm _ (h2 ▸ hg.mono hbe)
    have := (hlG e).mp (by show (Gr i.succ).val - 1 < (Gr i.succ).val; omega)
    exact Fin.le_def.mpr (by omega)
  have hes : Gr i.succ = e.succ := Fin.ext (by simp [e]; omega)
  have hgr := hg.right i e hes hGe
  dsimp only at hgr
  have hFb : Fr (F j).succ = j.succ := by
    apply Fr_eq hL hf hg
    intro x
    simp only [Fin.val_succ]
    constructor
    · intro hx
      have : (F x).val ≤ (F j).val := hf.mono (Fin.le_def.mpr (by omega))
      omega
    · intro hx; exact (hlF x).mpr (by omega)
  have hfr := hf.right (F j) j hFb rfl
  dsimp only at hfr
  have hch := chain_bwd hL hf hg (F j) e hbe (h2.trans hGe.symm) (fun y hy hy' =>
    Fr_const hL hf hg (F j).succ (Gr i.succ) (hFb.trans h1.symm) y
      (Fin.le_def.mpr (by simp; exact Fin.lt_def.mp hy))
      (by rw [hes]; exact Fin.succ_le_succ_iff.mpr hy'))
  rw [← hL.assoc _ _ _ (hX.bwd_ok j) (Fso j) (Gso _) (by ty) (by ty), hfr,
    hL.assoc _ _ _ (Fro _) (hY.bwd_ok _) (Gso _) (by ty) (by ty), hch, hgr,
    ← hes, hL.assoc _ _ _ (Fro _) (Gro _) (hZ.bwd_ok _) (by ty) (by ty)]

theorem comp_inner (j j' : Fin X.len) (hjj : j'.val = j.val + 1) (hG : G (F j) = G (F j')) :
    L.comp (X.bwd j) (L.comp (Fs j) (Gs (F j))) =
      L.comp (X.fwd j') (L.comp (Fs j') (Gs (F j'))) := by
  facts
  by_cases hFF : F j = F j'
  · have hfi := hf.inner j j' hjj hFF
    dsimp only at hfi
    rw [← hL.assoc _ _ _ (hX.bwd_ok j) (Fso j) (Gso _) (by ty) (by ty), hfi,
      hL.assoc _ _ _ (hX.fwd_ok _) (Fso _) (Gso _) (by ty) (by rw [Fst, Gss, hFF]), hFF]
  · have hle : F j ≤ F j' := hf.mono (Fin.le_def.mpr (by omega))
    have hlt : (F j).val < (F j').val := lt_of_le_of_ne hle (fun e => hFF (Fin.ext e))
    have hFb : Fr (F j).succ = j.succ := by
      apply Fr_eq hL hf hg
      intro x
      simp only [Fin.val_succ]
      constructor
      · intro hx
        have : (F x).val ≤ (F j).val := hf.mono (Fin.le_def.mpr (by omega))
        omega
      · intro hx; by_contra hc
        have : (F j').val ≤ (F x).val := hf.mono (Fin.le_def.mpr (by omega))
        omega
    have hFb' : Fr (F j').castSucc = j'.castSucc := by
      apply Fr_eq hL hf hg
      intro x
      simp only [Fin.val_castSucc]
      constructor
      · intro hx
        have : (F x).val ≤ (F j).val := hf.mono (Fin.le_def.mpr (by omega))
        omega
      · intro hx; by_contra hc
        have : (F j').val ≤ (F x).val := hf.mono (Fin.le_def.mpr (by omega))
        omega
    let c : Fin Y.len := ⟨(F j).val + 1, by have := (F j').isLt; omega⟩
    have hcb : c ≤ F j' := Fin.le_def.mpr (by show (F j).val + 1 ≤ (F j').val; omega)
    have hbc : F j ≤ c := Fin.le_def.mpr (by show (F j).val ≤ (F j).val + 1; omega)
    have hGc : G (F j) = G c := le_antisymm (hg.mono hbc) (hG ▸ hg.mono hcb)
    have hgi := hg.inner (F j) c rfl hGc
    dsimp only at hgi
    have hfr := hf.right (F j) j hFb rfl
    dsimp only at hfr
    have hfl := hf.left (F j') j' hFb' rfl
    dsimp only at hfl
    have hsc : (F j).succ = c.castSucc := Fin.ext rfl
    have hch := chain_fwd hL hf hg c (F j') hcb (hGc.symm.trans hG) (fun y hy hy' =>
      Fr_const hL hf hg c.castSucc (F j').castSucc
        (by rw [← hsc, hFb, hFb']; exact Fin.ext (by simp; omega)) y
        (Fin.castSucc_le_castSucc_iff.mpr hy)
        (Fin.le_def.mpr (by simp; exact Fin.lt_def.mp hy')))
    rw [← hL.assoc _ _ _ (hX.bwd_ok j) (Fso j) (Gso _) (by ty) (by ty), hfr,
      hL.assoc _ _ _ (Fro _) (hY.bwd_ok _) (Gso _) (by ty) (by ty), hgi, hsc, hch,
      ← hL.assoc _ _ _ (Fro _) (hY.fwd_ok _) (Gso _) (by ty) (by ty), ← hfl,
      hL.assoc _ _ _ (hX.fwd_ok _) (Fso _) (Gso _) (by ty) (by ty)]

theorem comp_empty (i : Fin Z.len) (h : Fr (Gr i.castSucc) = Fr (Gr i.succ)) :
    L.comp (L.comp (Frc (Gr i.castSucc)) (Grc i.castSucc)) (Z.fwd i) =
      L.comp (L.comp (Frc (Gr i.succ)) (Grc i.succ)) (Z.bwd i) := by
  facts
  by_cases hm : Gr i.castSucc = Gr i.succ
  · have hge := hg.empty i hm
    dsimp only at hge
    rw [hL.assoc _ _ _ (Fro _) (Gro _) (hZ.fwd_ok _) (by ty) (by ty), hge,
      hL.assoc _ _ _ (Fro _) (Gro _) (hZ.bwd_ok _) (by ty) (by ty), hm]
  · have hGr : Gr = regDual G := hg.reg_eq
    have hmono : Gr i.castSucc ≤ Gr i.succ := hGr ▸ regDual_mono G (Fin.castSucc_le_succ i)
    have hlt : (Gr i.castSucc).val < (Gr i.succ).val :=
      lt_of_le_of_ne (Fin.le_def.mp hmono) (fun e => hm (Fin.ext e))
    have hlG : ∀ y : Fin Y.len, y.val < (Gr i.castSucc).val ↔ (G y).val < i.val := by
      intro y; have := ltG hL hf hg y i.castSucc; simpa using this
    have hlG' : ∀ y : Fin Y.len, y.val < (Gr i.succ).val ↔ (G y).val < i.val + 1 := by
      intro y; have := ltG hL hf hg y i.succ; simpa using this
    let a : Fin Y.len := ⟨(Gr i.castSucc).val, by have := (Gr i.succ).isLt; omega⟩
    let e : Fin Y.len := ⟨(Gr i.succ).val - 1, by have := (Gr i.succ).isLt; omega⟩
    have hae : a ≤ e := Fin.le_def.mpr (by show (Gr i.castSucc).val ≤ (Gr i.succ).val - 1; omega)
    have hGa : G a = i := by
      have h1 := (hlG a).not.mp (by simp [a])
      have h2 := (hlG' a).mp (by show (Gr i.castSucc).val < (Gr i.succ).val; omega)
      exact Fin.ext (by omega)
    have hGe : G e = i := by
      have h1 := (hlG e).not.mp (by show ¬ ((Gr i.succ).val - 1 < (Gr i.castSucc).val); omega)
      have h2 := (hlG' e).mp (by show (Gr i.succ).val - 1 < (Gr i.succ).val; omega)
      exact Fin.ext (by omega)
    have hacs : Gr i.castSucc = a.castSucc := Fin.ext rfl
    have hes : Gr i.succ = e.succ := Fin.ext (by simp [e]; omega)
    have hgl := hg.left i a hacs hGa
    dsimp only at hgl
    have hgr := hg.right i e hes hGe
    dsimp only at hgr
    have hcr := chain_cross hL hf hg a (Fr_const hL hf hg _ _ h a (by rw [hacs])
      (Fin.le_def.mpr (by show (Gr i.castSucc).val + 1 ≤ (Gr i.succ).val; omega)))
    have hch := chain_bwd hL hf hg a e hae (hGa.trans hGe.symm) (fun y hy hy' =>
      Fr_const hL hf hg _ _ h y (Fin.le_def.mpr (by simp; have := Fin.lt_def.mp hy; simp [a] at this; omega))
        (by rw [hes]; exact Fin.succ_le_succ_iff.mpr hy'))
    rw [hL.assoc _ _ _ (Fro _) (Gro _) (hZ.fwd_ok _) (by ty) (by ty), ← hgl, hacs, hcr, hch, hgr,
      ← hes, hL.assoc _ _ _ (Fro _) (Gro _) (hZ.bwd_ok _) (by ty) (by ty)]

end CompOK

end Diagram.Theory.Normalize.Relative

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level}

theorem zz_comp_ok (hL : Lawful L) (f g : ZMap L) (hf : f.OK) (hg : g.OK) (h : f.cod = g.dom) :
    (ZMap.comp f g).OK := by
  obtain ⟨X, Y, F, Fr, Fs, Frc⟩ := f
  obtain ⟨Y', Z, G, Gr, Gs, Grc⟩ := g
  simp only at h; subst h
  rw [ZMap.comp_mk]
  have hX : X.OK := hf.dom_ok
  have hFr : Fr = regDual F := hf.reg_eq
  have hGr : Gr = regDual G := hg.reg_eq
  exact
  { dom_ok := hf.dom_ok
    cod_ok := hg.cod_ok
    mono := hg.mono.comp hf.mono
    reg_eq := by
      funext i
      change Fr (Gr i) = regDual (fun j => G (F j)) i
      rw [regDual_comp hg.mono F i, hFr, hGr]
    singC_ok := fun j => hL.comp_ok _ _ (hf.singC_ok j) (hg.singC_ok _)
      (by rw [hf.singC_tgt, hg.singC_src])
    regC_ok := fun i => hL.comp_ok _ _ (hf.regC_ok _) (hg.regC_ok i)
      (by rw [hf.regC_tgt, hg.regC_src])
    singC_src := fun j => by
      rw [hL.src_comp _ _ (by rw [hf.singC_tgt, hg.singC_src]), hf.singC_src]
    singC_tgt := fun j => by
      rw [hL.tgt_comp _ _ (by rw [hf.singC_tgt, hg.singC_src]), hg.singC_tgt]
    regC_src := fun i => by
      rw [hL.src_comp _ _ (by rw [hf.regC_tgt, hg.regC_src]), hf.regC_src]
    regC_tgt := fun i => by
      rw [hL.tgt_comp _ _ (by rw [hf.regC_tgt, hg.regC_src]), hg.regC_tgt]
    left := fun i j h1 h2 => comp_left hL hf hg i j h1 h2
    right := fun i j h1 h2 => comp_right hL hf hg i j h1 h2
    inner := fun j j' h1 h2 => comp_inner hL hf hg j j' h1 h2
    empty := fun i h => comp_empty hL hf hg i h }

theorem le_of_strictMono {n m : ℕ} {F : Fin n → Fin m} (hF : StrictMono F) :
    ∀ j : Fin n, j.val ≤ (F j).val := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := ih (by omega)
    simp only at this
    have h2 : F ⟨k, by omega⟩ < F ⟨k + 1, hk⟩ := hF (Fin.mk_lt_mk.mpr (by omega))
    have := Fin.lt_def.mp h2
    simp only at this ⊢
    omega

/-- A valid map whose singular map is the identity on values and whose components
are identities is the identity map. -/
theorem eq_id_of_comps (hL : Lawful L) (f : ZMap L) (hf : f.OK) (hlen : f.dom.len = f.cod.len)
    (hs : ∀ j, (f.sing j).val = j.val)
    (hsc : ∀ j, f.singC j = L.id (L.src (f.singC j)))
    (hrc : ∀ i, f.regC i = L.id (L.src (f.regC i))) : f = ZMap.id f.dom := by
  obtain ⟨X, Y, F, Fr, Fs, Frc⟩ := f
  simp only at hlen hs hsc hrc ⊢
  have hX : X.OK := hf.dom_ok
  have hY : Y.OK := hf.cod_ok
  have hFr : Fr = regDual F := hf.reg_eq
  have hFm : Monotone F := hf.mono
  have hFr_val : ∀ i, (Fr i).val = i.val := by
    intro i
    rw [hFr]
    apply (regDual_eq_iff hFm i i.val (by have := i.isLt; omega)).mpr
    intro k; rw [hs k]
  have hF_surj : ∀ y : Fin Y.len, F (Fin.cast hlen.symm y) = y := fun y => Fin.ext (by rw [hs]; simp)
  have hreg : ∀ i, Y.reg i = X.reg (Fr i) := by
    intro i
    have e1 := hf.regC_tgt i
    have e2 := hf.regC_src i
    dsimp only at e1 e2
    rw [← e1, hrc i, hL.tgt_id, e2]
  have hsing : ∀ j, Y.sing (F j) = X.sing j := by
    intro j
    have e1 := hf.singC_tgt j
    have e2 := hf.singC_src j
    dsimp only at e1 e2
    rw [← e1, hsc j, hL.tgt_id, e2]
  have hFs : ∀ j, Fs j = L.id (X.sing j) := fun j => by
    have e2 := hf.singC_src j; dsimp only at e2; rw [hsc j, e2]
  have hFrc : ∀ i, Frc i = L.id (X.reg (Fr i)) := fun i => by
    have e2 := hf.regC_src i; dsimp only at e2; rw [hrc i, e2]
  have hfwd : ∀ j, Y.fwd (F j) = X.fwd j := by
    intro j
    have hl := hf.left (F j) j (Fin.ext (by simp [hFr_val, hs])) rfl
    dsimp only at hl
    rw [hFs, hFrc, ← hX.fwd_tgt j, hL.comp_id _ (hX.fwd_ok j)] at hl
    rw [hl, ← hreg, ← hY.fwd_src (F j), hL.id_comp _ (hY.fwd_ok _)]
  have hbwd : ∀ j, Y.bwd (F j) = X.bwd j := by
    intro j
    have hl := hf.right (F j) j (Fin.ext (by simp [hFr_val, hs])) rfl
    dsimp only at hl
    rw [hFs, hFrc, ← hX.bwd_tgt j, hL.comp_id _ (hX.bwd_ok j)] at hl
    rw [hl, ← hreg, ← hY.bwd_src (F j), hL.id_comp _ (hY.bwd_ok _)]
  have hYX : Y = X := by
    refine Zigzag.ext' hlen.symm (fun i => ?_) (fun y => ?_) (fun y => ?_) (fun y => ?_)
    · rw [hreg]; congr 1; exact Fin.ext (by simp [hFr_val])
    · have := hsing (Fin.cast hlen.symm y); rw [hF_surj] at this; exact this
    · have := hfwd (Fin.cast hlen.symm y); rw [hF_surj] at this; exact this
    · have := hbwd (Fin.cast hlen.symm y); rw [hF_surj] at this; exact this
  subst hYX
  rw [ZMap.id_eq]
  have hF : F = fun j => j := funext fun j => Fin.ext (hs j)
  have hFr' : Fr = fun i => i := funext fun i => Fin.ext (hFr_val i)
  congr
  · funext j; exact hFs j
  · funext i; rw [hFrc i, hFr']

/-- Mutually inverse maps in `L.zz`: the singular map is the identity and the
components are mutually inverse; a property `Q` of mutually inverse components
(with components in a class `R`) therefore holds for every component. -/
theorem zz_inv_of (hL : Lawful L) (R Q : L.Mor → Prop)
    (hR : ∀ f g, R f → R g → InvPair L f g → Q f)
    (f g : ZMap L) (hf : f.OK) (hg : g.OK) (hRf : (∀ j, R (f.singC j)) ∧ ∀ i, R (f.regC i))
    (hRg : (∀ j, R (g.singC j)) ∧ ∀ i, R (g.regC i)) (h1 : f.cod = g.dom)
    (h2 : g.cod = f.dom) (e1 : ZMap.comp f g = ZMap.id f.dom) (e2 : ZMap.comp g f = ZMap.id g.dom) :
    f.dom.len = f.cod.len ∧ (∀ j, (f.sing j).val = j.val) ∧ (∀ j, Q (f.singC j)) ∧
      ∀ i, Q (f.regC i) := by
  obtain ⟨X, Y, F, Fr, Fs, Frc⟩ := f
  obtain ⟨Y', X', G, Gr, Gs, Grc⟩ := g
  simp only at h1 h2; subst h1
  have h2' := h2.symm; subst h2'
  rw [ZMap.comp_mk, ZMap.id_eq] at e1 e2
  simp only [ZMap.mk.injEq, heq_eq_eq, true_and] at e1 e2
  obtain ⟨es1, er1, esc1, erc1⟩ := e1
  obtain ⟨es2, er2, esc2, erc2⟩ := e2
  have hGF : ∀ j, G (F j) = j := congrFun es1
  have hFG : ∀ y, F (G y) = y := congrFun es2
  have hGrFr : ∀ y, Gr (Fr y) = y := congrFun er2
  have hFm : Monotone F := hf.mono
  have hGm : Monotone G := hg.mono
  have hF : StrictMono F := hFm.strictMono_of_injective
    (fun a b (e : F a = F b) => by rw [← hGF a, ← hGF b, e])
  have hG : StrictMono G := hGm.strictMono_of_injective
    (fun a b (e : G a = G b) => by rw [← hFG a, ← hFG b, e])
  have hs : ∀ j, (F j).val = j.val := fun j => by
    have a1 := le_of_strictMono hF j
    have a2 := le_of_strictMono hG (F j)
    rw [hGF] at a2; omega
  have hlen : X.len = Y.len := by
    apply le_antisymm
    · rcases Nat.eq_zero_or_pos X.len with h | h
      · omega
      · have := hs ⟨X.len - 1, by omega⟩; have := (F ⟨X.len - 1, by omega⟩).isLt; simp at *; omega
    · rcases Nat.eq_zero_or_pos Y.len with h | h
      · omega
      · have a1 := le_of_strictMono hG ⟨Y.len - 1, by omega⟩
        have := (G ⟨Y.len - 1, by omega⟩).isLt; simp at *; omega
  refine ⟨hlen, hs, ?_, ?_⟩
  · intro j
    have c1 := congrFun esc1 j
    have c2 := congrFun esc2 (F j)
    rw [hGF] at c2
    exact hR (Fs j) (Gs (F j)) (hRf.1 j) (hRg.1 _) ⟨hf.singC_ok j, hg.singC_ok _,
      (by rw [hf.singC_tgt, hg.singC_src]),
      (by rw [hg.singC_tgt, hf.singC_src]; change X.sing (G (F j)) = X.sing j; rw [hGF]),
      (by rw [c1, hf.singC_src]), (by rw [c2, hg.singC_src])⟩
  · intro y
    have c1 := congrFun erc1 (Fr y)
    have c2 := congrFun erc2 y
    rw [hGrFr] at c1
    exact hR (Frc y) (Grc (Fr y)) (hRf.2 y) (hRg.2 _) ⟨hf.regC_ok y, hg.regC_ok _,
      (by rw [hf.regC_tgt, hg.regC_src]; change Y.reg y = Y.reg (Gr (Fr y)); rw [hGrFr]),
      (by rw [hg.regC_tgt, hf.regC_src]),
      (by rw [c1, hf.regC_src]), (by rw [c2, hg.regC_src]; change _ = L.id (Y.reg (Gr (Fr y))); rw [hGrFr])⟩

/-- **`L.zz` is lawful when `L` is.** -/
theorem Lawful.zz (hL : Lawful L) : Lawful L.zz where
  src_id _ := rfl
  tgt_id _ := rfl
  id_ok X hX := zz_id_ok hL X hX
  src_ok _ hf := hf.dom_ok
  tgt_ok _ hf := hf.cod_ok
  src_comp f g _ := ZMap.comp_dom f g
  tgt_comp f g h := ZMap.comp_cod f g h
  comp_ok f g hf hg h := zz_comp_ok hL f g hf hg h
  id_comp f hf := zz_id_comp hL f hf
  comp_id f hf := zz_comp_id hL f hf
  assoc f g h hf hg hh h1 h2 := zz_assoc hL f g h hf hg hh h1 h2

/-- Every iterate of a lawful level is lawful. -/
theorem Lawful.iter (hL : Lawful L) : ∀ n, Lawful (L.iter n)
  | 0 => hL
  | n + 1 => (Lawful.iter hL n).zz

/-- Thin labels: a partial order is a lawful level. -/
theorem Lawful.ofPartialOrder (P : Type) [PartialOrder P] : Lawful (Level.ofPreorder P) where
  src_id _ := rfl
  tgt_id _ := rfl
  id_ok a _ := le_refl (show P from a)
  src_ok _ _ := trivial
  tgt_ok _ _ := trivial
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_ok f g hf hg h := by
    rcases f with ⟨a, b⟩; rcases g with ⟨c, d⟩
    change a ≤ d; change a ≤ b at hf; change c ≤ d at hg; change b = c at h
    exact hf.trans (h ▸ hg)
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ _ _ _ _ := rfl

end Diagram.Theory.Normalize.Relative
