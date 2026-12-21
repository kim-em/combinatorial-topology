module

public import Diagram.Typing.UnitDel

/-!
# Diagram.Typing.UnitDelM — deleting weak units along a globular map

Let `F : A → B` be a valid globular map of dense 1-diagrams of the label level whose regular
points in `B` are 0-cells. Then a height of `A` over a weak unit of `B` is a weak unit, with
identity component (`fibre_unit`). So `F` restricts to the non-unit heights:
`unitDelM F : unitDel A → unitDel B` (`unitDelM_ok`), and re-inserting units commutes with it
(`unitDelM_nat`).

The HRV conditions of `unitDelM F` come from those of `F` by chaining through the deleted units
(`chain`, `left_run`, `right_run`). A fibre of `unitDelM F` is empty when the fibre of `F` is
made of weak units only (an absorbed strand); then the two legs of the target cospan agree
(`absorbed`).
-/

@[expose] public section

namespace Diagram.Typing.UnitDel

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable {sig : Signature}

/-- A valid morphism of the label level into a 0-cell is an identity. -/
theorem eq_id_of_dim0 {f : LMor} (hf : (labLevel sig).MorOK f) (h : f.2.2.gen.dim = 0) :
    f = (labLevel sig).id f.1 ∧ f.1 = f.2.2 := by
  obtain ⟨a, l, b⟩ := f
  by_cases he : a = b
  · subst he
    have : l = none := ((morOK_id (sig := sig) (f := (a, l, a)) rfl).mp hf).1
    subst this; exact ⟨rfl, rfl⟩
  · obtain ⟨-, -, k, -⟩ := (stepOK_iff' sig).mp ((morOK_step (sig := sig) (f := (a, l, b)) he).mp hf)
    simp only at h k
    rcases k with k | ⟨d, -⟩
    · obtain ⟨hb, -, -, -, hd⟩ := isCancel_iff.mp k
      rw [hb] at h; simp only at h; omega
    · omega

section Fibre

variable {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular)

include hG in
/-- The regular components of a globular map are identities. -/
theorem lc_regC (p : Fin (F.cod.len + 1)) (x : LMor) : lcomp sig (F.regC p) x = x := by
  rw [show F.regC p = (labLevel sig).id _ from (hG p).2]; exact lc_idl _ x

/-- A unit of the domain absorbs nothing: its leg composites are its component. -/
theorem unit_fwd {j : Fin F.dom.len} (hu : IsUnitH F.dom j) :
    lcomp sig (F.dom.fwd j) (F.singC j) = F.singC j := by
  rw [hu.1]; exact lc_idl _ _

theorem unit_bwd {j : Fin F.dom.len} (hu : IsUnitH F.dom j) :
    lcomp sig (F.dom.bwd j) (F.singC j) = F.singC j := by
  rw [hu.2]; exact lc_idl _ _

include hF

theorem inner' (j j' : Fin F.dom.len) (h : j'.val = j.val + 1) (e : F.sing j = F.sing j') :
    lcomp sig (F.dom.bwd j) (F.singC j) = lcomp sig (F.dom.fwd j') (F.singC j') :=
  hF.inner j j' h e

theorem left' (i : Fin F.cod.len) (j : Fin F.dom.len) (h : F.reg i.castSucc = j.castSucc)
    (e : F.sing j = i) :
    lcomp sig (F.dom.fwd j) (F.singC j) = lcomp sig (F.regC i.castSucc) (F.cod.fwd i) :=
  hF.left i j h e

theorem right' (i : Fin F.cod.len) (j : Fin F.dom.len) (h : F.reg i.succ = j.succ)
    (e : F.sing j = i) :
    lcomp sig (F.dom.bwd j) (F.singC j) = lcomp sig (F.regC i.succ) (F.cod.bwd i) :=
  hF.right i j h e

theorem empty' (i : Fin F.cod.len) (h : F.reg i.castSucc = F.reg i.succ) :
    lcomp sig (F.regC i.castSucc) (F.cod.fwd i) = lcomp sig (F.regC i.succ) (F.cod.bwd i) :=
  hF.empty i h

/-- **Over a weak unit, only weak units.** -/
theorem fibre_unit (hD : ∀ i, (F.cod.reg i).gen.dim = 0) (j : Fin F.dom.len)
    (hu : IsUnitH F.cod (F.sing j)) :
    IsUnitH F.dom j ∧ F.singC j = (labLevel sig).id (F.dom.sing j) := by
  have hb : (F.cod.sing (F.sing j)).gen.dim = 0 := by
    rw [← hF.cod_ok.fwd_tgt, hu.1]; exact hD _
  obtain ⟨e1, e2⟩ := eq_id_of_dim0 (hF.singC_ok j) (by
    have e : (F.singC j).2.2 = F.cod.sing (F.sing j) := hF.singC_tgt j
    rw [e]; exact hb)
  have hs : F.dom.sing j = F.cod.sing (F.sing j) := by
    rw [← hF.singC_src, ← hF.singC_tgt]; exact e2
  have hs0 : (F.dom.sing j).gen.dim = 0 := by rw [hs]; exact hb
  obtain ⟨f1, -⟩ := eq_id_of_dim0 (hF.dom_ok.fwd_ok j)
    (by
      have e : (F.dom.fwd j).2.2 = F.dom.sing j := hF.dom_ok.fwd_tgt j
      rw [e]; exact hs0)
  obtain ⟨b1, -⟩ := eq_id_of_dim0 (hF.dom_ok.bwd_ok j)
    (by
      have e : (F.dom.bwd j).2.2 = F.dom.sing j := hF.dom_ok.bwd_tgt j
      rw [e]; exact hs0)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [f1]; exact congrArg _ (hF.dom_ok.fwd_src j)
  · rw [b1]; exact congrArg _ (hF.dom_ok.bwd_src j)
  · rw [e1]; exact congrArg _ (hF.singC_src j)

/-- Heights between two heights of one fibre lie in that fibre. -/
theorem sing_between {j t j' : Fin F.dom.len} (h1 : j ≤ t) (h2 : t ≤ j')
    (he : F.sing j = F.sing j') : F.sing t = F.sing j :=
  le_antisymm (he ▸ hF.mono h2) (hF.mono h1)

/-- **Chaining `inner` through weak units.** -/
theorem chain : ∀ (n j : ℕ) (hj : j + n + 1 < F.dom.len),
    F.sing ⟨j, by omega⟩ = F.sing ⟨j + n + 1, hj⟩ →
    (∀ t (ht : t < F.dom.len), j < t → t < j + n + 1 → IsUnitH F.dom ⟨t, ht⟩) →
    lcomp sig (F.dom.bwd ⟨j, by omega⟩) (F.singC ⟨j, by omega⟩) =
      lcomp sig (F.dom.fwd ⟨j + n + 1, hj⟩) (F.singC ⟨j + n + 1, hj⟩)
  | 0, j, hj, he, _ => inner' hF _ _ rfl he
  | n + 1, j, hj, he, hu => by
    have hs : F.sing ⟨j, by omega⟩ = F.sing ⟨j + 1, by omega⟩ :=
      (sing_between hF (t := ⟨j + 1, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
        (Fin.mk_le_mk.mpr (by omega)) he).symm
    have hu1 := hu (j + 1) (by omega) (by omega) (by omega)
    rw [inner' hF _ _ rfl hs, unit_fwd hu1, ← unit_bwd hu1]
    have := chain n (j + 1) (by omega) (hs.symm.trans (by rw [he]; congr 1; ext; simp; omega))
      (fun t ht h1 h2 => hu t ht (by omega) (by omega))
    rw [this]; congr 3 <;> omega

include hG

/-- **The first non-unit of a fibre**: its forward composite is the target's forward leg. -/
theorem left_run (h : Fin F.cod.len) (j : Fin F.dom.len) (hj : F.sing j = h)
    (hu : ∀ t, t < j → F.sing t = h → IsUnitH F.dom t) :
    lcomp sig (F.dom.fwd j) (F.singC j) = F.cod.fwd h := by
  have hlt : ∀ t : Fin F.dom.len, t.val < (F.reg h.castSucc).val ↔ (F.sing t).val < h.val :=
    fun t => by rw [hF.reg_eq]; exact lt_regDual_iff hF.mono t h.castSucc
  obtain ⟨j₀, hj₀⟩ : ∃ n, (F.reg h.castSucc).val = n := ⟨_, rfl⟩
  rw [hj₀] at hlt
  have hle : j₀ ≤ j.val := by
    by_contra hc
    have := (hlt j).mp (by omega)
    rw [hj] at this; omega
  rcases Nat.eq_or_lt_of_le hle with e | e
  · rw [left' hF h j (Fin.ext (by rw [Fin.val_castSucc, hj₀, e])) hj, lc_regC hG]
  · let J₀ : Fin F.dom.len := ⟨j₀, by omega⟩
    have hs : F.sing J₀ = h := by
      have a := (hlt J₀).not.mp (by simp [J₀])
      have b : F.sing J₀ ≤ F.sing j := hF.mono (Fin.mk_le_mk.mpr (by omega))
      rw [hj] at b
      exact le_antisymm b (Fin.le_def.mpr (by omega))
    have hu0 := hu J₀ (Fin.mk_lt_mk.mpr e) hs
    have l0 := left' hF h J₀ (Fin.ext (by rw [Fin.val_castSucc, hj₀])) hs
    rw [lc_regC hG, unit_fwd hu0] at l0
    rw [← l0, ← unit_bwd hu0]
    have := chain hF (j.val - j₀ - 1) j₀ (by omega)
      (hs.trans (hj.symm.trans (congrArg F.sing (Fin.ext (by simp; omega)))))
      (fun t ht h1 h2 => hu ⟨t, ht⟩ (Fin.mk_lt_mk.mpr (by omega))
        ((sing_between hF (t := ⟨t, ht⟩) (j := J₀) (j' := j) (Fin.mk_le_mk.mpr (by omega))
          (Fin.mk_le_mk.mpr (by omega)) (hs.trans hj.symm)).trans hs))
    rw [this]; congr 3 <;> first | omega | (ext; simp; omega)

/-- **The last non-unit of a fibre**: its backward composite is the target's backward leg. -/
theorem right_run (h : Fin F.cod.len) (j : Fin F.dom.len) (hj : F.sing j = h)
    (hu : ∀ t, j < t → F.sing t = h → IsUnitH F.dom t) :
    lcomp sig (F.dom.bwd j) (F.singC j) = F.cod.bwd h := by
  have hlt : ∀ t : Fin F.dom.len, t.val < (F.reg h.succ).val ↔ (F.sing t).val < h.val + 1 :=
    fun t => by rw [hF.reg_eq]; exact lt_regDual_iff hF.mono t h.succ
  have hreg : (F.reg h.succ).val ≤ F.dom.len := Nat.lt_succ_iff.mp (F.reg h.succ).isLt
  obtain ⟨r, hr⟩ : ∃ n, (F.reg h.succ).val = n := ⟨_, rfl⟩
  rw [hr] at hlt hreg
  have hjl : j.val < r := (hlt j).mpr (by rw [hj]; omega)
  rcases Nat.eq_or_lt_of_le (show j.val ≤ r - 1 by omega) with e | e
  · rw [right' hF h j (Fin.ext (by rw [Fin.val_succ, hr]; omega)) hj, lc_regC hG]
  · let J₁ : Fin F.dom.len := ⟨r - 1, by omega⟩
    have hs : F.sing J₁ = h := by
      have a := (hlt J₁).mp (by simp [J₁]; omega)
      have b : F.sing j ≤ F.sing J₁ := hF.mono (Fin.mk_le_mk.mpr (by omega))
      rw [hj] at b
      exact le_antisymm (Fin.le_def.mpr (by omega)) b
    have hu1 := hu J₁ (Fin.mk_lt_mk.mpr e) hs
    have r1 := right' hF h J₁ (Fin.ext (by rw [Fin.val_succ, hr]; simp [J₁]; omega)) hs
    rw [lc_regC hG, unit_bwd hu1] at r1
    rw [← r1, ← unit_fwd hu1]
    have := chain hF (r - 1 - j.val - 1) j.val (by omega)
      (hj.trans (hs.symm.trans (congrArg F.sing (Fin.ext (by simp [J₁]; omega)))))
      (fun t ht h1 h2 => hu ⟨t, ht⟩ (Fin.mk_lt_mk.mpr (by omega))
        ((sing_between hF (t := ⟨t, ht⟩) (j := j) (j' := J₁) (Fin.mk_le_mk.mpr (by omega))
          (Fin.mk_le_mk.mpr (by omega)) (hj.trans hs.symm)).trans hj))
    rw [this]; congr 3 <;> omega

/-- **An absorbed strand**: over a height whose fibre has only weak units, the two legs of the
target agree. -/
theorem absorbed (h : Fin F.cod.len) (hu : ∀ t, F.sing t = h → IsUnitH F.dom t) :
    F.cod.fwd h = F.cod.bwd h := by
  by_cases hne : ∃ t, F.sing t = h
  · obtain ⟨t, ht⟩ := hne
    rw [← left_run hF hG h t ht (fun t' _ h' => hu t' h'),
      ← right_run hF hG h t ht (fun t' _ h' => hu t' h'), unit_fwd (hu t ht),
      unit_bwd (hu t ht)]
  · have e := Diagram.Theory.Normalize.Relative.regDual_unhit hF.mono h
      (fun k hk => hne ⟨k, hk⟩)
    rw [← hF.reg_eq] at e
    have := empty' hF h e
    rwa [lc_regC hG, lc_regC hG] at this

end Fibre

/-! ## Restricting a map to the non-unit heights -/

/-- The kept heights of the domain go to kept heights of the target. -/
def Kept (F : ZMap (labLevel sig)) : Prop :=
  ∀ k : Fin (keep F.dom).length, (F.sing (idx F.dom k)).val ∈ keep F.cod

instance (F : ZMap (labLevel sig)) : Decidable (Kept F) := by unfold Kept; infer_instance

theorem idx_of_mem {A : Zigzag (labLevel sig)} {j : Fin A.len} (h : j.val ∈ keep A) :
    ∃ m, idx A m = j := by
  obtain ⟨m, hm, e⟩ := List.getElem_of_mem h
  exact ⟨⟨m, hm⟩, Fin.ext e⟩

theorem idx_of_not_unit {A : Zigzag (labLevel sig)} {j : Fin A.len} (h : ¬ IsUnitH A j) :
    ∃ m, idx A m = j :=
  idx_of_mem (mem_keep.mpr ⟨j.isLt, h⟩)

theorem kept_of {F : ZMap (labLevel sig)} (hF : F.OK) (hD : ∀ i, (F.cod.reg i).gen.dim = 0) :
    Kept F := fun k =>
  mem_keep.mpr ⟨(F.sing _).isLt, fun hu => idx_not_unit _ k (fibre_unit hF hD _ hu).1⟩

/-- The singular map between the kept heights. -/
def dsing (F : ZMap (labLevel sig)) (hK : Kept F) (k : Fin (keep F.dom).length) :
    Fin (keep F.cod).length :=
  ⟨(regDual (idx F.cod) (F.sing (idx F.dom k)).castSucc).val, by
    obtain ⟨m, hm⟩ := idx_of_mem (hK k)
    rw [← hm, regDual_castSucc_hit (idx_strictMono _)]; simp⟩

theorem idx_dsing {F : ZMap (labLevel sig)} (hK : Kept F) (k : Fin (keep F.dom).length) :
    idx F.cod (dsing F hK k) = F.sing (idx F.dom k) := by
  obtain ⟨m, hm⟩ := idx_of_mem (hK k)
  have : dsing F hK k = m := Fin.ext (by
    simp only [dsing]; rw [← hm, regDual_castSucc_hit (idx_strictMono _)]; rfl)
  rw [this, hm]

/-- **The restriction of `F` to the non-unit heights.** -/
def delM (F : ZMap (labLevel sig)) (hK : Kept F) : ZMap (labLevel sig) where
  dom := unitDel F.dom
  cod := unitDel F.cod
  sing := dsing F hK
  reg := regDual (dsing F hK)
  singC k := F.singC (idx F.dom k)
  regC i := (labLevel sig).id ((unitDel F.cod).reg i)

/-- Delete the weak units along `F` (`F` itself if a kept height goes to a unit). -/
def unitDelM (F : ZMap (labLevel sig)) : ZMap (labLevel sig) :=
  if hK : Kept F then delM F hK else F

theorem unitDelM_eq {F : ZMap (labLevel sig)} (hK : Kept F) : unitDelM F = delM F hK := by
  simp [unitDelM, hK]

section Del

variable {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular) (hK : Kept F)

include hF in
theorem dsing_mono : Monotone (dsing F hK) := fun a b h =>
  (idx_strictMono _).le_iff_le.mp (by
    rw [idx_dsing, idx_dsing]; exact hF.mono ((idx_strictMono _).monotone h))

include hF in
theorem delM_reg (p : Fin (F.cod.len + 1)) :
    regDual (dsing F hK) (regDual (idx F.cod) p) = regDual (idx F.dom) (F.reg p) := by
  rw [← regDual_comp (idx_strictMono _).monotone,
    show (fun t => idx F.cod (dsing F hK t)) = fun t => F.sing (idx F.dom t) from
      funext (idx_dsing hK), regDual_comp hF.mono, hF.reg_eq]

include hF in
theorem lt_dreg (k : Fin (keep F.dom).length) (i : Fin ((keep F.cod).length + 1)) :
    k.val < (regDual (dsing F hK) i).val ↔ (dsing F hK k).val < i.val :=
  lt_regDual_iff (dsing_mono hF hK) k i

include hF hG

theorem delM_regC_src (i : Fin ((keep F.cod).length + 1)) :
    (unitDel F.cod).reg i = (unitDel F.dom).reg (regDual (dsing F hK) i) := by
  obtain ⟨p, rfl⟩ := regDual_surj (idx_strictMono F.cod) i
  exact (unitDel_reg_dual hF.cod_ok p).trans ((hG p).1.trans
    ((unitDel_reg_dual hF.dom_ok (F.reg p)).symm.trans
      (congrArg (unitDel F.dom).reg (delM_reg hF hK p).symm)))

theorem delM_left (i : Fin (keep F.cod).length) (k : Fin (keep F.dom).length)
    (hr : regDual (dsing F hK) i.castSucc = k.castSucc) (hs : dsing F hK k = i) :
    lcomp sig (F.dom.fwd (idx F.dom k)) (F.singC (idx F.dom k)) =
      lcomp sig ((labLevel sig).id ((unitDel F.cod).reg i.castSucc))
        (F.cod.fwd (idx F.cod i)) := by
  rw [lc_idl]
  refine left_run hF hG _ _ ((idx_dsing hK k).symm.trans (congrArg (idx F.cod) hs))
    (fun t ht hst => ?_)
  by_contra hu
  obtain ⟨k', rfl⟩ := idx_of_not_unit hu
  have h1 : k' < k := (idx_strictMono _).lt_iff_lt.mp ht
  have h2 := (lt_dreg hF hK k' i.castSucc).mp (by
    have := congrArg Fin.val hr; simp only [Fin.val_castSucc] at this
    rw [this]; exact h1)
  simp only [Fin.val_castSucc] at h2
  have h3 : idx F.cod (dsing F hK k') < idx F.cod i := idx_strictMono _ (Fin.lt_def.mpr h2)
  rw [idx_dsing, hst] at h3
  exact lt_irrefl _ h3

theorem delM_right (i : Fin (keep F.cod).length) (k : Fin (keep F.dom).length)
    (hr : regDual (dsing F hK) i.succ = k.succ) (hs : dsing F hK k = i) :
    lcomp sig (F.dom.bwd (idx F.dom k)) (F.singC (idx F.dom k)) =
      lcomp sig ((labLevel sig).id ((unitDel F.cod).reg i.succ))
        (F.cod.bwd (idx F.cod i)) := by
  rw [lc_idl]
  refine right_run hF hG _ _ ((idx_dsing hK k).symm.trans (congrArg (idx F.cod) hs))
    (fun t ht hst => ?_)
  by_contra hu
  obtain ⟨k', rfl⟩ := idx_of_not_unit hu
  have h1 : k.val < k'.val := (idx_strictMono _).lt_iff_lt.mp ht
  have h2 := (lt_dreg hF hK k' i.succ).not.mp (by
    have := congrArg Fin.val hr; simp only [Fin.val_succ] at this
    rw [this]; omega)
  simp only [Fin.val_succ] at h2
  have h3 : idx F.cod i < idx F.cod (dsing F hK k') :=
    idx_strictMono _ (Fin.lt_def.mpr (by omega))
  rw [idx_dsing, hst] at h3
  exact lt_irrefl _ h3

omit hG in
theorem delM_inner (k k' : Fin (keep F.dom).length) (hk : k'.val = k.val + 1)
    (e : dsing F hK k = dsing F hK k') :
    lcomp sig (F.dom.bwd (idx F.dom k)) (F.singC (idx F.dom k)) =
      lcomp sig (F.dom.fwd (idx F.dom k')) (F.singC (idx F.dom k')) := by
  have hlt : (idx F.dom k).val < (idx F.dom k').val :=
    idx_strictMono _ (Fin.mk_lt_mk.mpr (by omega))
  have hk' : (keep F.dom)[k.val + 1]'(by omega) = (idx F.dom k').val := by
    simp only [idx]; congr 1; exact hk.symm
  have hlen := (idx F.dom k').isLt
  have hs : F.sing (idx F.dom k) = F.sing (idx F.dom k') := by
    rw [← idx_dsing hK, ← idx_dsing hK, e]
  have := chain hF ((idx F.dom k').val - (idx F.dom k).val - 1) (idx F.dom k).val (by omega)
    (hs.trans (congrArg F.sing (Fin.ext (by simp; omega))))
    (fun t ht h1 h2 => gap_units k.val (by omega) t ht h1 (by rw [hk']; omega))
  convert this using 3 <;> ext <;> simp <;> omega

theorem delM_empty (i : Fin (keep F.cod).length)
    (he : regDual (dsing F hK) i.castSucc = regDual (dsing F hK) i.succ) :
    F.cod.fwd (idx F.cod i) = F.cod.bwd (idx F.cod i) := by
  refine absorbed hF hG _ (fun t ht => ?_)
  by_contra hu
  obtain ⟨k', rfl⟩ := idx_of_not_unit hu
  have e : dsing F hK k' = i := (idx_strictMono _).injective (by rw [idx_dsing, ht])
  have a := (lt_dreg hF hK k' i.succ).mpr (by rw [e]; simp)
  have b := (lt_dreg hF hK k' i.castSucc).not.mpr (by rw [e]; simp)
  have := congrArg Fin.val he
  omega

/-- **Deleting weak units along a valid globular map gives a valid map.** -/
theorem delM_ok : (delM F hK).OK where
  dom_ok := unitDel_ok hF.dom_ok
  cod_ok := unitDel_ok hF.cod_ok
  mono := dsing_mono hF hK
  reg_eq := rfl
  singC_ok _ := hF.singC_ok _
  singC_src _ := hF.singC_src _
  singC_tgt k := (hF.singC_tgt _).trans (congrArg F.cod.sing (idx_dsing hK k).symm)
  regC_ok i := id_ok' ((unitDel_ok hF.cod_ok).reg_ok i)
  regC_src i := delM_regC_src hF hG hK i
  regC_tgt _ := rfl
  left i k hr hs := delM_left hF hG hK i k hr hs
  right i k hr hs := delM_right hF hG hK i k hr hs
  inner k k' hk e := delM_inner hF hK k k' hk e
  empty i he := by
    have := delM_empty hF hG hK i he
    exact (lc_idl _ _).trans (this.trans (lc_idl _ _).symm)

omit hG in
theorem nat_singC (j : Fin (keep F.dom).length) :
    lcomp sig (F.singC (idx F.dom j)) ((labLevel sig).id (F.cod.sing (idx F.cod (dsing F hK j)))) =
      lcomp sig ((labLevel sig).id (F.dom.sing (idx F.dom j))) (F.singC (idx F.dom j)) := by
  have e : (F.singC (idx F.dom j)).2.2 = F.cod.sing (F.sing (idx F.dom j)) := hF.singC_tgt _
  rw [lc_idl, idx_dsing, ← e]
  exact lc_idr (hF.singC_ok _)

/-- **Re-inserting units commutes with deleting them along `F`.** -/
theorem delM_nat :
    ZMap.comp (delM F hK) (unitIns F.cod) = ZMap.comp (unitIns F.dom) F := by
  unfold ZMap.comp
  split
  · split
    · congr 1
      · funext j; exact idx_dsing hK j
      · funext i; exact delM_reg hF hK i
      · funext j; exact nat_singC hF hK j
      · funext i
        show lcomp sig ((labLevel sig).id _) ((labLevel sig).id (F.cod.reg i)) =
          lcomp sig ((labLevel sig).id _) (F.regC i)
        rw [lc_idl, lc_idl, (hG i).2, (hG i).1]
    · exact absurd rfl ‹_›
  · exact absurd rfl ‹_›

end Del

section UnitDelM

variable {F : ZMap (labLevel sig)} (hF : F.OK) (hG : F.Globular)
  (hD : ∀ i, (F.cod.reg i).gen.dim = 0)
include hF hD

theorem unitDelM_dom : (unitDelM F).dom = unitDel F.dom := by
  rw [unitDelM_eq (kept_of hF hD)]; rfl

theorem unitDelM_cod : (unitDelM F).cod = unitDel F.cod := by
  rw [unitDelM_eq (kept_of hF hD)]; rfl

include hG

/-- **Deleting the weak units along `F` gives a valid map.** -/
theorem unitDelM_ok : (unitDelM F).OK := by
  rw [unitDelM_eq (kept_of hF hD)]; exact delM_ok hF hG _

/-- **Naturality**: `unitDelM F ≫ unitIns B = unitIns A ≫ F`. -/
theorem unitDelM_nat : ZMap.comp (unitDelM F) (unitIns F.cod) = ZMap.comp (unitIns F.dom) F := by
  rw [unitDelM_eq (kept_of hF hD)]; exact delM_nat hF hG _

end UnitDelM

end Diagram.Typing.UnitDel
