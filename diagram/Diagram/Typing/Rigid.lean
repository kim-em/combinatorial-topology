module

public import Diagram.Typing.Degen

/-!
# Diagram.Typing.Rigid — unit-free diagrams are their own normal forms

A dense diagram is **unit-free** (`UF`) when no cospan, at any depth, has both legs identities.
Every degeneracy into a unit-free diagram is its identity (`rigid_iter`): a singular height that
the degeneracy misses would have identity legs (`DegZ.unhit` and `ZMap.OK.empty`). So the
normal form of a valid unit-free diagram is the diagram itself (`nf_of_uf`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable {L : Level}

/-- Unit-free one level up, given a predicate on the level below. -/
def UnitFreeZ (R : L.Obj → Prop) (T : Zigzag L) : Prop :=
  (∀ i, R (T.reg i)) ∧ (∀ h, R (T.sing h)) ∧
    ∀ h, ¬ (T.fwd h = L.id (T.reg h.castSucc) ∧ T.bwd h = L.id (T.reg h.succ))

/-- Every degeneracy into an object satisfying `R` is its identity. -/
def RigidFor (O : NormOps L) (R : L.Obj → Prop) : Prop :=
  ∀ d, O.Deg d → R (L.tgt d) → d = L.id (L.tgt d)

/-- A strictly monotone surjection of finite ordinals is the identity. -/
theorem fin_strictMono_surj {n m : ℕ} {f : Fin n → Fin m} (hf : StrictMono f)
    (hs : Function.Surjective f) : ∃ _ : n = m, ∀ j, (f j).val = j.val := by
  let e := StrictMono.orderIsoOfSurjective f hf hs
  have hnm : n = m := by simpa using Fintype.card_congr e.toEquiv
  subst hnm
  refine ⟨rfl, fun j => ?_⟩
  have : e = OrderIso.refl _ := Subsingleton.elim _ _
  have hj : e j = j := by rw [this]; rfl
  exact congrArg Fin.val hj

/-- An unhit singular height has an empty fibre. -/
theorem regDual_unhit {n m : ℕ} (f : Fin n → Fin m) (h : Fin m) (hh : ∀ k, f k ≠ h) :
    regDual f h.castSucc = regDual f h.succ := by
  ext
  simp only [regDual, Fin.val_castSucc, Fin.val_succ]
  apply List.countP_congr
  intro x hx
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  have : (f k).val ≠ h.val := fun e => hh k (Fin.ext e)
  simp only [decide_eq_true_eq]
  omega

/-- The Wraith dual of a map with identity values. -/
theorem regDual_val_id {n m : ℕ} (f : Fin n → Fin m) (hf : ∀ j, (f j).val = j.val)
    (i : Fin (m + 1)) (hi : i.val ≤ n) : (regDual f i).val = i.val := by
  simp only [regDual]
  have e : List.ofFn f = List.ofFn f := rfl
  have h1 : (List.ofFn f).countP (fun j => decide (j.val < i.val)) =
      ((List.ofFn f).map Fin.val).countP (fun j => decide (j < i.val)) := by
    rw [List.countP_map]; rfl
  have h2 : (List.ofFn f).map Fin.val = (List.ofFn (fun j : Fin n => j)).map Fin.val := by
    simp only [List.map_ofFn]
    congr 1; funext j; exact hf j
  rw [h1, h2, List.countP_map]
  show (List.ofFn fun j : Fin n => j).countP (fun j => decide (j.val < i.val)) = _
  rw [countP_lt_ofFn_id]
  omega

theorem rigid_zz (hL : Lawful L) (O : NormOps L) (R : L.Obj → Prop) (hR : RigidFor O R) :
    RigidFor O.zz (UnitFreeZ R) := by
  intro d hd hT
  change NormOps.DegZ O.Deg d at hd
  change UnitFreeZ R d.cod at hT
  change d = ZMap.id d.cod
  obtain ⟨hok, hstrict, hsc, hrc, hun⟩ := hd
  have hX := hok.cod_ok
  have hrcid : ∀ i, d.regC i = L.id (d.cod.reg i) := fun i => by
    have := hR _ (hrc i) (by rw [hok.regC_tgt]; exact hT.1 i)
    rwa [hok.regC_tgt] at this
  have hscid : ∀ j, d.singC j = L.id (d.cod.sing (d.sing j)) := fun j => by
    have := hR _ (hsc j) (by rw [hok.singC_tgt]; exact hT.2.1 _)
    rwa [hok.singC_tgt] at this
  have idc : ∀ f, L.MorOK f → ∀ a, L.src f = a → L.comp (L.id a) f = f := by
    rintro f hf a rfl; exact hL.id_comp f hf
  have hhit : ∀ h, ∃ k, d.sing k = h := by
    intro h
    by_contra hne
    push Not at hne
    have e1 := hun h hne
    rw [hrcid, idc _ (hX.fwd_ok h) _ (hX.fwd_src h)] at e1
    have hf := hR _ e1 (by rw [hX.fwd_tgt h]; exact hT.2.1 h)
    have hem := hok.empty h (by rw [hok.reg_eq]; exact regDual_unhit _ h hne)
    rw [hrcid, hrcid, idc _ (hX.fwd_ok h) _ (hX.fwd_src h),
      idc _ (hX.bwd_ok h) _ (hX.bwd_src h)] at hem
    apply hT.2.2 h
    have hs1 : d.cod.reg h.castSucc = d.cod.sing h := by
      rw [← hX.fwd_src h, hf, hL.src_id, hX.fwd_tgt h]
    have hs2 : d.cod.reg h.succ = d.cod.sing h := by
      rw [← hX.bwd_src h, ← hem, hf, hL.src_id, hX.fwd_tgt h]
    rw [hX.fwd_tgt h] at hf
    exact ⟨by rw [hf, hs1], by rw [← hem, hf, hs2]⟩
  obtain ⟨hlen, hs⟩ := fin_strictMono_surj hstrict (fun h => hhit h)
  have hr : ∀ i, (d.reg i).val = i.val := fun i => by
    rw [hok.reg_eq]; exact regDual_val_id _ hs i (by omega)
  have hsing : ∀ j, d.sing j = Fin.cast hlen j := fun j => Fin.ext (hs j)
  have hsj : ∀ j, d.cod.sing (Fin.cast hlen j) = d.dom.sing j := fun j => by
    have := hok.singC_src j
    rw [hscid, hL.src_id, hsing] at this
    exact this
  have hd : d.dom = d.cod := by
    apply Zigzag.ext' hlen
    · intro i
      have := hok.regC_src (Fin.cast (by omega) i)
      rw [hrcid, hL.src_id] at this
      rw [this, show d.reg (Fin.cast (by omega) i) = i from Fin.ext (by rw [hr]; rfl)]
    · intro j
      have := hok.singC_src j
      rw [hscid, hL.src_id, hsing] at this
      exact this.symm
    · intro j
      have := hok.left (Fin.cast hlen j) j (Fin.ext (by rw [Fin.val_castSucc, hr]; rfl)) (hsing j)
      rw [hscid, hrcid, hsing, idc _ (hX.fwd_ok _) _ (hX.fwd_src _), hsj j,
        ← hok.dom_ok.fwd_tgt j, hL.comp_id _ (hok.dom_ok.fwd_ok j)] at this
      exact this
    · intro j
      have := hok.right (Fin.cast hlen j) j (Fin.ext (by rw [Fin.val_succ, hr]; rfl)) (hsing j)
      rw [hscid, hrcid, hsing, idc _ (hX.bwd_ok _) _ (hX.bwd_src _), hsj j,
        ← hok.dom_ok.bwd_tgt j, hL.comp_id _ (hok.dom_ok.bwd_ok j)] at this
      exact this
  refine ZMap.ext' (f := d) (g := ZMap.id d.cod) hd rfl ?_ ?_ ?_ ?_
  · intro j; rw [hs]; rfl
  · intro i; rw [hr]; rfl
  · intro j; rw [hscid, hsing]; rfl
  · intro i; rw [hrcid]; rfl

/-- Unit-free in every dimension. -/
def UF (L : Level) : (n : ℕ) → (L.iter n).Obj → Prop
  | 0 => fun _ => True
  | n + 1 => UnitFreeZ (L := L.iter n) (UF L n)

theorem rigid_iter (hL : Lawful L) (isId : L.Mor → Bool) :
    ∀ n, RigidFor ((NormOps.rigidBase L isId).iter n) (UF L n)
  | 0 => by
    rintro d ⟨-, hd⟩ -
    show d = L.id (L.tgt d)
    have e : L.tgt d = L.src d := by rw [hd, hL.tgt_id, hL.src_id]
    rw [e]; exact hd
  | n + 1 => rigid_zz (hL.iter n) _ _ (rigid_iter hL isId n)

variable {sig : Signature}

/-- **A valid unit-free diagram is its own normal form.** -/
theorem nf_of_uf (hL : LabelLawful sig) (n : ℕ) {T : (LL sig n).Obj} (hT : (LL sig n).ObjOK T)
    (hu : UF (labLevel sig) n T) : nf sig n T = T := by
  have hO := labOps_correct hL n
  have hS : SinkOK (LL sig n) T [] := by intro f hf; cases hf
  have hdeg := hO.norm_deg T [] hT hS
  have htgt := hO.norm_tgt T [] hT hS
  have := rigid_iter (lawful_labLevel hL) _ n _ hdeg (by rw [htgt]; exact hu)
  unfold nf
  rw [this, htgt, ((lawful_labLevel hL).iter n).src_id]

end Diagram.Typing
