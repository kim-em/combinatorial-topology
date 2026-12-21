module

public import Diagram.Typing.ConeNbhd

/-!
# Diagram.Typing.ConeCode — windows of checked 1-codes and their rewrites

Decoding is injective enough at level one to read codes back off windows: a checked 1-code
that decodes to a window of the decoding of another is the corresponding sublist of cospans
(`code1_win`). For a checked 1-rewrite, the position of each segment in the dense map is its
`segStart` (`decR1_reg`), and the singular components over a cone are its decoded witnesses
(`decR1_singC`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **Checked 1-codes decoding to a window** are the window's cospans. -/
theorem code1_win {r₁ r₂ : DiagN Cell0 Rew0} (h₁ : Diag.check (n := 1) sig r₁ = .ok ())
    (h₂ : Diag.check (n := 1) sig r₂ = .ok ()) {R : Zigzag (labLevel sig)}
    (hR : decD sig 1 r₂ = some R) {lo n : Nat} (hh : lo + n ≤ R.len)
    (hW : decD sig 1 r₁ = some (winZ R lo n hh)) :
    r₁ = ⟨R.reg ⟨lo, by omega⟩, (r₂.cospans.drop lo).take n⟩ := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  have hlo : lo < R.len + 1 := by omega
  obtain ⟨sl₁, hsl₁, hk₁, hreg₁, -, hfwd₁, hbwd₁⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r₁) hW
  obtain ⟨sl₂, hsl₂, hk₂, hreg₂, -, hfwd₂, hbwd₂⟩ := decZ_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := r₂) hR
  obtain ⟨sl₁', hsl₁', hok₁⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) h₁
  rw [hsl₁] at hsl₁'
  obtain rfl := Except.ok.inj hsl₁'
  obtain ⟨sl₂', hsl₂', hok₂⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) h₂
  rw [hsl₂] at hsl₂'
  obtain rfl := Except.ok.inj hsl₂'
  have hn : r₁.cospans.length = n := hk₁.symm
  have hm : r₂.cospans.length = R.len := hk₂.symm
  have c₁ : ∀ i (hi : i ≤ n), sl₁.getD (2 * i) default = R.reg ⟨lo + i, by omega⟩ := fun i hi =>
    Option.some.inj (hreg₁ ⟨i, by simp [winZ]; omega⟩)
  have c₂ : ∀ i (hi : i ≤ n), sl₂.getD (2 * (lo + i)) default = R.reg ⟨lo + i, by omega⟩ :=
    fun i hi => Option.some.inj (hreg₂ ⟨lo + i, by omega⟩)
  have hsrc : r₁.source = R.reg ⟨lo, hlo⟩ := by
    rw [← slicesAux_head hsl₁]
    exact c₁ 0 (Nat.zero_le _)
  have hc : ∀ i (h1 : i < r₁.cospans.length) (h2 : lo + i < r₂.cospans.length),
      r₁.cospans[i] = r₂.cospans[lo + i] := by
    intro i h1 h2
    have cF₁ := hok₁.fwd_ok i h1
    have cF₂ := hok₂.fwd_ok (lo + i) h2
    have cB₁ := hok₁.bwd_ok i h1
    have cB₂ := hok₂.bwd_ok (lo + i) h2
    have dF₁ := hfwd₁ ⟨i, by simp [winZ]; omega⟩
    have dF₂ := hfwd₂ ⟨lo + i, by omega⟩
    have dB₁ := hbwd₁ ⟨i, by simp [winZ]; omega⟩
    have dB₂ := hbwd₂ ⟨lo + i, by omega⟩
    simp only at dF₁ dF₂ dB₁ dB₂
    rw [c₁ i (by omega)] at cF₁ dF₁
    rw [c₂ i (by omega)] at cF₂ dF₂
    rw [c₁ (i + 1) (by omega)] at cB₁ dB₁
    rw [show 2 * (lo + i + 1) = 2 * (lo + (i + 1)) by omega, c₂ (i + 1) (by omega)] at cB₂ dB₂
    change (ops0 sig).checkR _ _ = _ at cF₁ cF₂ cB₁ cB₂
    have eF := dec0M_inj cF₁ cF₂ (dF₁.trans dF₂.symm)
    have eB := dec0M_inj cB₁ cB₂ (dB₁.trans dB₂.symm)
    show (⟨r₁.cospans[i].fwd, r₁.cospans[i].bwd⟩ : Cospan Rew0) =
      ⟨r₂.cospans[lo + i].fwd, r₂.cospans[lo + i].bwd⟩
    exact congrArg₂ Cospan.mk eF eB
  have hcs : r₁.cospans = (r₂.cospans.drop lo).take n := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i h1 h2
      rw [List.getElem_take, List.getElem_drop]
      exact hc i h1 (by omega)
  obtain ⟨a, b⟩ := r₁
  simp only at hsrc hcs
  subst hsrc hcs
  rfl

/-- The singular map of a decoded rewrite, as a list. -/
theorem ofFn_sing_eq {f : ZMap (labLevel sig)} {l : List Nat} (hl : l.length = f.dom.len)
    (h : ∀ j : Fin f.dom.len, l[j.val]? = some (f.sing j).val) :
    List.ofFn (fun j => (f.sing j).val) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_ofFn] at h1
  have := h ⟨i, h1⟩
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at this
  simp [this]

theorem regDual_val_countP {n m : Nat} (f : Fin n → Fin m) (i : Fin (m + 1)) :
    (regDual f i).val = (List.ofFn (fun j => (f j).val)).countP (fun x => decide (x < i.val)) := by
  simp only [regDual]
  have : List.ofFn (fun j => (f j).val) = (List.ofFn f).map Fin.val := by rw [List.map_ofFn]; rfl
  rw [this, List.countP_map]
  rfl

/-- **The shape of a checked 1-rewrite and of its decoding**: segments, the singular slice, and
the dense singular map, regular map and singular components by segment. -/
theorem decR1_facts {r s : DiagN Cell0 Rew0} {cones : List (Cone Rew0)}
    (hc : (ops sig 1).checkR cones r = .ok s) {f : ZMap (labLevel sig)}
    (hf : decR sig 1 r cones = some f) :
    ∃ sl fs, slicesAux (ops sig 0) r.source r.cospans = .ok sl ∧
      segsOf 0 r.cospans.length cones = some fs ∧
      SegsOK (ops sig 0) sl r.cospans 0 fs s.cospans ∧ s.source = r.source ∧
      decD sig 1 r = some f.dom ∧ decD sig 1 s = some f.cod ∧
      fs.length = f.cod.len ∧ segsWidth fs = f.dom.len ∧
      (∀ t (ht : t < f.cod.len + 1), (f.reg ⟨t, ht⟩).val = segStart fs t) ∧
      (∀ t u (ht : t < fs.length) (hu : u < fs[t].width) (hj : segStart fs t + u < f.dom.len),
        (f.sing ⟨segStart fs t + u, hj⟩).val = t) ∧
      (∀ j (hj : j < f.dom.len), dec0M (sl.getD (2 * j + 1) (Diagram.Internal.instInhabitedDiag 0).default)
        ((flatSing (Rew0.id) fs).getD j .id) = some (f.singC ⟨j, hj⟩)) ∧
      (∀ i, f.regC i = (labLevel sig).id (f.dom.reg (f.reg i))) := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨sl, fs, hsl, hfs, hseg, hs⟩ := checkR_segsOK hc
  obtain ⟨sl', cs', bs, hsl', hcs', hbs, hX, hY, hsing, hreg, hsc, hrc⟩ :=
    decZM_some (o := ops sig 0) (L := LL sig 0) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
      (d := r) (cones := cones) hf
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  obtain ⟨_, -, hcs, -, -⟩ := checkR_parts hc
  rw [hcs] at hcs'
  obtain rfl := Except.ok.inj hcs'
  have hbs' : bs = expandSegs (R := Rew 0) Rew0.id r.cospans fs := by
    unfold sparseToDense at hbs
    rw [hfs] at hbs
    exact (Option.some.inj hbs).symm
  subst hbs'
  have hw : segsWidth fs = r.cospans.length := by
    have := segsOf_width hfs
    rw [Nat.zero_add] at this
    exact this
  obtain ⟨hbm, -⟩ := bodiesMap_expandSegs (R := Rew 0) Rew0.id 0 r.cospans fs (by exact le_of_eq hw)
  obtain ⟨_, -, hkX, -⟩ := decZ_some hX
  obtain ⟨_, -, hkY, -⟩ := decZ_some hY
  have hlenY : fs.length = f.cod.len := by rw [hkY]; exact (SegsOK.length hseg).symm
  have hlenX : segsWidth fs = f.dom.len := by rw [hw]; exact hkX.symm
  have hsing' : List.ofFn (fun j => (f.sing j).val) = segMap 0 fs := by
    refine ofFn_sing_eq (by rw [length_segMap]; exact hlenX) (fun j => ?_)
    have := hsing j
    rw [hbm] at this
    exact this
  refine ⟨sl, fs, hsl, hfs, hseg, by rw [hs], hX, ?_, hlenY, hlenX, fun t ht => ?_,
    fun t u ht hu hj => ?_, fun j hj => ?_, hrc⟩
  · rw [hs]; exact hY
  · rw [hreg, regDual_val_countP, hsing']
    have := countP_segMap 0 fs t (by omega)
    simp only [Nat.zero_add] at this
    exact this
  · have h1 := segMap_at 0 fs t u ht hu
    rw [← hsing'] at h1
    simp only [List.getElem?_ofFn, Nat.zero_add] at h1
    split at h1
    · exact Option.some.inj h1
    · contradiction
  · have := hsc ⟨j, hj⟩
    rw [flatMap_sing_expandSegs (R := Rew 0) Rew0.id r.cospans fs (by exact le_of_eq hw)] at this
    exact this

end Diagram.Typing
