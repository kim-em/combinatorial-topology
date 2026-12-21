module

public import Diagram.Theory.Normalize.ZBundle
public import Diagram.Theory.Normalize.Relative.Category

/-!
# Diagram.Theory.Normalize.ZDesc — descended zigzag maps and composition

`descMap f e₁ e₂` is the zigzag map obtained from `f` by coarsening its source along `e₁`
and its target along `e₂`:
- its singular map reads `f` at the retained preimage;
- its regular map is the Wraith dual;
- its components are those of `f` at the retained singulars and at the representative
  regulars.

The coarse map of a top coarsening over an arrow (`ZBundle.coarseMapOf`) is a `descMap`,
definitionally (`ZBundle.coarseMapOf_eq_descMap`).

* `map_rPos_regDual`: the Wraith dual descends.  A regular position that the target
  coarsening sends to `r_{i'}` has a dual regular that the source coarsening sends to the
  coarse dual of `i'`.
* `descMap_regC_const`: over a lawful level, a valid `f` has constant regular components
  across every deleted target singular.
* **`descMap_comp`**: over a lawful level, descending commutes with composition:
  `descMap f e₁ e₂ ≫ descMap g e₂ e₃ = descMap (f ≫ g) e₁ e₃`.
* `descMap_ok`: a descended map of a valid map is valid.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

variable {L : Level}

/-! ## The retained preimage of a coarse singular -/

namespace LCoarsening

variable {k : ℕ} {Y : LInt L k}

/-- The retained singular over a coarse singular, read off the section. -/
def back (e : LCoarsening Y) (j' : Fin e.m) : Fin k :=
  sIdx (sec e.map (sPos j')) (e.isCoarsening.odd_preimage (by
    rw [sec_spec e.isCoarsening.surj]; simp only [sPos_val]; omega))

theorem ret_back (e : LCoarsening Y) (j' : Fin e.m) : ret e.map (e.back j') = true := by
  rw [ret_iff, back, sPos_sIdx, sec_spec e.isCoarsening.surj]; simp only [sPos_val]; omega

theorem rIdx_back (e : LCoarsening Y) (j' : Fin e.m) : rIdx e.map (e.back j') (e.ret_back j') = j' := by
  apply Fin.ext
  simp only [rIdx, sIdx_val, back, sPos_sIdx, sec_spec e.isCoarsening.surj, sPos_val]
  omega

theorem back_rIdx (e : LCoarsening Y) (j : Fin k) (hj : ret e.map j = true) :
    e.back (rIdx e.map j hj) = j :=
  (e.isCoarsening.sing_inj hj (by
    rw [← sPos_rIdx _ j hj, ← sPos_rIdx _ (e.back (rIdx _ j hj)) (e.ret_back _), e.rIdx_back])).symm

/-- The representative regular over a coarse regular, read off the section. -/
def rep (e : LCoarsening Y) (i' : Fin (e.m + 1)) : Fin (k + 1) :=
  ⟨(sec e.map (rPos i')).val / 2, by have := (sec e.map (rPos i')).isLt; omega⟩

theorem map_rep (e : LCoarsening Y) (i' : Fin (e.m + 1)) : e.map (rPos (e.rep i')) = rPos i' :=
  rep_spec e.isCoarsening i'

end LCoarsening

/-! ## Descended maps -/

/-- The closure condition: retained source singulars go to retained target singulars. -/
def DescClosed (f : ZMap L) {Zd Zc : Zigzag L} (ed : f.dom = Zd) (ec : f.cod = Zc)
    (e₁ : LCoarsening (ofZigzag Zd)) (e₂ : LCoarsening (ofZigzag Zc)) : Prop :=
  ∀ j, ret e₁.map j = true →
    ret e₂.map (Fin.cast (congrArg Zigzag.len ec) (f.sing (Fin.cast (congrArg Zigzag.len ed).symm j))) =
      true

/-- **The descended map**: `f` with its source coarsened along `e₁` and its target along `e₂`. -/
def descMap (f : ZMap L) {Zd Zc : Zigzag L} (ed : f.dom = Zd) (ec : f.cod = Zc)
    (e₁ : LCoarsening (ofZigzag Zd)) (e₂ : LCoarsening (ofZigzag Zc))
    (hcl : DescClosed f ed ec e₁ e₂) : ZMap L where
  dom := e₁.tgt.toZigzag
  cod := e₂.tgt.toZigzag
  sing j' := rIdx e₂.map _ (hcl _ (e₁.ret_back j'))
  reg := regDual fun j' => rIdx e₂.map _ (hcl _ (e₁.ret_back j'))
  singC j' := f.singC (Fin.cast (congrArg Zigzag.len ed).symm (e₁.back j'))
  regC i' := f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm (e₂.rep i'))

namespace ZBundle

variable {G : Graph} {M : Level} {E : ZBundle G M} {hE : E.Typed}

/-- The coarse map of a top coarsening is a descended map. -/
theorem coarseMapOf_eq_descMap (c : E.Coarsening hE) (a : Fin G.na) :
    coarseMapOf c a = descMap (E.map a) (hE.dom a) (hE.cod a) (c.fib (G.src a)) (c.fib (G.tgt a))
      (c.closed a) := rfl

end ZBundle

section Facts
variable {f : ZMap L} {Zd Zc : Zigzag L} {ed : f.dom = Zd} {ec : f.cod = Zc}
  {e₁ : LCoarsening (ofZigzag Zd)} {e₂ : LCoarsening (ofZigzag Zc)} {hcl : DescClosed f ed ec e₁ e₂}

theorem descMap_sing_rIdx (j : Fin Zd.len) (hj : ret e₁.map j = true) :
    (descMap f ed ec e₁ e₂ hcl).sing (rIdx _ j hj) =
      rIdx e₂.map (Fin.cast (congrArg Zigzag.len ec) (f.sing (Fin.cast (congrArg Zigzag.len ed).symm j)))
        (hcl j hj) := by
  have e := e₁.back_rIdx j hj
  apply Fin.ext
  show (e₂.map (sPos (Fin.cast _ (f.sing (Fin.cast _ (e₁.back (rIdx e₁.map j hj))))))).val / 2 = _
  rw [e]
  rfl

theorem descMap_singC_rIdx (j : Fin Zd.len) (hj : ret e₁.map j = true) :
    (descMap f ed ec e₁ e₂ hcl).singC (rIdx _ j hj) = f.singC (Fin.cast (congrArg Zigzag.len ed).symm j) := by
  show f.singC (Fin.cast _ (e₁.back (rIdx e₁.map j hj))) = _
  rw [e₁.back_rIdx j hj]

theorem pull_descMap_dom : pull e₁.map (ofZigzag (descMap f ed ec e₁ e₂ hcl).dom) = ofZigzag Zd :=
  (congrArg (pull e₁.map) (ofZigzag_toZigzag _)).trans e₁.pull_eq

theorem pull_descMap_cod : pull e₂.map (ofZigzag (descMap f ed ec e₁ e₂ hcl).cod) = ofZigzag Zc :=
  (congrArg (pull e₂.map) (ofZigzag_toZigzag _)).trans e₂.pull_eq

end Facts

/-- Closure along a composite. -/
theorem descClosed_comp {f g : ZMap L} {X Y Z : Zigzag L}
    {ef : f.dom = X} {ef' : f.cod = Y} {eg : g.dom = Y} {eg' : g.cod = Z}
    {e₁ : LCoarsening (ofZigzag X)} {e₂ : LCoarsening (ofZigzag Y)} {e₃ : LCoarsening (ofZigzag Z)}
    (h₁ : DescClosed f ef ef' e₁ e₂) (h₂ : DescClosed g eg eg' e₂ e₃) :
    DescClosed (ZMap.comp f g) ((ZMap.comp_dom f g).trans ef)
      ((ZMap.comp_cod f g (ef'.trans eg.symm)).trans eg') e₁ e₃ := by
  obtain ⟨fd, fc, fs, fr, fsc, frc⟩ := f
  obtain ⟨gd, gc, gs, gr, gsc, grc⟩ := g
  simp only at ef ef' eg eg'
  subst ef ef' eg' eg
  have key : ∀ (F : ZMap L) (_ : F = ⟨fd, gc, fun j => gs (fs j), fun i => fr (gr i),
      fun j => L.comp (fsc j) (gsc (fs j)), fun i => L.comp (frc (gr i)) (grc i)⟩)
      (P1 : F.dom = fd) (P2 : F.cod = gc), DescClosed F P1 P2 e₁ e₃ := by
    intro F hF P1 P2; subst hF; intro j hj; exact h₂ _ (h₁ j hj)
  exact key _ (ZMap.comp_mk _ _ _ _ _ _ _ _ _ _ _) _ _

/-! ## The Wraith dual descends -/

/-- **The Wraith dual descends.**  Let `s` be monotone and let `s'` be its descent along
coarsenings `c` (source) and `d` (target), on retained singulars.  If `d` sends `r_i` to
`r_{i'}`, then `c` sends the regular dual to `i` to the coarse regular dual to `i'`. -/
theorem map_rPos_regDual {k k' m m' : ℕ} {c : Pos k → Pos m} {d : Pos k' → Pos m'}
    (hc : IsCoarsening c) (hd : IsCoarsening d) {s : Fin k → Fin k'} (hs : Monotone s)
    {s' : Fin m → Fin m'} (hs' : Monotone s')
    (hcl : ∀ j, ret c j = true → ret d (s j) = true)
    (hsd : ∀ j (hj : ret c j = true), s' (rIdx c j hj) = rIdx d (s j) (hcl j hj))
    {i : Fin (k' + 1)} {i' : Fin (m' + 1)} (hi : d (rPos i) = rPos i') :
    c (rPos (regDual s i)) = rPos (regDual s' i') := by
  obtain ⟨q, hq⟩ := Dense.exists_map_rPos hc (regDual s i)
  rw [hq]
  congr 1
  symm
  apply regDual_ext hs'
  intro k₀
  obtain ⟨j, hj, rfl⟩ := exists_rIdx hc k₀
  have hdo : (d (sPos (s j))).val % 2 = 1 := ret_iff.mp (hcl j hj)
  have hco : (c (sPos j)).val % 2 = 1 := ret_iff.mp hj
  rw [hsd j hj]
  -- source side: `rIdx j < q ↔ j < regDual s i ↔ s j < i`
  have h1 : (rIdx c j hj).val < q.val ↔ j.val < (regDual s i).val := by
    have := hc.lt_iff_of_parity (p := sPos j) (q := rPos (regDual s i))
      (by rw [hq, hco]; simp only [rPos_val]; omega)
    rw [hq] at this
    simp only [rIdx_val, Fin.lt_def, sPos_val, rPos_val] at this ⊢
    constructor
    · intro h; have := this.mpr (by omega); omega
    · intro h; have := this.mp (by omega); omega
  have h2 : (rIdx d (s j) (hcl j hj)).val < i'.val ↔ (s j).val < i.val := by
    have := hd.lt_iff_of_parity (p := sPos (s j)) (q := rPos i)
      (by rw [hi, hdo]; simp only [rPos_val]; omega)
    rw [hi] at this
    simp only [rIdx_val, Fin.lt_def, sPos_val, rPos_val] at this ⊢
    constructor
    · intro h; have := this.mpr (by omega); omega
    · intro h; have := this.mp (by omega); omega
  rw [h1, h2]
  exact lt_regDual_iff hs j i

/-! ## Lawful levels -/

section Lawful
variable (hL : Lawful L)
include hL

/-- Over a lawful level, a valid map has constant regular components across every
deleted target singular. -/
theorem descMap_regC_const {f : ZMap L} (hf : f.OK) {Zd Zc : Zigzag L} (ed : f.dom = Zd)
    (ec : f.cod = Zc) (e₁ : LCoarsening (ofZigzag Zd)) (e₂ : LCoarsening (ofZigzag Zc))
    (hcl : DescClosed f ed ec e₁ e₂) (i : Fin Zc.len) (hi : ret e₂.map i = false) :
    f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.castSucc) =
      f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.succ) := by
  refine regC_eq_of_triv_cast hL hf ed ec i (Dense.triv_of_del e₂ hi) fun j hj =>
    Dense.triv_of_del e₁ ?_
  cases h : ret e₁.map j
  · rfl
  · have := hcl j h
    rw [hj] at this
    exact absurd (this.symm.trans hi) (by decide)

/-- A descended map of a valid map is valid. -/
theorem descMap_ok {f : ZMap L} (hf : f.OK) {Zd Zc : Zigzag L} (ed : f.dom = Zd)
    (ec : f.cod = Zc) (e₁ : LCoarsening (ofZigzag Zd)) (e₂ : LCoarsening (ofZigzag Zc))
    (hcl : DescClosed f ed ec e₁ e₂) : (descMap f ed ec e₁ e₂ hcl).OK :=
  desc_ok_cast hf ed ec e₁.isCoarsening e₂.isCoarsening pull_descMap_dom pull_descMap_cod
    (fun j hj => (congrArg sPos (descMap_sing_rIdx j hj)).trans (sPos_rIdx _ _ _)) rfl
    (fun j hj => descMap_singC_rIdx j hj) (fun i' => ⟨_, e₂.map_rep i', rfl⟩)
    (descMap_regC_const hL hf ed ec e₁ e₂ hcl)

omit hL in
/-- `descMap` only depends on the map, not on the proofs. -/
theorem descMap_congr {f f' : ZMap L} (h : f = f') {Zd Zc : Zigzag L} (ed : f.dom = Zd)
    (ec : f.cod = Zc) (ed' : f'.dom = Zd) (ec' : f'.cod = Zc) (e₁ : LCoarsening (ofZigzag Zd))
    (e₂ : LCoarsening (ofZigzag Zc)) (hcl : DescClosed f ed ec e₁ e₂) (hcl' : DescClosed f' ed' ec' e₁ e₂) :
    descMap f ed ec e₁ e₂ hcl = descMap f' ed' ec' e₁ e₂ hcl' := by
  subst h; rfl

omit hL in
theorem rIdx_congr {k m : ℕ} (c : Pos k → Pos m) {j j' : Fin k} (h : j = j') (hj : ret c j = true)
    (hj' : ret c j' = true) : rIdx c j hj = rIdx c j' hj' := by
  subst h; rfl

/-- **Descending commutes with composition**, over a lawful level. -/
theorem descMap_comp {f g : ZMap L} (hf : f.OK) (hg : g.OK) {X Y Z : Zigzag L}
    (ef : f.dom = X) (ef' : f.cod = Y) (eg : g.dom = Y) (eg' : g.cod = Z)
    (e₁ : LCoarsening (ofZigzag X)) (e₂ : LCoarsening (ofZigzag Y)) (e₃ : LCoarsening (ofZigzag Z))
    (h₁ : DescClosed f ef ef' e₁ e₂) (h₂ : DescClosed g eg eg' e₂ e₃)
    (h₃ : DescClosed (ZMap.comp f g) ((ZMap.comp_dom f g).trans ef)
      ((ZMap.comp_cod f g (ef'.trans eg.symm)).trans eg') e₁ e₃) :
    ZMap.comp (descMap f ef ef' e₁ e₂ h₁) (descMap g eg eg' e₂ e₃ h₂) =
      descMap (ZMap.comp f g) _ _ e₁ e₃ h₃ := by
  have hconst := descMap_regC_const hL hf ef ef' e₁ e₂ h₁
  have hmono' := (descMap_ok hL hg eg eg' e₂ e₃ h₂).mono
  obtain ⟨fd, fc, fs, fr, fsc, frc⟩ := f
  obtain ⟨gd, gc, gs, gr, gsc, grc⟩ := g
  simp only at ef ef' eg eg'
  subst ef ef' eg' eg
  have hgr : gr = regDual gs := hg.reg_eq
  have hm1 : ∀ j, ret e₁.map j = true → ret e₂.map (fs j) = true := h₁
  have hm2 : ∀ j, ret e₂.map j = true → ret e₃.map (gs j) = true := h₂
  have hm3 : ∀ j, ret e₁.map j = true → ret e₃.map (gs (fs j)) = true := fun j h => hm2 _ (hm1 j h)
  let S₁ : Fin e₁.m → Fin e₂.m := fun j' => rIdx e₂.map (fs (e₁.back j')) (hm1 _ (e₁.ret_back j'))
  let S₂ : Fin e₂.m → Fin e₃.m := fun j' => rIdx e₃.map (gs (e₂.back j')) (hm2 _ (e₂.ret_back j'))
  let S₃ : Fin e₁.m → Fin e₃.m := fun j' => rIdx e₃.map (gs (fs (e₁.back j'))) (hm3 _ (e₁.ret_back j'))
  have hS : (fun j' => S₂ (S₁ j')) = S₃ := funext fun j' =>
    rIdx_congr _ (congrArg gs (e₂.back_rIdx _ _)) _ _
  have eL : ZMap.comp (descMap ⟨fd, gd, fs, fr, fsc, frc⟩ rfl rfl e₁ e₂ h₁)
      (descMap ⟨gd, gc, gs, gr, gsc, grc⟩ rfl rfl e₂ e₃ h₂) =
      ⟨e₁.tgt.toZigzag, e₃.tgt.toZigzag, fun j' => S₂ (S₁ j'), fun i => regDual S₁ (regDual S₂ i),
        fun j' => L.comp (fsc (e₁.back j')) (gsc (e₂.back (S₁ j'))),
        fun i' => L.comp (frc (e₂.rep (regDual S₂ i'))) (grc (e₃.rep i'))⟩ :=
    ZMap.comp_mk _ _ _ _ _ _ _ _ _ _ _
  have eR : descMap (ZMap.comp ⟨fd, gd, fs, fr, fsc, frc⟩ ⟨gd, gc, gs, gr, gsc, grc⟩)
      ((ZMap.comp_dom _ _).trans rfl) ((ZMap.comp_cod _ _ rfl).trans rfl) e₁ e₃ h₃ =
      ⟨e₁.tgt.toZigzag, e₃.tgt.toZigzag, S₃, regDual S₃,
        fun j' => L.comp (fsc (e₁.back j')) (gsc (fs (e₁.back j'))),
        fun i' => L.comp (frc (gr (e₃.rep i'))) (grc (e₃.rep i'))⟩ :=
    descMap_congr (ZMap.comp_mk _ _ _ _ _ _ _ _ _ _ _) _ _ rfl rfl e₁ e₃ h₃ hm3
  rw [eL, eR]
  congr 1
  · funext i
    rw [← hS]
    exact (regDual_comp hmono' S₁ i).symm
  · funext j'
    rw [e₂.back_rIdx]
  · funext i'
    congr 1
    -- both middle regulars are sent by `e₂` to the coarse dual of `i'`
    have key := map_rPos_regDual e₂.isCoarsening e₃.isCoarsening hg.mono hmono' hm2
      (fun j hj => descMap_sing_rIdx (hcl := h₂) j hj) (e₃.map_rep i')
    rw [← hgr] at key
    apply regC_eq_of_collapse (f := ⟨fd, gd, fs, fr, fsc, frc⟩) e₂.isCoarsening
      (fun u hu => by simpa using hconst u hu)
    rw [e₂.map_rep]
    exact key.symm

end Lawful

end Diagram.Theory.Normalize
