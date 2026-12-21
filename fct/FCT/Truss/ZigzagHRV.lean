module

public import FCT.Truss.Zigzag
public import FCT.Truss.Determination
public import Diagram.Theory.Normalize.Relative.RegDual

/-!
# HRV zigzag maps are labelled bordisms (PLAN B1, ZZ1 converse)

`Zig C` (`FCT.Truss.Zigzag`) has as morphisms the labelled bordisms between open coordinate
1-trusses.  Heidemann–Reutter–Vicary (arXiv:2205.08952, Def. zigzag-map `:509–559`; row `ZZ1`)
define a zigzag map `X ⟶ Y` as data: a monotone singular map `fˢ : Fin k →o Fin l`, singular
slices `X(s_j) ⟶ Y(s_(fˢ j))`, regular slices `X(r_(fʳ i)) ⟶ Y(r_i)` over the dual regular map
`fʳ = (R fˢ)ᵒᵖ`, and four commuting squares.  This file proves that the two hom sets agree.

## Main declarations

* `Zig.Hom.fr_eq_regDual`: the regular map of a labelled bordism is the Wraith dual of its
  singular map, `fʳ = regDual fˢ` (diagram's `Diagram.Theory.Shape.regDual`, HRV's
  `min ({j | fˢ j ≥ i} ∪ {k})`).
* `Zig.HRVHom X Y`: HRV zigzag maps, with the regular slices indexed by `regDual fs` and the
  square axioms `left`, `right`, `inner`, `empty` in the form of `Zig.Hom.sq_left` etc. (the
  same four conditions as diagram's `ZMap.OK`).
* **`Zig.homEquiv : (X ⟶ Y) ≃ HRVHom X Y`**: a labelled bordism of zigzags is the same as an HRV
  zigzag map.  The forward map reads off `Zig.Hom.fs`, `sslice`, `rslice`; the inverse builds
  the labelled bordism over `Coord.openBordism fs` from cross labels (`LBordism.ofCross`).
  Injectivity is singular determination (`Coord.eq_openBordism`) plus `LBordism.ext`.  For the
  inverse, every related pair `(a, b)` factors through a related singular–singular or
  regular–regular pair, `a ≤ s_j ~ s_(fs j) = b` or `a = r_(regDual fs i) ~ r_i ≤ b`
  (`HRVHom.IsCand`, `HRVHom.isCand_exists`); any two such factorizations give the same morphism
  (`HRVHom.isCand_unique`), and the four cases of that are exactly HRV's four squares.
* Comparison with diagram's model `Diagram.Theory.Shape.Level.zz` (for `C : Type`, homs in
  `Type`): `catLevel C` is the level of morphisms of `C`; `Zig.toZigzag` gives valid zigzags
  (`Zig.toZigzag_ok`) and `HRVHom.toZMap` valid zigzag maps (`HRVHom.toZMap_ok`), injectively
  (`HRVHom.toZMap_injective`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory
open Diagram.Theory.Shape (regDual)

universe u₁ v₁

/-! ### Positions in `Open k` -/

namespace Coord

variable {k l : ℕ}

lemma Open.ext_iff' {a b : Open k} : a = b ↔ a.idx.val = b.idx.val :=
  ⟨fun h => h ▸ rfl, fun h => Coord.ext (Fin.ext h)⟩

@[simp] lemma Open.reg_val (i : Fin (k + 1)) : (Open.reg i).idx.val = 2 * i.val := rfl

@[simp] lemma Open.sing_val (j : Fin k) : (Open.sing j).idx.val = 2 * j.val + 1 := rfl

lemma Open.le_iff {a b : Open k} : a ≤ b ↔
    a.idx.val = b.idx.val ∨
      (a.idx.val % 2 = 0 ∧ (a.idx.val + 1 = b.idx.val ∨ b.idx.val + 1 = a.idx.val)) := by
  rw [le_def, Open.ext_iff']
  unfold IsReg Adj
  simp only [Fin.val_one]
  exact or_congr Iff.rfl (and_congr ⟨fun h => by omega, fun h => by omega⟩ Iff.rfl)

/-- Every element of `Open k` is regular or singular. -/
lemma Open.cases (a : Open k) : (∃ p, a = Open.reg p) ∨ ∃ j, a = Open.sing j := by
  have := a.idx.isLt
  by_cases hp : a.idx.val % 2 = 0
  · exact Or.inl ⟨⟨a.idx.val / 2, by omega⟩, Open.ext_iff'.2 (by simp only [Open.reg_val]; omega)⟩
  · exact Or.inr ⟨⟨a.idx.val / 2, by omega⟩, Open.ext_iff'.2 (by simp only [Open.sing_val]; omega)⟩

lemma Open.reg_injective : Function.Injective (Open.reg (k := k)) := fun i i' h =>
  Fin.ext (by have := congrArg (fun a : Open k => a.idx.val) h; simp at this; omega)

lemma Open.sing_injective : Function.Injective (Open.sing (k := k)) := fun j j' h =>
  Fin.ext (by have := congrArg (fun a : Open k => a.idx.val) h; simp at this; omega)

lemma Open.reg_le_sing_iff {p : Fin (k + 1)} {j : Fin k} :
    Open.reg p ≤ Open.sing j ↔ p = j.castSucc ∨ p = j.succ := by
  rw [Open.le_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [Open.reg_val, Open.sing_val, Fin.val_castSucc, Fin.val_succ]
  omega

lemma Open.le_sing_iff {a : Open k} {j : Fin k} :
    a ≤ Open.sing j ↔ a = Open.sing j ∨ a = Open.reg j.castSucc ∨ a = Open.reg j.succ := by
  rw [Open.le_iff, Open.ext_iff', Open.ext_iff', Open.ext_iff']
  simp only [Open.reg_val, Open.sing_val, Fin.val_castSucc, Fin.val_succ]
  omega

lemma Open.eq_of_le_reg {a : Open k} {p : Fin (k + 1)} (h : a ≤ Open.reg p) : a = Open.reg p := by
  rw [Open.le_iff] at h
  rw [Open.ext_iff']
  simp only [Open.reg_val] at h ⊢
  omega

lemma Open.eq_of_sing_le {b : Open k} {j : Fin k} (h : Open.sing j ≤ b) : b = Open.sing j := by
  rw [Open.le_iff] at h
  rw [Open.ext_iff']
  simp only [Open.sing_val] at h ⊢
  omega

/-! ### The relation of `openBordism g` on regular and singular elements -/

variable (g : Fin k →o Fin l)

lemma extMap_val (j : Fin k) : extMap g j.val = (g j).val := by simp [extMap]

/-- A sufficient condition for `regDual g i = p`: the singular heights below `p` map below `i`,
those from `p` on map to `i` or above. -/
lemma regDual_eq_of (i : Fin (l + 1)) (p : Fin (k + 1))
    (h₁ : ∀ j : Fin k, j.val + 1 = p.val → (g j).val < i.val)
    (h₂ : ∀ j : Fin k, j.val = p.val → i.val ≤ (g j).val) : regDual g i = p := by
  refine Diagram.Theory.Normalize.Relative.regDual_ext g.monotone i p fun j => ⟨fun hj => ?_, ?_⟩
  · have hp : p.val - 1 < k := by omega
    have := g.monotone (show j ≤ ⟨p.val - 1, hp⟩ from Fin.mk_le_mk.2 (by omega))
    have := h₁ ⟨p.val - 1, hp⟩ (by simp only; omega)
    exact lt_of_le_of_lt (Fin.le_def.1 ‹g j ≤ _›) this
  · intro hg
    by_contra hj
    have hp : p.val < k := by omega
    have := g.monotone (show (⟨p.val, hp⟩ : Fin k) ≤ j from Fin.mk_le_mk.2 (by omega))
    have := h₂ ⟨p.val, hp⟩ rfl
    have : (g ⟨p.val, hp⟩).val ≤ (g j).val := ‹g _ ≤ g j›
    omega

lemma openRel_sing {j : Fin k} {b : Open l} (h : openRel g (Open.sing j) b) :
    b = Open.sing (g j) := by
  obtain ⟨h₁, h₂⟩ := h
  rw [Open.sing_val, lo_odd', extMap_val] at h₁
  rw [Open.sing_val, hi_odd', extMap_val] at h₂
  rw [Open.ext_iff', Open.sing_val]
  omega

/-- On regular elements the relation of `openBordism g` is the graph of `regDual g`. -/
lemma regDual_of_openRel_reg {p : Fin (k + 1)} {i : Fin (l + 1)}
    (h : openRel g (Open.reg p) (Open.reg i)) : regDual g i = p := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [Open.reg_val] at h₁ h₂
  rw [lo_even] at h₁
  rw [hi_even] at h₂
  refine regDual_eq_of g i p (fun j hj => ?_) (fun j hj => ?_)
  · rw [ite_eq_right (by omega), show p.val - 1 = j.val by omega, extMap_val] at h₁
    omega
  · rw [ite_eq_right (by have := j.isLt; omega), show p.val = j.val by omega, extMap_val] at h₂
    omega

lemma openRel_reg_sing {p : Fin (k + 1)} {m : Fin l} (h : openRel g (Open.reg p) (Open.sing m)) :
    (∃ j : Fin k, j.succ = p ∧ g j = m) ∨ regDual g m.castSucc = p := by
  by_cases hex : ∃ j : Fin k, j.succ = p ∧ g j = m
  · exact Or.inl hex
  refine Or.inr (regDual_eq_of g _ p (fun j hj => ?_) (fun j hj => ?_))
  · obtain ⟨h₁, -⟩ := h
    rw [Open.reg_val, lo_even, ite_eq_right (by omega), show p.val - 1 = j.val by omega,
      extMap_val] at h₁
    simp only [Open.sing_val] at h₁
    have hne : g j ≠ m := fun he => hex ⟨j, Fin.ext (by simp; omega), he⟩
    have := Fin.val_ne_of_ne hne
    simp only [Fin.val_castSucc]
    omega
  · obtain ⟨-, h₂⟩ := h
    rw [Open.reg_val, hi_even, ite_eq_right (by have := j.isLt; omega), show p.val = j.val by omega,
      extMap_val] at h₂
    simp only [Open.sing_val] at h₂
    simp only [Fin.val_castSucc]
    omega

end Coord

/-! ### The regular map is the Wraith dual -/

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

open Coord

namespace Hom

variable {X Y : Zig C}

/-- A morphism of zigzags is the open bordism of its singular map (singular determination). -/
theorem bord_eq (f : X ⟶ Y) : bord f = openBordism (fs f) :=
  eq_openBordism (fs f) (bord f) (rel_fs f)

/-- **`fʳ = regDual fˢ`**: the regular map of a morphism of zigzags is the Wraith dual of its
singular map (HRV's `fʳ = (R fˢ)ᵒᵖ`). -/
theorem fr_eq_regDual (f : X ⟶ Y) (i : Fin (Y.len + 1)) : fr f i = regDual (fs f) i := by
  have h := rel_fr f i
  rw [bord_eq f] at h
  exact (regDual_of_openRel_reg (fs f) h).symm

/-- Morphisms of zigzags with equal bordisms and equal cross labels are equal. -/
theorem ext' {f f' : X ⟶ Y} (hB : bord f = bord f')
    (h : ∀ ⦃a b⦄ (hab : (bord f).rel a b) (hab' : (bord f').rel a b),
      (lab f).crossLabel hab = (lab f').crossLabel hab') : f = f' := by
  obtain ⟨B, F⟩ := f
  obtain ⟨B', F'⟩ := f'
  obtain rfl : B = B' := hB
  exact congrArg (Sigma.mk B) (LBordism.ext fun a b hab => h hab hab)

end Hom

/-! ### HRV zigzag maps -/

/-- An **HRV zigzag map** `X ⟶ Y` (HRV Def. zigzag-map): a monotone singular map, singular
slices, regular slices over the Wraith dual `regDual fs`, and the four square axioms. -/
structure HRVHom (X Y : Zig C) where
  /-- The singular map. -/
  fs : Fin X.len →o Fin Y.len
  /-- The singular slices `X(s_j) ⟶ Y(s_(fs j))`. -/
  sslice : ∀ j, X.sing j ⟶ Y.sing (fs j)
  /-- The regular slices `X(r_(regDual fs i)) ⟶ Y(r_i)`. -/
  rslice : ∀ i, X.reg (regDual fs i) ⟶ Y.reg i
  /-- Left boundary square, at a fibre-initial column. -/
  left : ∀ j (hj : regDual fs (fs j).castSucc = j.castSucc),
    rslice (fs j).castSucc ≫ Y.fwd (fs j) = eqToHom (congrArg X.reg hj) ≫ X.fwd j ≫ sslice j
  /-- Right boundary square, at a fibre-final column. -/
  right : ∀ j (hj : regDual fs (fs j).succ = j.succ),
    rslice (fs j).succ ≫ Y.bwd (fs j) = eqToHom (congrArg X.reg hj) ≫ X.bwd j ≫ sslice j
  /-- Interior triangle, consecutive columns in one fibre. -/
  inner : ∀ j j' (hjj : j.succ = j'.castSucc) (hfs : fs j = fs j'),
    X.bwd j ≫ sslice j = eqToHom (congrArg X.reg hjj) ≫ X.fwd j' ≫ sslice j' ≫
      eqToHom (congrArg Y.sing hfs.symm)
  /-- Empty-fibre square. -/
  empty : ∀ i (hi : regDual fs i.castSucc = regDual fs i.succ),
    rslice i.castSucc ≫ Y.fwd i = eqToHom (congrArg X.reg hi) ≫ rslice i.succ ≫ Y.bwd i

namespace HRVHom

variable {X Y : Zig C}

theorem ext {H H' : HRVHom X Y} (hfs : H.fs = H'.fs)
    (hs : ∀ j, H.sslice j ≫ eqToHom (by rw [hfs]) = H'.sslice j)
    (hr : ∀ i, eqToHom (by rw [hfs]) ≫ H.rslice i = H'.rslice i) : H = H' := by
  obtain ⟨fs, s, r, _, _, _, _⟩ := H
  obtain ⟨fs', s', r', _, _, _, _⟩ := H'
  obtain rfl : fs = fs' := hfs
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hs hr
  obtain rfl : s = s' := funext hs
  obtain rfl : r = r' := funext hr
  rfl

variable (H : HRVHom X Y)

open Coord

/-! #### Factorizations through singular–singular and regular–regular pairs -/

/-- The composite through a singular pair: `a ≤ s_j ~ s_(fs j) = b`. -/
def candA (j : Fin X.len) {a : Open X.len} {b : Open Y.len} (h₁ : a ≤ Open.sing j)
    (h₂ : Open.sing (H.fs j) = b) : X.label.obj a ⟶ Y.label.obj b :=
  X.label.map (homOfLE h₁) ≫ H.sslice j ≫ eqToHom (congrArg Y.label.obj h₂)

/-- The composite through a regular pair: `a = r_(regDual fs i) ~ r_i ≤ b`. -/
def candB (i : Fin (Y.len + 1)) {a : Open X.len} {b : Open Y.len}
    (h₁ : a = Open.reg (regDual H.fs i)) (h₂ : Open.reg i ≤ b) : X.label.obj a ⟶ Y.label.obj b :=
  eqToHom (congrArg X.label.obj h₁) ≫ H.rslice i ≫ Y.label.map (homOfLE h₂)

/-- `c` is the composite of some factorization through a singular or a regular pair. -/
def IsCand (a : Open X.len) (b : Open Y.len) (c : X.label.obj a ⟶ Y.label.obj b) : Prop :=
  (∃ j h₁ h₂, c = H.candA j h₁ h₂) ∨ ∃ i h₁ h₂, c = H.candB i h₁ h₂

omit [Category.{v₁} C] in
lemma _root_.FCT.Truss.Zig.map_homOfLE_src {P : Type*} [Preorder P] {D : Type*} [Category D]
    (L : P ⥤ D) {a a' b : P} (e : a = a') (h : a ≤ b) (h' : a' ≤ b) :
    L.map (homOfLE h) = eqToHom (congrArg L.obj e) ≫ L.map (homOfLE h') := by
  subst e; simp

lemma candA_inner (j j' : Fin X.len) (hjj : j.succ = j'.castSucc) {b : Open Y.len}
    (h₁ : Open.reg j.succ ≤ Open.sing j) (h₁' : Open.reg j.succ ≤ Open.sing j')
    (h₂ : Open.sing (H.fs j) = b) (h₂' : Open.sing (H.fs j') = b) :
    H.candA j h₁ h₂ = H.candA j' h₁' h₂' := by
  have hg : H.fs j = H.fs j' := Open.sing_injective (h₂.trans h₂'.symm)
  have e : X.label.map (homOfLE h₁') = eqToHom (congrArg X.reg hjj) ≫ X.fwd j' :=
    map_homOfLE_src X.label (congrArg Open.reg hjj) _ _
  unfold candA
  rw [e]
  change X.bwd j ≫ _ = _
  rw [← Category.assoc, H.inner j j' hjj hg]
  simp

lemma candA_eq_candA (j j' : Fin X.len) {a : Open X.len} {b : Open Y.len} (h₁ : a ≤ Open.sing j)
    (h₁' : a ≤ Open.sing j') (h₂ : Open.sing (H.fs j) = b) (h₂' : Open.sing (H.fs j') = b) :
    H.candA j h₁ h₂ = H.candA j' h₁' h₂' := by
  by_cases hjj : j = j'
  · subst hjj; rfl
  have hv : j.val ≠ j'.val := fun h => hjj (Fin.ext h)
  rcases Open.le_sing_iff.1 h₁ with e | e | e <;> rcases Open.le_sing_iff.1 h₁' with e' | e' | e' <;>
    have e'' := e.symm.trans e' <;> rw [Open.ext_iff'] at e'' <;>
    simp only [Open.reg_val, Open.sing_val, Fin.val_castSucc, Fin.val_succ] at e'' <;>
    try omega
  · subst e'
    exact (H.candA_inner j' j (Fin.ext (by simp; omega)) h₁' h₁ h₂' h₂).symm
  · subst e
    exact H.candA_inner j j' (Fin.ext (by simp; omega)) h₁ h₁' h₂ h₂'

lemma candB_eq_candB (i i' : Fin (Y.len + 1)) {a : Open X.len} {b : Open Y.len}
    (h₁ : a = Open.reg (regDual H.fs i)) (h₁' : a = Open.reg (regDual H.fs i'))
    (h₂ : Open.reg i ≤ b) (h₂' : Open.reg i' ≤ b) : H.candB i h₁ h₂ = H.candB i' h₁' h₂' := by
  by_cases hii : i = i'
  · subst hii; rfl
  have hv : i.val ≠ i'.val := fun h => hii (Fin.ext h)
  have hd : regDual H.fs i = regDual H.fs i' := Open.reg_injective (h₁.symm.trans h₁')
  subst h₁
  -- `b` is singular, adjacent to both `r_i` and `r_i'`.
  rcases Open.cases b with ⟨q, rfl⟩ | ⟨m, rfl⟩
  · rw [Open.eq_of_le_reg h₂ |> Open.reg_injective] at hii
    exact absurd (Open.reg_injective (Open.eq_of_le_reg h₂')) (Ne.symm (by
      rintro rfl; exact hii rfl))
  rcases Open.reg_le_sing_iff.1 h₂ with rfl | rfl <;>
    rcases Open.reg_le_sing_iff.1 h₂' with rfl | rfl
  · exact absurd rfl hii
  · unfold candB
    change _ ≫ _ ≫ Y.fwd m = _ ≫ _ ≫ Y.bwd m
    rw [H.empty m hd]
    simp
  · unfold candB
    change _ ≫ _ ≫ Y.bwd m = _ ≫ _ ≫ Y.fwd m
    rw [H.empty m hd.symm]
    simp
  · exact absurd rfl hii

lemma candA_eq_candB (j : Fin X.len) (i : Fin (Y.len + 1)) {a : Open X.len} {b : Open Y.len}
    (h₁ : a ≤ Open.sing j) (h₂ : Open.sing (H.fs j) = b) (h₁' : a = Open.reg (regDual H.fs i))
    (h₂' : Open.reg i ≤ b) : H.candA j h₁ h₂ = H.candB i h₁' h₂' := by
  subst h₂ h₁'
  have hlt := Diagram.Theory.Normalize.Relative.lt_regDual_iff H.fs.monotone j i
  rcases Open.reg_le_sing_iff.1 h₁ with hd | hd <;>
    rcases Open.reg_le_sing_iff.1 h₂' with rfl | rfl
  · -- fibre-initial: the left square
    unfold candA candB
    rw [map_homOfLE_src X.label (congrArg Open.reg hd) _ (Open.reg_lt_sing j).1.le]
    change _ = _ ≫ _ ≫ Y.fwd (H.fs j)
    rw [H.left j hd]
    simp
    rfl
  · rw [hd] at hlt; simp at hlt
  · rw [hd] at hlt; simp at hlt
  · -- fibre-final: the right square
    unfold candA candB
    rw [map_homOfLE_src X.label (congrArg Open.reg hd) _ (Open.reg_lt_sing j).2.le]
    change _ = _ ≫ _ ≫ Y.bwd (H.fs j)
    rw [H.right j hd]
    simp
    rfl

/-- **Any two factorizations agree**: this is where the four square axioms are used. -/
theorem isCand_unique {a : Open X.len} {b : Open Y.len} {c c' : X.label.obj a ⟶ Y.label.obj b}
    (hc : H.IsCand a b c) (hc' : H.IsCand a b c') : c = c' := by
  rcases hc with ⟨j, h₁, h₂, rfl⟩ | ⟨i, h₁, h₂, rfl⟩ <;>
    rcases hc' with ⟨j', h₁', h₂', rfl⟩ | ⟨i', h₁', h₂', rfl⟩
  · exact H.candA_eq_candA j j' h₁ h₁' h₂ h₂'
  · exact H.candA_eq_candB j i' h₁ h₂ h₁' h₂'
  · exact (H.candA_eq_candB j' i h₁' h₂' h₁ h₂).symm
  · exact H.candB_eq_candB i i' h₁ h₁' h₂ h₂'

/-- **Every related pair factors** through a singular or a regular pair. -/
theorem isCand_exists {a : Open X.len} {b : Open Y.len} (h : openRel H.fs a b) :
    ∃ c, H.IsCand a b c := by
  rcases Open.cases a with ⟨p, rfl⟩ | ⟨j, rfl⟩
  · rcases Open.cases b with ⟨i, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨_, Or.inr ⟨i, congrArg Open.reg (regDual_of_openRel_reg H.fs h).symm, le_rfl, rfl⟩⟩
    · rcases openRel_reg_sing H.fs h with ⟨j, rfl, rfl⟩ | hd
      · exact ⟨_, Or.inl ⟨j, (Open.reg_lt_sing j).2.le, rfl, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨m.castSucc, congrArg Open.reg hd.symm, (Open.reg_lt_sing m).1.le, rfl⟩⟩
  · exact ⟨_, Or.inl ⟨j, le_rfl, (openRel_sing H.fs h).symm, rfl⟩⟩

/-! #### The labelled bordism of an HRV map -/

/-- The cross labels of the labelled bordism of `H`. -/
noncomputable def κ ⦃a : Open X.len⦄ ⦃b : Open Y.len⦄ (h : (openBordism H.fs).rel a b) :
    X.label.obj a ⟶ Y.label.obj b :=
  (H.isCand_exists h).choose

lemma isCand_κ {a : Open X.len} {b : Open Y.len} (h : (openBordism H.fs).rel a b) :
    H.IsCand a b (H.κ h) :=
  (H.isCand_exists h).choose_spec

lemma κ_eq {a : Open X.len} {b : Open Y.len} (h : (openBordism H.fs).rel a b)
    {c : X.label.obj a ⟶ Y.label.obj b} (hc : H.IsCand a b c) : H.κ h = c :=
  H.isCand_unique (H.isCand_κ h) hc

lemma κ_natural_left ⦃a a' : Open X.len⦄ ⦃b : Open Y.len⦄ (f : a ⟶ a')
    (h : (openBordism H.fs).rel a' b) :
    X.label.map f ≫ H.κ h = H.κ ((openBordism H.fs).isBordism.mono (leOfHom f) le_rfl h) := by
  refine (H.κ_eq _ ?_).symm
  rcases H.isCand_κ h with ⟨j, h₁, h₂, hc⟩ | ⟨i, h₁, h₂, hc⟩
  · refine Or.inl ⟨j, (leOfHom f).trans h₁, h₂, ?_⟩
    rw [hc, candA, candA, ← Category.assoc, ← Functor.map_comp]
    rfl
  · obtain rfl : a = a' := (Open.eq_of_le_reg (h₁ ▸ leOfHom f)).trans h₁.symm
    refine Or.inr ⟨i, h₁, h₂, ?_⟩
    rw [hc, Subsingleton.elim f (𝟙 a), CategoryTheory.Functor.map_id, Category.id_comp]

lemma κ_natural_right ⦃a : Open X.len⦄ ⦃b b' : Open Y.len⦄ (h : (openBordism H.fs).rel a b)
    (g : b ⟶ b') :
    H.κ h ≫ Y.label.map g = H.κ ((openBordism H.fs).isBordism.mono le_rfl (leOfHom g) h) := by
  refine (H.κ_eq _ ?_).symm
  rcases H.isCand_κ h with ⟨j, h₁, h₂, hc⟩ | ⟨i, h₁, h₂, hc⟩
  · obtain rfl : b' = b := (Open.eq_of_sing_le (h₂ ▸ leOfHom g)).trans h₂
    refine Or.inl ⟨j, h₁, h₂, ?_⟩
    rw [hc, Subsingleton.elim g (𝟙 b'), CategoryTheory.Functor.map_id, Category.comp_id]
  · refine Or.inr ⟨i, h₁, h₂.trans (leOfHom g), ?_⟩
    rw [hc, candB, candB, Category.assoc, Category.assoc, ← Functor.map_comp]
    rfl

/-- The labelled bordism of an HRV zigzag map, over `openBordism H.fs`. -/
noncomputable def toLBordism : LBordism (openBordism H.fs) X.label Y.label :=
  LBordism.ofCross H.κ H.κ_natural_left H.κ_natural_right

/-- The morphism of zigzags of an HRV zigzag map. -/
noncomputable def toHom : X ⟶ Y := ⟨openBordism H.fs, H.toLBordism⟩

lemma toHom_crossLabel {a : Open X.len} {b : Open Y.len} (h : (Hom.bord H.toHom).rel a b)
    {c : X.label.obj a ⟶ Y.label.obj b} (hc : H.IsCand a b c) :
    (Hom.lab H.toHom).crossLabel h = c :=
  (LBordism.ofCross_crossLabel _ _ _ h).trans (H.κ_eq h hc)

end HRVHom

namespace Hom

variable {X Y : Zig C}

open Coord

/-- The HRV zigzag map of a morphism of zigzags. -/
noncomputable def toHRV (f : X ⟶ Y) : HRVHom X Y where
  fs := fs f
  sslice := sslice f
  rslice i := eqToHom (congrArg X.reg (fr_eq_regDual f i).symm) ≫ rslice f i
  left j hj := by
    rw [Category.assoc, sq_left f j ((fr_eq_regDual f _).trans hj)]
    simp
  right j hj := by
    rw [Category.assoc, sq_right f j ((fr_eq_regDual f _).trans hj)]
    simp
  inner j j' hjj hfs := sq_inner f j j' hjj hfs
  empty i hi := by
    rw [Category.assoc, sq_empty f i
      ((fr_eq_regDual f _).trans (hi.trans (fr_eq_regDual f _).symm))]
    simp

/-- Every factorization of a related pair through the HRV data of `f` is the cross label of
`f`. -/
lemma eq_crossLabel_of_isCand (f : X ⟶ Y) {a : Open X.len} {b : Open Y.len}
    (h : (bord f).rel a b) {c : X.label.obj a ⟶ Y.label.obj b} (hc : (toHRV f).IsCand a b c) :
    c = (lab f).crossLabel h := by
  rcases hc with ⟨j, h₁, h₂, rfl⟩ | ⟨i, h₁, h₂, rfl⟩
  · dsimp only [HRVHom.candA, toHRV, sslice] at h₂ ⊢
    rw [← Category.assoc, LBordism.map_crossLabel,
      LBordism.crossLabel_tgt_congr (lab f) h₂ _ h]
  · subst h₁
    dsimp only [HRVHom.candB, toHRV, rslice] at h ⊢
    rw [eqToHom_refl, Category.id_comp, Category.assoc, LBordism.crossLabel_map,
      LBordism.crossLabel_src_congr (lab f) (congrArg Open.reg (fr_eq_regDual f i).symm)]

end Hom

namespace HRVHom

variable {X Y : Zig C}

open Coord

theorem toHRV_toHom (H : HRVHom X Y) : Hom.toHRV H.toHom = H := by
  have hfs : Hom.fs H.toHom = H.fs := by
    ext j
    exact congrArg Fin.val (Open.sing_injective
      (Hom.sing_fs H.toHom j |>.trans ((Hom.bord H.toHom).sing_eq (Open.sing_dim j)
        (Open.sing_dim (H.fs j)) (openBordism_sing H.fs j))))
  refine ext hfs (fun j => ?_) (fun i => ?_)
  · change (Hom.lab H.toHom).crossLabel (Hom.rel_fs _ j) ≫ _ = _
    rw [H.toHom_crossLabel _ (Or.inl ⟨j, le_rfl, congrArg Open.sing (DFunLike.congr_fun hfs j).symm,
      rfl⟩)]
    simp only [candA, homOfLE_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (by simp : ∀ {A B B' : C} (s : A ⟶ B) (p : B = B') (q : B' = B),
      (s ≫ eqToHom p) ≫ eqToHom q = s) _ _ _
  · change eqToHom _ ≫ eqToHom _ ≫ (Hom.lab H.toHom).crossLabel (Hom.rel_fr _ i) = _
    rw [H.toHom_crossLabel _ (Or.inr ⟨i, congrArg Open.reg ((Hom.fr_eq_regDual _ i).trans
      (by rw [hfs])), le_rfl, rfl⟩)]
    simp only [candB, homOfLE_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (by simp : ∀ {A A' A'' B : C} (s : A ⟶ B) (p : A = A') (q : A' = A'') (r : A'' = A),
      eqToHom p ≫ eqToHom q ≫ eqToHom r ≫ s = s) _ _ _ _

end HRVHom

namespace Hom

variable {X Y : Zig C}

theorem toHom_toHRV (f : X ⟶ Y) : (toHRV f).toHom = f :=
  ext' (bord_eq f).symm fun _ _ hab hab' =>
    (HRVHom.toHom_crossLabel _ hab ((toHRV f).isCand_κ hab)).trans
      (eq_crossLabel_of_isCand f hab' ((toHRV f).isCand_κ hab))

end Hom

/-- **HRV fullness (row ZZ1)**: morphisms of zigzags (labelled bordisms of open coordinate
1-trusses) are exactly HRV zigzag maps. -/
noncomputable def homEquiv (X Y : Zig C) : (X ⟶ Y) ≃ HRVHom X Y where
  toFun := Hom.toHRV
  invFun := HRVHom.toHom
  left_inv := Hom.toHom_toHRV
  right_inv := HRVHom.toHRV_toHom

end Zig

/-! ### Comparison with diagram's dense model `Level.zz` -/

section DiagramComparison

open Diagram.Theory.Shape

/-- The level of morphisms of a small category `C`: a morphism is a typed arrow `⟨a, b, f⟩`,
composition is composition in `C` when the arrows are composable. -/
noncomputable def catLevel (C : Type) [Category.{0} C] : Level := by
  classical
  exact {
    Obj := C
    Mor := Σ a b : C, a ⟶ b
    src f := f.1
    tgt f := f.2.1
    id a := ⟨a, a, 𝟙 a⟩
    comp f g := if h : f.2.1 = g.1 then ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩ else f
    ObjOK _ := True
    MorOK _ := True }

variable {C : Type} [Category.{0} C]

lemma catLevel_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (catLevel C).comp ⟨a, b, f⟩ ⟨b, c, g⟩ = ⟨a, c, f ≫ g⟩ := by
  simp [catLevel]

lemma catLevel_mor_ext {a a' b b' : C} (ea : a = a') (eb : b = b') (f : a ⟶ b) (f' : a' ⟶ b')
    (h : f = eqToHom ea ≫ f' ≫ eqToHom eb.symm) :
    (⟨a, b, f⟩ : (catLevel C).Mor) = ⟨a', b', f'⟩ := by
  subst ea eb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

lemma catLevel_mor_inj {a b : C} {f f' : a ⟶ b}
    (h : (⟨a, b, f⟩ : (catLevel C).Mor) = ⟨a, b, f'⟩) : f = f' := by
  simpa using h

/-- The dense zigzag of a zigzag in a small category. -/
def Zig.toZigzag (X : Zig C) : Zigzag (catLevel C) where
  len := X.len
  reg := X.reg
  sing := X.sing
  fwd j := ⟨_, _, X.fwd j⟩
  bwd j := ⟨_, _, X.bwd j⟩

/-- It is a valid zigzag of `Level.zz`. -/
theorem Zig.toZigzag_ok (X : Zig C) : X.toZigzag.OK :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace Zig.HRVHom

variable {X Y : Zig C}

/-- The dense zigzag map of an HRV zigzag map. -/
def toZMap (H : HRVHom X Y) : ZMap (catLevel C) where
  dom := X.toZigzag
  cod := Y.toZigzag
  sing := H.fs
  reg := regDual H.fs
  singC j := ⟨_, _, H.sslice j⟩
  regC i := ⟨_, _, H.rslice i⟩

/-- **HRV zigzag maps are valid zigzag maps of diagram's `Level.zz`**: the four square axioms are
`ZMap.OK`'s `left`, `right`, `inner`, `empty`. -/
theorem toZMap_ok (H : HRVHom X Y) : H.toZMap.OK where
  dom_ok := X.toZigzag_ok
  cod_ok := Y.toZigzag_ok
  mono := H.fs.monotone
  reg_eq := rfl
  singC_ok _ := trivial
  regC_ok _ := trivial
  singC_src _ := rfl
  singC_tgt _ := rfl
  regC_src _ := rfl
  regC_tgt _ := rfl
  left := fun (i : Fin Y.len) (j : Fin X.len) (hj : regDual H.fs i.castSucc = j.castSucc)
      (hs : H.fs j = i) => by
    subst hs
    change (catLevel C).comp ⟨_, _, X.fwd j⟩ ⟨_, _, H.sslice j⟩ =
      (catLevel C).comp ⟨_, _, H.rslice (H.fs j).castSucc⟩ ⟨_, _, Y.fwd (H.fs j)⟩
    rw [catLevel_comp, catLevel_comp]
    refine catLevel_mor_ext (congrArg X.reg hj.symm) rfl _ _ ?_
    rw [H.left j hj]
    simp
  right := fun (i : Fin Y.len) (j : Fin X.len) (hj : regDual H.fs i.succ = j.succ)
      (hs : H.fs j = i) => by
    subst hs
    change (catLevel C).comp ⟨_, _, X.bwd j⟩ ⟨_, _, H.sslice j⟩ =
      (catLevel C).comp ⟨_, _, H.rslice (H.fs j).succ⟩ ⟨_, _, Y.bwd (H.fs j)⟩
    rw [catLevel_comp, catLevel_comp]
    refine catLevel_mor_ext (congrArg X.reg hj.symm) rfl _ _ ?_
    rw [H.right j hj]
    simp
  inner := fun (j j' : Fin X.len) (hjj : j'.val = j.val + 1) (hfs : H.fs j = H.fs j') => by
    change (catLevel C).comp ⟨_, _, X.bwd j⟩ ⟨_, _, H.sslice j⟩ =
      (catLevel C).comp ⟨_, _, X.fwd j'⟩ ⟨_, _, H.sslice j'⟩
    rw [catLevel_comp, catLevel_comp]
    have hjj' : j.succ = j'.castSucc := Fin.ext (by simp [hjj])
    refine catLevel_mor_ext (congrArg X.reg hjj') (congrArg Y.sing hfs) _ _ ?_
    rw [H.inner j j' hjj' hfs]
    simp only [Category.assoc]
  empty := fun (i : Fin Y.len) (hi : regDual H.fs i.castSucc = regDual H.fs i.succ) => by
    change (catLevel C).comp ⟨_, _, H.rslice i.castSucc⟩ ⟨_, _, Y.fwd i⟩ =
      (catLevel C).comp ⟨_, _, H.rslice i.succ⟩ ⟨_, _, Y.bwd i⟩
    rw [catLevel_comp, catLevel_comp]
    refine catLevel_mor_ext (congrArg X.reg hi) rfl _ _ ?_
    rw [H.empty i hi]
    simp

/-- Distinct HRV zigzag maps give distinct dense zigzag maps. -/
theorem toZMap_injective : Function.Injective (toZMap (X := X) (Y := Y)) := by
  intro H H' h
  obtain ⟨fs, s, r, _, _, _, _⟩ := H
  obtain ⟨fs', s', r', _, _, _, _⟩ := H'
  unfold toZMap at h
  injection h with _ _ hfs hreg hs hr
  obtain rfl : fs = fs' := DFunLike.coe_injective hfs
  obtain rfl : s = s' := funext fun j => catLevel_mor_inj (congrFun hs j)
  obtain rfl : r = r' := funext fun i => catLevel_mor_inj (congrFun hr i)
  rfl

end Zig.HRVHom

/-- The dense zigzag map of a morphism of zigzags. -/
noncomputable def Zig.Hom.toZMap {X Y : Zig C} (f : X ⟶ Y) : ZMap (catLevel C) :=
  (Zig.Hom.toHRV f).toZMap

/-- **Morphisms of zigzags embed into valid zigzag maps of `Level.zz`**, injectively. -/
theorem Zig.Hom.toZMap_ok {X Y : Zig C} (f : X ⟶ Y) : (Zig.Hom.toZMap f).OK :=
  (Zig.Hom.toHRV f).toZMap_ok

theorem Zig.Hom.toZMap_injective {X Y : Zig C} :
    Function.Injective (Zig.Hom.toZMap (X := X) (Y := Y)) :=
  HRVHom.toZMap_injective.comp (Zig.homEquiv X Y).injective

end DiagramComparison

/-! ### Checks -/

section Checks

open Coord Diagram.Theory.Shape

/-- The Wraith dual of the merge `Fin 2 → Fin 1`: `r₀ ↦ r₀`, `r₁ ↦ r₂`. -/
example : regDual (fun _ : Fin 2 => (0 : Fin 1)) 0 = 0 ∧ regDual (fun _ : Fin 2 => (0 : Fin 1)) 1 = 2 :=
  by decide

/-- `fʳ = regDual fˢ` on the nonidentity regular step. -/
example : Zig.Hom.fr regularStepZ = regDual (Zig.Hom.fs regularStepZ) :=
  funext (Zig.Hom.fr_eq_regDual _)

/-- The regular step is a valid zigzag map of diagram's `Level.zz` over `catLevel (Fin 2)`. -/
example : (Zig.Hom.toZMap regularStepZ).OK := Zig.Hom.toZMap_ok _

/-- The HRV map of two points merging, `Fin 2 → Fin 1`, in the walking arrow with constant
label `0`: all slices are identities, and the squares hold because `Fin 2` is thin. -/
def mergeHRV : Zig.HRVHom (⟨2, constLabel 0⟩ : Zig (Fin 2)) ⟨1, constLabel 0⟩ where
  fs := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  sslice _ := 𝟙 _
  rslice _ := 𝟙 _
  left _ _ := Subsingleton.elim _ _
  right _ _ := Subsingleton.elim _ _
  inner _ _ _ _ := Subsingleton.elim _ _
  empty _ _ := Subsingleton.elim _ _

/-- Its labelled bordism lies over the merge bordism: the middle regular element `r₁` of the
source goes to the point `s₀` only. -/
example : (Zig.Hom.bord mergeHRV.toHom).rel ⟨2⟩ ⟨1⟩ ∧ ¬ (Zig.Hom.bord mergeHRV.toHom).rel ⟨2⟩ ⟨0⟩ := by
  change openRel mergeHRV.fs ⟨2⟩ ⟨1⟩ ∧ ¬ openRel mergeHRV.fs ⟨2⟩ ⟨0⟩
  decide

/-- Round trip through the HRV data. -/
example : Zig.homEquiv _ _ mergeHRV.toHom = mergeHRV := (Zig.homEquiv _ _).apply_symm_apply _

end Checks

end FCT.Truss
