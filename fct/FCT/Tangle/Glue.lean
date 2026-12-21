module

public import FCT.Truss.ZigzagHRV

/-!
# Concatenation of zigzags (Wei Def 4.5, first part)

Two zigzags `X` and `Y` whose ends agree, `X(r_a) = Y(r_0)`, concatenate to a zigzag of length
`a + b` (Wei's thesis Def 4.5; TT `StrictGluing.lean` `stack`, `left`, `right`, `label`,
`label_left`, `label_right`, `ext_label`, `existsUnique_label`; statements only).  On the
classifier side this is the gluing of two towers along a common end.

The position `c` of `Open (a + b)` lies in the left copy of `Open a` if `c ≤ 2a`, and in the right
copy of `Open b`, shifted by `2a`, if `2a ≤ c`; the seam `2a` lies in both.  Every face arrow of
`Open (a + b)` lies in one copy (`Zig.concatMap_left`, `Zig.concatMap_right`), so the label is
read in `X` or in `Y`, and the seam equation makes the two readings agree.

## Main declarations

* `Zig.leftIncl`, `Zig.rightIncl`: the two order embeddings into `Open (a + b)`.
* `Zig.concat X Y seam`, with **`Zig.concat_left`** and **`Zig.concat_right`**: the label of the
  concatenation restricts strictly to the labels of `X` and `Y`.
* **`Zig.concat_ext`** and **`Zig.existsUnique_concat`**: a label on `Open (a + b)` is determined
  by its two restrictions, and two labels that agree on the seam have a unique common extension.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

universe u₁ v₁

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

/-! ### Transport of arrows along equal positions -/

/-- Arrows of a functor out of a preorder, conjugated by equalities, depend only on their ends. -/
lemma eqToHom_map_eqToHom {P : Type*} [Preorder P] (F : P ⥤ C) {a a' b b' : P} (ea : a = a')
    (eb : b = b') (h : a ≤ b) (h' : a' ≤ b') {Z W : C} (e₁ : Z = F.obj a) (e₂ : F.obj b = W)
    (e₁' : Z = F.obj a') (e₂' : F.obj b' = W) :
    eqToHom e₁ ≫ F.map (homOfLE h) ≫ eqToHom e₂ = eqToHom e₁' ≫ F.map (homOfLE h') ≫ eqToHom e₂' := by
  subst ea eb
  rfl

lemma map_homOfLE_refl {P : Type*} [Preorder P] (F : P ⥤ C) (a : P) (h : a ≤ a) :
    F.map (homOfLE h) = 𝟙 _ := by
  rw [show homOfLE h = 𝟙 a from Subsingleton.elim _ _, F.map_id]

/-! ### Positions -/

variable {a b : ℕ}

/-- The face order of `Open k` on positions: equal, or a regular position next to a singular
one. -/
lemma idx_of_le {k : ℕ} {c d : Open k} (h : c ≤ d) :
    c.idx.val = d.idx.val ∨
      (c.idx.val % 2 = 0 ∧ (c.idx.val + 1 = d.idx.val ∨ d.idx.val + 1 = c.idx.val)) :=
  Open.le_iff.1 h

lemma le_of_idx {k l : ℕ} {c d : Open k} {c' d' : Open l} (hc : c'.idx.val + 2 * a = c.idx.val)
    (hd : d'.idx.val + 2 * a = d.idx.val) (h : c ≤ d) : c' ≤ d' := by
  rw [Open.le_iff]
  rcases idx_of_le h with h | h <;> omega

/-- The left copy of `Open a` in `Open (a + b)`. -/
def leftIncl (a b : ℕ) : Open a →o Open (a + b) :=
  ⟨fun c => ⟨⟨c.idx.val, by have := c.idx.isLt; omega⟩⟩, fun c d h => by
    refine Open.le_iff.2 ?_
    change c.idx.val = d.idx.val ∨ (c.idx.val % 2 = 0 ∧
      (c.idx.val + 1 = d.idx.val ∨ d.idx.val + 1 = c.idx.val))
    exact idx_of_le h⟩

/-- The right copy of `Open b` in `Open (a + b)`, shifted by `2a`. -/
def rightIncl (a b : ℕ) : Open b →o Open (a + b) :=
  ⟨fun c => ⟨⟨c.idx.val + 2 * a, by have := c.idx.isLt; omega⟩⟩, fun c d h => by
    refine Open.le_iff.2 ?_
    change c.idx.val + 2 * a = d.idx.val + 2 * a ∨ ((c.idx.val + 2 * a) % 2 = 0 ∧
      (c.idx.val + 2 * a + 1 = d.idx.val + 2 * a ∨ d.idx.val + 2 * a + 1 = c.idx.val + 2 * a))
    rcases idx_of_le h with h | h <;> omega⟩

/-- A position at or left of the seam, read in `Open a`. -/
def leftPos (c : Open (a + b)) (h : c.idx.val ≤ 2 * a) : Open a := ⟨⟨c.idx.val, by omega⟩⟩

/-- A position at or right of the seam, read in `Open b`. -/
def rightPos (c : Open (a + b)) (h : 2 * a ≤ c.idx.val) : Open b :=
  ⟨⟨c.idx.val - 2 * a, by have := c.idx.isLt; omega⟩⟩

lemma leftPos_mono {c d : Open (a + b)} (hc : c.idx.val ≤ 2 * a) (hd : d.idx.val ≤ 2 * a)
    (h : c ≤ d) : leftPos c hc ≤ leftPos d hd :=
  le_of_idx (a := 0) (by simp [leftPos]) (by simp [leftPos]) h

lemma rightPos_mono {c d : Open (a + b)} (hc : 2 * a ≤ c.idx.val) (hd : 2 * a ≤ d.idx.val)
    (h : c ≤ d) : rightPos c hc ≤ rightPos d hd := by
  rw [Open.le_iff]
  simp only [rightPos]
  rcases idx_of_le h with h | h <;> omega

/-- Arrows into a position at or left of the seam start there too. -/
lemma idx_le_of_le {c d : Open (a + b)} (h : c ≤ d) (hd : d.idx.val ≤ 2 * a) :
    c.idx.val ≤ 2 * a := by
  rcases idx_of_le h with h | ⟨h0, h | h⟩ <;> omega

/-- Arrows into a position right of the seam start at or right of it. -/
lemma le_idx_of_le {c d : Open (a + b)} (h : c ≤ d) (hd : ¬ d.idx.val ≤ 2 * a) :
    2 * a ≤ c.idx.val := by
  rcases idx_of_le h with h | ⟨h0, h | h⟩ <;> omega

/-! ### The concatenated label -/

variable (X Y : Zig C) (seam : X.reg (Fin.last X.len) = Y.reg 0)

/-- The objects of the concatenated label. -/
def concatObj (c : Open (X.len + Y.len)) : C :=
  if h : c.idx.val ≤ 2 * X.len then X.label.obj (leftPos c h)
  else Y.label.obj (rightPos c (by omega))

lemma concatObj_left (c : Open (X.len + Y.len)) (h : c.idx.val ≤ 2 * X.len) :
    concatObj X Y c = X.label.obj (leftPos c h) := by
  simp only [concatObj, h, dite_true]

include seam in
lemma concatObj_right (c : Open (X.len + Y.len)) (h : 2 * X.len ≤ c.idx.val) :
    concatObj X Y c = Y.label.obj (rightPos c h) := by
  by_cases h' : c.idx.val ≤ 2 * X.len
  · rw [concatObj_left X Y c h']
    have e₁ : leftPos c h' = Open.reg (Fin.last X.len) :=
      Open.ext_iff'.2 (by simp only [leftPos, Open.reg_val, Fin.val_last]; omega)
    have e₂ : rightPos c h = Open.reg 0 :=
      Open.ext_iff'.2 (by simp only [rightPos, Open.reg_val, Fin.val_zero]; omega)
    rw [e₁, e₂]
    exact seam
  · simp only [concatObj, h', dite_false]

/-- The arrows of the concatenated label: read in `X` if the target is at or left of the seam, in
`Y` otherwise. -/
def concatMap {c d : Open (X.len + Y.len)} (hcd : c ≤ d) : concatObj X Y c ⟶ concatObj X Y d :=
  if hd : d.idx.val ≤ 2 * X.len then
    eqToHom (concatObj_left X Y c (idx_le_of_le hcd hd)) ≫
      X.label.map (homOfLE (leftPos_mono _ hd hcd)) ≫ eqToHom (concatObj_left X Y d hd).symm
  else
    eqToHom (concatObj_right X Y seam c (le_idx_of_le hcd hd)) ≫
      Y.label.map (homOfLE (rightPos_mono _ (by omega) hcd)) ≫
        eqToHom (concatObj_right X Y seam d (by omega)).symm

lemma concatMap_left {c d : Open (X.len + Y.len)} (hcd : c ≤ d) (hc : c.idx.val ≤ 2 * X.len)
    (hd : d.idx.val ≤ 2 * X.len) :
    concatMap X Y seam hcd = eqToHom (concatObj_left X Y c hc) ≫
      X.label.map (homOfLE (leftPos_mono hc hd hcd)) ≫ eqToHom (concatObj_left X Y d hd).symm := by
  simp only [concatMap, hd, dite_true]

lemma concatMap_right {c d : Open (X.len + Y.len)} (hcd : c ≤ d) (hc : 2 * X.len ≤ c.idx.val)
    (hd : 2 * X.len ≤ d.idx.val) :
    concatMap X Y seam hcd = eqToHom (concatObj_right X Y seam c hc) ≫
      Y.label.map (homOfLE (rightPos_mono hc hd hcd)) ≫
        eqToHom (concatObj_right X Y seam d hd).symm := by
  by_cases hd' : d.idx.val ≤ 2 * X.len
  · -- Both ends are the seam, and both readings are identities.
    have hcd' : c = d := Open.ext_iff'.2 (by rcases idx_of_le hcd with h | ⟨h0, h | h⟩ <;> omega)
    subst hcd'
    rw [concatMap_left X Y seam hcd hd' hd', map_homOfLE_refl, map_homOfLE_refl]
    simp
  · simp only [concatMap, hd', dite_false]

/-- **The concatenated label.** -/
def concatLabel : Open (X.len + Y.len) ⥤ C where
  obj := concatObj X Y
  map f := concatMap X Y seam (leOfHom f)
  map_id c := by
    by_cases hc : c.idx.val ≤ 2 * X.len
    · rw [concatMap_left X Y seam _ hc hc, map_homOfLE_refl]; simp
    · rw [concatMap_right X Y seam _ (by omega) (by omega), map_homOfLE_refl]; simp
  map_comp {c d e} f g := by
    have hcd := leOfHom f
    have hde := leOfHom g
    by_cases he : e.idx.val ≤ 2 * X.len
    · have hd := idx_le_of_le hde he
      have hc := idx_le_of_le hcd hd
      rw [concatMap_left X Y seam _ hc he, concatMap_left X Y seam _ hc hd,
        concatMap_left X Y seam _ hd he]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← X.label.map_comp_assoc]
      rfl
    · have hd := le_idx_of_le hde he
      have hc : 2 * X.len ≤ c.idx.val := by
        rcases idx_of_le hcd with h | ⟨h0, h | h⟩ <;> rcases idx_of_le hde with h' | ⟨h0', h' | h'⟩ <;>
          omega
      rw [concatMap_right X Y seam _ hc (by omega), concatMap_right X Y seam _ hc hd,
        concatMap_right X Y seam _ hd (by omega)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Y.label.map_comp_assoc]
      rfl

/-- **The concatenation of zigzags** along equal ends (Wei `stack` with `label`). -/
abbrev concat : Zig C := ⟨X.len + Y.len, concatLabel X Y seam⟩

/-- **The concatenation restricts to `X`** on the left copy (Wei `label_left`). -/
theorem concat_left : (leftIncl X.len Y.len).monotone.functor ⋙ concatLabel X Y seam = X.label := by
  refine CategoryTheory.Functor.ext (fun c => concatObj_left X Y _ (by
    have := c.idx.isLt; change c.idx.val ≤ _; omega)) fun c d f => ?_
  change concatMap X Y seam ((leftIncl X.len Y.len).monotone (leOfHom f)) = _
  rw [concatMap_left X Y seam ((leftIncl X.len Y.len).monotone (leOfHom f)) (by have := c.idx.isLt; change c.idx.val ≤ _; omega)
    (by have := d.idx.isLt; change d.idx.val ≤ _; omega)]
  exact eqToHom_map_eqToHom X.label rfl rfl _ _ _ _ _ _

/-- **The concatenation restricts to `Y`** on the right copy (Wei `label_right`). -/
theorem concat_right :
    (rightIncl X.len Y.len).monotone.functor ⋙ concatLabel X Y seam = Y.label := by
  have hpos : ∀ c : Open Y.len, rightPos (rightIncl X.len Y.len c) (by
      change _ ≤ c.idx.val + _; omega) = c := fun c =>
    Open.ext_iff'.2 (by change c.idx.val + 2 * X.len - 2 * X.len = c.idx.val; omega)
  refine CategoryTheory.Functor.ext (fun c => (concatObj_right X Y seam _ (by
    change _ ≤ c.idx.val + _; omega)).trans (congrArg Y.label.obj (hpos c))) fun c d f => ?_
  change concatMap X Y seam ((rightIncl X.len Y.len).monotone (leOfHom f)) = _
  rw [concatMap_right X Y seam ((rightIncl X.len Y.len).monotone (leOfHom f)) (by change _ ≤ c.idx.val + _; omega)
    (by change _ ≤ d.idx.val + _; omega)]
  exact eqToHom_map_eqToHom Y.label (hpos c) (hpos d) _ _ _ _ _ _

/-- **A label on `Open (a + b)` is determined by its restrictions to the two copies** (Wei
`ext_label`). -/
theorem concat_ext {F G : Open (a + b) ⥤ C}
    (hl : (leftIncl a b).monotone.functor ⋙ F = (leftIncl a b).monotone.functor ⋙ G)
    (hr : (rightIncl a b).monotone.functor ⋙ F = (rightIncl a b).monotone.functor ⋙ G) :
    F = G := by
  -- Every position lies in one of the copies, and so does every arrow.
  have hL : ∀ (c : Open (a + b)) (h : c.idx.val ≤ 2 * a), leftIncl a b (leftPos c h) = c :=
    fun c h => rfl
  have hR : ∀ (c : Open (a + b)) (h : 2 * a ≤ c.idx.val), rightIncl a b (rightPos c h) = c :=
    fun c h => Open.ext_iff'.2 (by simp only [rightPos, rightIncl]; change _ - _ + _ = _; omega)
  refine CategoryTheory.Functor.ext (fun c => ?_) fun c d f => ?_
  · by_cases h : c.idx.val ≤ 2 * a
    · rw [← hL c h]; exact Functor.congr_obj hl _
    · rw [← hR c (by omega)]; exact Functor.congr_obj hr _
  · by_cases hd : d.idx.val ≤ 2 * a
    · have hc := idx_le_of_le (leOfHom f) hd
      have := Functor.congr_hom hl (homOfLE (leftPos_mono hc hd (leOfHom f)))
      exact this
    · have hc := le_idx_of_le (leOfHom f) hd
      obtain ⟨c', rfl⟩ : ∃ c', rightIncl a b c' = c := ⟨_, hR c hc⟩
      obtain ⟨d', rfl⟩ : ∃ d', rightIncl a b d' = d := ⟨_, hR d (by omega)⟩
      have hf : c' ≤ d' := le_of_idx (a := a) rfl rfl (leOfHom f)
      have := Functor.congr_hom hr (homOfLE hf)
      exact this

include seam in
/-- **Labels that agree on the seam have a unique common extension** (Wei `existsUnique_label`). -/
theorem existsUnique_concat :
    ∃! F : Open (X.len + Y.len) ⥤ C,
      (leftIncl X.len Y.len).monotone.functor ⋙ F = X.label ∧
        (rightIncl X.len Y.len).monotone.functor ⋙ F = Y.label :=
  ⟨concatLabel X Y seam, ⟨concat_left X Y seam, concat_right X Y seam⟩, fun _ ⟨hl, hr⟩ =>
    concat_ext ((hl.trans (concat_left X Y seam).symm)) (hr.trans (concat_right X Y seam).symm)⟩

end Zig

end FCT.Truss
