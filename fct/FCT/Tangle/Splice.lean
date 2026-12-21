module

public import FCT.Tangle.Glue

/-!
# Splicing maps of zigzags (Wei Def 4.5, maps)

Two maps of zigzags `f : X ⟶ X'` and `g : Y ⟶ Y'` whose regular end slices agree under the
seams splice to a map of concatenations `X ++ Y ⟶ X' ++ Y'` (Wei's thesis Def 4.5; TT
`StrictGluing.lean` `splice`, `splice_id`, `splice_comp`; statements only).  W splices the
singular maps only, and labels the glued bundle separately; here a map of zigzags is a labelled
bordism, and the splice carries its labels.

The bordism of the splice is the open bordism of the concatenated singular maps
(`Coord.spliceFs`).  Its relation is the union of the two relations, placed side by side
(`Coord.openRel_splice_iff`), so its collage is covered by the two collages of `f` and `g`, as
lower sets meeting in the seam.  The label of the splice is glued from the two collage labels by
a general gluing of functors along two lower sets (`lowerGlue`).

## Main declarations

* `lowerGlue i j F G`: a functor on a poset covered by the ranges of two order embeddings,
  both lower sets, glued from functors on the pieces that agree on the overlap, with
  `lowerGlue_left`, `lowerGlue_right` and `lowerGlue_ext`.
* `Coord.spliceFs f g` and `Coord.openRel_splice_iff`.
* `Zig.Hom.topSlice`, `Zig.Hom.botSlice`, and the end functors `Zig.topEnd`, `Zig.botEnd`
  (`Zig D ⥤ D`, the labels of the last and the first regular element).
* **`Zig.splice f g`**, with `Zig.splice_id` and **`Zig.splice_comp`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

universe u₁ v₁

/-! ### Gluing functors along two lower sets -/

section GlueFunctor

variable {C : Type u₁} [Category.{v₁} C] {P A B : Type*} [PartialOrder P] [PartialOrder A]
  [PartialOrder B] (i : A ↪o P) (j : B ↪o P) (F : A ⥤ C) (G : B ⥤ C)

/-- The data for gluing two functors along the ranges of two order embeddings: the ranges are
lower sets covering `P`, and the functors agree on the overlap. -/
structure LowerGlueData : Prop where
  lower_left : IsLowerSet (Set.range i)
  lower_right : IsLowerSet (Set.range j)
  cover : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j
  obj_eq : ∀ a b, i a = j b → F.obj a = G.obj b
  map_eq : ∀ {a a' : A} {b b' : B} (h : a ≤ a') (h' : b ≤ b') (e : i a = j b) (e' : i a' = j b'),
    F.map (homOfLE h) = eqToHom (obj_eq a b e) ≫ G.map (homOfLE h') ≫
      eqToHom (obj_eq a' b' e').symm

variable {i j F G} (hd : LowerGlueData i j F G)
include hd

attribute [local instance] Classical.propDecidable

lemma LowerGlueData.right_of_not_left {x : P} (hx : ¬ ∃ a, i a = x) : ∃ b, j b = x :=
  (hd.cover x).resolve_left hx

/-- The objects of the glued functor. -/
noncomputable def lowerGlueObj (x : P) : C :=
  if h : ∃ a, i a = x then F.obj h.choose else G.obj (hd.right_of_not_left h).choose

lemma lowerGlueObj_left (a : A) : lowerGlueObj hd (i a) = F.obj a := by
  have h : ∃ a', i a' = i a := ⟨a, rfl⟩
  rw [lowerGlueObj, dite_eq_left_of_eq_true (eq_true h), i.injective h.choose_spec]

lemma lowerGlueObj_right (b : B) : lowerGlueObj hd (j b) = G.obj b := by
  by_cases h : ∃ a, i a = j b
  · obtain ⟨a, ha⟩ := h
    rw [← ha, lowerGlueObj_left]
    exact hd.obj_eq a b ha
  · rw [lowerGlueObj, dite_eq_right_of_eq_false (eq_false h), j.injective (hd.right_of_not_left h).choose_spec]

lemma LowerGlueData.mem_left {x y : P} (h : x ≤ y) (hy : ∃ a, i a = y) : ∃ a, i a = x :=
  hd.lower_left h hy

lemma LowerGlueData.mem_right {x y : P} (h : x ≤ y) (hy : ¬ ∃ a, i a = y) : ∃ b, j b = x :=
  hd.lower_right h (hd.right_of_not_left hy)

lemma lowerGlueObj_left' {x : P} (h : ∃ a, i a = x) : F.obj h.choose = lowerGlueObj hd x := by
  have := lowerGlueObj_left hd h.choose
  rw [h.choose_spec] at this
  exact this.symm

lemma lowerGlueObj_right' {x : P} (h : ∃ b, j b = x) : G.obj h.choose = lowerGlueObj hd x := by
  have := lowerGlueObj_right hd h.choose
  rw [h.choose_spec] at this
  exact this.symm

/-- The arrows of the glued functor: read in `F` if the target lies in the left piece, in `G`
otherwise. -/
noncomputable def lowerGlueMap {x y : P} (h : x ≤ y) : lowerGlueObj hd x ⟶ lowerGlueObj hd y :=
  if hy : ∃ a, i a = y then
    eqToHom (lowerGlueObj_left' hd (hd.mem_left h hy)).symm ≫
      F.map (homOfLE (i.le_iff_le.1 (by
        rw [(hd.mem_left h hy).choose_spec, hy.choose_spec]; exact h))) ≫
      eqToHom (lowerGlueObj_left' hd hy)
  else
    eqToHom (lowerGlueObj_right' hd (hd.mem_right h hy)).symm ≫
      G.map (homOfLE (j.le_iff_le.1 (by
        rw [(hd.mem_right h hy).choose_spec, (hd.right_of_not_left hy).choose_spec]; exact h))) ≫
      eqToHom (lowerGlueObj_right' hd (hd.right_of_not_left hy))

lemma lowerGlueMap_congr {x x' y y' : P} (ex : x = x') (ey : y = y') (h : x ≤ y) (h' : x' ≤ y') :
    lowerGlueMap hd h = eqToHom (by rw [ex]) ≫ lowerGlueMap hd h' ≫ eqToHom (by rw [ey]) := by
  subst ex ey
  simp

lemma lowerGlueMap_left {a a' : A} (h : a ≤ a') :
    lowerGlueMap hd (i.monotone h) = eqToHom (lowerGlueObj_left hd a) ≫ F.map (homOfLE h) ≫
      eqToHom (lowerGlueObj_left hd a').symm := by
  have hy : ∃ a'', i a'' = i a' := ⟨a', rfl⟩
  rw [lowerGlueMap, dite_eq_left_of_eq_true (eq_true hy)]
  exact Zig.eqToHom_map_eqToHom F (i.injective (hd.mem_left (i.monotone h) hy).choose_spec)
    (i.injective hy.choose_spec) _ _ _ _ _ _

lemma lowerGlueMap_right {b b' : B} (h : b ≤ b') :
    lowerGlueMap hd (j.monotone h) = eqToHom (lowerGlueObj_right hd b) ≫ G.map (homOfLE h) ≫
      eqToHom (lowerGlueObj_right hd b').symm := by
  by_cases hy : ∃ a, i a = j b'
  · obtain ⟨a', ha'⟩ := hy
    obtain ⟨a, ha⟩ := hd.mem_left (j.monotone h) ⟨a', ha'⟩
    have haa : a ≤ a' := i.le_iff_le.1 (by rw [ha, ha']; exact j.monotone h)
    rw [lowerGlueMap_congr hd ha.symm ha'.symm _ (i.monotone haa), lowerGlueMap_left hd haa, hd.map_eq haa h ha ha']
    simp
  · rw [lowerGlueMap, dite_eq_right_of_eq_false (eq_false hy)]
    exact Zig.eqToHom_map_eqToHom G (j.injective (hd.mem_right (j.monotone h) hy).choose_spec)
      (j.injective (hd.right_of_not_left hy).choose_spec) _ _ _ _ _ _

lemma lowerGlueMap_left' {a a' : A} {x y : P} (hx : i a = x) (hy : i a' = y) (h : x ≤ y) :
    lowerGlueMap hd h = eqToHom (show lowerGlueObj hd x = F.obj a by rw [← hx, lowerGlueObj_left]) ≫
      F.map (homOfLE (i.le_iff_le.1 (by rw [hx, hy]; exact h))) ≫
      eqToHom (show F.obj a' = lowerGlueObj hd y by rw [← hy, lowerGlueObj_left]) := by
  subst hx hy
  rw [lowerGlueMap_left hd]

lemma lowerGlueMap_right' {b b' : B} {x y : P} (hx : j b = x) (hy : j b' = y) (h : x ≤ y) :
    lowerGlueMap hd h = eqToHom (show lowerGlueObj hd x = G.obj b by rw [← hx, lowerGlueObj_right]) ≫
      G.map (homOfLE (j.le_iff_le.1 (by rw [hx, hy]; exact h))) ≫
      eqToHom (show G.obj b' = lowerGlueObj hd y by rw [← hy, lowerGlueObj_right]) := by
  subst hx hy
  rw [lowerGlueMap_right hd]

lemma lowerGlueMap_self (x : P) : lowerGlueMap hd (le_refl x) = 𝟙 _ := by
  rcases hd.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [lowerGlueMap_left hd (le_refl a), show homOfLE (le_refl a) = 𝟙 a from rfl, F.map_id]; simp
  · rw [lowerGlueMap_right hd (le_refl b), show homOfLE (le_refl b) = 𝟙 b from rfl, G.map_id]; simp

lemma lowerGlueMap_comp {x y z : P} (h₁ : x ≤ y) (h₂ : y ≤ z) :
    lowerGlueMap hd (h₁.trans h₂) = lowerGlueMap hd h₁ ≫ lowerGlueMap hd h₂ := by
  rcases hd.cover z with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨b, rfl⟩ := hd.lower_left h₂ ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := hd.lower_left h₁ ⟨b, rfl⟩
    have hab := i.le_iff_le.1 h₁
    have hbc := i.le_iff_le.1 h₂
    rw [lowerGlueMap_left hd hab, lowerGlueMap_left hd hbc,
      show lowerGlueMap hd (h₁.trans h₂) = lowerGlueMap hd (i.monotone (hab.trans hbc)) from rfl,
      lowerGlueMap_left hd (hab.trans hbc)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← F.map_comp_assoc]
    rfl
  · obtain ⟨b, rfl⟩ := hd.lower_right h₂ ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := hd.lower_right h₁ ⟨b, rfl⟩
    have hab := j.le_iff_le.1 h₁
    have hbc := j.le_iff_le.1 h₂
    rw [lowerGlueMap_right hd hab, lowerGlueMap_right hd hbc,
      show lowerGlueMap hd (h₁.trans h₂) = lowerGlueMap hd (j.monotone (hab.trans hbc)) from rfl,
      lowerGlueMap_right hd (hab.trans hbc)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← G.map_comp_assoc]
    rfl

/-- **The glued functor.** -/
noncomputable def lowerGlue : P ⥤ C where
  obj := lowerGlueObj hd
  map f := lowerGlueMap hd (leOfHom f)
  map_id x := lowerGlueMap_self hd x
  map_comp f g := lowerGlueMap_comp hd (leOfHom f) (leOfHom g)

/-- The glued functor restricts to `F` on the left piece. -/
theorem lowerGlue_left : i.toOrderHom.monotone.functor ⋙ lowerGlue hd = F :=
  CategoryTheory.Functor.ext (fun a => lowerGlueObj_left hd a) fun a a' f => by
    change lowerGlueMap hd (i.monotone (leOfHom f)) = _
    rw [lowerGlueMap_left hd (leOfHom f)]
    rfl

/-- The glued functor restricts to `G` on the right piece. -/
theorem lowerGlue_right : j.toOrderHom.monotone.functor ⋙ lowerGlue hd = G :=
  CategoryTheory.Functor.ext (fun b => lowerGlueObj_right hd b) fun b b' f => by
    change lowerGlueMap hd (j.monotone (leOfHom f)) = _
    rw [lowerGlueMap_right hd (leOfHom f)]
    rfl

omit hd in
/-- A functor on `P` is determined by its restrictions to two lower sets covering `P`. -/
theorem lowerGlue_ext (hl : IsLowerSet (Set.range i))
    (hr : IsLowerSet (Set.range j)) (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) {H K : P ⥤ C}
    (h₁ : i.toOrderHom.monotone.functor ⋙ H = i.toOrderHom.monotone.functor ⋙ K)
    (h₂ : j.toOrderHom.monotone.functor ⋙ H = j.toOrderHom.monotone.functor ⋙ K) : H = K := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · rcases hc x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Functor.congr_obj h₁ a
    · exact Functor.congr_obj h₂ b
  · rcases hc y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨a, rfl⟩ := hl (leOfHom f) ⟨b, rfl⟩
      exact Functor.congr_hom h₁ (homOfLE (i.le_iff_le.1 (leOfHom f)))
    · obtain ⟨a, rfl⟩ := hr (leOfHom f) ⟨b, rfl⟩
      exact Functor.congr_hom h₂ (homOfLE (j.le_iff_le.1 (leOfHom f)))

end GlueFunctor

/-! ### Concatenated singular maps -/

namespace Coord

variable {a b a' b' : ℕ} (f : Fin a →o Fin a') (g : Fin b →o Fin b')

/-- **The concatenation of singular maps** (Wei `splice`). -/
def spliceFs : Fin (a + b) →o Fin (a' + b') where
  toFun j := if h : j.val < a then ⟨(f ⟨j.val, h⟩).val, by have := (f ⟨j.val, h⟩).isLt; omega⟩
    else ⟨a' + (g ⟨j.val - a, by omega⟩).val, by have := (g ⟨j.val - a, by omega⟩).isLt; omega⟩
  monotone' j j' hjj := by
    have hjj' : j.val ≤ j'.val := hjj
    change (dite _ _ _ : Fin _).val ≤ (dite _ _ _ : Fin _).val
    by_cases h : j.val < a <;> by_cases h' : j'.val < a <;> simp only [h, h', dite_true, dite_false]
    · exact f.monotone (Fin.mk_le_mk.2 hjj')
    · have := (f ⟨j.val, h⟩).isLt; omega
    · omega
    · have := g.monotone (show (⟨j.val - a, by omega⟩ : Fin b) ≤ ⟨j'.val - a, by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
      exact Nat.add_le_add_left this _

lemma spliceFs_lt (j : Fin (a + b)) (h : j.val < a) : (spliceFs f g j).val = (f ⟨j.val, h⟩).val := by
  change (dite _ _ _ : Fin _).val = _
  simp only [h, dite_true]

lemma spliceFs_ge (j : Fin (a + b)) (h : a ≤ j.val) :
    (spliceFs f g j).val = a' + (g ⟨j.val - a, by omega⟩).val := by
  change (dite _ _ _ : Fin _).val = _
  simp only [show ¬ j.val < a by omega, dite_false]

lemma extMap_splice_lt {n : ℕ} (hn : n < a) : extMap (spliceFs f g) n = extMap f n := by
  simp only [extMap, show n < a + b by omega, hn, dite_true]
  exact spliceFs_lt f g ⟨n, by omega⟩ hn

lemma extMap_splice_ge {n : ℕ} (hn : a ≤ n) (hn' : n < a + b) :
    extMap (spliceFs f g) n = a' + extMap g (n - a) := by
  simp only [extMap, hn', show n - a < b by omega, dite_true]
  exact spliceFs_ge f g ⟨n, hn'⟩ hn

lemma hi_lt {k l : ℕ} (f : Fin k →o Fin l) {c : ℕ} (hc : c < 2 * k) : hi f c < 2 * l := by
  rcases parity_cases c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [hi_odd']; have := extMap_lt f (j := m) (by omega); omega
  · rw [hi_even]; have := extMap_lt f (j := m) (by omega); split_ifs <;> omega

lemma lo_pos {k l : ℕ} (f : Fin k →o Fin l) {c : ℕ} (hc : c ≠ 0) : 1 ≤ lo f c := by
  rcases lo_parity f (a := c) with ⟨h, -⟩ | h
  · exact absurd h hc
  · omega

/-- **The relation of the concatenated singular map** is the union of the two relations, side
by side (Wei `nat_rel_splice`). -/
theorem rel_splice_iff {c d : ℕ} (hc : c ≤ 2 * (a + b)) :
    (lo (spliceFs f g) c ≤ d ∧ d ≤ hi (spliceFs f g) c) ↔
      (c ≤ 2 * a ∧ d ≤ 2 * a' ∧ lo f c ≤ d ∧ d ≤ hi f c) ∨
      (2 * a ≤ c ∧ 2 * a' ≤ d ∧ lo g (c - 2 * a) ≤ d - 2 * a' ∧ d - 2 * a' ≤ hi g (c - 2 * a)) := by
  rcases parity_cases c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [lo_odd' (spliceFs f g), hi_odd' (spliceFs f g)]
    by_cases hm : m < a
    · rw [extMap_splice_lt f g hm, lo_odd' f, hi_odd' f]
      have := extMap_lt f (j := m) hm
      omega
    · rw [extMap_splice_ge f g (by omega) (by omega),
        show 2 * m + 1 - 2 * a = 2 * (m - a) + 1 by omega, lo_odd' g, hi_odd' g]
      omega
  · rw [lo_even (spliceFs f g), hi_even (spliceFs f g), show 2 * m - 2 * a = 2 * (m - a) by omega,
      lo_even f, hi_even f, lo_even g, hi_even g]
    rcases lt_trichotomy m a with hm | rfl | hm
    · have e₁ : m - 1 < a := by omega
      rw [extMap_splice_lt f g e₁, extMap_splice_lt f g hm]
      have := extMap_lt f (j := m) hm
      split_ifs <;> omega
    · by_cases h0 : m = 0
      · subst h0
        by_cases hb : b = 0
        · subst hb; simp; omega
        · rw [extMap_splice_ge f g le_rfl (by omega)]
          split_ifs <;> omega
      · have := extMap_lt f (j := m - 1) (by omega)
        rw [extMap_splice_lt f g (by omega)]
        by_cases hb : b = 0
        · subst hb; split_ifs <;> omega
        · rw [extMap_splice_ge f g le_rfl (by omega)]
          split_ifs <;> omega
    · rw [extMap_splice_ge f g (n := m - 1) (by omega) (by omega),
        show m - 1 - a = m - a - 1 by omega]
      by_cases hmb : m = a + b
      · split_ifs <;> omega
      · rw [extMap_splice_ge f g (by omega) (by omega)]
        split_ifs <;> omega

lemma rel_last {k l : ℕ} (f : Fin k →o Fin l) : lo f (2 * k) ≤ 2 * l ∧ 2 * l ≤ hi f (2 * k) := by
  rw [lo_even, hi_even]
  simp only [↓reduceIte]
  split_ifs with h
  · omega
  · have := extMap_lt f (j := k - 1) (by omega); omega

lemma rel_zero {k l : ℕ} (f : Fin k →o Fin l) : lo f 0 ≤ 0 ∧ 0 ≤ hi f 0 := by
  simp [lo]

lemma spliceFs_id : spliceFs (OrderHom.id : Fin a →o Fin a) (OrderHom.id : Fin b →o Fin b) =
    OrderHom.id := by
  ext j
  by_cases h : j.val < a
  · rw [spliceFs_lt _ _ j h]; rfl
  · rw [spliceFs_ge _ _ j (by omega)]; change a + (j.val - a) = j.val; omega

lemma spliceFs_comp {a'' b'' : ℕ} (f' : Fin a' →o Fin a'') (g' : Fin b' →o Fin b'') :
    spliceFs (f'.comp f) (g'.comp g) = (spliceFs f' g').comp (spliceFs f g) := by
  ext j
  change _ = (spliceFs f' g' (spliceFs f g j)).val
  by_cases h : j.val < a
  · have h₁ := spliceFs_lt f g j h
    rw [spliceFs_lt _ _ j h, spliceFs_lt f' g' _ (by rw [h₁]; exact (f _).isLt)]
    exact congrArg (fun x => (f' x).val) (Fin.ext h₁.symm)
  · have h₁ := spliceFs_ge f g j (by omega)
    rw [spliceFs_ge _ _ j (by omega), spliceFs_ge f' g' _ (by omega)]
    exact congrArg (fun x => a'' + (g' x).val) (Fin.ext (by simp only [h₁]; omega))

end Coord

/-! ### The end functors of zigzags -/

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

namespace Hom

variable {X Y Z : Zig C}

lemma rel_iff (f : X ⟶ Y) (c : Open X.len) (d : Open Y.len) :
    (bord f).rel c d ↔ openRel (fs f) c d := by
  rw [bord_eq f]; rfl

/-- The last regular elements are related. -/
lemma rel_top (f : X ⟶ Y) : (bord f).rel (Open.reg (Fin.last X.len)) (Open.reg (Fin.last Y.len)) := by
  rw [rel_iff]
  exact rel_last (fs f)

/-- The first regular elements are related. -/
lemma rel_bot (f : X ⟶ Y) : (bord f).rel (Open.reg 0) (Open.reg 0) := by
  rw [rel_iff]
  exact rel_zero (fs f)

/-- The **top slice** of a map of zigzags: its cross label on the last regular elements. -/
def topSlice (f : X ⟶ Y) : X.reg (Fin.last X.len) ⟶ Y.reg (Fin.last Y.len) :=
  (lab f).crossLabel (rel_top f)

/-- The **bottom slice** of a map of zigzags: its cross label on the first regular elements. -/
def botSlice (f : X ⟶ Y) : X.reg 0 ⟶ Y.reg 0 :=
  (lab f).crossLabel (rel_bot f)

lemma crossLabel_id {a a' : Open X.len} (h : (bord (𝟙 X)).rel a a') :
    (lab (𝟙 X)).crossLabel h = X.label.map (homOfLE h) :=
  LBordism.id_crossLabel X.label h

lemma crossLabel_comp (f : X ⟶ Y) (g : Y ⟶ Z) {a : Open X.len} {b : Open Y.len} {c : Open Z.len}
    (h : (bord (f ≫ g)).rel a c) (h₁ : (bord f).rel a b) (h₂ : (bord g).rel b c) :
    (lab (f ≫ g)).crossLabel h = (lab f).crossLabel h₁ ≫ (lab g).crossLabel h₂ :=
  LBordism.comp_crossLabel (lab f) (lab g) h h₁ h₂

lemma topSlice_id (X : Zig C) : topSlice (𝟙 X) = 𝟙 _ := by
  rw [topSlice, crossLabel_id]; exact map_homOfLE_refl X.label _ le_rfl

lemma botSlice_id (X : Zig C) : botSlice (𝟙 X) = 𝟙 _ := by
  rw [botSlice, crossLabel_id]; exact map_homOfLE_refl X.label _ le_rfl

lemma topSlice_comp (f : X ⟶ Y) (g : Y ⟶ Z) : topSlice (f ≫ g) = topSlice f ≫ topSlice g :=
  crossLabel_comp f g _ _ _

lemma botSlice_comp (f : X ⟶ Y) (g : Y ⟶ Z) : botSlice (f ≫ g) = botSlice f ≫ botSlice g :=
  crossLabel_comp f g _ _ _

end Hom

open Hom

/-- **The upper end functor** `Zig C ⥤ C`: the label of the last regular element. -/
noncomputable def topEnd : Zig C ⥤ C where
  obj X := X.reg (Fin.last X.len)
  map f := topSlice f
  map_id X := topSlice_id X
  map_comp f g := topSlice_comp f g

/-- **The lower end functor** `Zig C ⥤ C`: the label of the first regular element. -/
noncomputable def botEnd : Zig C ⥤ C where
  obj X := X.reg 0
  map f := botSlice f
  map_id X := botSlice_id X
  map_comp f g := botSlice_comp f g

/-! ### Splicing maps of zigzags -/

open Hom

lemma leftIncl_le_iff {a b : ℕ} {c d : Open a} : leftIncl a b c ≤ leftIncl a b d ↔ c ≤ d := by
  rw [Open.le_iff, Open.le_iff]; exact Iff.rfl

lemma rightIncl_le_iff {a b : ℕ} {c d : Open b} : rightIncl a b c ≤ rightIncl a b d ↔ c ≤ d := by
  rw [Open.le_iff, Open.le_iff]
  change (_ + _ = _ + _ ∨ ((_ + _) % 2 = 0 ∧ (_ + _ + 1 = _ + _ ∨ _ + _ + 1 = _ + _))) ↔ _
  omega

lemma leftIncl_injective {a b : ℕ} : Function.Injective (leftIncl a b) := fun _ _ h =>
  le_antisymm (leftIncl_le_iff.1 (le_of_eq h)) (leftIncl_le_iff.1 (le_of_eq h.symm))

lemma rightIncl_injective {a b : ℕ} : Function.Injective (rightIncl a b) := fun _ _ h =>
  le_antisymm (rightIncl_le_iff.1 (le_of_eq h)) (rightIncl_le_iff.1 (le_of_eq h.symm))

variable {X Y X' Y' : Zig C} (f : X ⟶ X') (g : Y ⟶ Y')

/-- The bordism of a splice: the open bordism of the concatenated singular maps. -/
noncomputable abbrev spliceBord :
    Bordism (str (2 * (X.len + Y.len) + 1) 1) (str (2 * (X'.len + Y'.len) + 1) 1) :=
  openBordism (spliceFs (fs f) (fs g))

lemma spliceBord_left (c : Open X.len) (d : Open X'.len) :
    (spliceBord f g).rel (leftIncl _ _ c) (leftIncl _ _ d) ↔ (bord f).rel c d := by
  rw [rel_iff]
  have hc := c.idx.isLt
  have hd := d.idx.isLt
  change (lo _ c.idx.val ≤ d.idx.val ∧ d.idx.val ≤ hi _ c.idx.val) ↔
    (lo _ c.idx.val ≤ d.idx.val ∧ d.idx.val ≤ hi _ c.idx.val)
  rw [rel_splice_iff (fs f) (fs g) (by omega)]
  constructor
  · rintro (⟨-, -, h⟩ | ⟨h1, h2, -, -⟩)
    · exact h
    · rw [show c.idx.val = 2 * X.len by omega, show d.idx.val = 2 * X'.len by omega]
      exact rel_last (fs f)
  · exact fun h => Or.inl ⟨by omega, by omega, h⟩

lemma spliceBord_right (c : Open Y.len) (d : Open Y'.len) :
    (spliceBord f g).rel (rightIncl _ _ c) (rightIncl _ _ d) ↔ (bord g).rel c d := by
  rw [rel_iff]
  have hc := c.idx.isLt
  have hd := d.idx.isLt
  change (lo _ (c.idx.val + 2 * X.len) ≤ d.idx.val + 2 * X'.len ∧
      d.idx.val + 2 * X'.len ≤ hi _ (c.idx.val + 2 * X.len)) ↔
    (lo _ c.idx.val ≤ d.idx.val ∧ d.idx.val ≤ hi _ c.idx.val)
  rw [rel_splice_iff (fs f) (fs g) (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
  constructor
  · rintro (⟨h1, h2, -, -⟩ | ⟨-, -, h⟩)
    · rw [show c.idx.val = 0 by omega, show d.idx.val = 0 by omega]
      exact rel_zero (fs g)
    · exact h
  · exact fun h => Or.inr ⟨by omega, by omega, h⟩

lemma spliceBord_cases {c : Open (X.len + Y.len)} {d : Open (X'.len + Y'.len)}
    (h : (spliceBord f g).rel c d) :
    (c.idx.val ≤ 2 * X.len ∧ d.idx.val ≤ 2 * X'.len) ∨
      (2 * X.len ≤ c.idx.val ∧ 2 * X'.len ≤ d.idx.val) := by
  have h' : openRel _ c d := h
  have hc := c.idx.isLt
  rcases (rel_splice_iff (fs f) (fs g) (c := c.idx.val) (d := d.idx.val) (by omega)).1 h' with
    ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- A related pair whose target is in the left copy has its source there too. -/
lemma spliceBord_left_of_le {c : Open (X.len + Y.len)} {d : Open (X'.len + Y'.len)}
    (h : (spliceBord f g).rel c d) (hd : d.idx.val ≤ 2 * X'.len) : c.idx.val ≤ 2 * X.len := by
  have h' : openRel _ c d := h
  have hc := c.idx.isLt
  rcases (rel_splice_iff (fs f) (fs g) (c := c.idx.val) (d := d.idx.val) (by omega)).1 h' with
    ⟨h1, -⟩ | ⟨h1, h2, h3, -⟩
  · exact h1
  · by_contra hne
    have := lo_pos (fs g) (c := c.idx.val - 2 * X.len) (by omega)
    omega

/-- A related pair whose target is in the right copy has its source there too. -/
lemma spliceBord_right_of_le {c : Open (X.len + Y.len)} {d : Open (X'.len + Y'.len)}
    (h : (spliceBord f g).rel c d) (hd : 2 * X'.len ≤ d.idx.val) : 2 * X.len ≤ c.idx.val := by
  have h' : openRel _ c d := h
  have hc := c.idx.isLt
  rcases (rel_splice_iff (fs f) (fs g) (c := c.idx.val) (d := d.idx.val) (by omega)).1 h' with
    ⟨h1, h2, -, h4⟩ | ⟨h1, -⟩
  · by_contra hne
    have := hi_lt (fs f) (c := c.idx.val) (by omega)
    omega
  · exact h1

/-- The collage of `f` in the collage of the splice. -/
def collLeft : Collage (bord f) ↪o Collage (spliceBord f g) where
  toFun := Sum.map (leftIncl X.len Y.len) (leftIncl X'.len Y'.len)
  inj' := Sum.map_injective.2 ⟨leftIncl_injective, leftIncl_injective⟩
  map_rel_iff' {x y} := by
    rcases x with c | c <;> rcases y with d | d
    · exact leftIncl_le_iff
    · exact spliceBord_left f g c d
    · exact Iff.rfl
    · exact leftIncl_le_iff

/-- The collage of `g` in the collage of the splice. -/
def collRight : Collage (bord g) ↪o Collage (spliceBord f g) where
  toFun := Sum.map (rightIncl X.len Y.len) (rightIncl X'.len Y'.len)
  inj' := Sum.map_injective.2 ⟨rightIncl_injective, rightIncl_injective⟩
  map_rel_iff' {x y} := by
    rcases x with c | c <;> rcases y with d | d
    · exact rightIncl_le_iff
    · exact spliceBord_right f g c d
    · exact Iff.rfl
    · exact rightIncl_le_iff

lemma mem_range_collLeft (x : Collage (spliceBord f g)) :
    x ∈ Set.range (collLeft f g) ↔
      Sum.elim (fun c : Open _ => c.idx.val ≤ 2 * X.len) (fun d : Open _ => d.idx.val ≤ 2 * X'.len)
        x := by
  rcases x with c | d
  · refine ⟨?_, fun h => ⟨Sum.inl (leftPos c h), rfl⟩⟩
    rintro ⟨c₀ | d₀, h⟩
    · obtain rfl := Sum.inl_injective h; exact Nat.le_of_lt_succ c₀.idx.isLt
    · cases h
  · refine ⟨?_, fun h => ⟨Sum.inr (leftPos d h), rfl⟩⟩
    rintro ⟨c₀ | d₀, h⟩
    · cases h
    · obtain rfl := Sum.inr_injective h; exact Nat.le_of_lt_succ d₀.idx.isLt

lemma mem_range_collRight (x : Collage (spliceBord f g)) :
    x ∈ Set.range (collRight f g) ↔
      Sum.elim (fun c : Open _ => 2 * X.len ≤ c.idx.val) (fun d : Open _ => 2 * X'.len ≤ d.idx.val)
        x := by
  rcases x with c | d
  · refine ⟨?_, fun h => ⟨Sum.inl (rightPos c h), congrArg Sum.inl
      (Open.ext_iff'.2 (by have h' : 2 * X.len ≤ c.idx.val := h; change _ - _ + _ = _; omega))⟩⟩
    rintro ⟨c₀ | d₀, h⟩
    · cases h; exact Nat.le_add_left _ _
    · cases h
  · refine ⟨?_, fun h => ⟨Sum.inr (rightPos d h), congrArg Sum.inr
      (Open.ext_iff'.2 (by have h' : 2 * X'.len ≤ d.idx.val := h; change _ - _ + _ = _; omega))⟩⟩
    rintro ⟨c₀ | d₀, h⟩
    · cases h
    · cases h; exact Nat.le_add_left _ _

lemma isLowerSet_collLeft : IsLowerSet (Set.range (collLeft f g)) := by
  intro x y hxy hx
  rw [mem_range_collLeft] at hx ⊢
  rcases x with c | c <;> rcases y with d | d
  · exact idx_le_of_le (b := Y.len) hxy hx
  · exact absurd hxy id
  · exact spliceBord_left_of_le f g hxy hx
  · exact idx_le_of_le (b := Y'.len) hxy hx

lemma isLowerSet_collRight : IsLowerSet (Set.range (collRight f g)) := by
  intro x y hxy hx
  rw [mem_range_collRight] at hx ⊢
  rcases x with c | c <;> rcases y with d | d
  · change 2 * X.len ≤ c.idx.val at hx
    change 2 * X.len ≤ d.idx.val
    rcases idx_of_le hxy with h' | ⟨h0, h' | h'⟩ <;> omega
  · exact absurd hxy id
  · exact spliceBord_right_of_le f g hxy hx
  · change 2 * X'.len ≤ c.idx.val at hx
    change 2 * X'.len ≤ d.idx.val
    rcases idx_of_le hxy with h' | ⟨h0, h' | h'⟩ <;> omega

lemma collLeft_eq_collRight {x : Collage (bord f)} {y : Collage (bord g)}
    (h : collLeft f g x = collRight f g y) :
    (x = Collage.inl (bord f) (Open.reg (Fin.last _)) ∧ y = Collage.inl (bord g) (Open.reg 0)) ∨
      (x = Collage.inr (bord f) (Open.reg (Fin.last _)) ∧
        y = Collage.inr (bord g) (Open.reg 0)) := by
  rcases x with c | c <;> rcases y with d | d
  · have h' := congrArg (fun z => Sum.elim (fun c : Open _ => c.idx.val)
      (fun _ => 0) z) h
    have hc := c.idx.isLt
    change c.idx.val = d.idx.val + 2 * X.len at h'
    refine Or.inl ⟨congrArg Sum.inl (Open.ext_iff'.2 ?_), congrArg Sum.inl (Open.ext_iff'.2 ?_)⟩ <;>
      simp only [Open.reg_val, Fin.val_last, Fin.val_zero] <;> omega
  · cases h
  · cases h
  · have h' := congrArg (fun z => Sum.elim (fun _ => 0)
      (fun c : Open _ => c.idx.val) z) h
    have hc := c.idx.isLt
    change c.idx.val = d.idx.val + 2 * X'.len at h'
    refine Or.inr ⟨congrArg Sum.inr (Open.ext_iff'.2 ?_), congrArg Sum.inr (Open.ext_iff'.2 ?_)⟩ <;>
      simp only [Open.reg_val, Fin.val_last, Fin.val_zero] <;> omega

variable (s : X.reg (Fin.last X.len) = Y.reg 0) (s' : X'.reg (Fin.last X'.len) = Y'.reg 0)
  (hfg : topSlice f ≫ eqToHom s' = eqToHom s ≫ botSlice g)

include s s' in
lemma splice_obj_eq (x : Collage (bord f)) (y : Collage (bord g))
    (e : collLeft f g x = collRight f g y) : (lab f).label.obj x = (lab g).label.obj y := by
  rcases collLeft_eq_collRight f g e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (LBordism.obj_inl _ _).trans (s.trans (LBordism.obj_inl _ _).symm)
  · exact (LBordism.obj_inr _ _).trans (s'.trans (LBordism.obj_inr _ _).symm)

include hfg in
/-- The gluing data of a splice. -/
lemma spliceGlueData : LowerGlueData (collLeft f g) (collRight f g) (lab f).label (lab g).label where
  lower_left := isLowerSet_collLeft f g
  lower_right := isLowerSet_collRight f g
  cover x := by
    rw [mem_range_collLeft, mem_range_collRight]
    rcases x with c | d
    · exact le_total _ _
    · exact le_total _ _
  obj_eq := splice_obj_eq f g s s'
  map_eq {x x' y y'} h h' e e' := by
    rcases collLeft_eq_collRight f g e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases collLeft_eq_collRight f g e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [map_homOfLE_refl _ _ h, map_homOfLE_refl _ _ h']; simp
    · have kf : (lab f).label.map (homOfLE h) =
          eqToHom (LBordism.obj_inl (lab f) _) ≫ topSlice f ≫
          eqToHom (LBordism.obj_inr (lab f) _).symm := by
        simp only [topSlice, LBordism.crossLabel, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]
      have kg : (lab g).label.map (homOfLE h') =
          eqToHom (LBordism.obj_inl (lab g) _) ≫ botSlice g ≫
          eqToHom (LBordism.obj_inr (lab g) _).symm := by
        simp only [botSlice, LBordism.crossLabel, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]
      have hb : botSlice g = eqToHom s.symm ≫ topSlice f ≫ eqToHom s' := by rw [hfg]; simp
      rw [kf, kg, hb]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    · exact absurd h id
    · rw [map_homOfLE_refl _ _ h, map_homOfLE_refl _ _ h']; simp

/-- The label of a splice, glued from the collage labels of `f` and `g`. -/
noncomputable def spliceLabel : Collage (spliceBord f g) ⥤ C :=
  lowerGlue (spliceGlueData f g s s' hfg)

lemma spliceLabel_inl :
    (Collage.inlHom (spliceBord f g)).monotone.functor ⋙ spliceLabel f g s s' hfg =
      concatLabel X Y s := by
  refine concat_ext ?_ ?_
  · calc _ = (Collage.inlHom (bord f)).monotone.functor ⋙
          (collLeft f g).toOrderHom.monotone.functor ⋙ spliceLabel f g s s' hfg := rfl
      _ = X.label := by rw [spliceLabel, lowerGlue_left]; exact (lab f).inl_comp
      _ = _ := (concat_left X Y s).symm
  · calc _ = (Collage.inlHom (bord g)).monotone.functor ⋙
          (collRight f g).toOrderHom.monotone.functor ⋙ spliceLabel f g s s' hfg := rfl
      _ = Y.label := by rw [spliceLabel, lowerGlue_right]; exact (lab g).inl_comp
      _ = _ := (concat_right X Y s).symm

lemma spliceLabel_inr :
    (Collage.inrHom (spliceBord f g)).monotone.functor ⋙ spliceLabel f g s s' hfg =
      concatLabel X' Y' s' := by
  refine concat_ext ?_ ?_
  · calc _ = (Collage.inrHom (bord f)).monotone.functor ⋙
          (collLeft f g).toOrderHom.monotone.functor ⋙ spliceLabel f g s s' hfg := rfl
      _ = X'.label := by rw [spliceLabel, lowerGlue_left]; exact (lab f).inr_comp
      _ = _ := (concat_left X' Y' s').symm
  · calc _ = (Collage.inrHom (bord g)).monotone.functor ⋙
          (collRight f g).toOrderHom.monotone.functor ⋙ spliceLabel f g s s' hfg := rfl
      _ = Y'.label := by rw [spliceLabel, lowerGlue_right]; exact (lab g).inr_comp
      _ = _ := (concat_right X' Y' s').symm

/-- **The splice of maps of zigzags** (Wei `splice`): maps `f : X ⟶ X'` and `g : Y ⟶ Y'` whose
regular end slices agree under the seams give a map `X ++ Y ⟶ X' ++ Y'`. -/
noncomputable def splice : concat X Y s ⟶ concat X' Y' s' :=
  ⟨spliceBord f g, ⟨spliceLabel f g s s' hfg, spliceLabel_inl f g s s' hfg,
    spliceLabel_inr f g s s' hfg⟩⟩

/-- A cross label is the label of its collage arrow, up to the identifications of the ends. -/
lemma crossLabel_heq {T S : Type*} [PartialOrder T] [PartialOrder S] {X₀ : OneTrussStr T}
    {Y₀ : OneTrussStr S} {B : Bordism X₀ Y₀} {L : T ⥤ C} {L' : S ⥤ C} (F : LBordism B L L')
    {a : T} {b : S} (h : B.rel a b) :
    F.crossLabel h ≍ F.label.map (homOfLE (show Collage.inl B a ≤ Collage.inr B b from h)) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The cross labels of a splice on the left copy are those of `f`. -/
theorem splice_crossLabel_left {c : Open X.len} {d : Open X'.len} (h : (bord f).rel c d)
    (h' : (bord (splice f g s s' hfg)).rel (leftIncl _ _ c) (leftIncl _ _ d)) :
    (lab (splice f g s s' hfg)).crossLabel h' =
      eqToHom (Functor.congr_obj (concat_left X Y s) c) ≫ (lab f).crossLabel h ≫
        eqToHom (Functor.congr_obj (concat_left X' Y' s') d).symm := by
  refine (conj_eqToHom_iff_heq' _ _ _ (Functor.congr_obj (concat_left X' Y' s') d).symm).2 ?_
  refine (crossLabel_heq _ h').trans (HEq.trans ?_ (crossLabel_heq (lab f) h).symm)
  exact Functor.hcongr_hom (lowerGlue_left (spliceGlueData f g s s' hfg))
    (homOfLE (show Collage.inl (bord f) c ≤ Collage.inr (bord f) d from h))

/-- The cross labels of a splice on the right copy are those of `g`. -/
theorem splice_crossLabel_right {c : Open Y.len} {d : Open Y'.len} (h : (bord g).rel c d)
    (h' : (bord (splice f g s s' hfg)).rel (rightIncl _ _ c) (rightIncl _ _ d)) :
    (lab (splice f g s s' hfg)).crossLabel h' =
      eqToHom (Functor.congr_obj (concat_right X Y s) c) ≫ (lab g).crossLabel h ≫
        eqToHom (Functor.congr_obj (concat_right X' Y' s') d).symm := by
  refine (conj_eqToHom_iff_heq' _ _ _ (Functor.congr_obj (concat_right X' Y' s') d).symm).2 ?_
  refine (crossLabel_heq _ h').trans (HEq.trans ?_ (crossLabel_heq (lab g) h).symm)
  exact Functor.hcongr_hom (lowerGlue_right (spliceGlueData f g s s' hfg))
    (homOfLE (show Collage.inl (bord g) c ≤ Collage.inr (bord g) d from h))

omit s' in
include s in
/-- **Splicing identities gives the identity** (Wei `splice_id`). -/
theorem splice_id :
    splice (𝟙 X) (𝟙 Y) s s (by rw [topSlice_id, botSlice_id]; simp) = 𝟙 (concat X Y s) := by
  refine Hom.ext' ?_ fun a b hab hab' => eq_of_heq ?_
  · change openBordism (spliceFs (fs (𝟙 X)) (fs (𝟙 Y))) = Bordism.id _
    rw [fs_id, fs_id, spliceFs_id]
    exact (eq_openBordism _ _ fun j => le_rfl).symm
  · rcases spliceBord_cases _ _ hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a₀, rfl⟩ : ∃ a₀, leftIncl X.len Y.len a₀ = a := ⟨leftPos a h1, rfl⟩
      obtain ⟨b₀, rfl⟩ : ∃ b₀, leftIncl X.len Y.len b₀ = b := ⟨leftPos b h2, rfl⟩
      have h₀ := (spliceBord_left (𝟙 X) (𝟙 Y) a₀ b₀).1 hab
      rw [splice_crossLabel_left _ _ _ _ _ h₀, crossLabel_id, crossLabel_id]
      refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
      exact (Functor.hcongr_hom (concat_left X Y s) (homOfLE h₀)).symm
    · obtain ⟨a₀, rfl⟩ : ∃ a₀, rightIncl X.len Y.len a₀ = a :=
        ⟨rightPos a h1, Open.ext_iff'.2 (by change _ - _ + _ = _; omega)⟩
      obtain ⟨b₀, rfl⟩ : ∃ b₀, rightIncl X.len Y.len b₀ = b :=
        ⟨rightPos b h2, Open.ext_iff'.2 (by change _ - _ + _ = _; omega)⟩
      have h₀ := (spliceBord_right (𝟙 X) (𝟙 Y) a₀ b₀).1 hab
      rw [splice_crossLabel_right _ _ _ _ _ h₀, crossLabel_id, crossLabel_id]
      refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
      exact (Functor.hcongr_hom (concat_right X Y s) (homOfLE h₀)).symm

variable {X'' Y'' : Zig C} (f' : X' ⟶ X'') (g' : Y' ⟶ Y'')
  (s'' : X''.reg (Fin.last X''.len) = Y''.reg 0)
  (hfg' : topSlice f' ≫ eqToHom s'' = eqToHom s' ≫ botSlice g')

/-- **Splicing is functorial** (Wei `splice_comp`). -/
theorem splice_comp :
    splice f g s s' hfg ≫ splice f' g' s' s'' hfg' = splice (f ≫ f') (g ≫ g') s s'' (by
      rw [topSlice_comp, botSlice_comp, Category.assoc, hfg', ← Category.assoc, hfg,
        Category.assoc]) := by
  refine Hom.ext' ?_ fun a c hac hac' => ?_
  · refine eq_openBordism _ _ fun j => ?_
    rw [fs_comp, fs_comp, spliceFs_comp]
    exact ⟨_, openBordism_sing _ j, openBordism_sing _ _⟩
  · rcases spliceBord_cases _ _ hac' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a₀, rfl⟩ : ∃ a₀, leftIncl X.len Y.len a₀ = a := ⟨leftPos a h1, rfl⟩
      obtain ⟨c₀, rfl⟩ : ∃ c₀, leftIncl X''.len Y''.len c₀ = c := ⟨leftPos c h2, rfl⟩
      have h₀ := (spliceBord_left (f ≫ f') (g ≫ g') a₀ c₀).1 hac'
      obtain ⟨b₀, hb₁, hb₂⟩ : ∃ b₀ : Open X'.len, (bord f).rel a₀ b₀ ∧ (bord f').rel b₀ c₀ := h₀
      rw [crossLabel_comp _ _ hac
          (show (bord (splice f g s s' hfg)).rel _ _ from (spliceBord_left f g a₀ b₀).2 hb₁)
          (show (bord (splice f' g' s' s'' hfg')).rel _ _ from
            (spliceBord_left f' g' b₀ c₀).2 hb₂),
        splice_crossLabel_left f g s s' hfg hb₁, splice_crossLabel_left f' g' s' s'' hfg' hb₂,
        splice_crossLabel_left (f ≫ f') (g ≫ g') s s'' _
          (show (bord (f ≫ f')).rel a₀ c₀ from ⟨b₀, hb₁, hb₂⟩),
        crossLabel_comp f f' (show (bord (f ≫ f')).rel a₀ c₀ from ⟨b₀, hb₁, hb₂⟩) hb₁ hb₂]
      simp
    · obtain ⟨a₀, rfl⟩ : ∃ a₀, rightIncl X.len Y.len a₀ = a :=
        ⟨rightPos a h1, Open.ext_iff'.2 (by change _ - _ + _ = _; omega)⟩
      obtain ⟨c₀, rfl⟩ : ∃ c₀, rightIncl X''.len Y''.len c₀ = c :=
        ⟨rightPos c h2, Open.ext_iff'.2 (by change _ - _ + _ = _; omega)⟩
      have h₀ := (spliceBord_right (f ≫ f') (g ≫ g') a₀ c₀).1 hac'
      obtain ⟨b₀, hb₁, hb₂⟩ : ∃ b₀ : Open Y'.len, (bord g).rel a₀ b₀ ∧ (bord g').rel b₀ c₀ := h₀
      rw [crossLabel_comp _ _ hac
          (show (bord (splice f g s s' hfg)).rel _ _ from (spliceBord_right f g a₀ b₀).2 hb₁)
          (show (bord (splice f' g' s' s'' hfg')).rel _ _ from
            (spliceBord_right f' g' b₀ c₀).2 hb₂),
        splice_crossLabel_right f g s s' hfg hb₁, splice_crossLabel_right f' g' s' s'' hfg' hb₂,
        splice_crossLabel_right (f ≫ f') (g ≫ g') s s'' _
          (show (bord (g ≫ g')).rel a₀ c₀ from ⟨b₀, hb₁, hb₂⟩),
        crossLabel_comp g g' (show (bord (g ≫ g')).rel a₀ c₀ from ⟨b₀, hb₁, hb₂⟩) hb₁ hb₂]
      simp

end Zig

end FCT.Truss
