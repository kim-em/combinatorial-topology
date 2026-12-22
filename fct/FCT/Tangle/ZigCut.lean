module

public import FCT.Tangle.GlueTower

/-!
# Cutting families of zigzags (Wei's thesis Def 4.5)

A zigzag `X` of length `a + b` is the concatenation of its first `a` and its last `b` singular
heights (`Zig.exists_concat_eq`).  A map of zigzags `f : X₁ ++ X₂ ⟶ Y₁ ++ Y₂` whose singular map
sends exactly the singular heights of `X₁` into those of `Y₁` is the splice of a unique pair of
maps `X₁ ⟶ Y₁`, `X₂ ⟶ Y₂` (`Zig.exists_splice_eq`, `Zig.splice_injective`).

Hence a family of zigzags `F : E ⥤ Zig D` over a poset with a greatest element `b` is cut at any
regular height `i` of `F b`: it is the pointwise concatenation of two families with agreeing ends,
the first of which has `i` singular heights over `b` (`Zig.exists_concatFunctor_eq`).  Over `e ≤ b`
the cut is at the regular height of `F e` dual to `i`, the number of singular heights of `F e`
sent below `i`.  This is the cut of a tower into slabs (Wei Def 4.5, TT `OrderedSlabs.segment`,
`slab`; statements only), read on classifiers.

## Main declarations

* `Zig.exists_concat_eq`.
* `Coord.cutFs₁`, `Coord.cutFs₂`, `Coord.spliceFs_cut`.
* **`Zig.exists_splice_eq`**, `Zig.splice_injective`.
* **`Zig.exists_concatFunctor_eq`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

universe u₁ v₁

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

/-! ### Splitting one zigzag -/

/-- **A zigzag is the concatenation of its two parts at any regular height.** -/
theorem exists_concat_eq (X : Zig C) (a : ℕ) (ha : a ≤ X.len) :
    ∃ (X₁ X₂ : Zig C) (s : X₁.reg (Fin.last X₁.len) = X₂.reg 0), X₁.len = a ∧
      X₂.len = X.len - a ∧ concat X₁ X₂ s = X := by
  obtain ⟨n, L⟩ := X
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by simp only at ha; omega⟩
  refine ⟨⟨a, (leftIncl a b).monotone.functor ⋙ L⟩, ⟨b, (rightIncl a b).monotone.functor ⋙ L⟩,
    congrArg L.obj (Open.ext_iff'.2 (by
      show (Open.reg (Fin.last a)).idx.val = (Open.reg (0 : Fin (b + 1))).idx.val + 2 * a
      simp)), rfl, by simp, ?_⟩
  exact congrArg (Zig.mk (a + b)) (concat_ext (concat_left _ _ _) (concat_right _ _ _))

end Zig

/-! ### Cutting singular maps -/

namespace Coord

variable {a b a' b' : ℕ} (g : Fin (a + b) →o Fin (a' + b'))
  (hg : ∀ t : Fin (a + b), (g t).val < a' ↔ t.val < a)

include hg

/-- The left part of a singular map that respects a cut. -/
def cutFs₁ : Fin a →o Fin a' :=
  ⟨fun t => ⟨(g ⟨t.val, by omega⟩).val, (hg _).2 t.isLt⟩, fun t t' h =>
    g.monotone (Fin.mk_le_mk.2 (Fin.mk_le_mk.1 h))⟩

/-- The right part of a singular map that respects a cut. -/
def cutFs₂ : Fin b →o Fin b' :=
  ⟨fun t => ⟨(g ⟨t.val + a, by omega⟩).val - a', by
      have := (g ⟨t.val + a, by omega⟩).isLt
      have := (hg ⟨t.val + a, by omega⟩).not.2 (by simp); omega⟩, fun t t' h => by
    have h' := g.monotone (Fin.mk_le_mk.2 (Nat.add_le_add_right (Fin.mk_le_mk.1 h) a) :
      (⟨t.val + a, by omega⟩ : Fin (a + b)) ≤ ⟨t'.val + a, by omega⟩)
    exact Fin.mk_le_mk.2 (Nat.sub_le_sub_right h' _)⟩

/-- **A singular map that respects a cut is the concatenation of its two parts.** -/
theorem spliceFs_cut : spliceFs (cutFs₁ g hg) (cutFs₂ g hg) = g := by
  ext t
  by_cases ht : t.val < a
  · rw [spliceFs_lt _ _ t ht]; rfl
  · rw [spliceFs_ge _ _ t (by omega)]
    have := (hg t).not.2 ht
    change a' + ((g ⟨t.val - a + a, _⟩).val - a') = _
    rw [show (⟨t.val - a + a, _⟩ : Fin (a + b)) = t from Fin.ext (by simp; omega)]
    omega

end Coord

/-! ### Cutting one map of zigzags -/

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

/-- The bordism of a monotone map determines it. -/
lemma fs_eq_of_bord_eq {X Y : Zig C} (f : X ⟶ Y) {g : Fin X.len →o Fin Y.len}
    (h : Hom.bord f = openBordism g) : Hom.fs f = g := by
  ext j
  have := Hom.rel_fs f j
  rw [h] at this
  exact congrArg Fin.val (Open.sing_injective (openRel_sing g this))

lemma openBordism_splice_left {a b a' b' : ℕ} (g₁ : Fin a →o Fin a') (g₂ : Fin b →o Fin b')
    (c : Open a) (d : Open a') :
    (openBordism (spliceFs g₁ g₂)).rel (leftIncl _ _ c) (leftIncl _ _ d) ↔
      (openBordism g₁).rel c d := by
  have hc := c.idx.isLt
  have hd := d.idx.isLt
  change (lo _ c.idx.val ≤ d.idx.val ∧ d.idx.val ≤ hi _ c.idx.val) ↔
    (lo _ c.idx.val ≤ d.idx.val ∧ d.idx.val ≤ hi _ c.idx.val)
  rw [rel_splice_iff g₁ g₂ (by omega)]
  constructor
  · rintro (⟨-, -, h⟩ | ⟨h1, h2, -, -⟩)
    · exact h
    · rw [show c.idx.val = 2 * a by omega, show d.idx.val = 2 * a' by omega]
      exact rel_last g₁
  · exact fun h => Or.inl ⟨by omega, by omega, h⟩

lemma openBordism_splice_right {a b a' b' : ℕ} (g₁ : Fin a →o Fin a') (g₂ : Fin b →o Fin b')
    (c : Open b) (d : Open b') :
    (openBordism (spliceFs g₁ g₂)).rel (rightIncl _ _ c) (rightIncl _ _ d) ↔
      (openBordism g₂).rel c d := by
  have hc := c.idx.isLt
  have hd := d.idx.isLt
  change (lo _ (c.idx.val + 2 * a) ≤ d.idx.val + 2 * a' ∧
      d.idx.val + 2 * a' ≤ hi _ (c.idx.val + 2 * a)) ↔
    (lo _ c.idx.val ≤ d.idx.val ∧ d.idx.val ≤ hi _ c.idx.val)
  rw [rel_splice_iff g₁ g₂ (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
  constructor
  · rintro (⟨h1, h2, -, -⟩ | ⟨-, -, h⟩)
    · rw [show c.idx.val = 0 by omega, show d.idx.val = 0 by omega]
      exact rel_zero g₂
    · exact h
  · exact fun h => Or.inr ⟨by omega, by omega, h⟩

section OneMap

variable {X₁ X₂ Y₁ Y₂ : Zig C} {s : X₁.reg (Fin.last X₁.len) = X₂.reg 0}
  {s' : Y₁.reg (Fin.last Y₁.len) = Y₂.reg 0} (f : concat X₁ X₂ s ⟶ concat Y₁ Y₂ s')
  (hf : ∀ t, (Hom.fs f t).val < Y₁.len ↔ t.val < X₁.len)

include hf

lemma bord_eq_splice : Hom.bord f = openBordism (spliceFs (cutFs₁ _ hf) (cutFs₂ _ hf)) := by
  rw [spliceFs_cut, Hom.bord_eq]

/-- The left collage inside the collage of `f`. -/
def cutCollLeft : Collage (openBordism (cutFs₁ _ hf)) ↪o Collage (Hom.bord f) where
  toFun := Sum.map (leftIncl X₁.len X₂.len) (leftIncl Y₁.len Y₂.len)
  inj' := Sum.map_injective.2 ⟨leftIncl_injective, leftIncl_injective⟩
  map_rel_iff' {x y} := by
    rcases x with c | c <;> rcases y with d | d
    · exact leftIncl_le_iff
    · change (Hom.bord f).rel _ _ ↔ _
      rw [bord_eq_splice f hf]
      exact openBordism_splice_left _ _ c d
    · exact Iff.rfl
    · exact leftIncl_le_iff

/-- The right collage inside the collage of `f`. -/
def cutCollRight : Collage (openBordism (cutFs₂ _ hf)) ↪o Collage (Hom.bord f) where
  toFun := Sum.map (rightIncl X₁.len X₂.len) (rightIncl Y₁.len Y₂.len)
  inj' := Sum.map_injective.2 ⟨rightIncl_injective, rightIncl_injective⟩
  map_rel_iff' {x y} := by
    rcases x with c | c <;> rcases y with d | d
    · exact rightIncl_le_iff
    · change (Hom.bord f).rel _ _ ↔ _
      rw [bord_eq_splice f hf]
      exact openBordism_splice_right _ _ c d
    · exact Iff.rfl
    · exact rightIncl_le_iff

/-- The label of the left part. -/
noncomputable def cutLabelLeft : Collage (openBordism (cutFs₁ _ hf)) ⥤ C :=
  (cutCollLeft f hf).toOrderHom.monotone.functor ⋙ (Hom.lab f).label

/-- The label of the right part. -/
noncomputable def cutLabelRight : Collage (openBordism (cutFs₂ _ hf)) ⥤ C :=
  (cutCollRight f hf).toOrderHom.monotone.functor ⋙ (Hom.lab f).label

/-- The left part of a map that respects a cut. -/
noncomputable def cutLeft : X₁ ⟶ Y₁ :=
  ⟨openBordism (cutFs₁ _ hf), ⟨cutLabelLeft f hf,
    (show (leftIncl X₁.len X₂.len).monotone.functor ⋙
        (Collage.inlHom (Hom.bord f)).monotone.functor ⋙ (Hom.lab f).label = _ by
      rw [(Hom.lab f).inl_comp]; exact concat_left _ _ _),
    (show (leftIncl Y₁.len Y₂.len).monotone.functor ⋙
        (Collage.inrHom (Hom.bord f)).monotone.functor ⋙ (Hom.lab f).label = _ by
      rw [(Hom.lab f).inr_comp]; exact concat_left _ _ _)⟩⟩

/-- The right part of a map that respects a cut. -/
noncomputable def cutRight : X₂ ⟶ Y₂ :=
  ⟨openBordism (cutFs₂ _ hf), ⟨cutLabelRight f hf,
    (show (rightIncl X₁.len X₂.len).monotone.functor ⋙
        (Collage.inlHom (Hom.bord f)).monotone.functor ⋙ (Hom.lab f).label = _ by
      rw [(Hom.lab f).inl_comp]; exact concat_right _ _ _),
    (show (rightIncl Y₁.len Y₂.len).monotone.functor ⋙
        (Collage.inrHom (Hom.bord f)).monotone.functor ⋙ (Hom.lab f).label = _ by
      rw [(Hom.lab f).inr_comp]; exact concat_right _ _ _)⟩⟩

lemma fs_cutLeft : Hom.fs (cutLeft f hf) = cutFs₁ _ hf := fs_eq_of_bord_eq _ rfl

lemma fs_cutRight : Hom.fs (cutRight f hf) = cutFs₂ _ hf := fs_eq_of_bord_eq _ rfl

lemma cutLeft_crossLabel {c : Open X₁.len} {d : Open Y₁.len}
    (h : (Hom.bord (cutLeft f hf)).rel c d) :
    (Hom.lab (cutLeft f hf)).crossLabel h ≍
      (Hom.lab f).label.map (homOfLE (show Collage.inl (Hom.bord f) (leftIncl _ _ c) ≤
        Collage.inr (Hom.bord f) (leftIncl _ _ d) by
          change (Hom.bord f).rel _ _; rw [bord_eq_splice f hf]
          exact (openBordism_splice_left _ _ c d).2 h)) :=
  crossLabel_heq _ h

lemma cutRight_crossLabel {c : Open X₂.len} {d : Open Y₂.len}
    (h : (Hom.bord (cutRight f hf)).rel c d) :
    (Hom.lab (cutRight f hf)).crossLabel h ≍
      (Hom.lab f).label.map (homOfLE (show Collage.inl (Hom.bord f) (rightIncl _ _ c) ≤
        Collage.inr (Hom.bord f) (rightIncl _ _ d) by
          change (Hom.bord f).rel _ _; rw [bord_eq_splice f hf]
          exact (openBordism_splice_right _ _ c d).2 h)) :=
  crossLabel_heq _ h

omit hf in
lemma map_homOfLE_heq {P : Type*} [Preorder P] (F : P ⥤ C) {a a' b b' : P} (ea : a = a')
    (eb : b = b') (h : a ≤ b) (h' : a' ≤ b') : F.map (homOfLE h) ≍ F.map (homOfLE h') := by
  subst ea eb; rfl

/-- **The two parts agree on the seam.** -/
lemma cut_slices :
    Hom.topSlice (cutLeft f hf) ≫ eqToHom s' = eqToHom s ≫ Hom.botSlice (cutRight f hf) := by
  have key : Hom.topSlice (cutLeft f hf) ≍ Hom.botSlice (cutRight f hf) :=
    (cutLeft_crossLabel f hf _).trans (HEq.trans (map_homOfLE_heq _
      (congrArg (Collage.inl _) (Open.ext_iff'.2 (by
        show (Open.reg (Fin.last X₁.len)).idx.val = (Open.reg (0 : Fin (X₂.len + 1))).idx.val + _
        simp)))
      (congrArg (Collage.inr _) (Open.ext_iff'.2 (by
        show (Open.reg (Fin.last Y₁.len)).idx.val = (Open.reg (0 : Fin (Y₂.len + 1))).idx.val + _
        simp))) _ _) (cutRight_crossLabel f hf _).symm)
  rw [(conj_eqToHom_iff_heq' _ _ s s'.symm).2 key]
  simp

/-- **A map that respects a cut is the splice of its two parts.** -/
theorem splice_cut : splice (cutLeft f hf) (cutRight f hf) s s' (cut_slices f hf) = f := by
  refine Hom.ext' ?_ fun a b hab hab' => ?_
  · change openBordism (spliceFs (Hom.fs (cutLeft f hf)) (Hom.fs (cutRight f hf))) = _
    rw [fs_cutLeft, fs_cutRight, bord_eq_splice f hf]
  · rcases spliceBord_cases _ _ hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a₀, rfl⟩ : ∃ a₀, leftIncl X₁.len X₂.len a₀ = a := ⟨leftPos a h1, rfl⟩
      obtain ⟨b₀, rfl⟩ : ∃ b₀, leftIncl Y₁.len Y₂.len b₀ = b := ⟨leftPos b h2, rfl⟩
      have h₀ := (spliceBord_left (cutLeft f hf) (cutRight f hf) a₀ b₀).1 hab
      rw [splice_crossLabel_left _ _ _ _ _ h₀]
      refine ((conj_eqToHom_iff_heq' _ _ _ _).2 ?_).symm
      exact (crossLabel_heq _ hab').trans (cutLeft_crossLabel f hf h₀).symm
    · obtain ⟨a₀, rfl⟩ : ∃ a₀, rightIncl X₁.len X₂.len a₀ = a :=
        ⟨rightPos a h1, Open.ext_iff'.2 (by change _ - _ + _ = _; omega)⟩
      obtain ⟨b₀, rfl⟩ : ∃ b₀, rightIncl Y₁.len Y₂.len b₀ = b :=
        ⟨rightPos b h2, Open.ext_iff'.2 (by change _ - _ + _ = _; omega)⟩
      have h₀ := (spliceBord_right (cutLeft f hf) (cutRight f hf) a₀ b₀).1 hab
      rw [splice_crossLabel_right _ _ _ _ _ h₀]
      refine ((conj_eqToHom_iff_heq' _ _ _ _).2 ?_).symm
      exact (crossLabel_heq _ hab').trans (cutRight_crossLabel f hf h₀).symm

omit hf in
/-- **A map of concatenations respecting the cut is a splice.** -/
theorem exists_splice_eq (hf : ∀ t, (Hom.fs f t).val < Y₁.len ↔ t.val < X₁.len) :
    ∃ (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (h : Hom.topSlice f₁ ≫ eqToHom s' = eqToHom s ≫ Hom.botSlice f₂),
      splice f₁ f₂ s s' h = f :=
  ⟨_, _, _, splice_cut f hf⟩

omit hf in
/-- Local copy of `Zig.crossLabel_congr_hom` (FCT/Tangle/Gaunt.lean), which is not imported here. -/
private lemma crossLabel_congr_hom {X Y : Zig C} {φ ψ : X ⟶ Y} (e : φ = ψ) {a : Open X.len} {b : Open Y.len}
    (h : (Hom.bord φ).rel a b) (h' : (Hom.bord ψ).rel a b) :
    (Hom.lab φ).crossLabel h = (Hom.lab ψ).crossLabel h' := by
  subst e; rfl

omit hf in
lemma fs_splice {X Y X' Y' : Zig C} {s₀ : X.reg (Fin.last X.len) = Y.reg 0}
    {s₀' : X'.reg (Fin.last X'.len) = Y'.reg 0} (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (h) :
    Hom.fs (splice f₁ f₂ s₀ s₀' h) = spliceFs (Hom.fs f₁) (Hom.fs f₂) :=
  fs_eq_of_bord_eq _ rfl

omit hf in
/-- **Splices determine their parts.** -/
theorem splice_injective {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂} {h h'}
    (e : splice f₁ f₂ s s' h = splice g₁ g₂ s s' h') : f₁ = g₁ ∧ f₂ = g₂ := by
  have hfs := (fs_splice f₁ f₂ h).symm.trans ((congrArg Hom.fs e).trans (fs_splice g₁ g₂ h'))
  have h₁ : Hom.fs f₁ = Hom.fs g₁ := by
    ext j
    have := congrArg (fun φ => (φ (⟨j.val, by omega⟩ : Fin (X₁.len + X₂.len))).val) hfs
    simpa [spliceFs_lt] using this
  have h₂ : Hom.fs f₂ = Hom.fs g₂ := by
    ext j
    have := congrArg (fun φ => (φ (⟨j.val + X₁.len, by omega⟩ : Fin (X₁.len + X₂.len))).val) hfs
    simpa [spliceFs_ge] using this
  refine ⟨Hom.ext' (by rw [Hom.bord_eq, Hom.bord_eq g₁, h₁]) fun a b hab hab' => ?_,
    Hom.ext' (by rw [Hom.bord_eq, Hom.bord_eq g₂, h₂]) fun a b hab hab' => ?_⟩
  · have k := crossLabel_congr_hom e
      (show (Hom.bord (splice f₁ f₂ s s' h)).rel _ _ from (spliceBord_left f₁ f₂ a b).2 hab)
      (show (Hom.bord (splice g₁ g₂ s s' h')).rel _ _ from (spliceBord_left g₁ g₂ a b).2 hab')
    rw [splice_crossLabel_left _ _ _ _ _ hab, splice_crossLabel_left _ _ _ _ _ hab'] at k
    exact (cancel_mono _).1 ((cancel_epi _).1 k)
  · have k := crossLabel_congr_hom e
      (show (Hom.bord (splice f₁ f₂ s s' h)).rel _ _ from (spliceBord_right f₁ f₂ a b).2 hab)
      (show (Hom.bord (splice g₁ g₂ s s' h')).rel _ _ from (spliceBord_right g₁ g₂ a b).2 hab')
    rw [splice_crossLabel_right _ _ _ _ _ hab, splice_crossLabel_right _ _ _ _ _ hab'] at k
    exact (cancel_mono _).1 ((cancel_epi _).1 k)

end OneMap

/-! ### Cutting a family of zigzags over a poset with a greatest element -/

lemma fs_conj {Z W W' Z' : Zig C} (p : Z = W) (q : W' = Z') (φ : W ⟶ W') (t : Fin Z.len) :
    (Hom.fs (eqToHom p ≫ φ ≫ eqToHom q) t).val = (Hom.fs φ ⟨t.val, by subst p; exact t.isLt⟩).val := by
  subst p q
  simp

section Family

variable {E : Type*} [PartialOrder E] (F : E ⥤ Zig C) {b : E} (hb : ∀ e, e ≤ b) (i : ℕ)

/-- The singular map of `F (e ≤ b)`. -/
noncomputable abbrev toTop (e : E) : Fin (F.obj e).len →o Fin (F.obj b).len :=
  Hom.fs (F.map (homOfLE (hb e)))

lemma exists_cutIdx (e : E) : ∃ k, k = (F.obj e).len ∨
    ∃ h : k < (F.obj e).len, i ≤ (toTop F hb e ⟨k, h⟩).val := ⟨_, Or.inl rfl⟩

open Classical in
/-- **The cut position over `e`**: the number of singular heights of `F e` sent below `i`. -/
noncomputable def cutIdx (e : E) : ℕ := Nat.find (exists_cutIdx F hb i e)

lemma cutIdx_le (e : E) : cutIdx F hb i e ≤ (F.obj e).len := by
  classical
  rcases Nat.find_spec (exists_cutIdx F hb i e) with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

lemma lt_cutIdx_iff (e : E) (t : Fin (F.obj e).len) :
    t.val < cutIdx F hb i e ↔ (toTop F hb e t).val < i := by
  classical
  constructor
  · intro ht
    have := Nat.find_min (exists_cutIdx F hb i e) ht
    simp only [not_or, not_exists, not_le] at this
    exact this.2 t.isLt
  · intro ht
    by_contra hc
    rcases Nat.find_spec (exists_cutIdx F hb i e) with h | ⟨h, h'⟩
    · change cutIdx F hb i e = _ at h; omega
    · change i ≤ (toTop F hb e ⟨cutIdx F hb i e, h⟩).val at h'
      have := (toTop F hb e).monotone (show (⟨_, h⟩ : Fin _) ≤ t from Fin.mk_le_mk.2 (by
        change cutIdx F hb i e ≤ t.val; omega))
      change (toTop F hb e ⟨cutIdx F hb i e, h⟩) ≤ _ at this
      have := Fin.le_def.1 this
      omega

lemma toTop_top : toTop F hb b = OrderHom.id := by
  rw [toTop, show homOfLE (hb b) = 𝟙 b from Subsingleton.elim _ _, F.map_id, Hom.fs_id]

lemma cutIdx_top (hi : i ≤ (F.obj b).len) : cutIdx F hb i b = i := by
  have key := lt_cutIdx_iff F hb i b
  rw [toTop_top] at key
  have h₁ := cutIdx_le F hb i b
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := (key ⟨cutIdx F hb i b, by omega⟩).2 h; simp at this
  · have := (key ⟨i, by omega⟩).1 h; simp at this

lemma toTop_comp {e e' : E} (h : e ≤ e') (t : Fin (F.obj e).len) :
    toTop F hb e' (Hom.fs (F.map (homOfLE h)) t) = toTop F hb e t := by
  rw [toTop, toTop, ← Hom.fs_comp_apply, ← F.map_comp]
  rfl

include hb in
/-- **A family of zigzags over a poset with a greatest element `b` is cut at any regular height
`i` of `F b`** (Wei Def 4.5, read on classifiers): it is the pointwise concatenation of two
families with agreeing ends, of lengths `i` and `len (F b) - i` over `b`. -/
theorem exists_concatFunctor_eq (hi : i ≤ (F.obj b).len) :
    ∃ (F₁ F₂ : E ⥤ Zig C) (agree : F₁ ⋙ topEnd = F₂ ⋙ botEnd),
      concatFunctor F₁ F₂ agree = F ∧ (F₁.obj b).len = i ∧ (F₂.obj b).len = (F.obj b).len - i := by
  choose X₁ X₂ sm hl₁ hl₂ hX using fun e => exists_concat_eq (F.obj e) (cutIdx F hb i e)
    (cutIdx_le F hb i e)
  let φ : ∀ {e e' : E} (_ : e ≤ e'), concat (X₁ e) (X₂ e) (sm e) ⟶ concat (X₁ e') (X₂ e') (sm e') :=
    fun {e e'} h => eqToHom (hX e) ≫ F.map (homOfLE h) ≫ eqToHom (hX e').symm
  have hφ : ∀ {e e' : E} (h : e ≤ e') (t : Fin (concat (X₁ e) (X₂ e) (sm e)).len),
      (Hom.fs (φ h) t).val < (X₁ e').len ↔ t.val < (X₁ e).len := by
    intro e e' h t
    rw [fs_conj, hl₁, hl₁, lt_cutIdx_iff, toTop_comp]
    exact (lt_cutIdx_iff F hb i e ⟨t.val, _⟩).symm
  have hφid : ∀ e, φ (le_refl e) = 𝟙 _ := fun e => by
    simp only [φ, show homOfLE (le_refl e) = 𝟙 e from Subsingleton.elim _ _, F.map_id]
    simp
  have hφcomp : ∀ {e e' e'' : E} (h : e ≤ e') (h' : e' ≤ e''), φ (h.trans h') = φ h ≫ φ h' :=
    fun {e e' e''} h h' => by
      simp only [φ, show homOfLE (h.trans h') = homOfLE h ≫ homOfLE h' from Subsingleton.elim _ _,
        F.map_comp]
      simp
  -- The two parts of each map, and their functoriality, by uniqueness of splices.
  have hid : ∀ e, cutLeft (φ (le_refl e)) (hφ _) = 𝟙 _ ∧ cutRight (φ (le_refl e)) (hφ _) = 𝟙 _ :=
    fun e => splice_injective ((splice_cut _ (hφ (le_refl e))).trans
      ((hφid e).trans (splice_id (X := X₁ e) (Y := X₂ e) (sm e)).symm))
  have hcomp : ∀ {e e' e'' : E} (h : e ≤ e') (h' : e' ≤ e''),
      cutLeft (φ (h.trans h')) (hφ _) = cutLeft (φ h) (hφ _) ≫ cutLeft (φ h') (hφ _) ∧
      cutRight (φ (h.trans h')) (hφ _) = cutRight (φ h) (hφ _) ≫ cutRight (φ h') (hφ _) :=
    fun h h' => splice_injective ((splice_cut _ (hφ (h.trans h'))).trans
      ((hφcomp h h').trans ((congrArg₂ (· ≫ ·) (splice_cut _ (hφ h))
        (splice_cut _ (hφ h'))).symm.trans (splice_comp _ _ _ _ _ _ _ _ _))))
  let F₁ : E ⥤ Zig C :=
    { obj := X₁
      map := fun h => cutLeft (φ (leOfHom h)) (hφ _)
      map_id := fun e => (hid e).1
      map_comp := fun h h' => (hcomp (leOfHom h) (leOfHom h')).1 }
  let F₂ : E ⥤ Zig C :=
    { obj := X₂
      map := fun h => cutRight (φ (leOfHom h)) (hφ _)
      map_id := fun e => (hid e).2
      map_comp := fun h h' => (hcomp (leOfHom h) (leOfHom h')).2 }
  have agree : F₁ ⋙ topEnd = F₂ ⋙ botEnd := CategoryTheory.Functor.ext sm fun e e' h => by
    change Hom.topSlice (cutLeft (φ (leOfHom h)) (hφ _)) = eqToHom (sm e) ≫
      Hom.botSlice (cutRight (φ (leOfHom h)) (hφ _)) ≫ eqToHom (sm e').symm
    rw [← Category.assoc, ← cut_slices]
    simp
  refine ⟨F₁, F₂, agree, CategoryTheory.Functor.ext hX fun e e' h => ?_, by
    rw [hl₁, cutIdx_top F hb i hi], by rw [hl₂, cutIdx_top F hb i hi]⟩
  change splice (cutLeft (φ (leOfHom h)) (hφ _)) (cutRight (φ (leOfHom h)) (hφ _)) _ _ _ = _
  rw [splice_cut]
  simp only [φ]
  rfl

end Family

end Zig

end FCT.Truss
