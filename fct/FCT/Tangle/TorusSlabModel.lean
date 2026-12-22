module

public import FCT.Tangle.TorusModel

/-!
# Decidable models of the critical slabs of the torus movie (Wei's thesis Ex 4.33)

Level three of the cell tables of the torus movie (TT `TorusCriticalTests.lean`; statements only):
models (`FCT.Truss.TotalModel`) of the four critical double cones.

* `Torus.slabTower X` is the tower of the movie slab of a time diagram `X`
  (`Torus.slabTower_eq`).
* The label maps of a planar tower are cross labels of the maps of its time diagram
  (`Torus.planarTower_map`).  At the first and at the last regular positions of two pictures
  they are the end slices, which are identities because maps of fixed-boundary zigzags fix their
  ends (`Torus.planarTower_fs_bot`, `planarTower_fs_top`).
* Two ways to read off the singular values at level three:
  * `TotalModel.sigma_of_len_le_one`: every strict arrow ends at an interval with at most one
    mark.  This gives `Torus.slabModel`.
  * `Torus.slab_regSigma`: every arrow into an interval with two or more marks is an identity or
    joins end positions (`Torus.EndArrows`, checked by `decide`).  This gives `Torus.slabModel'`.
* **`Torus.birthModel`, `deathModel`** (`19` cells) and **`splitModel`, `mergeModel`** (`35`
  cells) of `birth`, `death`, `splitSaddle`, `mergeSaddle` (`birth_eq`, `splitSaddle_eq`, ...).
  The lengths of their marked intervals are evaluated by `decide +kernel`, and their apices lie
  above every cell.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory CategoryTheory.Limits Coord Zig LSTower

namespace TotalModel

variable {B : PartOrd.{0}} {n : ℕ} {C : Type*} [Category C]

/-- **Forced singular values**: if every strict arrow of the model ends at a zigzag of length at
most one, the singular values are `Torus.coneSigma`. -/
theorem sigma_of_len_le_one (A : LSTower B n (Zig C)) {Nb : ℕ} {Tb : ℕ → ℕ → Bool}
    (M : TotalModel A.top Nb Tb) (m : ℕ → ℕ) (hm : ∀ x, (A.label.obj x).len = m (M.equiv x))
    (h : ∀ a b : Fin Nb, Tb a b = true → a ≠ b → m b ≤ 1) (x y : A.top) (hxy : x ≤ y) (j : ℕ)
    (hj : j < (A.label.obj x).len) :
    (Zig.Hom.fs (A.label.map (homOfLE hxy)) ⟨j, hj⟩).val =
      Torus.coneSigma (M.equiv x) (M.equiv y) j := by
  by_cases e : x = y
  · subst e
    rw [Subsingleton.elim (homOfLE hxy) (𝟙 x), CategoryTheory.Functor.map_id]
    simp only [Torus.coneSigma, ite_true]
    exact Zig.Hom.fs_id_val _ _
  · have hne : (M.equiv x : ℕ) ≠ M.equiv y := fun h' => e (M.equiv.injective (Fin.ext h'))
    simp only [Torus.coneSigma, hne, ite_false]
    refine Zig.Hom.fs_val_of_len_le_one _ ?_ _
    rw [hm y]
    exact h _ _ ((M.le_iff x y).1 hxy) (M.equiv.injective.ne e)

/-- The label map of a reflexive arrow is the identity on singular values. -/
lemma fs_map_refl (A : LSTower B n (Zig C)) (x : A.top) (h : x ≤ x) (j : Fin (A.label.obj x).len) :
    (Zig.Hom.fs (A.label.map (homOfLE h)) j).val = j.val := by
  rw [Subsingleton.elim (homOfLE h) (𝟙 x), CategoryTheory.Functor.map_id]
  exact Zig.Hom.fs_id_val _ _

end TotalModel

noncomputable section

namespace Torus

/-! ### Label maps of planar towers -/

section PlanarMaps

variable {C : Cat.{0, 0}} {s' t' : C} {s t : Ends s' t'}

/-- The label maps of a planar tower are cross labels of the maps of its time diagram. -/
theorem planarTower_map (X : Ends (C := Cat.of (Ends s' t')) s t)
    {x y : (timeTower (D := Cat.of (Ends s' t')) X).top}
    (a : Open (X.zig.label.obj x.pt).zig.len) (b : Open (X.zig.label.obj y.pt).zig.len)
    (h : (⟨x, a⟩ : (planarTower X).top) ≤ ⟨y, b⟩)
    (r : (Hom.bord (X.zig.label.map (homOfLE ((timePos (D := Cat.of (Ends s' t')) X).monotone h.1))).1).rel a b) :
    (planarTower X).label.map (homOfLE h) =
      (Hom.lab (X.zig.label.map (homOfLE ((timePos (D := Cat.of (Ends s' t')) X).monotone h.1))).1).crossLabel r :=
  LTBord.crossLabel_congr (congrArg (fun f => incl.map ((Ends.forget s' t').map f))
    (timeTower_map (D := Cat.of (Ends s' t')) X h.1)) h.2 r

end PlanarMaps

section PlanarFs

variable {E : Cat.{0, 0}} {u v : E} {s' t' : Ends u v} {s t : Ends (C := Cat.of (Ends u v)) s' t'}

lemma ends_fs_eqToHom_val {U U' : Ends u v} (e : U = U') (j : Fin U.zig.len) :
    (Hom.fs (eqToHom e).1 j).val = j.val := by
  subst e; exact Hom.fs_id_val _ _

lemma fs_conj_eqToHom {U₁ U₂ U₃ U₄ : Ends u v} (p : U₁ = U₂) (g : U₂ ⟶ U₃) (q : U₃ = U₄)
    (hg : ∀ j, (Hom.fs g.1 j).val = j.val) (j : Fin U₁.zig.len) :
    (Hom.fs ((Ends.forget u v).map (eqToHom p ≫ g ≫ eqToHom q)) j).val = j.val := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hg j

lemma fs_eqToHom_of_eq {U U' : Ends u v} (g : U ⟶ U') (e : U = U') (hg : g = eqToHom e)
    (j : Fin U.zig.len) : (Hom.fs g.1 j).val = j.val := by
  subst hg; exact ends_fs_eqToHom_val e j

/-- At the first regular positions, the label map of a planar tower is the identity on singular
values. -/
theorem planarTower_fs_bot (X : Ends (C := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) s t)
    {x y : (timeTower (D := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) X).top}
    (a : Open (X.zig.label.obj x.pt).zig.len) (b : Open (X.zig.label.obj y.pt).zig.len)
    (h : (⟨x, a⟩ : (planarTower (C := Cat.of (Ends u v)) X).top) ≤ ⟨y, b⟩) (ha : a.idx.val = 0) (hb : b.idx.val = 0)
    (j : Fin ((X.zig.label.obj x.pt).zig.label.obj a).zig.len) :
    (Hom.fs ((Ends.forget u v).map ((planarTower (C := Cat.of (Ends u v)) X).label.map (homOfLE h))) j).val = j.val := by
  set f := (X.zig.label.map (homOfLE ((timePos (D := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) X).monotone h.1))).1
  have ea : a = Open.reg 0 := Open.ext_iff'.2 (by simp [ha])
  have eb : b = Open.reg 0 := Open.ext_iff'.2 (by simp [hb])
  have r : (Hom.bord f).rel a b := ea ▸ eb ▸ Hom.rel_bot f
  have e1 := planarTower_map (C := Cat.of (Ends u v)) X a b h r
  have e2 := crossLabel_congr_pos (Hom.lab f) ea eb r (Hom.rel_bot f)
  rw [e2] at e1
  rw [e1]
  have hfix : Hom.botSlice f = eqToHom _ :=
    (X.zig.label.map (homOfLE ((timePos (D := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) X).monotone h.1))).2.1
  exact fs_conj_eqToHom _ _ _ (fs_eqToHom_of_eq _ _ hfix) j
/-- At the last regular positions, the label map of a planar tower is the identity on singular
values. -/
theorem planarTower_fs_top (X : Ends (C := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) s t)
    {x y : (timeTower (D := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) X).top}
    (a : Open (X.zig.label.obj x.pt).zig.len) (b : Open (X.zig.label.obj y.pt).zig.len)
    (h : (⟨x, a⟩ : (planarTower (C := Cat.of (Ends u v)) X).top) ≤ ⟨y, b⟩) (ha : a.idx.val = 2 * (X.zig.label.obj x.pt).zig.len)
    (hb : b.idx.val = 2 * (X.zig.label.obj y.pt).zig.len)
    (j : Fin ((X.zig.label.obj x.pt).zig.label.obj a).zig.len) :
    (Hom.fs ((Ends.forget u v).map ((planarTower (C := Cat.of (Ends u v)) X).label.map (homOfLE h))) j).val = j.val := by
  set f := (X.zig.label.map (homOfLE ((timePos (D := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) X).monotone h.1))).1
  have ea : a = Open.reg (Fin.last _) := Open.ext_iff'.2 (by simp [ha])
  have eb : b = Open.reg (Fin.last _) := Open.ext_iff'.2 (by simp [hb])
  have r : (Hom.bord f).rel a b := ea ▸ eb ▸ Hom.rel_top f
  have e1 := planarTower_map (C := Cat.of (Ends u v)) X a b h r
  have e2 := crossLabel_congr_pos (Hom.lab f) ea eb r (Hom.rel_top f)
  rw [e2] at e1
  rw [e1]
  have hfix : Hom.topSlice f = eqToHom _ :=
    (X.zig.label.map (homOfLE ((timePos (D := Cat.of (Ends (C := Cat.of (Ends u v)) s' t')) X).monotone h.1))).2.2
  exact fs_conj_eqToHom _ _ _ (fs_eqToHom_of_eq _ _ hfix) j
end PlanarFs

/-! ### Slab towers -/

variable {j k : ℕ} {s t : Lvl2 j k}

/-- The planar tower of a time diagram of planar pictures. -/
abbrev slabPlanar (X : Ends s t) : LSTower pointPoset.{0} 2 Lvl1 :=
  planarTower (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X

/-- The tower of a movie slab: positions in time, in the planar picture, in the marked
interval. -/
abbrev slabTower (X : Ends s t) : LSTower pointPoset.{0} 3 Bool :=
  unLast ((slabPlanar X).mapLabel (Ends.forget false false))

lemma slabTower_eq (X : Ends s t) : Boundary.tower (slabBoundary s t) X = slabTower X := rfl

/-- The number of cells of a slab. -/
abbrev slabCard (k₁ : ℕ) (m₂ m₃ : ℕ → ℕ) : ℕ :=
  Flat.off (TotalModel.widths m₃) 0 (planarCard k₁ m₂)

/-- The table of a slab. -/
abbrev slabTab (k₁ : ℕ) (m₂ : ℕ → ℕ) (σ₂ : ℕ → ℕ → ℕ → ℕ) (m₃ : ℕ → ℕ)
    (σ₃ : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → Bool :=
  TotalModel.stepTab (planarCard k₁ m₂) (planarTab k₁ m₂ σ₂) m₃ σ₃

/-- The lengths of the marked intervals of a slab, at the positions of its planar tower. -/
def IsLen₃ (X : Ends s t) (m₂ : ℕ → ℕ) (σ₂ : ℕ → ℕ → ℕ → ℕ)
    (hX : IsSigma (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂)
    (m₃ : ℕ → ℕ) : Prop :=
  ∀ e : (slabPlanar X).top, (((slabPlanar X).mapLabel (Ends.forget false false)).label.obj e).len =
    m₃ ((planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂ hX).equiv e)

/-- **The model of a movie slab** whose strict arrows of marked intervals end at intervals with
at most one mark. -/
def slabModel (X : Ends s t) (m₂ : ℕ → ℕ) (σ₂ : ℕ → ℕ → ℕ → ℕ)
    (hX : IsSigma (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂)
    (m₃ : ℕ → ℕ) (hm : IsLen₃ X m₂ σ₂ hX m₃)
    (h : ∀ a b : Fin (planarCard X.zig.len m₂), planarTab X.zig.len m₂ σ₂ a b = true → a ≠ b →
      m₃ b ≤ 1) :
    TotalModel (slabTower X).top (slabCard X.zig.len m₂ m₃) (slabTab X.zig.len m₂ σ₂ m₃ coneSigma) :=
  TotalModel.unLast ((slabPlanar X).mapLabel (Ends.forget false false))
    (planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂ hX) m₃ hm
    coneSigma (TotalModel.sigma_of_len_le_one _ _ m₃ hm h)

/-- The singular values of a slab whose arrows into intervals with two or more marks are at
the ends of the planar pictures: the identity there, `0` elsewhere. -/
def regSigma (m₃ : ℕ → ℕ) (_p q j : ℕ) : ℕ := if m₃ q ≤ 1 then 0 else j

/-- The planar position of a flat position: the time position and the position in the picture. -/
abbrev planarDec (k₁ : ℕ) (m₂ : ℕ → ℕ) (a : ℕ) : ℕ × ℕ :=
  Flat.dec (TotalModel.widths m₂) 0 a (Flat.off (TotalModel.widths fun _ => k₁) 0 1)

/-- Every arrow of the planar table into an interval with two or more marks is an identity, or
joins the first, or the last, regular positions of two pictures. -/
def EndArrows (k₁ : ℕ) (m₂ : ℕ → ℕ) (σ₂ : ℕ → ℕ → ℕ → ℕ) (m₃ : ℕ → ℕ) : Prop :=
  ∀ p q : Fin (planarCard k₁ m₂), planarTab k₁ m₂ σ₂ p q = true → 2 ≤ m₃ q →
    p = q ∨ ((planarDec k₁ m₂ p).2 = 0 ∧ (planarDec k₁ m₂ q).2 = 0) ∨
      ((planarDec k₁ m₂ p).2 = 2 * m₂ (planarDec k₁ m₂ p).1 ∧
        (planarDec k₁ m₂ q).2 = 2 * m₂ (planarDec k₁ m₂ q).1)

instance (k₁ : ℕ) (m₂ : ℕ → ℕ) (σ₂ : ℕ → ℕ → ℕ → ℕ) (m₃ : ℕ → ℕ) :
    Decidable (EndArrows k₁ m₂ σ₂ m₃) := by unfold EndArrows; infer_instance

/-- **The singular values at the ends of the pictures** (`regSigma`). -/
theorem slab_regSigma (X : Ends s t) (m₂ : ℕ → ℕ) (σ₂ : ℕ → ℕ → ℕ → ℕ)
    (hX : IsSigma (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂)
    (m₃ : ℕ → ℕ) (hm : IsLen₃ X m₂ σ₂ hX m₃) (h : EndArrows X.zig.len m₂ σ₂ m₃)
    (x' y' : (slabPlanar X).top) (hxy : x' ≤ y') (i : ℕ)
    (hi : i < (((slabPlanar X).mapLabel (Ends.forget false false)).label.obj x').len) :
    (Hom.fs (((slabPlanar X).mapLabel (Ends.forget false false)).label.map (homOfLE hxy))
      ⟨i, hi⟩).val =
      regSigma m₃
        ((planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂ hX).equiv x')
        ((planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂ hX).equiv y')
        i := by
  have dec_eq : ∀ p : (slabPlanar X).top,
      planarDec X.zig.len m₂ ((planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t)
        X m₂ σ₂ hX).equiv p) = (p.base.pt.idx.val, p.pt.idx.val) := fun ⟨x, a⟩ =>
    dec_planarModel_equiv (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂ hX x a
  unfold regSigma
  split_ifs with hq
  · exact Hom.fs_val_of_len_le_one _ (by rw [hm y']; exact hq) _
  rcases h _ _ (((planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t)
      X m₂ σ₂ hX).le_iff x' y').1 hxy) (by omega) with e | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain rfl : x' = y' := (planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t)
      X m₂ σ₂ hX).equiv.injective e
    exact TotalModel.fs_map_refl ((slabPlanar X).mapLabel (Ends.forget false false)) x' hxy ⟨i, hi⟩
  · rw [dec_eq x'] at ha
    rw [dec_eq y'] at hb
    exact planarTower_fs_bot (E := Cat.of Bool) (u := false) (v := false) X x'.pt y'.pt hxy ha hb
      ⟨i, hi⟩
  · rw [dec_eq x'] at ha
    rw [dec_eq y'] at hb
    have ha' : x'.pt.idx.val = 2 * (X.zig.label.obj x'.base.pt).zig.len :=
      ha.trans (by rw [hX.1 x'.base.pt])
    have hb' : y'.pt.idx.val = 2 * (X.zig.label.obj y'.base.pt).zig.len :=
      hb.trans (by rw [hX.1 y'.base.pt])
    exact planarTower_fs_top (E := Cat.of Bool) (u := false) (v := false) X x'.pt y'.pt hxy ha' hb'
      ⟨i, hi⟩

/-- **The model of a movie slab** whose arrows into intervals with two or more marks are at the
ends of the pictures. -/
def slabModel' (X : Ends s t) (m₂ : ℕ → ℕ) (σ₂ : ℕ → ℕ → ℕ → ℕ)
    (hX : IsSigma (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂)
    (m₃ : ℕ → ℕ) (hm : IsLen₃ X m₂ σ₂ hX m₃) (h : EndArrows X.zig.len m₂ σ₂ m₃) :
    TotalModel (slabTower X).top (slabCard X.zig.len m₂ m₃)
      (slabTab X.zig.len m₂ σ₂ m₃ (regSigma m₃)) :=
  TotalModel.unLast ((slabPlanar X).mapLabel (Ends.forget false false))
    (planarModel (C := Lvl1) (s' := mi j) (t' := mi k) (s := s) (t := t) X m₂ σ₂ hX) m₃ hm
    (regSigma m₃) (slab_regSigma X m₂ σ₂ hX m₃ hm h)

/-! ### The birth and the death -/

/-- The marks of the intervals of the birth, at the planar positions: the empty picture, the
apex picture and the circle. -/
def birthLen₃ (i : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 2, 1, 0].getD i 0

/-- The marks of the intervals of the death. -/
def deathLen₃ (i : ℕ) : ℕ := [0, 1, 2, 1, 0, 0, 1, 0, 0].getD i 0

theorem birth_isSigma : IsSigma (C := Lvl1) (s' := mi 0) (t' := mi 0) (s := emptySlice)
    (t := circle) birthDiagram (coneLen 0 1 2) coneSigma :=
  coneSigma_spec (C := Lvl1) (s' := mi 0) (t' := mi 0) (s := emptySlice) (t := circle)
    (Boundary.terminal (intervals 0 0)).2 le_rfl

theorem death_isSigma : IsSigma (C := Lvl1) (s' := mi 0) (t' := mi 0) (s := circle)
    (t := emptySlice) deathDiagram (coneLen 2 1 0) coneSigma :=
  coneSigma_spec (C := Lvl1) (s' := mi 0) (t' := mi 0) (s := circle) (t := emptySlice)
    (Boundary.terminal (intervals 0 0)).2 le_rfl

theorem birth_isLen₃ : IsLen₃ birthDiagram _ _ birth_isSigma birthLen₃ := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

theorem death_isLen₃ : IsLen₃ deathDiagram _ _ death_isSigma deathLen₃ := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

lemma birth_eq : birth = slabTower birthDiagram := rfl

lemma death_eq : death = slabTower deathDiagram := rfl

/-- The table of the birth. -/
abbrev birthTab : ℕ → ℕ → Bool := slabTab 1 (coneLen 0 1 2) coneSigma birthLen₃ coneSigma

/-- The table of the death. -/
abbrev deathTab : ℕ → ℕ → Bool := slabTab 1 (coneLen 2 1 0) coneSigma deathLen₃ coneSigma

/-- **The model of the birth**: `19` cells. -/
def birthModel : TotalModel (slabTower birthDiagram).top 19 birthTab :=
  slabModel birthDiagram _ _ birth_isSigma birthLen₃ birth_isLen₃ (by decide)

/-- **The model of the death**: `19` cells. -/
def deathModel : TotalModel (slabTower deathDiagram).top 19 deathTab :=
  slabModel deathDiagram _ _ death_isSigma deathLen₃ death_isLen₃ (by decide)

/-- The apex of the birth (time `s₀`, picture position `s₀`, interval position `s₀`) is at flat
position `3`, and every cell lies below it. -/
example : (List.range 19).all (fun a => birthTab a 3) = true := by decide

/-- The apex of the death is at flat position `15`, and every cell lies below it. -/
example : (List.range 19).all (fun a => deathTab a 15) = true := by decide

/-! ### The split and the merge -/

/-- The time diagram of the split saddle. -/
abbrev splitCone : Ends (C := Lvl2 2 2) strands exchange :=
  (Boundary.terminal (slabBoundary strands exchange)).1

/-- The time diagram of the merge saddle. -/
abbrev mergeCone : Ends (C := Lvl2 2 2) exchange strands :=
  (Boundary.terminal (slabBoundary exchange strands)).1

lemma splitSaddle_eq : splitSaddle = slabTower splitCone := rfl

lemma mergeSaddle_eq : mergeSaddle = slabTower mergeCone := rfl

/-- The marks of the intervals of the split: the strands, the apex picture and the exchange. -/
def splitLen₃ (i : ℕ) : ℕ := [2, 2, 1, 2, 2, 1, 0, 1, 2].getD i 0

/-- The marks of the intervals of the merge. -/
def mergeLen₃ (i : ℕ) : ℕ := [2, 1, 0, 1, 2, 2, 1, 2, 2].getD i 0

theorem split_isSigma : IsSigma (C := Lvl1) (s' := mi 2) (t' := mi 2) (s := strands)
    (t := exchange) splitCone (coneLen 0 1 2) coneSigma :=
  coneSigma_spec (C := Lvl1) (s' := mi 2) (t' := mi 2) (s := strands) (t := exchange)
    (Boundary.terminal (intervals 2 2)).2 le_rfl

theorem merge_isSigma : IsSigma (C := Lvl1) (s' := mi 2) (t' := mi 2) (s := exchange)
    (t := strands) mergeCone (coneLen 2 1 0) coneSigma :=
  coneSigma_spec (C := Lvl1) (s' := mi 2) (t' := mi 2) (s := exchange) (t := strands)
    (Boundary.terminal (intervals 2 2)).2 le_rfl

theorem split_isLen₃ : IsLen₃ splitCone _ _ split_isSigma splitLen₃ := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

theorem merge_isLen₃ : IsLen₃ mergeCone _ _ merge_isSigma mergeLen₃ := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

/-- The table of the split. -/
abbrev splitTab : ℕ → ℕ → Bool :=
  slabTab 1 (coneLen 0 1 2) coneSigma splitLen₃ (regSigma splitLen₃)

/-- The table of the merge. -/
abbrev mergeTab : ℕ → ℕ → Bool :=
  slabTab 1 (coneLen 2 1 0) coneSigma mergeLen₃ (regSigma mergeLen₃)

/-- **The model of the split saddle**: `35` cells. -/
def splitModel : TotalModel (slabTower splitCone).top 35 splitTab :=
  slabModel' splitCone _ _ split_isSigma splitLen₃ split_isLen₃ (by decide)

/-- **The model of the merge saddle**: `35` cells. -/
def mergeModel : TotalModel (slabTower mergeCone).top 35 mergeTab :=
  slabModel' mergeCone _ _ merge_isSigma mergeLen₃ merge_isLen₃ (by decide)

/-- The apex of the split is at flat position `11`, and every cell lies below it. -/
example : (List.range 35).all (fun a => splitTab a 11) = true := by decide

/-- The apex of the merge is at flat position `23`, and every cell lies below it. -/
example : (List.range 35).all (fun a => mergeTab a 23) = true := by decide

end Torus

end

end FCT.Truss
