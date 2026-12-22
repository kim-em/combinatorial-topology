module

public import FCT.Tangle.TotalModel
public import FCT.Tangle.TorusSaddleCMD

/-!
# Decidable models of the low levels of the torus movie (Wei's thesis Ex 4.33)

Models (`FCT.Truss.TotalModel`) of the time towers and of the planar towers of fixed-boundary
zigzags, the first levels of the cell tables of the torus movie (TT `TorusMoviePieces.lean`,
`TorusCriticalTests.lean`; statements only).

* `Torus.timeModel X`: the time tower of `X` is `Open X.len` (`timeModel_equiv`).
* `Torus.planarModel Y m σ`: the planar tower over the time tower of `Y`, from the lengths `m` of
  the zigzags `Y(c)` and the values `σ` of the singular maps of `Y(c ≤ c')`
  (`planarModel_equiv`, `dec_planarModel_equiv`).
* For a double cone whose apex has length at most one, the singular values are the identity on
  each zigzag and `0` into the apex (`Torus.coneSigma`, `coneSigma_spec`).
* The marked interval with `k` marks, the cup and the cap (`miModel`, `cupModel`, `capModel`),
  with their tables checked to be partial orders by `decide`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory CategoryTheory.Limits Coord Zig LSTower

noncomputable section

namespace Torus

/-! ### Time towers -/

section Time

variable {D : Cat.{0, 0}} {s t : D}

instance : Unique (pointPoset.{0} : Type) := inferInstanceAs (Unique PUnit.{1})

/-- The model of a one-point base. -/
abbrev pointModel : TotalModel (pointPoset.{0} : Type) 1 (fun _ _ => true) := TotalModel.point _

/-- The table of a time tower with `k` singular times. -/
abbrev timeTab (k : ℕ) : ℕ → ℕ → Bool :=
  TotalModel.stepTab 1 (fun _ _ => true) (fun _ => k) fun _ _ j => j

/-- **The model of a time tower**: the positions of the time diagram. -/
def timeModel (X : Ends s t) :
    TotalModel (timeTower X).top (Flat.off (TotalModel.widths fun _ => X.zig.len) 0 1)
      (timeTab X.zig.len) :=
  TotalModel.unLast _ pointModel _ (fun _ => rfl) _ fun _ _ _ j hj =>
    Hom.fs_id_val X.zig ⟨j, hj⟩

/-- The label maps of a time tower are those of its time diagram. -/
theorem timeTower_map (Y : Ends s t) {x y : (timeTower Y).top} (h : x ≤ y) :
    (timeTower Y).label.map (homOfLE h) = Y.zig.label.map (homOfLE ((timePos Y).monotone h)) := by
  obtain ⟨⟨⟩, a⟩ := x
  obtain ⟨⟨⟩, b⟩ := y
  exact Bundle.crossLabel_map_refl _ _ h.2

lemma timeModel_equiv (X : Ends s t) (e : (timeTower X).top) :
    ((timeModel X).equiv e : ℕ) = e.pt.idx.val := by
  obtain ⟨x, a⟩ := e
  exact (TotalModel.unLast_equiv _ _ _ _ _ _ x a).trans (by simp [Flat.off])

end Time

/-! ### Planar towers -/

section Planar

variable {C : Cat.{0, 0}} {s' t' : C} {s t : Ends s' t'}

/-- The tower of a fixed-boundary zigzag of fixed-boundary zigzags: positions in time, then in
the zigzag at that time. -/
abbrev planarTower (Y : Ends (C := Cat.of (Ends s' t')) s t) : LSTower pointPoset.{0} 2 C :=
  unLast ((timeTower (D := Cat.of (Ends s' t')) Y).mapLabel (Ends.forget s' t'))

/-- The singular values of `Y(c ≤ c')`, at the positions of `c` and `c'`. -/
def IsSigma (Y : Ends (C := Cat.of (Ends s' t')) s t) (m : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ c : Open Y.zig.len, (Y.zig.label.obj c).zig.len = m c.idx.val) ∧
    ∀ (c c' : Open Y.zig.len) (h : c ≤ c') (j : ℕ) (hj : j < (Y.zig.label.obj c).zig.len),
      (Hom.fs (Y.zig.label.map (homOfLE h)).1 ⟨j, hj⟩).val = σ c.idx.val c'.idx.val j

/-- The table of a planar tower. -/
abbrev planarTab (k : ℕ) (m : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → Bool :=
  TotalModel.stepTab (Flat.off (TotalModel.widths fun _ => k) 0 1) (timeTab k) m σ

/-- The number of cells of a planar tower. -/
abbrev planarCard (k : ℕ) (m : ℕ → ℕ) : ℕ :=
  Flat.off (TotalModel.widths m) 0 (Flat.off (TotalModel.widths fun _ => k) 0 1)

lemma planar_hm (Y : Ends (C := Cat.of (Ends s' t')) s t) (m : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → ℕ)
    (hY : IsSigma Y m σ) (e : (timeTower (D := Cat.of (Ends s' t')) Y).top) :
    (((timeTower (D := Cat.of (Ends s' t')) Y).mapLabel (Ends.forget s' t')).label.obj e).len =
      m ((timeModel (D := Cat.of (Ends s' t')) Y).equiv e) := by
  rw [timeModel_equiv]; exact hY.1 e.pt

lemma planar_hσ (Y : Ends (C := Cat.of (Ends s' t')) s t) (m : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → ℕ)
    (hY : IsSigma Y m σ) (x y : (timeTower (D := Cat.of (Ends s' t')) Y).top) (h : x ≤ y) (j : ℕ)
    (hj : j <
      (((timeTower (D := Cat.of (Ends s' t')) Y).mapLabel (Ends.forget s' t')).label.obj x).len) :
    (Hom.fs (((timeTower (D := Cat.of (Ends s' t')) Y).mapLabel (Ends.forget s' t')).label.map
      (homOfLE h)) ⟨j, hj⟩).val =
      σ ((timeModel (D := Cat.of (Ends s' t')) Y).equiv x)
        ((timeModel (D := Cat.of (Ends s' t')) Y).equiv y) j := by
  refine (congrArg Fin.val (congrArg (fun f => Hom.fs f ⟨j, hj⟩)
      (congrArg (fun f => (Ends.forget s' t').map f)
        (timeTower_map (D := Cat.of (Ends s' t')) Y h)))).trans ?_
  rw [timeModel_equiv, timeModel_equiv]
  exact hY.2 _ _ _ j hj

/-- **The model of a planar tower.** -/
def planarModel (Y : Ends (C := Cat.of (Ends s' t')) s t) (m : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → ℕ)
    (hY : IsSigma Y m σ) :
    TotalModel (planarTower Y).top (planarCard Y.zig.len m) (planarTab Y.zig.len m σ) :=
  TotalModel.unLast ((timeTower (D := Cat.of (Ends s' t')) Y).mapLabel (Ends.forget s' t'))
    (timeModel (D := Cat.of (Ends s' t')) Y) m (planar_hm Y m σ hY) σ (planar_hσ Y m σ hY)

lemma planarModel_equiv (Y : Ends (C := Cat.of (Ends s' t')) s t) (m : ℕ → ℕ)
    (σ : ℕ → ℕ → ℕ → ℕ) (hY : IsSigma Y m σ) (x : (timeTower (D := Cat.of (Ends s' t')) Y).top)
    (a : Open (Y.zig.label.obj x.pt).zig.len) :
    ((planarModel Y m σ hY).equiv (Bundle.Total.mk x a) : ℕ) =
      Flat.off (TotalModel.widths m) 0 x.pt.idx.val + a.idx.val := by
  show Flat.off (TotalModel.widths m) 0 ((timeModel (D := Cat.of (Ends s' t')) Y).equiv x) +
    a.idx.val = _
  rw [timeModel_equiv]

lemma dec_planarModel_equiv (Y : Ends (C := Cat.of (Ends s' t')) s t) (m : ℕ → ℕ)
    (σ : ℕ → ℕ → ℕ → ℕ) (hY : IsSigma Y m σ) (x : (timeTower (D := Cat.of (Ends s' t')) Y).top)
    (a : Open (Y.zig.label.obj x.pt).zig.len) :
    Flat.dec (TotalModel.widths m) 0 ((planarModel Y m σ hY).equiv (Bundle.Total.mk x a))
        (Flat.off (TotalModel.widths fun _ => Y.zig.len) 0 1) =
      (x.pt.idx.val, a.idx.val) := by
  rw [planarModel_equiv]
  have hx : x.pt.idx.val < 2 * Y.zig.len + 1 := x.pt.idx.isLt
  have ha := a.idx.isLt
  have e := hY.1 x.pt
  have := Flat.dec_off (TotalModel.widths m) x.pt.idx.val 0
    (Flat.off (TotalModel.widths fun _ => Y.zig.len) 0 1) a.idx.val
    (by simp only [Flat.off, TotalModel.widths]; omega)
    (by simp only [TotalModel.widths, Nat.zero_add]; omega)
  rwa [Nat.zero_add] at this

/-! ### Double cones -/

/-- The singular values of a double cone: the identity on each zigzag, `0` into the apex. -/
def coneSigma (c c' j : ℕ) : ℕ := if c = c' then j else 0

/-- The lengths of the zigzags of a double cone `s → V ← t`. -/
def coneLen (ls lV lt : ℕ) (c : ℕ) : ℕ := if c = 0 then ls else if c = 1 then lV else lt

/-- **The singular values of a double cone** whose apex has length at most one. -/
theorem coneSigma_spec {V : Ends s' t'} (hV : IsTerminal V) (hlen : V.zig.len ≤ 1) :
    IsSigma (Zig.cone s t hV) (coneLen s.zig.len V.zig.len t.zig.len) coneSigma := by
  refine ⟨fun c => ?_, fun c c' h j hj => ?_⟩
  · show (coneObj s t V c).zig.len = _
    unfold coneObj coneLen
    split_ifs <;> rfl
  · by_cases hc : c = c'
    · subst hc
      rw [Subsingleton.elim (homOfLE h) (𝟙 c), CategoryTheory.Functor.map_id]
      simp only [coneSigma, ite_true]
      exact Hom.fs_id_val _ _
    · have hne : c.idx.val ≠ c'.idx.val := fun e => hc (Open.ext_iff'.2 e)
      have h1 : c'.idx.val = 1 := by
        by_contra h1
        exact hc (Open.eq_of_le_of_ne_apex h h1)
      simp only [coneSigma, hne, ite_false]
      refine Hom.fs_val_of_len_le_one _ ?_ _
      change (coneObj s t V c').zig.len ≤ 1
      rw [coneObj_apex h1]
      exact hlen

end Planar

/-! ### Level one: marked intervals -/

/-- The table of the marked interval with `k` marks. -/
abbrev miTab (k : ℕ) : ℕ → ℕ → Bool := timeTab k

/-- **The model of the marked interval with `k` marks.** -/
abbrev miModel (k : ℕ) : TotalModel (miTower k).top (Flat.off (TotalModel.widths fun _ => k) 0 1)
    (miTab k) :=
  timeModel (D := Cat.of Bool) (markedInterval k)

/-! ### Level two: the cup and the cap -/

/-- The singular values of the planar cones: their apex is the once-marked interval. -/
theorem planarCone_spec {j k : ℕ} :
    IsSigma (C := Cat.of Bool) (s' := false) (t' := false) (s := mi j) (t := mi k)
      (Boundary.terminal (intervals j k)).1 (coneLen j 1 k) coneSigma :=
  coneSigma_spec (C := Cat.of Bool) (s' := false) (t' := false) (s := mi j) (t := mi k)
    (Boundary.terminal pointEnds).2 le_rfl

/-- **The model of the cup**: the planar tower of the double cone with no point below and two
above. -/
def cupModel : TotalModel (planarTower (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 0)
    (t := mi 2) cupPiece).top (planarCard 1 (coneLen 0 1 2)) (planarTab 1 (coneLen 0 1 2) coneSigma) :=
  planarModel (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 0) (t := mi 2) cupPiece _ _
    planarCone_spec

/-- **The model of the cap.** -/
def capModel : TotalModel (planarTower (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 2)
    (t := mi 0) capPiece).top (planarCard 1 (coneLen 2 1 0)) (planarTab 1 (coneLen 2 1 0) coneSigma) :=
  planarModel (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 2) (t := mi 0) capPiece _ _
    planarCone_spec

/-- The cup has nine cells: the empty interval, the apex interval and the twice-marked
interval. -/
example : planarCard 1 (coneLen 0 1 2) = 9 := by decide

/-- The table of the twice-marked interval is a partial order, and its top singular position lies
above its two neighbours. -/
example : Tab.IsPoset 5 (miTab 2) ∧ miTab 2 2 3 = true ∧ miTab 2 4 3 = true ∧
    miTab 2 3 4 = false := ⟨(miModel 2).isPoset, by decide, by decide, by decide⟩

/-- In the cup, the apex cell (time `s₀`, position `s₀` of `mi 1`, flat position `2`) lies above
the cells of the twice-marked interval at time `r₁` (flat positions `4` to `8`) and of the empty
interval (flat position `0`). -/
example : (List.range 9).all (fun a => planarTab 1 (coneLen 0 1 2) coneSigma a 2) = true := by
  decide

end Torus

end

end FCT.Truss
