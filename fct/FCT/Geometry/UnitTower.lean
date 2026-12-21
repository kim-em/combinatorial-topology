module

public import FCT.Geometry.CMD

/-!
# The unit tower and the normal form at unmarked cells (Wei 3.30, 3.33)

* `Bundle.unit B`: the bundle over `B` whose fibres are single regular points, and
  `STower.unit B n`, the tower of height `n` made of these.  Every cell is regular at every level
  (`dimSig_unit`).
* **`STower.isCoarsening_proj`**: every tower coarsens onto the unit tower, by its projection.
* `LSTower.collapse A K hK`: if the labelling of `A` factors through the projection to the base,
  the collapse is a labelled coarsening onto the unit tower labelled by `K`.
  **`LSTower.isTop_collapse`**: for labels in a thin category it is terminal, so it is the
  normal form.
* At an unmarked cell `x` of a Boolean-labelled tower, everything below `x` is unmarked, so
  the local brace collapses: `isTop_collapse_localBrace_of_unmarked` (the normal form of the
  local brace is the unmarked unit tower, Wei `EmptyTangle.norm_eq_empty`),
  `tdimSig_of_unmarked` (the transverse signature is all-regular, Wei `unmarked_signature`),
  `totalDim_tdimSig_of_unmarked`, `isTransversal_tdimSig_of_unmarked`.  This is the unmarked
  half of Wei's Prop 3.33.
* `LSTower.empty B n`, the unmarked unit tower, is an `(m, n)`-CMD for `m < n`
  (`isCMDmn_empty`, Wei `empty_cmd`).

Check: the cut point of the unmarked open interval with one cut is singular, but its transverse
signature is regular.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### The one-point regular 1-truss and the unit bundle -/

namespace Bundle

variable (B : Type u) [PartialOrder B]

instance unitFibre_subsingleton (x : B) : Subsingleton {e : B // (OrderHom.id : B →o B) e = x} :=
  ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- The frame order of a point. -/
@[instance_reducible] def unitFrame (x : B) : LinearOrder {e : B // (OrderHom.id : B →o B) e = x} :=
  LinearOrder.lift' (fun _ => ()) fun a b _ => Subtype.ext (a.2.trans b.2.symm)

/-- The one-point regular 1-truss on the fibre of the identity over `x`. -/
def unitFibre (x : B) : OneTrussStr {e : B // (OrderHom.id : B →o B) e = x} where
  frame := unitFrame B x
  dim _ := 1
  finite := Finite.of_subsingleton
  nonempty := ⟨⟨x, rfl⟩⟩
  dim_of_lt a b h := absurd (Subtype.ext (a.2.trans b.2.symm)) h.ne
  lt_or_gt_iff a b := by
    obtain rfl : a = b := Subtype.ext (a.2.trans b.2.symm)
    refine iff_of_false (by simp) ?_
    rintro (h | h) <;> exact @lt_irrefl _ (unitFrame B x).toPartialOrder.toPreorder a h.1

@[simp] lemma unitFibre_dim (x : B) (a : {e : B // (OrderHom.id : B →o B) e = x}) :
    (unitFibre B x).dim a = 1 := rfl

lemma unitFibre_fLE (x : B) (a b : {e : B // (OrderHom.id : B →o B) e = x}) :
    (unitFibre B x).FLE a b := by
  obtain rfl : a = b := Subsingleton.elim a b
  exact @le_refl _ (unitFrame B x).toPartialOrder.toPreorder a

/-- **The unit bundle**: the identity of `B`, with one regular point over each element. -/
def unit : Bundle B B where
  proj := OrderHom.id
  fibre := unitFibre B
  arrow {x y} h :=
    { nonempty := ⟨⟨x, rfl⟩, ⟨y, rfl⟩, h⟩
      mono := fun a a' b b' ha hb hab =>
        show a'.1 ≤ b'.1 from le_trans (le_trans (show a'.1 ≤ a.1 from ha) hab) hb
      sing_exists := fun a h => absurd ((unitFibre_dim B x a).symm.trans h) (by decide)
      sing_unique := fun _ b _ h => absurd ((unitFibre_dim B y b).symm.trans h) (by decide)
      reg_exists := fun b _ => ⟨⟨x, rfl⟩, rfl, h.trans_eq b.2.symm⟩
      reg_unique := fun a a' _ _ _ _ _ _ => Subtype.ext (a.2.trans a'.2.symm)
      bimono := fun a a' _ _ haa _ _ _ => by
        obtain rfl : a = a' := Subtype.ext (a.2.trans a'.2.symm)
        exact (unitFibre B x).fLT_irrefl a haa }

@[simp] lemma unit_dim (x : B) : (unit B).dim x = 1 := rfl

end Bundle

namespace STower

variable (B : PartOrd.{u})

/-- **The unit tower** of height `n`: unit bundles all the way up. -/
def unit : (n : ℕ) → STower B n B
  | 0 => base
  | n + 1 => snoc (unit n) (Bundle.unit B)

variable {B}

@[simp] lemma proj_unit (n : ℕ) : (unit B n).proj = OrderHom.id := by
  induction n with
  | zero => rfl
  | succ n ih => change (unit B n).proj.comp OrderHom.id = _; rw [ih]; rfl

/-- Every cell of the unit tower is regular at every level. -/
@[simp] theorem dimSig_unit (n : ℕ) (x : B) : (unit B n).dimSig x = fun _ => 1 := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    change Fin.snoc (α := fun _ => Fin 2) ((unit B n).dimSig x) 1 = _
    rw [ih]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- **Every tower coarsens onto the unit tower**, by its projection to the base. -/
theorem isCoarsening_proj {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.IsCoarsening (unit B n) T.proj := by
  induction T with
  | base => rfl
  | @snoc n E F T p ih =>
    refine ⟨T.proj, ih, ⟨T.proj.comp p.proj, fun _ => rfl, fun x s t _ => ?_⟩, rfl, fun x => ?_⟩
    · exact Bundle.unitFibre_fLE B _ _ _
    · refine ⟨fun _ _ => rfl, fun t => ?_⟩
      obtain ⟨s⟩ := (p.fibre x).nonempty
      exact ⟨s, Subtype.ext ((congrArg T.proj s.2).trans t.2.symm)⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- The unit tower labelled by a functor on the base. -/
def unitL (B : PartOrd.{u}) (n : ℕ) (K : B ⥤ C) : LSTower B n C := ⟨B, STower.unit B n, K⟩

/-- **The collapse** of a tower whose labelling factors through the base. -/
def collapse (A : LSTower B n C) (K : B ⥤ C) (hK : A.tower.proj.monotone.functor ⋙ K = A.label) :
    Coarsening A (unitL B n K) where
  toFun := A.tower.proj
  isCoarsening := STower.isCoarsening_proj A.tower
  label := hK

/-- **The collapse is terminal** when labels lie in a thin category: every coarsening out of `A`
collapses in turn, compatibly. -/
theorem isTop_collapse [Quiver.IsThin C] (A : LSTower B n C) (K : B ⥤ C)
    (hK : A.tower.proj.monotone.functor ⋙ K = A.label) :
    IsTop (⟨unitL B n K, A.collapse K hK⟩ : Out A) := by
  intro R
  have hK' : R.tgt.tower.proj.monotone.functor ⋙ K = R.tgt.label := by
    refine CategoryTheory.Functor.ext (fun y => ?_) fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨a, rfl⟩ := R.map.surjective y
    change K.obj (R.tgt.tower.proj (R.map.toFun a)) = _
    rw [R.map.isCoarsening.proj_eq]
    exact (congrArg (fun L : A.top ⥤ C => L.obj a) hK).trans
      (congrArg (fun L : A.top ⥤ C => L.obj a) R.map.label).symm
  exact ⟨R.tgt.collapse K hK', Coarsening.ext fun a => R.map.isCoarsening.proj_eq a⟩

/-! ### Unmarked cells -/

/-- Below an unmarked cell everything is unmarked. -/
lemma label_eq_false_of_le (A : LSTower B n Bool) {x y : A.top} (hxy : y ≤ x)
    (hx : A.label.obj x = false) : A.label.obj y = false := by
  have := leOfHom (A.label.map (homOfLE hxy))
  rw [hx] at this
  exact Bool.eq_false_iff.2 fun h => by rw [h] at this; exact absurd this (by decide)

/-- At an unmarked cell the labelling of the local brace factors through the base. -/
lemma localBrace_label_of_unmarked (A : LSTower B n Bool) {x : A.top} {b : B}
    (hb : A.tower.proj x = b) (hx : A.label.obj x = false) :
    (A.localBraceOver x b hb).tower.proj.monotone.functor ⋙ (Functor.const _).obj false =
      (A.localBraceOver x b hb).label :=
  CategoryTheory.Functor.ext (fun y => (A.label_eq_false_of_le y.2 hx).symm)
    fun _ _ _ => Subsingleton.elim _ _

/-- **The normal form of the local brace at an unmarked cell is the unmarked unit tower** (the
unmarked half of Wei Prop 3.33, `EmptyTangle.norm_eq_empty`). -/
theorem isTop_collapse_localBrace_of_unmarked (A : LSTower B n Bool) {x : A.top} {b : B}
    (hb : A.tower.proj x = b) (hx : A.label.obj x = false) :
    IsTop (⟨_, (A.localBraceOver x b hb).collapse _ (A.localBrace_label_of_unmarked hb hx)⟩ :
      Out (A.localBraceOver x b hb)) :=
  isTop_collapse _ _ _

/-- **At an unmarked cell the transverse signature is all-regular** (Wei `unmarked_signature`). -/
theorem tdimSig_of_unmarked (A : LSTower B n Bool) {x : A.top} (hx : A.label.obj x = false) :
    A.tdimSig x = fun _ => 1 := by
  rw [A.tdimSig_eq_of_isTop x rfl (A.isTop_collapse_localBrace_of_unmarked rfl hx)]
  exact STower.dimSig_unit n _

theorem totalDim_tdimSig_of_unmarked (A : LSTower B n Bool) {x : A.top}
    (hx : A.label.obj x = false) : totalDim (A.tdimSig x) = n := by
  rw [A.tdimSig_of_unmarked hx, totalDim_one]

theorem isTransversal_tdimSig_of_unmarked (A : LSTower B n Bool) {x : A.top}
    (hx : A.label.obj x = false) : IsTransversal (A.tdimSig x) := by
  rw [A.tdimSig_of_unmarked hx]; exact isTransversal_one n

/-- **The empty tangle**: the unit tower, unmarked. -/
def empty (B : PartOrd.{u}) (n : ℕ) : LSTower B n Bool := unitL B n ((Functor.const _).obj false)

/-- The empty tangle is an `(m, n)`-CMD for every `m < n` (Wei `empty_cmd`). -/
theorem isCMDmn_empty {m : ℕ} (hm : m < n) : (empty B n).IsCMDmn m :=
  ⟨hm, fun _ => isTransversal_tdimSig_of_unmarked _ rfl, fun _ h => absurd h Bool.false_ne_true⟩

end LSTower

/-! ### Checks -/

namespace Checks

open LSTower

/-- The open interval with one cut over the point, unmarked. -/
abbrev cut : LSTower (PartOrd.of PUnit.{1}) 1 Bool :=
  pointTower (Coord.str 3 1) ((Functor.const _).obj false)

/-- The cut point. -/
def cutPoint : cut.top := (⟨⟨1, by omega⟩⟩ : Coord 3 1)

/-- The cut point is singular... -/
example : cut.tower.dimSig cutPoint = fun _ => 0 := by
  funext i; rw [Subsingleton.elim i 0]; rfl

/-- ...but unmarked, so its local brace normalises away the cut: its transverse signature is
regular. -/
example : cut.tdimSig cutPoint = fun _ => 1 := tdimSig_of_unmarked _ rfl

example : cut.IsCMDmn 0 :=
  ⟨by decide, fun _ => isTransversal_tdimSig_of_unmarked _ rfl, fun _ h => absurd h Bool.false_ne_true⟩

end Checks

end FCT.Truss
