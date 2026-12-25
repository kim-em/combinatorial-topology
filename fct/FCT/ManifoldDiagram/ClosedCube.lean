module

public import FCT.ManifoldDiagram.CornerModel
public import FCT.ManifoldDiagram.CompactInvariance

/-!
# The closed cube is a compact combinatorial manifold diagram

The closed interval `s r s` as a constant bundle `closedBundle B`, the closed level
`𝕋̄ × A = closedCons A` (the closed interval underneath, the tower `A` above pulled back to it),
and the closed cube `closedCube K n = 𝕋̄ⁿ` with labels read off the base.

* `ClosedTruss.le_iff`, `ClosedTruss.dim_eq`, `ClosedTruss.fLE_iff`: the closed interval 1-truss
  on `Coord 3 0`.
* `Bundle.isHalfOpen_restrict_closedBundle_zero`, `…_two`: the down-set of a singular end of the
  closed interval is half-open (`s r` at the lower end, `r s` at the upper end);
  `Bundle.isPointRegular_restrict_closedBundle_one`: the down-set of the regular middle is
  point-regular.
* **`LSTower.isCompactCombConicalAt_closedCons`** (MD arXiv:2208.13758, Lemma 2.3.1 (1), compact
  case, for a closed level): `𝕋̄ × A` is compact combinatorially conical at every cell over a cell
  where `A` is.  At an end the local brace is `𝕋^± × ` the local brace of the image cell, in the
  middle it is `𝕋 × ` that local brace, so the corner cases of `CornerNormal` apply.
* `Bundle.HomOver.injective_of_closedBundle`, **`LSTower.IsEPNormal.closedCons`**: `𝕋̄ × A` is
  DD-normalized if `A` is; `LSTower.isFibClosed_closedCons`.
* `LSTower.isEPNormal_relabel_iff`, `LSTower.isCompactCombMDiag_ccs_iff`: component splittings.
* **`LSTower.isCompactCombMDiag_ccs_closedCube`** (MD Defn. 2.2.16): over a point, the component
  splitting of the closed cube is a compact combinatorial manifold diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

universe u u₁ u₂ v₁

/-- **The closed interval 1-truss** `s r s`. -/
def closedTruss : OneTrussStr (ULift.{u} (Coord 3 0)) :=
  (Coord.str 3 0).ofOrderIso (uliftOrderIso (Coord 3 0))

namespace ClosedTruss

lemma dim_eq (c : ULift.{u} (Coord 3 0)) : closedTruss.{u}.dim c = c.down.dim := rfl

lemma dim_val (c : ULift.{u} (Coord 3 0)) : (closedTruss.{u}.dim c).val = c.down.idx.val % 2 := by
  rw [dim_eq]; simp only [Coord.dim, Fin.val_zero, zero_add]

/-- The face order of the closed interval: equal, or the regular middle below an end. -/
lemma le_iff {c c' : ULift.{u} (Coord 3 0)} :
    c ≤ c' ↔ c.down.idx.val = c'.down.idx.val ∨ c.down.idx.val = 1 := by
  rcases c with ⟨⟨⟨i, hi⟩⟩⟩
  rcases c' with ⟨⟨⟨j, hj⟩⟩⟩
  change Coord.le _ _ ↔ _
  simp only [Coord.le, Coord.IsReg, Coord.Adj, Fin.ext_iff, Coord.mk.injEq, Fin.val_zero]
  omega

lemma fLE_iff {c c' : ULift.{u} (Coord 3 0)} :
    closedTruss.{u}.FLE c c' ↔ c.down.idx.val ≤ c'.down.idx.val := Iff.rfl

/-- The element at position `i`. -/
def pt (i : Fin 3) : ULift.{u} (Coord 3 0) := ⟨⟨i⟩⟩

end ClosedTruss

namespace LSTower

/-- The total poset of the constant closed bundle over `B`. -/
abbrev closedTot (B : PartOrd.{u}) : PartOrd.{u} :=
  PartOrd.of
    (Bundle.PullTotal (LSTower.pointBundle closedTruss.{u}) (OrderHom.const B PUnit.unit))

/-- **The constant closed bundle** over `B`: the closed interval `s r s` over every point. -/
def closedBundle (B : PartOrd.{u}) : Bundle B (closedTot B) :=
  (LSTower.pointBundle closedTruss.{u}).pullback (OrderHom.const B PUnit.unit)

/-- The projection of the constant closed bundle. -/
def closedProj (B : PartOrd.{u}) : closedTot B →o B := (closedBundle B).proj

end LSTower

namespace Bundle

open LSTower

variable {B : PartOrd.{u}}

/-- The point of `closedTot B` over `x` at position `i`. -/
def closedPt (x : B) (i : Fin 3) : closedTot.{u} B := ⟨(x, ClosedTruss.pt i), rfl⟩

@[simp] lemma closedBundle_proj (z : closedTot.{u} B) : (closedBundle B).proj z = z.1.1 := rfl

lemma closedBundle_dim (z : closedTot.{u} B) :
    (closedBundle B).dim z = closedTruss.{u}.dim z.1.2 := rfl

lemma closedTot_le {z w : closedTot.{u} B} : z ≤ w ↔ z.1.1 ≤ w.1.1 ∧ z.1.2 ≤ w.1.2 := Iff.rfl

/-- The fibres of the constant closed bundle are closed. -/
lemma isClosed_closedBundle_fibre (x : B) : ((closedBundle B).fibre x).IsClosed := by
  refine (OneTrussStr.isClosed_ofOrderIso _).2 ((OneTrussStr.isClosed_ofOrderIso _).2
    ((OneTrussStr.isClosed_ofOrderIso _).2 ?_))
  unfold OneTrussStr.IsClosed
  decide

/-- The fibre of the restriction of the closed bundle to the down-set of `z`, over `y`. -/
abbrev ClosedFib (z : closedTot.{u} B) (y : Set.Iic ((closedBundle B).proj z)) : Type u :=
  {a : Set.Iic z // ((closedBundle B).restrict z).proj a = y}

lemma closedFib_base {z : closedTot.{u} B} {y : Set.Iic ((closedBundle B).proj z)}
    (a : ClosedFib z y) : a.1.1.1.1 = y.1 := congrArg Subtype.val a.2

lemma closedFib_ext {z : closedTot.{u} B} {y : Set.Iic ((closedBundle B).proj z)}
    {a b : ClosedFib z y} (h : a.1.1.1.2.down.idx.val = b.1.1.1.2.down.idx.val) : a = b :=
  Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ((closedFib_base a).trans (closedFib_base b).symm)
    (ULift.ext (Coord.ext (Fin.ext h))))))

lemma closedFib_le_iff {z : closedTot.{u} B} {y : Set.Iic ((closedBundle B).proj z)}
    {a b : ClosedFib z y} : a ≤ b ↔ a.1.1.1.2 ≤ b.1.1.1.2 := by
  change a.1.1 ≤ b.1.1 ↔ _
  rw [closedTot_le, closedFib_base a, closedFib_base b]
  exact and_iff_right le_rfl

/-- The point of the restricted fibre over `y` at position `i`, if it lies below `z`. -/
def closedFibPt {z : closedTot.{u} B} (y : Set.Iic ((closedBundle B).proj z)) (i : Fin 3)
    (hi : ClosedTruss.pt i ≤ z.1.2) : ClosedFib z y :=
  ⟨⟨closedPt y.1 i, closedTot_le.2 ⟨y.2, hi⟩⟩, Subtype.ext rfl⟩

/-- **The down-set of the lower end of the closed interval is half-open** (`s r`). -/
theorem isHalfOpen_restrict_closedBundle_zero (z : closedTot.{u} B)
    (hz : z.1.2.down.idx.val = 0) : ((closedBundle B).restrict z).IsHalfOpen 0 := by
  intro y
  have hlt : ∀ a : ClosedFib z y, a.1.1.1.2.down.idx.val < 2 := fun a => by
    have h := ClosedTruss.le_iff.1 (closedTot_le.1 a.1.2).2
    omega
  refine ⟨⟨⟨⟨fun a => ⟨⟨⟨a.1.1.1.2.down.idx.val, hlt a⟩⟩⟩,
    fun w => closedFibPt y ⟨w.down.idx.val, by omega⟩ (ClosedTruss.le_iff.2 (by
      change w.down.idx.val = _ ∨ w.down.idx.val = 1
      omega)),
    fun a => closedFib_ext rfl, fun w => rfl⟩, ?_⟩, ?_, ?_⟩⟩
  · intro a b
    have ha := hlt a
    have hb := hlt b
    rw [show a ≤ b ↔ _ from closedFib_le_iff, ClosedTruss.le_iff, HalfTruss.le_iff,
      HalfTruss.dim_eq, HalfTruss.dim_eq]
    simp only [Coord.dim, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_add]
    change ¬ (a.1.1.1.2.down.idx.val % 2 = 0 ∧ b.1.1.1.2.down.idx.val % 2 = 1) ↔ _
    omega
  · intro a b
    exact Iff.rfl
  · intro a
    rw [HalfTruss.dim_eq]
    change _ = closedTruss.{u}.dim a.1.1.1.2
    rw [ClosedTruss.dim_eq]
    rfl

/-- **The down-set of the upper end of the closed interval is half-open** (`r s`). -/
theorem isHalfOpen_restrict_closedBundle_two (z : closedTot.{u} B)
    (hz : z.1.2.down.idx.val = 2) : ((closedBundle B).restrict z).IsHalfOpen 1 := by
  intro y
  have hlt : ∀ a : ClosedFib z y, 1 ≤ a.1.1.1.2.down.idx.val := fun a => by
    have h := ClosedTruss.le_iff.1 (closedTot_le.1 a.1.2).2
    omega
  have hlt' : ∀ a : ClosedFib z y, a.1.1.1.2.down.idx.val - 1 < 2 := fun a => by
    have := a.1.1.1.2.down.idx.isLt
    omega
  refine ⟨⟨⟨⟨fun a => ⟨⟨⟨a.1.1.1.2.down.idx.val - 1, hlt' a⟩⟩⟩,
    fun w => closedFibPt y ⟨w.down.idx.val + 1, by omega⟩ (ClosedTruss.le_iff.2 (by
      change w.down.idx.val + 1 = _ ∨ w.down.idx.val + 1 = 1
      omega)),
    fun a => closedFib_ext (by
      change _ - 1 + 1 = _
      have := hlt a
      omega), fun w => by
      apply ULift.ext; apply Coord.ext; apply Fin.ext
      change w.down.idx.val + 1 - 1 = _
      omega⟩, ?_⟩, ?_, ?_⟩⟩
  · intro a b
    have ha := hlt a
    have hb := hlt b
    have ha' := hlt' a
    have hb' := hlt' b
    rw [show a ≤ b ↔ _ from closedFib_le_iff, ClosedTruss.le_iff, HalfTruss.le_iff,
      HalfTruss.dim_eq, HalfTruss.dim_eq]
    simp only [Coord.dim, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    change ¬ ((1 + (a.1.1.1.2.down.idx.val - 1)) % 2 = 0 ∧
      (1 + (b.1.1.1.2.down.idx.val - 1)) % 2 = 1) ↔ _
    omega
  · intro a b
    have ha := hlt a
    have hb := hlt b
    change a.1.1.1.2.down.idx.val - 1 ≤ b.1.1.1.2.down.idx.val - 1 ↔
      a.1.1.1.2.down.idx.val ≤ b.1.1.1.2.down.idx.val
    omega
  · intro a
    have ha := hlt a
    rw [HalfTruss.dim_eq]
    change _ = closedTruss.{u}.dim a.1.1.1.2
    rw [ClosedTruss.dim_eq]
    apply Fin.ext
    change (1 + (_ - 1)) % 2 = (0 + _) % 2
    omega

/-- **The down-set of the regular middle of the closed interval is point-regular.** -/
theorem isPointRegular_restrict_closedBundle_one (z : closedTot.{u} B)
    (hz : z.1.2.down.idx.val = 1) : ((closedBundle B).restrict z).IsPointRegular := by
  have h1 : ∀ {y : Set.Iic ((closedBundle B).proj z)} (a : ClosedFib z y),
      a.1.1.1.2.down.idx.val = 1 := fun a => by
    have h := ClosedTruss.le_iff.1 (closedTot_le.1 a.1.2).2
    omega
  refine ⟨fun y => ⟨fun a b => closedFib_ext ((h1 a).trans (h1 b).symm)⟩, fun e => ?_⟩
  change closedTruss.{u}.dim e.1.1.2 = 1
  apply Fin.ext
  rw [ClosedTruss.dim_val]
  have := h1 (y := (closedBundle B).restrictProj z e) ⟨e, rfl⟩
  change e.1.1.2.down.idx.val = 1 at this
  rw [this]; rfl


lemma closedBundle_fLE {x : B} (a b : {z : closedTot.{u} B // (closedBundle B).proj z = x}) :
    ((closedBundle B).fibre x).FLE a b ↔ a.1.1.2.down.idx.val ≤ b.1.1.2.down.idx.val := Iff.rfl

lemma closedBundle_dim_val (e : closedTot.{u} B) :
    ((closedBundle B).dim e).val = e.1.2.down.idx.val % 2 := ClosedTruss.dim_val _

lemma closedTot_ext {e e' : closedTot.{u} B} (h : e.1.1 = e'.1.1)
    (h' : e.1.2.down.idx.val = e'.1.2.down.idx.val) : e = e' :=
  Subtype.ext (Prod.ext h (ULift.ext (Coord.ext (Fin.ext h'))))

/-- The ends of the closed interval are singular endpoints. -/
lemma isSE_closedBundle {e : closedTot.{u} B} (h : e.1.2.down.idx.val ≠ 1) :
    (closedBundle B).IsSE e := by
  have hlt := e.1.2.down.idx.isLt
  refine ⟨?_, Fin.ext ((closedBundle_dim_val e).trans (by simp only [Fin.val_zero]; omega))⟩
  rcases (by omega : e.1.2.down.idx.val = 0 ∨ e.1.2.down.idx.val = 2) with h0 | h2
  · exact .inl fun b => (closedBundle_fLE _ _).2 (by change e.1.2.down.idx.val ≤ _; omega)
  · exact .inr fun b => (closedBundle_fLE _ _).2 (by
      have := b.1.1.2.down.idx.isLt
      change _ ≤ e.1.2.down.idx.val; omega)

/-- **Endpoint-preserving coarsenings out of the closed bundle are injective**: they keep the
ends singular and the middle regular, and the middle lies between the ends in the frame order. -/
theorem HomOver.injective_of_closedBundle {E' : Type u} [PartialOrder E'] {q : Bundle B E'}
    (c : HomOver (closedBundle B) q OrderHom.id) (hc : c.IsCoarsening) (hce : c.IsEndPres) :
    Function.Injective c.toFun := by
  intro e₁ e₂ h
  have hproj : e₁.1.1 = e₂.1.1 := by
    have := congrArg q.proj h
    rwa [c.proj_toFun, c.proj_toFun] at this
  have key : ∀ e, q.dim (c.toFun e) = (closedBundle B).dim e := by
    intro e
    rcases Fin.exists_fin_two.mp ⟨(closedBundle B).dim e, rfl⟩ with h0 | h1
    · rw [h0]
      refine (isEndPres_iff c).1 hce e (isSE_closedBundle fun h1 => ?_)
      have := closedBundle_dim_val e
      rw [h0, h1] at this
      exact absurd this (by decide)
    · rw [h1]
      exact dim_map_eq_one hc h1
  have hd : (closedBundle B).dim e₁ = (closedBundle B).dim e₂ := by rw [← key, ← key, h]
  have hv₁ := closedBundle_dim_val e₁
  have hv₂ := closedBundle_dim_val e₂
  rw [hd] at hv₁
  have h₁ := e₁.1.2.down.idx.isLt
  have h₂ := e₂.1.2.down.idx.isLt
  refine closedTot_ext hproj ?_
  by_contra hne
  have hs : e₁.1.2.down.idx.val + e₂.1.2.down.idx.val = 2 := by omega
  set x := e₁.1.1
  let a₁ : {z : closedTot.{u} B // (closedBundle B).proj z = x} := ⟨e₁, rfl⟩
  let a₂ : {z : closedTot.{u} B // (closedBundle B).proj z = x} := ⟨e₂, hproj.symm⟩
  let r : {z : closedTot.{u} B // (closedBundle B).proj z = x} := ⟨closedPt x 1, rfl⟩
  have hr : q.dim (c.toFun r.1) = 1 := dim_map_eq_one hc (Fin.ext (by
    rw [closedBundle_dim_val]; rfl))
  have hs₁ : q.dim (c.toFun e₁) = 0 := by
    rw [key]; apply Fin.ext; rw [closedBundle_dim_val]; simp only [Fin.val_zero]; omega
  have hle : ∀ (a b : {z : closedTot.{u} B // (closedBundle B).proj z = x}),
      a.1.1.2.down.idx.val ≤ b.1.1.2.down.idx.val →
      (q.fibre x).FLE ⟨c.toFun a.1, (c.proj_toFun a.1).trans a.2⟩
        ⟨c.toFun b.1, (c.proj_toFun b.1).trans b.2⟩ := fun a b hab =>
    c.frame_mono x ((closedBundle_fLE a b).2 hab)
  have e₂₁ : (⟨c.toFun a₂.1, (c.proj_toFun a₂.1).trans a₂.2⟩ : {e : E' // q.proj e = x}) =
      ⟨c.toFun a₁.1, (c.proj_toFun a₁.1).trans a₁.2⟩ := Subtype.ext h.symm
  have hmid : (⟨c.toFun r.1, (c.proj_toFun r.1).trans r.2⟩ :
      {e : E' // q.proj e = x}) = ⟨c.toFun a₁.1, (c.proj_toFun a₁.1).trans a₁.2⟩ := by
    rcases (by omega : e₁.1.2.down.idx.val = 0 ∨ e₁.1.2.down.idx.val = 2) with h0 | h2
    · refine (q.fibre x).fLE_antisymm ?_ (hle a₁ r (by change e₁.1.2.down.idx.val ≤ 1; omega))
      have := hle r a₂ (by change 1 ≤ e₂.1.2.down.idx.val; omega)
      rwa [e₂₁] at this
    · refine (q.fibre x).fLE_antisymm (hle r a₁ (by change 1 ≤ e₁.1.2.down.idx.val; omega)) ?_
      have := hle a₂ r (by change e₂.1.2.down.idx.val ≤ 1; omega)
      rwa [e₂₁] at this
  have hm := congrArg Subtype.val hmid
  change c.toFun r.1 = c.toFun e₁ at hm
  rw [hm, hs₁] at hr
  exact absurd hr (by decide)

end Bundle

namespace STower

variable {B B' : PartOrd.{u}}

/-- **Pullbacks keep fibrewise closedness.** -/
theorem isFibClosed_pull : ∀ {k : ℕ} {F : PartOrd.{u}} (U : STower B k F) (G : B' →o B),
    U.IsFibClosed → (U.pull G).IsFibClosed
  | 0, _, base, _, _ => trivial
  | _ + 1, _, snoc U _, G, h =>
    And.intro (isFibClosed_pull U G (And.left h))
      fun _ => (OneTrussStr.isClosed_ofOrderIso _).2 ((And.right h) _)

end STower

namespace LSTower

open FCT.Truss.Bundle

variable {C : Type u₁} [Category.{v₁} C] {m : ℕ}

/-- **The closed level `𝕋̄ × A`**: the constant closed bundle underneath, with the tower above
pulled back to it. -/
def closedCons {B : PartOrd.{u}} (A : LSTower B m C) : LSTower B (m + 1) C :=
  LSTower.cons (E := closedTot B) (closedBundle B) (A.pull (closedProj B))

variable {B : PartOrd.{0}} {P : Type u₁} [PartialOrder P]

/-- Compact combinatorial conicality of `𝕋̄ × A` at a cell over an end of the closed interval. -/
theorem isCompactCombConicalAt_closedCons_end (d : Fin 2) (A : LSTower B m P)
    (y : (A.pull (closedProj B)).top)
    (hp : ((closedBundle B).restrict ((A.tower.pull (closedProj B)).proj y)).IsHalfOpen d)
    (hA : A.IsCompactCombConicalAt (STower.pullMap A.tower (closedProj B) y)) :
    (closedCons A).IsCompactCombConicalAt y := by
  set z := (A.tower.pull (closedProj B)).proj y
  set x := STower.pullMap A.tower (closedProj B) y
  have hx : A.tower.proj x = closedProj B z := STower.proj_pullMap A.tower _ y
  have hb : (STower.cons (closedBundle B) (A.pull (closedProj B)).tower).proj y =
      (closedBundle B).proj z := by
    rw [STower.proj_cons]; rfl
  rw [isCompactCombConicalAt_iff_over (closedCons A) y _ hb]
  obtain ⟨i, hi⟩ :=
    exists_isIso_localBraceOver_cons (closedBundle B) (A.pull (closedProj B)) y hb
  obtain ⟨g, hg⟩ := exists_isIso_localBraceOver_pull A (closedProj B) y z rfl _ rfl hx
  have hV : ∃ g : Coarsening ((A.pull (closedProj B)).localBraceOver y z rfl)
      ((A.localBraceOver x _ hx).pull ((closedBundle B).restrict z).proj), g.IsIso := ⟨g, hg⟩
  obtain ⟨j, hj⟩ := exists_isIso_cons_pull hp.toHalf hp.isCoarsening_toHalf hp.ofHalf
    hp.isCoarsening_ofHalf hV
  refine (isCornerCone_epnf_ccs_iff (i.comp j).compIso (i.comp j).toFun (hi.comp hj).isEP
    fun _ => rfl).1 ?_
  refine (congrArg (fun L => L.epnf.tgt.IsCornerCone)
    (ccs_cons_half d (A.localBraceOver x _ hx))).mpr ?_
  refine isCornerCone_epnf_relabel _ (isCornerCone_epnf_cons_half d ?_)
  exact (isCompactCombConicalAt_iff_over A x _ hx).1 hA

/-- Compact combinatorial conicality of `𝕋̄ × A` at a cell over the regular middle of the closed
interval. -/
theorem isCompactCombConicalAt_closedCons_mid (A : LSTower B m P)
    (y : (A.pull (closedProj B)).top)
    (hp : ((closedBundle B).restrict ((A.tower.pull (closedProj B)).proj y)).IsPointRegular)
    (hA : A.IsCompactCombConicalAt (STower.pullMap A.tower (closedProj B) y)) :
    (closedCons A).IsCompactCombConicalAt y := by
  set z := (A.tower.pull (closedProj B)).proj y
  set x := STower.pullMap A.tower (closedProj B) y
  have hx : A.tower.proj x = closedProj B z := STower.proj_pullMap A.tower _ y
  have hb : (STower.cons (closedBundle B) (A.pull (closedProj B)).tower).proj y =
      (closedBundle B).proj z := by
    rw [STower.proj_cons]; rfl
  rw [isCompactCombConicalAt_iff_over (closedCons A) y _ hb]
  set L₀ := A.localBraceOver x _ hx
  obtain ⟨i, hi⟩ :=
    exists_isIso_localBraceOver_cons (closedBundle B) (A.pull (closedProj B)) y hb
  obtain ⟨g, hg⟩ := exists_isIso_localBraceOver_pull A (closedProj B) y z rfl _ rfl hx
  have hV : ∃ g : Coarsening ((A.pull (closedProj B)).localBraceOver y z rfl)
      (L₀.pull ((closedBundle B).restrict z).proj), g.IsIso := ⟨g, hg⟩
  obtain ⟨j, hj⟩ := exists_isIso_cons_pull (Bundle.toUnit _) (Bundle.isCoarsening_toUnit _)
    (Bundle.IsPointRegular.ofUnit hp) (Bundle.IsPointRegular.isCoarsening_ofUnit hp) hV
  obtain ⟨k₁, hk₁⟩ := exists_pullId L₀
  refine (isCornerCone_epnf_ccs_iff ((i.comp j).comp (k₁.cons _)).compIso
    ((i.comp j).comp (k₁.cons _)).toFun ((hi.comp hj).comp (Coarsening.IsIso.cons' _ hk₁)).isEP
    fun _ => rfl).1 ?_
  exact isCornerCone_epnf_cornerCons ((isCompactCombConicalAt_iff_over A x _ hx).1 hA) .mid

/-- **`𝕋̄ × A` is compact combinatorially conical over every cell where `A` is** (MD
arXiv:2208.13758, Lemma 2.3.1 (1), compact case, for a closed level): at the ends of the closed
interval its local brace is that of a half-open corner level, in the middle that of an open
level. -/
theorem isCompactCombConicalAt_closedCons (A : LSTower B m P) (y : (closedCons A).top)
    (hA : A.IsCompactCombConicalAt (STower.pullMap A.tower (closedProj B) y)) :
    (closedCons A).IsCompactCombConicalAt y := by
  set z := (A.tower.pull (closedProj B)).proj y
  have hz := z.1.2.down.idx.isLt
  rcases (by omega : z.1.2.down.idx.val = 0 ∨ z.1.2.down.idx.val = 1 ∨ z.1.2.down.idx.val = 2)
    with h | h | h
  · exact isCompactCombConicalAt_closedCons_end 0 A y
      (isHalfOpen_restrict_closedBundle_zero z h) hA
  · exact isCompactCombConicalAt_closedCons_mid A y
      (isPointRegular_restrict_closedBundle_one z h) hA
  · exact isCompactCombConicalAt_closedCons_end 1 A y
      (isHalfOpen_restrict_closedBundle_two z h) hA

/-- The constant section of the closed bundle at position `i`. -/
def closedSec (i : Fin 3) (B : PartOrd.{u}) : B →o closedTot.{u} B :=
  ⟨fun b => closedPt b i, fun _ _ h => ⟨h, le_rfl⟩⟩

/-- **Closed levels keep DD-normality**: `𝕋̄ × A` is DD-normalized if `A` is.  An
endpoint-preserving coarsening out of `𝕋̄ × A` is injective (`injective_of_isEP_cons`): its
bottom map is injective (`HomOver.injective_of_closedBundle`), and its restrictions along the
three constant sections are endpoint-preserving coarsenings out of copies of `A`. -/
theorem IsEPNormal.closedCons {A : LSTower B m C} (hA : A.IsEPNormal) :
    (closedCons A).IsEPNormal := by
  intro R hR
  refine isIso_of_isEP_of_injective R.map hR ?_
  exact injective_of_isEP_cons (p := closedBundle B) (A := A.pull (closedProj B)) R.map hR
    (fun c hc hce => HomOver.injective_of_closedBundle c hc hce)
    fun e => ⟨closedSec e.1.2.down.idx B, e.1.1, closedTot_ext rfl rfl, hA.pull_pull _ _ rfl⟩

/-- **Towers of height zero are DD-normalized**: their coarsenings are identities. -/
theorem isEPNormal_of_zero (A : LSTower B 0 C) : A.IsEPNormal := by
  intro R hR
  refine isIso_of_isEP_of_injective R.map hR ?_
  obtain ⟨At, AT, AL⟩ := A
  obtain ⟨⟨Dt, DT, DL⟩, c⟩ := R
  cases AT
  cases DT
  have h : c.toFun = OrderHom.id := c.isCoarsening
  intro a b hab
  rw [h] at hab
  exact hab

/-- **Closed levels keep fibrewise closedness.** -/
theorem isFibClosed_closedCons {A : LSTower B m C} (hA : A.tower.IsFibClosed) :
    (closedCons A).tower.IsFibClosed :=
  (STower.isFibClosed_cons (closedBundle B) _).2
    ⟨isClosed_closedBundle_fibre, STower.isFibClosed_pull _ _ hA⟩

/-- **The closed cube** `𝕋̄ⁿ` over `B`, labelled through the projection to the base. -/
def closedCube (K : B ⥤ C) : (n : ℕ) → LSTower B n C
  | 0 => unitL B 0 K
  | n + 1 => closedCons (closedCube K n)

theorem isEPNormal_closedCube (K : B ⥤ C) : (n : ℕ) → (closedCube K n).IsEPNormal
  | 0 => isEPNormal_of_zero _
  | n + 1 => (isEPNormal_closedCube K n).closedCons

theorem isFibClosed_closedCube (K : B ⥤ C) : (n : ℕ) → (closedCube K n).tower.IsFibClosed
  | 0 => trivial
  | n + 1 => isFibClosed_closedCons (isFibClosed_closedCube K n)

/-- **The closed cube is compact combinatorially conical at every cell** (over a point). -/
theorem isCompactCombConicalAt_closedCube [Subsingleton B] (K : B ⥤ P) :
    (n : ℕ) → (x : (closedCube K n).top) → (closedCube K n).IsCompactCombConicalAt x
  | 0, x => isCompactCombConicalAt_of_zero _ x
  | n + 1, x => isCompactCombConicalAt_closedCons _ x (isCompactCombConicalAt_closedCube K n _)

/-! ### Component splittings -/

variable {Q : Type u₂} [PartialOrder Q]

/-- Compact combinatorial conicality only depends on the labels through equality. -/
lemma isCompactCombConicalAt_mk_congr {n : ℕ} {T : PartOrd.{0}} {U : STower B n T} {L L' : T ⥤ P}
    (h : L = L') (x : T) :
    (LSTower.mk T U L).IsCompactCombConicalAt x ↔ (LSTower.mk T U L').IsCompactCombConicalAt x := by
  subst h; rfl

/-- **DD-normality is invariant under component-refining relabellings.** -/
theorem isEPNormal_relabel_iff {n : ℕ} {A : LSTower B n Q} {π : Q →o P}
    (hA : A.IsCompRefining π) : (A.relabel π).IsEPNormal ↔ A.IsEPNormal := by
  constructor
  · intro h R hR
    obtain ⟨d, hcd, -⟩ := h (R.relabel π) hR
    exact R.map.isIso_ofInverse d.toFun d.isCoarsening fun s =>
      DFunLike.congr_fun (congrArg Coarsening.toFun hcd) s
  · intro h R hR
    obtain ⟨d, hcd, -⟩ := h ⟨_, R.map.lift hA⟩ hR
    exact R.map.isIso_ofInverse d.toFun d.isCoarsening fun s =>
      DFunLike.congr_fun (congrArg Coarsening.toFun hcd) s

/-- **The component splitting is compact combinatorially conical where the tower is.** -/
theorem isCompactCombConicalAt_ccs_iff {n : ℕ} (A : LSTower B n P) (x : A.top) :
    A.ccs.IsCompactCombConicalAt x ↔ A.IsCompactCombConicalAt x := by
  have h := isCompactCombConicalAt_relabel_iff (A := A.ccs) (π := Comp.lbl A.labelHom) x
    ((isCompRefining_ccs A).localBraceOver x _ rfl)
  have e := isCompactCombConicalAt_mk_congr (T := A.top) (U := A.tower)
    (L := (A.ccs.relabel (Comp.lbl A.labelHom)).label) (L' := A.label)
    (StratCoarsening.functor_ext fun _ => rfl) x
  exact h.symm.trans e

/-- **The component splitting is a compact combinatorial manifold diagram** iff the tower is
fibrewise closed, DD-normalized and compact combinatorially conical everywhere. -/
theorem isCompactCombMDiag_ccs_iff {n : ℕ} (A : LSTower B n P) :
    A.ccs.IsCompactCombMDiag ↔
      A.tower.IsFibClosed ∧ A.IsEPNormal ∧ ∀ x, A.IsCompactCombConicalAt x := by
  have hN : A.ccs.IsEPNormal ↔ A.IsEPNormal := by
    have h := isEPNormal_relabel_iff (isCompRefining_ccs A)
    rw [relabel_ccs] at h
    exact h.symm
  refine ⟨fun h => ⟨h.2.1, hN.1 h.2.2.1, fun x => (isCompactCombConicalAt_ccs_iff A x).1
    (h.2.2.2 x)⟩, fun h => ⟨A.isStrat_ccs, h.1, hN.2 h.2.1, fun x =>
    (isCompactCombConicalAt_ccs_iff A x).2 (h.2.2 x)⟩⟩

/-- **The closed cube is a compact combinatorial manifold diagram** (MD arXiv:2208.13758,
Defn. 2.2.16), with its component splitting as stratification. -/
theorem isCompactCombMDiag_ccs_closedCube [Subsingleton B] (K : B ⥤ P) (n : ℕ) :
    (closedCube K n).ccs.IsCompactCombMDiag :=
  (isCompactCombMDiag_ccs_iff _).2 ⟨isFibClosed_closedCube K n, isEPNormal_closedCube K n,
    isCompactCombConicalAt_closedCube K n⟩

end LSTower

end FCT.Truss
