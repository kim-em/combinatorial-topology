module

public import FCT.Tangle.Sides

/-!
# Globularity (Wei Def 4.13–4.14, Lemma 4.15 at the top level)

A family of towers over the walking arrow `0 → 1` is an **identity** if it is isomorphic to a
constant family, the pullback of a tower over a point.  A tower `U` over `E` is **locally raw
trivial** on an arrow `a ≤ b` of `E` if its pullback along the arrow is an identity, and
**locally trivial** if the normal form of that pullback is (Wei's thesis Def 4.13; TT
`ArrowGlobularity.lean` `IsIdentity`, `LocallyRawTrivial`, `LocallyTrivial`; statements only).

A tower `A` of height `n + 1 + k` is **boundary (raw) globular at level `n + 1`** if its upper `k`
levels, read as a tower over the total poset of level `n + 1`, are locally (raw) trivial on
every arrow of either end section of level `n + 1`; it is **globular at level `n + 1`** if they
are locally trivial on every arrow between fibre-regular cells of level `n + 1` (Def 4.14,
`BoundaryRawAt`, `BoundaryAt`, `GlobularAt`).  The three global notions ask this at every
positive level.

## Main declarations

* `arrowPoset`, `pointPoset`, `arrowMap h : arrowPoset →o B` for `h : x ≤ y`, `toPoint E`.
* `LSTower.pull A G`, the labelled pullback, and `LSTower.const F E`, the constant family.
* `LSTower.IsConst` (Wei `IsIdentity`, over any base), invariant under isomorphism
  (`isConst_iff_of_isIso`).  In height zero it says that the labelling factors through the point
  (`isConst_zero_iff`); so at the top level, boundary raw globularity asks that the labels be
  identities along the arrows of the end sections.
* `LSTower.LocallyRawTrivial`, `LSTower.LocallyTrivial` (an existential over normal forms, with
  the universal form `locallyTrivial_iff_forall`), and
  `locallyTrivial_iff_locallyRawTrivial_of_isNormal`.
* `LSTower.upperPart k A`, the labelled upper `k` levels, and **`LSTower.IsNormal.upperPart`**:
  the upper part of a normal tower is normal (one half of Wei `isNormal_iff_blocks`).
* `LSTower.BoundaryRawAt`, `BoundaryAt`, `GlobularAt`; `BoundaryRawGlobular`,
  `BoundaryGlobular`, `Globular` (Def 4.14), with `boundaryAt_of_globularAt` and
  `boundaryGlobular_of_globular`.
* Lemma 4.15 at the top level: `boundaryRawAt_iff_boundaryAt_zero`.  The general Lemma 4.15
  (normal and boundary globular implies boundary raw globular) needs the stability of normality
  under pullback along open maps at tower level, and is not proved here.

Wei's identities are equalities of `LabObj`s; here they are labelled isomorphisms
(`Coarsening.IsIso`), the native notion of sameness of labelled towers.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### The walking arrow -/

/-- The point poset. -/
abbrev pointPoset : PartOrd.{u} := PartOrd.of PUnit.{u + 1}

/-- The **walking arrow** `0 → 1`. -/
abbrev arrowPoset : PartOrd.{u} := PartOrd.of (ULift.{u} (Fin 2))

/-- The map to the point. -/
def toPoint (E : PartOrd.{u}) : E →o pointPoset.{u} := ⟨fun _ => PUnit.unit, fun _ _ _ => le_rfl⟩

/-- The map of the walking arrow onto an arrow `x ≤ y`. -/
def arrowMap {B : PartOrd.{u}} {x y : B} (h : x ≤ y) : arrowPoset.{u} →o B where
  toFun p := if p.down = 0 then x else y
  monotone' a b hab := by
    change a.down ≤ b.down at hab
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact h
    · exact absurd (le_antisymm (hb ▸ hab) (Fin.zero_le _)) ha
    · exact le_rfl

@[simp] lemma arrowMap_zero {B : PartOrd.{u}} {x y : B} (h : x ≤ y) : arrowMap h ⟨0⟩ = x := rfl
@[simp] lemma arrowMap_one {B : PartOrd.{u}} {x y : B} (h : x ≤ y) : arrowMap h ⟨1⟩ = y := rfl

/-- The arrow of an image is the image of the arrow. -/
lemma arrowMap_comp {B B' : PartOrd.{u}} (G : B →o B') {x y : B} (h : x ≤ y) :
    arrowMap (G.monotone h) = G.comp (arrowMap h) := by
  ext p
  change (if p.down = 0 then G x else G y) = G (if p.down = 0 then x else y)
  split_ifs <;> rfl

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C]

/-! ### Pullbacks and constant families -/

section Pull

variable {k : ℕ} {E E' : PartOrd.{u}}

/-- **The labelled pullback** of a tower along a monotone map of bases. -/
def pull (A : LSTower E k C) (G : E' →o E) : LSTower E' k C where
  top := STower.pullTop A.tower G
  tower := A.tower.pull G
  label := (STower.pullMap A.tower G).monotone.functor ⋙ A.label

/-- The **constant family** on `E` with fibre `F`. -/
abbrev const (F : LSTower pointPoset.{u} k C) (E : PartOrd.{u}) : LSTower E k C := F.pull (toPoint E)

/-- A family is **constant** if it is isomorphic to a constant family (Wei `IsIdentity`, there
over the walking arrow and as an equality). -/
def IsConst (A : LSTower E k C) : Prop :=
  ∃ (F : LSTower pointPoset.{u} k C) (c : Coarsening A (F.const E)), c.IsIso

end Pull

section Iso

variable {B : PartOrd.{u}} {n : ℕ} {A D W : LSTower B n C}

lemma Coarsening.isIso_id (A : LSTower B n C) : (Coarsening.id A).IsIso :=
  ⟨Coarsening.id A, Coarsening.ext fun _ => rfl, Coarsening.ext fun _ => rfl⟩

lemma Coarsening.IsIso.comp {c : Coarsening A D} {d : Coarsening D W} (hc : c.IsIso)
    (hd : d.IsIso) : (c.comp d).IsIso := by
  obtain ⟨c', hc1, -⟩ := hc
  obtain ⟨d', hd1, -⟩ := hd
  refine Coarsening.isIso_of_comp_eq_id (d := d'.comp c') (Coarsening.ext fun a => ?_)
  have e1 := congrArg (fun k : Coarsening A A => k.toFun a) hc1
  have e2 := congrArg (fun k : Coarsening D D => k.toFun (c.toFun a)) hd1
  simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at e1 e2 ⊢
  rw [e2, e1]

/-- The inverse of an isomorphism. -/
lemma Coarsening.IsIso.exists_inv {c : Coarsening A D} (hc : c.IsIso) :
    ∃ d : Coarsening D A, d.IsIso := by
  obtain ⟨d, hcd, hdc⟩ := hc
  exact ⟨d, c, hdc, hcd⟩

/-- Constancy is invariant under isomorphism. -/
theorem IsConst.of_isIso {c : Coarsening A D} (hc : c.IsIso) (hA : A.IsConst) : D.IsConst := by
  obtain ⟨F, e, he⟩ := hA
  obtain ⟨d, hd⟩ := hc.exists_inv
  exact ⟨F, d.comp e, hd.comp he⟩

theorem isConst_iff_of_isIso {c : Coarsening A D} (hc : c.IsIso) : A.IsConst ↔ D.IsConst := by
  obtain ⟨d, hd⟩ := hc.exists_inv
  exact ⟨IsConst.of_isIso hc, IsConst.of_isIso hd⟩

/-- Constant families are constant. -/
lemma isConst_const (F : LSTower pointPoset.{u} n C) (E : PartOrd.{u}) : (F.const E).IsConst :=
  ⟨F, Coarsening.id _, Coarsening.isIso_id _⟩

/-- **In height zero a family is constant iff its labelling factors through the point.** -/
theorem isConst_zero_iff {E : PartOrd.{u}} (L : E ⥤ C) :
    (⟨E, .base, L⟩ : LSTower E 0 C).IsConst ↔
      ∃ L₀ : pointPoset.{u} ⥤ C, L = (toPoint E).monotone.functor ⋙ L₀ := by
  constructor
  · rintro ⟨⟨_, F₀, L₀⟩, c, -⟩
    cases F₀
    refine ⟨L₀, ?_⟩
    have hc : c.toFun = OrderHom.id := c.isCoarsening
    have := c.label
    rw [hc] at this
    exact this.symm
  · rintro ⟨L₀, rfl⟩
    exact ⟨⟨_, .base, L₀⟩, Coarsening.id _, Coarsening.isIso_id _⟩

end Iso

/-! ### Local triviality (Def 4.13) -/

section Local

variable {k : ℕ} {E : PartOrd.{u}}

/-- `U` is **locally raw trivial** on the arrow `h : x ≤ y` if its pullback along the arrow is
an identity (Wei `LocallyRawTrivial`). -/
def LocallyRawTrivial (U : LSTower E k C) {x y : E} (h : x ≤ y) : Prop :=
  (U.pull (arrowMap h)).IsConst

/-- `U` is **locally trivial** on the arrow `h : x ≤ y` if the normal form of its pullback along
the arrow is an identity (Wei `LocallyTrivial`, which normalises relative to the base). -/
def LocallyTrivial (U : LSTower E k C) {x y : E} (h : x ≤ y) : Prop :=
  ∃ R : Out (U.pull (arrowMap h)), IsTop R ∧ R.tgt.IsConst

variable {U : LSTower E k C} {x y : E} {h : x ≤ y}

/-- Local triviality does not depend on the choice of normal form. -/
theorem locallyTrivial_iff_forall :
    U.LocallyTrivial h ↔ ∀ R : Out (U.pull (arrowMap h)), IsTop R → R.tgt.IsConst := by
  refine ⟨fun ⟨R, hR, hc⟩ R' hR' => ?_, fun H => ?_⟩
  · obtain ⟨i, ⟨-, hi⟩, -⟩ := existsUnique_iso_of_isTop hR hR'
    exact hc.of_isIso hi
  · obtain ⟨R, hR⟩ := exists_isTop' (U.pull (arrowMap h))
    exact ⟨R, hR, H R hR⟩

/-- **On a normal pullback, local triviality is local raw triviality.** -/
theorem locallyTrivial_iff_locallyRawTrivial_of_isNormal (hn : (U.pull (arrowMap h)).IsNormal) :
    U.LocallyTrivial h ↔ U.LocallyRawTrivial h :=
  ⟨fun H => locallyTrivial_iff_forall.1 H _ hn, fun H => ⟨_, hn, H⟩⟩

end Local

/-! ### Upper parts -/

section Upper

variable {B : PartOrd.{u}}

/-- Coarsenings of upper towers over a fixed base extend by a common lower tower. -/
lemma _root_.FCT.Truss.STower.IsCoarsening.append_right {n : ℕ} {E : PartOrd.{u}}
    (S : STower B n E) : ∀ {k : ℕ} {F F' : PartOrd.{u}} {U : STower E k F} {U' : STower E k F'}
    {f : F →o F'}, U.IsCoarsening U' f → (S.append U).IsCoarsening (S.append U') f
  | 0, _, _, .base, .base, f, hf => by
    obtain rfl : f = OrderHom.id := hf
    exact .id S
  | _ + 1, _, _, .snoc U p, .snoc U' p', _, hf => by
    obtain ⟨a, ha, c, hc, hcc⟩ := STower.isCoarsening_snoc_iff.1 hf
    rw [STower.append_snoc, STower.append_snoc]
    exact STower.isCoarsening_snoc_iff.2 ⟨a, append_right S ha, c, hc, hcc⟩

/-- A coarsening of stacked towers over a common rigid lower tower is a coarsening of the upper
towers. -/
lemma _root_.FCT.Truss.STower.IsCoarsening.of_append {n : ℕ} {E : PartOrd.{u}}
    (S : STower B n E) : ∀ {k : ℕ} {F F' : PartOrd.{u}} {U : STower E k F} {U' : STower E k F'}
    {f : F →o F'}, (S.append U).IsCoarsening (S.append U') f → U.IsCoarsening U' f
  | 0, _, _, .base, .base, _, hf => STower.IsCoarsening.eq_id hf
  | _ + 1, _, _, .snoc U p, .snoc U' p', _, hf => by
    rw [STower.append_snoc, STower.append_snoc] at hf
    obtain ⟨a, ha, c, hc, hcc⟩ := STower.isCoarsening_snoc_iff.1 hf
    exact STower.isCoarsening_snoc_iff.2 ⟨a, of_append S ha, c, hc, hcc⟩

variable {n : ℕ}

/-- **The labelled upper `k` levels** of a tower of height `n + k`, over the total poset of
level `n`. -/
def upperPart (k : ℕ) (A : LSTower B (n + k) C) : LSTower (STower.midTop k A.tower) k C :=
  ⟨A.top, STower.upperPart k A.tower, A.label⟩

/-- The tower `A` with its upper part replaced. -/
def withUpper (k : ℕ) (A : LSTower B (n + k) C) (D : LSTower (STower.midTop k A.tower) k C) :
    LSTower B (n + k) C :=
  ⟨D.top, (STower.lowerPart k A.tower).append D.tower, D.label⟩

lemma isCoarsening_tower_iff {k : ℕ} (A : LSTower B (n + k) C) {F : PartOrd.{u}}
    (T : STower B (n + k) F) (f : A.top →o F) :
    A.tower.IsCoarsening T f ↔
      ((STower.lowerPart k A.tower).append (STower.upperPart k A.tower)).IsCoarsening T f := by
  rw [STower.append_lowerPart_upperPart]

lemma isCoarsening_tower_iff' {k : ℕ} (A : LSTower B (n + k) C) {F : PartOrd.{u}}
    (T : STower B (n + k) F) (f : F →o A.top) :
    T.IsCoarsening A.tower f ↔
      T.IsCoarsening ((STower.lowerPart k A.tower).append (STower.upperPart k A.tower)) f := by
  rw [STower.append_lowerPart_upperPart]

/-- A coarsening of the upper part is a coarsening of the tower. -/
def Coarsening.toWithUpper {k : ℕ} {A : LSTower B (n + k) C}
    {D : LSTower (STower.midTop k A.tower) k C} (c : Coarsening (upperPart k A) D) :
    Coarsening A (withUpper k A D) :=
  ⟨c.toFun, (isCoarsening_tower_iff A _ _).2 (c.isCoarsening.append_right _), c.label⟩

/-- A coarsening of the tower with a replaced upper part is a coarsening of upper parts. -/
def Coarsening.ofWithUpper {k : ℕ} {A : LSTower B (n + k) C}
    {D : LSTower (STower.midTop k A.tower) k C} (c : Coarsening (withUpper k A D) A) :
    Coarsening D (upperPart k A) :=
  ⟨c.toFun, STower.IsCoarsening.of_append _ ((isCoarsening_tower_iff' A _ _).1 c.isCoarsening),
    c.label⟩

/-- **The upper part of a normal tower is normal** (one half of Wei `isNormal_iff_blocks`). -/
theorem IsNormal.upperPart {k : ℕ} {A : LSTower B (n + k) C} (hA : A.IsNormal) :
    (LSTower.upperPart k A).IsNormal := fun R => by
  obtain ⟨h, eh⟩ := hA ⟨_, R.map.toWithUpper⟩
  refine ⟨h.ofWithUpper, Coarsening.ext fun a => ?_⟩
  exact DFunLike.congr_fun (congrArg Coarsening.toFun eh) a

end Upper

/-! ### Globularity (Def 4.14) -/

section Globular

variable {B : PartOrd.{u}} (n k : ℕ)

/-- The bundle of level `n + 1` of a tower of height `n + 1 + k`. -/
abbrev levelBundle (A : LSTower B (n + 1 + k) C) :
    Bundle (STower.lowerPart k A.tower).lowerTop (STower.midTop k A.tower) :=
  (STower.lowerPart k A.tower).topBundle

/-- **Boundary raw globularity at level `n + 1`** (Wei `BoundaryRawAt`): over every arrow of
either end section of level `n + 1`, the upper `k` levels are an identity. -/
def BoundaryRawAt (A : LSTower B (n + 1 + k) C) (hA : A.tower.IsFibOpen) : Prop :=
  ∀ (e : FrameEnd) {a b : (STower.lowerPart k A.tower).lowerTop} (h : a ≤ b),
    (upperPart k A).LocallyRawTrivial ((STower.sideSec e n k A.tower hA).monotone h)

/-- **Boundary globularity at level `n + 1`** (Wei `BoundaryAt`): the same up to normal forms. -/
def BoundaryAt (A : LSTower B (n + 1 + k) C) (hA : A.tower.IsFibOpen) : Prop :=
  ∀ (e : FrameEnd) {a b : (STower.lowerPart k A.tower).lowerTop} (h : a ≤ b),
    (upperPart k A).LocallyTrivial ((STower.sideSec e n k A.tower hA).monotone h)

/-- **Globularity at level `n + 1`** (Wei `GlobularAt`): over every arrow between cells of
level `n + 1` that are regular in their fibres, the normal form of the upper `k` levels is an
identity. -/
def GlobularAt (A : LSTower B (n + 1 + k) C) : Prop :=
  ∀ {x y : STower.midTop k A.tower}, (levelBundle n k A).dim x = 1 →
    (levelBundle n k A).dim y = 1 → ∀ h : x ≤ y, (upperPart k A).LocallyTrivial h

variable {n k}

private lemma bundle_dim_val {E F : Type*} [PartialOrder E] [PartialOrder F] (p : Bundle E F)
    {x : E} (s : {e : F // p.proj e = x}) : p.dim s.1 = (p.fibre x).dim s := by
  obtain ⟨e, rfl⟩ := s
  rfl

/-- Cells on an end section are regular in their fibres. -/
lemma dim_sideSec (e : FrameEnd) {A : LSTower B (n + 1 + k) C} (hA : A.tower.IsFibOpen)
    (a : (STower.lowerPart k A.tower).lowerTop) :
    (levelBundle n k A).dim (STower.sideSec e n k A.tower hA a) = 1 := by
  have h := hA.lowerPart (k := k)
  rw [← STower.snoc_unsnoc (STower.lowerPart k A.tower)] at h
  exact (bundle_dim_val _ _).trans (OneTrussStr.dim_frameEnd (h.2 a) e)

/-- **Globular implies boundary globular**, at each level. -/
theorem boundaryAt_of_globularAt {A : LSTower B (n + 1 + k) C} (hA : A.tower.IsFibOpen)
    (hg : GlobularAt n k A) : BoundaryAt n k A hA := fun e _ _ _ =>
  hg (dim_sideSec e hA _) (dim_sideSec e hA _) _

/-- At the top level there are no upper levels to normalise: **Lemma 4.15 at level `n + 1` of a
tower of height `n + 1`**. -/
theorem boundaryRawAt_iff_boundaryAt_zero {A : LSTower B (n + 1 + 0) C} (hA : A.tower.IsFibOpen) :
    BoundaryRawAt n 0 A hA ↔ BoundaryAt n 0 A hA := by
  refine forall_congr' fun e => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun h => (locallyTrivial_iff_locallyRawTrivial_of_isNormal ?_).symm
  exact isTop_refl_zero _

/-! #### Global notions -/

/-- Read a tower at a height written differently. -/
def castHeight {N M : ℕ} (h : N = M) (A : LSTower B N C) : LSTower B M C :=
  ⟨A.top, h ▸ A.tower, A.label⟩

@[simp] lemma castHeight_rfl {N : ℕ} (A : LSTower B N C) : A.castHeight rfl = A := rfl

lemma IsFibOpen.castHeight {N M : ℕ} (h : N = M) {A : LSTower B N C} (hA : A.tower.IsFibOpen) :
    (A.castHeight h).tower.IsFibOpen := by
  subst h; exact hA

variable {N : ℕ}

/-- **Boundary raw globular** (Def 4.14): boundary raw globular at every positive level. -/
def BoundaryRawGlobular (A : LSTower B N C) (hA : A.tower.IsFibOpen) : Prop :=
  ∀ n k (h : N = n + 1 + k), BoundaryRawAt n k (A.castHeight h) (IsFibOpen.castHeight h hA)

/-- **Boundary globular** (Def 4.14): boundary globular at every positive level. -/
def BoundaryGlobular (A : LSTower B N C) (hA : A.tower.IsFibOpen) : Prop :=
  ∀ n k (h : N = n + 1 + k), BoundaryAt n k (A.castHeight h) (IsFibOpen.castHeight h hA)

/-- **Globular** (Def 4.14): globular at every positive level. -/
def Globular (A : LSTower B N C) : Prop :=
  ∀ n k (h : N = n + 1 + k), GlobularAt n k (A.castHeight h)

theorem boundaryGlobular_of_globular {A : LSTower B N C} (hA : A.tower.IsFibOpen)
    (hg : A.Globular) : A.BoundaryGlobular hA := fun n k h =>
  boundaryAt_of_globularAt _ (hg n k h)

end Globular

end LSTower

end FCT.Truss
