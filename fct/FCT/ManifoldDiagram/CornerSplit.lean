module

public import FCT.ManifoldDiagram.CompactComb
public import FCT.Truss.DenseTowerComparisonCons

/-!
# Splitting off corners (MD arXiv:2208.13758, Term. 2.2.14, Defn. 2.2.15)

The compact case of MD Thm. 2.3.3 (MD Thm. 2.3.8) needs the corner analogue of
`LSTower.exists_isIso_shift`: when is a stratified tower `𝕋^σ × U`, the product of a corner truss
on its bottom levels with a tower `U` on top (`LSTower.cornerShift`)?  At an open corner level the
bottom bundle is point-regular, as in the open case.  At a half-open level two things are needed:
the bottom bundle has the half-open 1-truss `s r` (or `r s`) as every fibre, and the tower above is
**constant along it**, pulled back from the base along its projection.  Unlike the open case, the
second condition does not follow from the signature of a top cell: over a half-open bottom
`{s, r}` the fibres above `s` and above `r` may differ (a boundary point with strands leaving it
into the interior).  So it is an explicit, levelwise condition, and it is necessary.

## Main declarations

* `HalfTruss.le_iff`, `HalfTruss.fLE_iff`: the face and frame orders of the half-open 1-truss in
  terms of dimensions.
* **`Bundle.IsHalfOpen d p`**: every fibre of `p` is isomorphic to `halfTruss d`.
  **`IsHalfOpen.le_iff`**: the face order of a half-open bundle is the product order
  (`e ≤ e'` iff the projections are ordered and not `dim e = 0`, `dim e' = 1`); across fibres
  this is forced by the bordism axioms.  `IsHalfOpen.toHalf`, `IsHalfOpen.ofHalf`: coarsenings
  to and from `halfBundle d B`; conversely **`Bundle.isHalfOpen_of_coarsenings`**.
* **`LSTower.exists_isIso_cons_pull`** and its converse `exists_isIso_pull_of_isIso_cons`:
  bottom bundles coarsening to each other can be exchanged under a pulled-back tower.
* `Bundle.IsCorner p c` (point-regular for `mid`, half-open for `lo`, `hi`) and
  **`LSTower.exists_isIso_cornerCons`**: one corner level splits off.
* **`LSTower.CornerSplits U k σ S`** (`S` splits off `𝕋^σ` level by level with `U` on top) and
  **`LSTower.cornerSplits_iff`**: `CornerSplits U k σ S ↔ S ≅ U.cornerShift k σ`.
  `CornerSplits.isCornerCone`: with `U` a stratified open cone, `S` is a corner cone.
* `LSTower.dimSig_cornerCons_zero`, `dimSig_cornerCons_succ`, `STower.dimSig_pull`: at a top cell
  the bottom entry of `𝕋^c × A` is `Corner.sig c` (regular only for the open corner), and above
  it the signature is that of `A`.
* `LSTower.IsConst.exists_isIso_pull`: constant families (`LSTower.IsConst`, Wei's identities)
  are pulled back along every base map, so constancy over the walking arrow gives the
  constancy hypothesis.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### The half-open 1-truss -/

namespace HalfTruss

variable {d : Fin 2}

lemma dim_eq (c : ULift.{u} (Coord 2 d)) : (halfTruss.{u} d).dim c = c.down.dim := rfl

lemma eq_of_dim_eq {c c' : ULift.{u} (Coord 2 d)}
    (h : (halfTruss.{u} d).dim c = (halfTruss.{u} d).dim c') : c = c' := by
  rcases c with ⟨⟨⟨i, hi⟩⟩⟩
  rcases c' with ⟨⟨⟨j, hj⟩⟩⟩
  rw [dim_eq, dim_eq] at h
  simp only [Coord.dim, Fin.ext_iff] at h
  have : i = j := by omega
  subst this; rfl

lemma exists_dim (δ : Fin 2) : ∃ c : ULift.{u} (Coord 2 d), (halfTruss.{u} d).dim c = δ :=
  ⟨⟨⟨⟨(δ.val + d.val) % 2, Nat.mod_lt _ (by decide)⟩⟩⟩, by
    rw [dim_eq]; simp only [Coord.dim]; ext; simp only; omega⟩

lemma le_iff {c c' : ULift.{u} (Coord 2 d)} :
    c ≤ c' ↔ ¬ ((halfTruss.{u} d).dim c = 0 ∧ (halfTruss.{u} d).dim c' = 1) := by
  rcases c with ⟨⟨⟨i, hi⟩⟩⟩
  rcases c' with ⟨⟨⟨j, hj⟩⟩⟩
  rw [dim_eq, dim_eq]
  change Coord.le _ _ ↔ _
  simp only [Coord.le, Coord.IsReg, Coord.Adj, Coord.dim, Fin.ext_iff, Coord.mk.injEq]
  omega

lemma fLT_iff {c c' : ULift.{u} (Coord 2 d)} (hc : (halfTruss.{u} d).dim c = 0)
    (hc' : (halfTruss.{u} d).dim c' = 1) : (halfTruss.{u} d).FLT c c' ↔ d = 0 := by
  rcases c with ⟨⟨⟨i, hi⟩⟩⟩
  rcases c' with ⟨⟨⟨j, hj⟩⟩⟩
  rw [dim_eq] at hc hc'
  simp only [Coord.dim, Fin.ext_iff] at hc hc'
  change (i : ℕ) < j ↔ _
  rw [Fin.ext_iff]
  omega

/-- The element of the half-open 1-truss of dimension `δ`. -/
def ofDim (d δ : Fin 2) : ULift.{u} (Coord 2 d) :=
  ⟨⟨⟨(δ.val + d.val) % 2, Nat.mod_lt _ (by decide)⟩⟩⟩

@[simp] lemma dim_ofDim (δ : Fin 2) : (halfTruss.{u} d).dim (ofDim d δ) = δ := by
  rw [dim_eq]; simp only [ofDim, Coord.dim]; ext; simp only; omega

lemma ofDim_dim (c : ULift.{u} (Coord 2 d)) : ofDim d ((halfTruss.{u} d).dim c) = c :=
  eq_of_dim_eq (by rw [dim_ofDim])

/-- **The frame order of the half-open 1-truss**: `c ≼ c'` iff they have the same dimension or
`c` has dimension `d` (the first element of `Coord 2 d`). -/
lemma fLE_iff {c c' : ULift.{u} (Coord 2 d)} :
    (halfTruss.{u} d).FLE c c' ↔
      ((halfTruss.{u} d).dim c = (halfTruss.{u} d).dim c' ∨ (halfTruss.{u} d).dim c = d) := by
  rcases c with ⟨⟨⟨i, hi⟩⟩⟩
  rcases c' with ⟨⟨⟨j, hj⟩⟩⟩
  rw [dim_eq, dim_eq]
  change (i : ℕ) ≤ j ↔ _
  simp only [Coord.dim, Fin.ext_iff]
  omega

end HalfTruss

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type u₁} [PartialOrder S]

lemma fLE_iff_eq_or_fLT (X : OneTrussStr T) {a b : T} : X.FLE a b ↔ a = b ∨ X.FLT a b :=
  @le_iff_eq_or_lt _ X.frame.toPartialOrder a b

lemma fLT_iff_not_fLE (X : OneTrussStr T) {a b : T} : X.FLT a b ↔ ¬ X.FLE b a :=
  (@not_le _ X.frame b a).symm

end OneTrussStr

/-! ### Half-open bundles -/

namespace Bundle

variable {B E : Type u} [PartialOrder B] [PartialOrder E] {d : Fin 2}

/-- **A half-open bundle**: every fibre is the half-open 1-truss `s r` (`d = 0`) or `r s`
(`d = 1`), as for `halfBundle d B`. -/
def IsHalfOpen (d : Fin 2) (p : Bundle B E) : Prop :=
  ∀ x, Nonempty ((p.fibre x).Iso (halfTruss.{u} d))

namespace IsHalfOpen

variable {p : Bundle B E} (hp : p.IsHalfOpen d)
include hp

lemma exists_dim (x : B) (δ : Fin 2) : ∃ e, p.proj e = x ∧ p.dim e = δ := by
  obtain ⟨φ⟩ := hp x
  obtain ⟨c, hc⟩ := HalfTruss.exists_dim.{u} (d := d) δ
  refine ⟨(φ.toOrderIso.symm c).1, (φ.toOrderIso.symm c).2, ?_⟩
  rw [dim_val, ← φ.dim_eq, OrderIso.apply_symm_apply, hc]

lemma eq_of_dim {e e' : E} (h : p.proj e = p.proj e') (hd : p.dim e = p.dim e') : e = e' := by
  obtain ⟨φ⟩ := hp (p.proj e)
  have : φ.toOrderIso ⟨e, rfl⟩ = φ.toOrderIso ⟨e', h.symm⟩ := by
    refine HalfTruss.eq_of_dim_eq ?_
    rw [φ.dim_eq, φ.dim_eq, ← dim_val, ← dim_val]
    exact hd
  exact congrArg Subtype.val (φ.toOrderIso.injective this)

lemma le_iff_of_proj_eq {e e' : E} (h : p.proj e = p.proj e') :
    e ≤ e' ↔ ¬ (p.dim e = 0 ∧ p.dim e' = 1) := by
  obtain ⟨φ⟩ := hp (p.proj e)
  have h₁ : e ≤ e' ↔ (⟨e, rfl⟩ : {a : E // p.proj a = p.proj e}) ≤ ⟨e', h.symm⟩ := Iff.rfl
  rw [h₁, ← φ.toOrderIso.le_iff_le, HalfTruss.le_iff, φ.dim_eq, φ.dim_eq, ← dim_val, ← dim_val]

lemma fLT_iff {x : B} (a b : {e : E // p.proj e = x}) (ha : p.dim a.1 = 0) (hb : p.dim b.1 = 1) :
    (p.fibre x).FLT a b ↔ d = 0 := by
  obtain ⟨φ⟩ := hp x
  rw [← φ.fLT_iff, HalfTruss.fLT_iff] <;> rw [φ.dim_eq, ← dim_val] <;> assumption

lemma fLT_symm_iff {x : B} (a b : {e : E // p.proj e = x}) (ha : p.dim a.1 = 0)
    (hb : p.dim b.1 = 1) : (p.fibre x).FLT b a ↔ d ≠ 0 := by
  rw [OneTrussStr.fLT_iff_not_fLE, OneTrussStr.fLE_iff_eq_or_fLT, hp.fLT_iff a b ha hb]
  have hne : a ≠ b := fun h => by rw [h, hb] at ha; exact absurd ha (by decide)
  simp only [hne, false_or]

lemma fLE_iff {x : B} (a b : {e : E // p.proj e = x}) :
    (p.fibre x).FLE a b ↔ (p.dim a.1 = p.dim b.1 ∨ p.dim a.1 = d) := by
  obtain ⟨φ⟩ := hp x
  rw [← φ.frame_iff, HalfTruss.fLE_iff, φ.dim_eq, φ.dim_eq, ← dim_val, ← dim_val]

/-- **The face order of a half-open bundle is the product order**: `e ≤ e'` iff the projections
are ordered and `e` is not singular below a regular `e'`.  Across fibres this is forced by the
bordism axioms: `s ≤ r'` would cross `r ≤ s'` in the frame orders. -/
theorem le_iff {e e' : E} : e ≤ e' ↔ p.proj e ≤ p.proj e' ∧ ¬ (p.dim e = 0 ∧ p.dim e' = 1) := by
  -- the singular element of a fibre lies below the singular element of every later fibre
  have hss : ∀ {e e' : E}, p.proj e ≤ p.proj e' → p.dim e = 0 → p.dim e' = 0 → e ≤ e' := by
    intro e e' hxy he he'
    have hb := p.arrow hxy
    obtain ⟨b, hb0, hab⟩ := hb.sing_exists ⟨e, rfl⟩ (by rw [← dim_val]; exact he)
    have : b.1 = e' := hp.eq_of_dim b.2 (by rw [dim_val, hb0, he'])
    rw [← this]
    exact hab
  constructor
  · intro hee
    refine ⟨p.proj.monotone hee, fun ⟨he, he'⟩ => ?_⟩
    obtain ⟨s', hs'x, hs'⟩ := hp.exists_dim (p.proj e') 0
    obtain ⟨r, hrx, hr⟩ := hp.exists_dim (p.proj e) 1
    -- `r ≤ e ≤ e' ≤ s'`
    have hes' : e' ≤ s' := (hp.le_iff_of_proj_eq hs'x.symm).2 fun h => by
      rw [hs'] at h; exact absurd h.2 (by decide)
    have hre : r ≤ e := (hp.le_iff_of_proj_eq hrx).2 fun h => by
      rw [hr] at h; exact absurd h.1 (by decide)
    have hb := p.arrow (p.proj.monotone hee)
    by_cases hd : d = 0
    · exact hb.bimono (a := ⟨e, rfl⟩) (a' := ⟨r, hrx⟩) (b := ⟨s', hs'x⟩) (b' := ⟨e', rfl⟩)
        ((hp.fLT_iff ⟨e, rfl⟩ ⟨r, hrx⟩ he hr).2 hd) ((hp.fLT_iff ⟨s', hs'x⟩ ⟨e', rfl⟩ hs' he').2 hd)
        hee (le_trans hre (le_trans hee hes'))
    · exact hb.bimono (a := ⟨r, hrx⟩) (a' := ⟨e, rfl⟩) (b := ⟨e', rfl⟩) (b' := ⟨s', hs'x⟩)
        ((hp.fLT_symm_iff ⟨e, rfl⟩ ⟨r, hrx⟩ he hr).2 hd)
        ((hp.fLT_symm_iff ⟨s', hs'x⟩ ⟨e', rfl⟩ hs' he').2 hd)
        (le_trans hre (le_trans hee hes')) hee
  · rintro ⟨hxy, hd⟩
    rcases Fin.exists_fin_two.mp ⟨p.dim e, rfl⟩ with he | he <;>
      rcases Fin.exists_fin_two.mp ⟨p.dim e', rfl⟩ with he' | he'
    · exact hss hxy he he'
    · exact absurd ⟨he, he'⟩ hd
    · -- `e ≤ s ≤ e'` with `s` the singular element over `e`
      obtain ⟨s, hsx, hs⟩ := hp.exists_dim (p.proj e) 0
      refine le_trans ((hp.le_iff_of_proj_eq hsx.symm).2 fun h => ?_) (hss (hsx ▸ hxy) hs he')
      rw [he] at h; exact absurd h.1 (by decide)
    · have hb := p.arrow hxy
      obtain ⟨a, ha1, hae⟩ := hb.reg_exists ⟨e', rfl⟩ (by rw [← dim_val]; exact he')
      have : a.1 = e := hp.eq_of_dim a.2 (by rw [dim_val, ha1, he])
      rw [← this]
      exact hae

end IsHalfOpen

end Bundle

namespace Bundle

variable {B : PartOrd.{u}} {E : Type u} [PartialOrder E] {d : Fin 2} {p : Bundle B E}

/-- The point of `halfTot d B` over `x` of dimension `δ`. -/
def halfPt (d : Fin 2) (x : B) (δ : Fin 2) : halfTot.{u} d B := ⟨(x, HalfTruss.ofDim d δ), rfl⟩

@[simp] lemma halfBundle_proj (z : halfTot.{u} d B) : (halfBundle d B).proj z = z.1.1 := rfl

lemma halfBundle_dim (z : halfTot.{u} d B) :
    (halfBundle d B).dim z = (halfTruss.{u} d).dim z.1.2 := rfl

lemma halfTot_le {z w : halfTot.{u} d B} : z ≤ w ↔ z.1.1 ≤ w.1.1 ∧ z.1.2 ≤ w.1.2 := Iff.rfl

lemma halfBundle_fLE {x : B} (a b : {z : halfTot.{u} d B // (halfBundle d B).proj z = x}) :
    ((halfBundle d B).fibre x).FLE a b ↔ (halfTruss.{u} d).FLE a.1.1.2 b.1.1.2 := Iff.rfl

namespace IsHalfOpen

variable (hp : p.IsHalfOpen d)
include hp

/-- **A half-open bundle maps onto the constant half-open bundle** by its projection and
dimension. -/
def toHalf : Hom p (halfBundle d B) where
  toFun := ⟨fun e => halfPt d (p.proj e) (p.dim e), fun e e' h => by
    refine ⟨p.proj.monotone h, HalfTruss.le_iff.2 ?_⟩
    simp only [halfPt, HalfTruss.dim_ofDim]
    exact (hp.le_iff.1 h).2⟩
  proj_toFun _ := rfl
  frame_mono x a b h := by
    rw [halfBundle_fLE]
    change (halfTruss.{u} d).FLE (HalfTruss.ofDim d (p.dim a.1)) (HalfTruss.ofDim d (p.dim b.1))
    rw [HalfTruss.fLE_iff, HalfTruss.dim_ofDim, HalfTruss.dim_ofDim]
    exact (hp.fLE_iff a b).1 h

lemma toHalf_apply (e : E) : (hp.toHalf).toFun e = halfPt d (p.proj e) (p.dim e) := rfl

lemma isCoarsening_toHalf : hp.toHalf.IsCoarsening := by
  rw [← Hom.isCoarsening_toHomOver_iff, HomOver.isCoarsening_iff']
  refine ⟨fun e he => ?_, fun x z hz => ?_⟩
  · rw [halfBundle_dim]
    change (halfTruss.{u} d).dim (HalfTruss.ofDim d (p.dim e)) = 1
    rw [HalfTruss.dim_ofDim, he]
  · obtain ⟨e, hex, hed⟩ := hp.exists_dim x ((halfTruss.{u} d).dim z.1.2)
    refine ⟨e, hex, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact hex.trans hz.symm
    · change HalfTruss.ofDim d (p.dim e) = z.1.2
      rw [hed, HalfTruss.ofDim_dim]

/-- The element of a half-open bundle over `x` of dimension `δ`. -/
noncomputable def pt (x : B) (δ : Fin 2) : E := (hp.exists_dim x δ).choose

lemma proj_pt (x : B) (δ : Fin 2) : p.proj (hp.pt x δ) = x := (hp.exists_dim x δ).choose_spec.1

lemma dim_pt (x : B) (δ : Fin 2) : p.dim (hp.pt x δ) = δ := (hp.exists_dim x δ).choose_spec.2

/-- **The constant half-open bundle maps onto a half-open bundle.** -/
noncomputable def ofHalf : Hom (halfBundle d B) p where
  toFun := ⟨fun z => hp.pt z.1.1 ((halfTruss.{u} d).dim z.1.2), fun z w h => by
    refine hp.le_iff.2 ⟨?_, ?_⟩
    · rw [proj_pt, proj_pt]; exact h.1
    · rw [dim_pt, dim_pt]; exact HalfTruss.le_iff.1 h.2⟩
  proj_toFun z := hp.proj_pt _ _
  frame_mono x a b h := by
    rw [hp.fLE_iff]
    change p.dim (hp.pt _ _) = p.dim (hp.pt _ _) ∨ p.dim (hp.pt _ _) = d
    rw [dim_pt, dim_pt]
    exact HalfTruss.fLE_iff.1 ((halfBundle_fLE a b).1 h)

lemma isCoarsening_ofHalf : hp.ofHalf.IsCoarsening := by
  rw [← Hom.isCoarsening_toHomOver_iff, HomOver.isCoarsening_iff']
  refine ⟨fun z hz => ?_, fun x e he => ?_⟩
  · change p.dim (hp.pt _ _) = 1
    rw [dim_pt]; exact hz
  · refine ⟨halfPt d x (p.dim e), rfl, hp.eq_of_dim ?_ ?_⟩
    · change p.proj (hp.pt _ _) = _
      rw [proj_pt]; exact he.symm
    · change p.dim (hp.pt _ _) = _
      rw [dim_pt]; exact HalfTruss.dim_ofDim _

end IsHalfOpen

variable (p) in
/-- Every bundle maps onto the unit bundle by its projection. -/
def toUnit : Hom p (unit B) where
  toFun := p.proj
  proj_toFun _ := rfl
  frame_mono x _ _ _ := by
    have := unitFibre_subsingleton B x
    exact (unitFibre B x).fLE_of_subsingleton _ _

variable (p) in
lemma isCoarsening_toUnit : (toUnit p).IsCoarsening := by
  rw [← Hom.isCoarsening_toHomOver_iff, HomOver.isCoarsening_iff']
  refine ⟨fun _ _ => rfl, fun x y hy => ?_⟩
  obtain ⟨a⟩ := (p.fibre x).nonempty
  exact ⟨a.1, a.2, a.2.trans hy.symm⟩

/-- The unit bundle maps onto a point-regular bundle. -/
noncomputable def IsPointRegular.ofUnit (hp : p.IsPointRegular) : Hom (unit B) p :=
  ⟨hp.fromUnit.toFun, hp.fromUnit.proj_toFun, hp.fromUnit.frame_mono⟩

lemma IsPointRegular.isCoarsening_ofUnit (hp : p.IsPointRegular) : hp.ofUnit.IsCoarsening :=
  hp.isCoarsening_fromUnit

/-- **Rigidity of bundles**: a coarsening of a bundle to itself is the identity. -/
lemma Hom.apply_eq_of_isCoarsening {E : Type u} [PartialOrder E] {q : Bundle B E} {c : Hom q q}
    (hc : c.IsCoarsening) (e : E) : c.toFun e = e :=
  congrArg Subtype.val ((c.fib (q.proj e)).apply_eq_of_surjective (hc _).2 ⟨e, rfl⟩)

lemma Hom.dim_map_eq_one {E E' : Type u} [PartialOrder E] [PartialOrder E'] {q : Bundle B E}
    {q' : Bundle B E'} {c : Hom q q'} (hc : c.IsCoarsening) {e : E} (he : q.dim e = 1) :
    q'.dim (c.toFun e) = 1 :=
  ((HomOver.isCoarsening_iff' c.toHomOver).1 hc).1 e he

/-- **Bundles coarsening to and from the constant half-open bundle are half-open.** -/
theorem isHalfOpen_of_coarsenings (c : Hom p (halfBundle d B)) (hc : c.IsCoarsening)
    (c' : Hom (halfBundle d B) p) (hc' : c'.IsCoarsening) : p.IsHalfOpen d := by
  have h₁ : ∀ e, c'.toFun (c.toFun e) = e := Hom.apply_eq_of_isCoarsening (hc.comp hc')
  have h₂ : ∀ z, c.toFun (c'.toFun z) = z := Hom.apply_eq_of_isCoarsening (hc'.comp hc)
  intro x
  let pt : ULift.{u} (Coord 2 d) → halfTot.{u} d B := fun w => ⟨(x, w), rfl⟩
  have hpt : ∀ a : {e : E // p.proj e = x}, pt (c.toFun a.1).1.2 = c.toFun a.1 := fun a =>
    Subtype.ext (Prod.ext ((c.proj_toFun a.1).trans a.2).symm rfl)
  have hdim : ∀ e, (halfBundle d B).dim (c.toFun e) = p.dim e := fun e => by
    rcases Fin.exists_fin_two.mp ⟨p.dim e, rfl⟩ with he | he
    · rcases Fin.exists_fin_two.mp ⟨(halfBundle d B).dim (c.toFun e), rfl⟩ with h | h
      · rw [h, he]
      · have := Hom.dim_map_eq_one hc' h
        rw [h₁, he] at this
        exact absurd this (by decide)
    · rw [he]; exact Hom.dim_map_eq_one hc he
  refine ⟨⟨⟨⟨fun a => (c.toFun a.1).1.2, fun w => ⟨c'.toFun (pt w), c'.proj_toFun _⟩,
    fun a => Subtype.ext (by simp only [hpt, h₁]), fun w => by simp only [h₂]; rfl⟩, ?_⟩, ?_, ?_⟩⟩
  · intro a b
    change (c.toFun a.1).1.2 ≤ (c.toFun b.1).1.2 ↔ a.1 ≤ b.1
    refine ⟨fun h => ?_, fun h => (c.toFun.monotone h).2⟩
    have : c.toFun a.1 ≤ c.toFun b.1 := by
      rw [← hpt a, ← hpt b]; exact ⟨le_rfl, h⟩
    have := c'.toFun.monotone this
    rwa [h₁, h₁] at this
  · intro a b
    change (halfTruss.{u} d).FLE (c.toFun a.1).1.2 (c.toFun b.1).1.2 ↔ _
    refine ⟨fun h => ?_, fun h => c.frame_mono x h⟩
    have h' := c'.frame_mono x (a := ⟨c.toFun a.1, (c.proj_toFun a.1).trans a.2⟩)
      (b := ⟨c.toFun b.1, (c.proj_toFun b.1).trans b.2⟩) h
    exact (p.fLE_congr rfl (h₁ a.1) (h₁ b.1) _ _ a.2 b.2).1 h'
  · intro a
    change (halfTruss.{u} d).dim (c.toFun a.1).1.2 = _
    rw [← halfBundle_dim, hdim, dim_val]

end Bundle

/-! ### Signatures -/

namespace STower

/-- **Pullbacks keep signatures.** -/
theorem dimSig_pull : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F) {E' : PartOrd.{u}}
    (G : E' →o E) (z : pullTop U G), (U.pull G).dimSig z = U.dimSig (pullMap U G z)
  | 0, _, _, base, _, _, _ => funext fun i => i.elim0
  | _ + 1, _, _, snoc U q, _, G, z => by
    change Fin.snoc (α := fun _ => Fin 2) ((U.pull G).dimSig z.1.1) ((q.pullback _).dim z) =
      Fin.snoc (α := fun _ => Fin 2) (U.dimSig (q.proj z.1.2)) (q.dim z.1.2)
    rw [dimSig_pull U G z.1.1, show (q.pullback _).dim z = q.dim z.1.2 from
      q.dim_eq_fibre ⟨z.1.2, z.2.symm⟩, z.2]

end STower

/-- The bottom signature entry of a corner level: regular for the open corner, singular for the
half-open ones. -/
def Corner.sig : Corner → Fin 2
  | .mid => 1
  | .lo => 0
  | .hi => 0

namespace Bundle

/-- **Top cells of the constant half-open bundle are singular.** -/
lemma dim_halfBundle_of_isTop {B : PartOrd.{u}} {d : Fin 2} {z : halfTot.{u} d B} (hz : IsTop z) :
    (halfBundle d B).dim z = 0 := by
  have h := (hz (halfPt d z.1.1 0)).2
  rw [HalfTruss.le_iff] at h
  rw [halfBundle_dim]
  rcases Fin.exists_fin_two.mp ⟨(halfTruss.{u} d).dim z.1.2, rfl⟩ with h' | h'
  · exact h'
  · exact absurd ⟨HalfTruss.dim_ofDim 0, h'⟩ h

/-- The constant half-open bundle is half-open. -/
lemma isHalfOpen_halfBundle {B : PartOrd.{u}} (d : Fin 2) : (halfBundle d B).IsHalfOpen d :=
  isHalfOpen_of_coarsenings (Hom.id _) Hom.isCoarsening_id (Hom.id _) Hom.isCoarsening_id

end Bundle

/-! ### Splitting off a bottom bundle along which the tower above is pulled back -/

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {n : ℕ}

/-- **Moving a pulled-back tower along a coarsening of bottom bundles**: if the tower `V` above `p`
coarsens to a pullback of `A` along the projection of `p`, then `V` over `p` coarsens to the
pullback of `A` over `p'`. -/
theorem nonempty_coarsening_cons_pull {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'}
    (c : Bundle.Hom p p') (hc : c.IsCoarsening) {V : LSTower E n C} {A : LSTower B n C}
    (g : Coarsening V (A.pull p.proj)) :
    Nonempty (Coarsening (V.cons p) ((A.pull p'.proj).cons p')) := by
  have hm : p'.proj.comp c.toFun = p.proj.comp OrderHom.id :=
    OrderHom.ext _ _ (funext c.proj_toFun)
  obtain ⟨f, hf, he⟩ := ((STower.isCoarseningOver_id_iff.2 g.isCoarsening).comp
    (STower.isCoarseningOver_pullMap A.tower p.proj)).lift p'.proj c.toFun hm
  refine ⟨⟨f, STower.isCoarsening_cons_iff.2 ⟨c, hc, hf⟩, ?_⟩⟩
  refine (comp_label_eq
    (F₁ := f.monotone.functor ⋙ (STower.pullMap A.tower p'.proj).monotone.functor)
    (F₂ := g.toFun.monotone.functor ⋙ (STower.pullMap A.tower p.proj).monotone.functor)
    (fun x => DFunLike.congr_fun he x) A.label).trans ?_
  exact g.label

/-- The converse direction of `nonempty_coarsening_cons_pull`. -/
theorem nonempty_coarsening_pull_cons {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'}
    (c : Bundle.Hom p' p) (hc : c.IsCoarsening) {V : LSTower E n C} {A : LSTower B n C}
    (g : Coarsening (A.pull p.proj) V) :
    Nonempty (Coarsening ((A.pull p'.proj).cons p') (V.cons p)) := by
  have hm : p.proj.comp c.toFun = p'.proj := OrderHom.ext _ _ (funext c.proj_toFun)
  obtain ⟨f, hf, he⟩ := (STower.isCoarseningOver_pullMap A.tower p'.proj).lift p.proj c.toFun hm
  refine ⟨⟨g.toFun.comp f, STower.isCoarsening_cons_iff.2 ⟨c, hc,
    hf.comp (STower.isCoarseningOver_id_iff.2 g.isCoarsening)⟩, ?_⟩⟩
  let f' : (A.pull p'.proj).top →o (A.pull p.proj).top := f
  have e₁ : f'.monotone.functor ⋙ (g.toFun.monotone.functor ⋙ V.label) =
      f'.monotone.functor ⋙ (A.pull p.proj).label := by rw [g.label]
  refine e₁.trans ?_
  exact comp_label_eq
    (F₁ := f.monotone.functor ⋙ (STower.pullMap A.tower p.proj).monotone.functor)
    (F₂ := (STower.pullMap A.tower p'.proj).monotone.functor)
    (fun x => DFunLike.congr_fun he x) A.label

/-- Two coarsenings in opposite directions make an isomorphism (rigidity). -/
lemma exists_isIso_of_nonempty {A D : LSTower B n C} (h : Nonempty (Coarsening A D))
    (h' : Nonempty (Coarsening D A)) : ∃ c : Coarsening A D, c.IsIso := by
  obtain ⟨c⟩ := h
  obtain ⟨d⟩ := h'
  exact ⟨c, Coarsening.isIso_of_comp_eq_id (d := d) (Coarsening.eq_id _)⟩

/-- **Bottom bundles that coarsen to each other** can be exchanged under a pulled-back tower. -/
theorem exists_isIso_cons_pull {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'}
    (c : Bundle.Hom p p') (hc : c.IsCoarsening) (c' : Bundle.Hom p' p) (hc' : c'.IsCoarsening)
    {V : LSTower E n C} {A : LSTower B n C} (hV : ∃ g : Coarsening V (A.pull p.proj), g.IsIso) :
    ∃ g : Coarsening (V.cons p) ((A.pull p'.proj).cons p'), g.IsIso := by
  obtain ⟨g, g', -, -⟩ := hV
  exact exists_isIso_of_nonempty (nonempty_coarsening_cons_pull c hc g)
    (nonempty_coarsening_pull_cons c' hc' g')

/-- **The converse of `exists_isIso_cons_pull`**: an isomorphism `V.cons p ≅ (A.pull p'.proj).cons p'`
gives coarsenings of the bottom bundles in both directions, and makes `V` the pullback of `A`
along the projection of `p`. -/
theorem exists_isIso_pull_of_isIso_cons {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'}
    {V : LSTower E n C} {A : LSTower B n C}
    (h : ∃ g : Coarsening (V.cons p) ((A.pull p'.proj).cons p'), g.IsIso) :
    (∃ c : Bundle.Hom p p', c.IsCoarsening) ∧ (∃ c : Bundle.Hom p' p, c.IsCoarsening) ∧
      ∃ g : Coarsening V (A.pull p.proj), g.IsIso := by
  obtain ⟨G, G', -, -⟩ := h
  obtain ⟨c, hc, hf⟩ := STower.isCoarsening_cons_iff.1 G.isCoarsening
  obtain ⟨c', hc', hf'⟩ := STower.isCoarsening_cons_iff.1 G'.isCoarsening
  refine ⟨⟨c, hc⟩, ⟨c', hc'⟩, exists_isIso_of_nonempty ?_ ?_⟩
  · have hm : p.proj.comp OrderHom.id = p'.proj.comp c.toFun :=
      OrderHom.ext _ _ (funext fun e => (c.proj_toFun e).symm)
    obtain ⟨f, hf₁, he⟩ := (hf.comp (STower.isCoarseningOver_pullMap A.tower p'.proj)).lift
      p.proj OrderHom.id hm
    refine ⟨⟨f, STower.isCoarseningOver_id_iff.1 hf₁, ?_⟩⟩
    refine (comp_label_eq
      (F₁ := f.monotone.functor ⋙ (STower.pullMap A.tower p.proj).monotone.functor)
      (F₂ := G.toFun.monotone.functor ⋙ (STower.pullMap A.tower p'.proj).monotone.functor)
      (fun x => DFunLike.congr_fun he x) A.label).trans ?_
    exact G.label
  · have hm : p'.proj.comp c.toFun = p.proj := OrderHom.ext _ _ (funext c.proj_toFun)
    obtain ⟨f, hf₁, he⟩ := (STower.isCoarseningOver_pullMap A.tower p.proj).lift p'.proj c.toFun hm
    have hid : c'.toFun.comp c.toFun = OrderHom.id :=
      OrderHom.ext _ _ (funext (Bundle.Hom.apply_eq_of_isCoarsening (hc.comp hc')))
    have h₂ := hf₁.comp hf'
    rw [hid] at h₂
    refine ⟨⟨G'.toFun.comp f, STower.isCoarseningOver_id_iff.1 h₂, ?_⟩⟩
    let f' : (A.pull p.proj).top →o ((A.pull p'.proj).cons p').top := f
    have e₁ : f'.monotone.functor ⋙ (G'.toFun.monotone.functor ⋙ (V.cons p).label) =
        f'.monotone.functor ⋙ ((A.pull p'.proj).cons p').label := by rw [G'.label]
    refine e₁.trans ?_
    exact comp_label_eq
      (F₁ := f.monotone.functor ⋙ (STower.pullMap A.tower p'.proj).monotone.functor)
      (F₂ := (STower.pullMap A.tower p.proj).monotone.functor)
      (fun x => DFunLike.congr_fun he x) A.label

/-- Coarsenings under a common bottom bundle keep isomorphisms. -/
lemma Coarsening.IsIso.cons' {E : PartOrd.{u}} (p : Bundle B E) {A D : LSTower E n C}
    {c : Coarsening A D} (hc : c.IsIso) : (c.cons p).IsIso := by
  obtain ⟨d, -, -⟩ := hc
  exact Coarsening.isIso_of_comp_eq_id (d := d.cons p) (Coarsening.eq_id _)

/-! ### Corner levels -/

/-- The bottom bundle of a positive-height tower. -/
abbrev botBundle (S : LSTower B (n + 1) C) : Bundle B S.tower.uncons.1 := S.tower.uncons.2.1

/-- The labelled tower above the bottom bundle. -/
def above (S : LSTower B (n + 1) C) : LSTower S.tower.uncons.1 n C :=
  ⟨S.top, S.tower.uncons.2.2, S.label⟩

/-- A positive-height tower is its upper tower over its bottom bundle. -/
theorem exists_isIso_cons_upper (S : LSTower B (n + 1) C) :
    ∃ g : Coarsening S (S.above.cons S.botBundle), g.IsIso := by
  have hS : STower.cons S.botBundle S.tower.uncons.2.2 = S.tower := STower.cons_uncons _
  let i : Coarsening S (S.above.cons S.botBundle) :=
    ⟨OrderHom.id, by rw [show (S.above.cons S.botBundle).tower = S.tower from hS]; exact .id _, rfl⟩
  let i' : Coarsening (S.above.cons S.botBundle) S :=
    ⟨OrderHom.id, by rw [show (S.above.cons S.botBundle).tower = S.tower from hS]; exact .id _, rfl⟩
  exact ⟨i, Coarsening.isIso_of_comp_eq_id (d := i') (Coarsening.eq_id _)⟩

/-- **Corner bundles** (MD Term. 2.2.14): the unit bundle for the open corner, the half-open
bundles `s r` and `r s` for `-` and `+`. -/
def _root_.FCT.Truss.Bundle.IsCorner {E : Type u} [PartialOrder E] (p : Bundle B E) : Corner → Prop
  | .mid => p.IsPointRegular
  | .lo => p.IsHalfOpen 0
  | .hi => p.IsHalfOpen 1

/-- **Splitting off one corner level.**  If the bottom bundle of `V.cons p` is a corner bundle of
type `c` and the tower `V` above it is pulled back from the base along the projection of `p`
(*constant along the corner*), then `V.cons p` is `𝕋^c × A`. -/
theorem exists_isIso_cornerCons {E : PartOrd.{u}} {p : Bundle B E} {c : Corner} (hp : p.IsCorner c)
    {V : LSTower E n C} {A : LSTower B n C} (hV : ∃ g : Coarsening V (A.pull p.proj), g.IsIso) :
    ∃ g : Coarsening (V.cons p) (cornerCons c A), g.IsIso := by
  cases c with
  | mid =>
    obtain ⟨g, hg⟩ := exists_isIso_cons_pull (Bundle.toUnit p) (Bundle.isCoarsening_toUnit p)
      (Bundle.IsPointRegular.ofUnit hp) (Bundle.IsPointRegular.isCoarsening_ofUnit hp) hV
    obtain ⟨k, hk⟩ := exists_pullId A
    exact ⟨g.comp (k.cons _), hg.comp (Coarsening.IsIso.cons' _ hk)⟩
  | lo =>
    exact exists_isIso_cons_pull (Bundle.IsHalfOpen.toHalf hp)
      (Bundle.IsHalfOpen.isCoarsening_toHalf hp) (Bundle.IsHalfOpen.ofHalf hp)
      (Bundle.IsHalfOpen.isCoarsening_ofHalf hp) hV
  | hi =>
    exact exists_isIso_cons_pull (Bundle.IsHalfOpen.toHalf hp)
      (Bundle.IsHalfOpen.isCoarsening_toHalf hp) (Bundle.IsHalfOpen.ofHalf hp)
      (Bundle.IsHalfOpen.isCoarsening_ofHalf hp) hV

/-- Corner levels keep isomorphisms. -/
theorem exists_isIso_cornerCons_of_isIso (c : Corner) {A A' : LSTower B n C} {g : Coarsening A A'}
    (hg : g.IsIso) : ∃ g' : Coarsening (cornerCons c A) (cornerCons c A'), g'.IsIso := by
  obtain ⟨g₁, -, -⟩ := id hg
  cases c with
  | mid => exact ⟨g.cons _, Coarsening.IsIso.cons' _ hg⟩
  | lo =>
    obtain ⟨h, -⟩ := g.exists_pull (halfProj 0 B)
    obtain ⟨h', -⟩ := g₁.exists_pull (halfProj 0 B)
    exact exists_isIso_of_nonempty ⟨h.cons _⟩ ⟨h'.cons _⟩
  | hi =>
    obtain ⟨h, -⟩ := g.exists_pull (halfProj 1 B)
    obtain ⟨h', -⟩ := g₁.exists_pull (halfProj 1 B)
    exact exists_isIso_of_nonempty ⟨h.cons _⟩ ⟨h'.cons _⟩

/-- The identification of a point-regular bottom bundle with the unit bundle is an
isomorphism. -/
lemma isIso_toUnitCons {E : PartOrd.{u}} {p : Bundle B E} (hp : p.IsPointRegular)
    (A : LSTower E (n + 1) C) : (toUnitCons hp A).IsIso :=
  Coarsening.isIso_of_comp_eq_id (d := ofUnitCons hp A) (Coarsening.eq_id _)

/-- **The bottom signature entry of a top cell of `𝕋^c × A`** is `c.sig`. -/
theorem dimSig_cornerCons_zero (c : Corner) (A : LSTower B n C) {y : (cornerCons c A).top}
    (hy : IsTop y) : (cornerCons c A).tower.dimSig y 0 = c.sig := by
  cases c with
  | mid =>
    have := STower.dimSig_cons (Bundle.unit B) A.tower (y : A.top)
    exact (congrFun this 0).trans rfl
  | lo =>
    have := STower.dimSig_cons (halfBundle 0 B) (A.tower.pull (halfProj 0 B))
      (y : STower.pullTop A.tower (halfProj 0 B))
    exact (congrFun this 0).trans (Bundle.dim_halfBundle_of_isTop (STower.isTop_proj _ hy))
  | hi =>
    have := STower.dimSig_cons (halfBundle 1 B) (A.tower.pull (halfProj 1 B))
      (y : STower.pullTop A.tower (halfProj 1 B))
    exact (congrFun this 0).trans (Bundle.dim_halfBundle_of_isTop (STower.isTop_proj _ hy))

/-- Above the bottom entry, `𝕋^c × A` has the signature of `A`. -/
theorem dimSig_cornerCons_succ (c : Corner) (A : LSTower B n C) (y : (cornerCons c A).top)
    (i : Fin n) : ∃ y' : A.top, (cornerCons c A).tower.dimSig y i.succ = A.tower.dimSig y' i := by
  cases c with
  | mid =>
    refine ⟨y, ?_⟩
    have := STower.dimSig_cons (Bundle.unit B) A.tower (y : A.top)
    exact (congrFun this i.succ).trans (Fin.cons_succ _ _ _)
  | lo =>
    refine ⟨STower.pullMap A.tower (halfProj 0 B) y, ?_⟩
    have := STower.dimSig_cons (halfBundle 0 B) (A.tower.pull (halfProj 0 B))
      (y : STower.pullTop A.tower (halfProj 0 B))
    refine ((congrFun this i.succ).trans (Fin.cons_succ _ _ _)).trans ?_
    exact congrFun (STower.dimSig_pull A.tower (halfProj 0 B) _) i
  | hi =>
    refine ⟨STower.pullMap A.tower (halfProj 1 B) y, ?_⟩
    have := STower.dimSig_cons (halfBundle 1 B) (A.tower.pull (halfProj 1 B))
      (y : STower.pullTop A.tower (halfProj 1 B))
    refine ((congrFun this i.succ).trans (Fin.cons_succ _ _ _)).trans ?_
    exact congrFun (STower.dimSig_pull A.tower (halfProj 1 B) _) i

/-! ### Constancy -/

/-- **Constant families are pulled back from every base**: a tower isomorphic to a constant
family (Wei `IsIdentity`, `LSTower.IsConst`) is the pullback along any `G` of a constant family. -/
theorem IsConst.exists_isIso_pull {E : PartOrd.{u}} {V : LSTower E n C} (hV : V.IsConst)
    (G : E →o B) : ∃ (A : LSTower B n C) (g : Coarsening V (A.pull G)), g.IsIso := by
  obtain ⟨F, c, hc⟩ := hV
  obtain ⟨k, hk⟩ := exists_pullComp F (toPoint B) G
  have e : (toPoint B).comp G = toPoint E := OrderHom.ext _ _ (funext fun _ => rfl)
  obtain ⟨c', hc'⟩ := (exists_isIso_congr (congrArg F.pull e)).2 ⟨c, hc⟩
  obtain ⟨k', hk'⟩ := hk.exists_inv
  exact ⟨F.const B, c'.comp k', hc'.comp hk'⟩

/-! ### Splitting off corners -/

variable {m : ℕ}

/-- **`S` splits off the corner `𝕋^σ` level by level, with `U` on top.**  At an open corner level
the bottom bundle is point-regular (and the tower above is rebased onto the base, as in
`exists_isIso_shift`); at a half-open corner level the bottom bundle is half-open of the right
type and the tower above is *constant along it*: pulled back from the base along its
projection.  Unlike the open case, this constancy is not implied by the signature of a top cell. -/
def CornerSplits (U : LSTower B (m + 1) C) :
    (k : ℕ) → (Fin k → Corner) → LSTower B (m + k + 1) C → Prop
  | 0, _, S => ∃ g : Coarsening S U, g.IsIso
  | k + 1, σ, S =>
    (σ 0 = .mid ∧ ∃ hp : S.botBundle.IsPointRegular,
        CornerSplits U k (Fin.tail σ) (S.above.rebase hp.orderIso)) ∨
    (σ 0 ≠ .mid ∧ S.botBundle.IsCorner (σ 0) ∧ ∃ A : LSTower B (m + k + 1) C,
        (∃ g : Coarsening S.above (A.pull S.botBundle.proj), g.IsIso) ∧
          CornerSplits U k (Fin.tail σ) A)

/-- **Splitting off corners** (the analogue of `exists_isIso_shift` for corners): a tower that
splits off `𝕋^σ` level by level with `U` on top is isomorphic to `𝕋^σ × U`. -/
theorem CornerSplits.exists_isIso {U : LSTower B (m + 1) C} :
    (k : ℕ) → (σ : Fin k → Corner) → (S : LSTower B (m + k + 1) C) → CornerSplits U k σ S →
      ∃ g : Coarsening S (U.cornerShift k σ), g.IsIso
  | 0, _, _, h => h
  | k + 1, σ, S, .inl ⟨h0, hp, h⟩ => by
    obtain ⟨g, hg⟩ := CornerSplits.exists_isIso k (Fin.tail σ) _ h
    obtain ⟨i, hi⟩ := exists_isIso_cons_upper S
    have e : U.cornerShift (k + 1) σ = cornerCons .mid (U.cornerShift k (Fin.tail σ)) := by
      change cornerCons (σ 0) _ = _
      rw [h0]
    rw [exists_isIso_congr e]
    exact ⟨(i.comp (toUnitCons hp S.above)).comp (g.cons _),
      (hi.comp (isIso_toUnitCons hp S.above)).comp (Coarsening.IsIso.cons' _ hg)⟩
  | k + 1, σ, S, .inr ⟨_, hp, A, hA, h⟩ => by
    obtain ⟨g, hg⟩ := CornerSplits.exists_isIso k (Fin.tail σ) _ h
    obtain ⟨i, hi⟩ := exists_isIso_cons_upper S
    obtain ⟨j, hj⟩ := exists_isIso_cornerCons hp hA
    obtain ⟨l, hl⟩ := exists_isIso_cornerCons_of_isIso (σ 0) hg
    exact ⟨(i.comp j).comp l, (hi.comp hj).comp hl⟩

/-- **The converse**: a tower isomorphic to `𝕋^σ × U` splits off `𝕋^σ` level by level. -/
theorem cornerSplits_of_isIso {U : LSTower B (m + 1) C} :
    (k : ℕ) → (σ : Fin k → Corner) → (S : LSTower B (m + k + 1) C) →
      (∃ g : Coarsening S (U.cornerShift k σ), g.IsIso) → CornerSplits U k σ S
  | 0, _, _, h => h
  | k + 1, σ, S, h => by
    obtain ⟨i, hi⟩ := exists_isIso_cons_upper S
    obtain ⟨i', hi'⟩ := hi.exists_inv
    obtain ⟨g, hg⟩ := h
    have hG : ∃ G : Coarsening (S.above.cons S.botBundle)
        (cornerCons (σ 0) (U.cornerShift k (Fin.tail σ))), G.IsIso := ⟨i'.comp g, hi'.comp hg⟩
    have ih := cornerSplits_of_isIso (U := U) k (Fin.tail σ)
    cases hσ : σ 0 with
    | mid =>
      rw [hσ] at hG
      obtain ⟨G, G', -, -⟩ := hG
      obtain ⟨c, hc⟩ := STower.IsCoarsening.bottom G'.isCoarsening
      have hp : S.botBundle.IsPointRegular := hc.isPointRegular (Bundle.isPointRegular_unit B)
      exact .inl ⟨hσ, hp, ih _ (exists_isIso_of_nonempty
        ⟨Coarsening.ofCons _ ((ofUnitCons hp S.above).comp G)⟩
        ⟨Coarsening.ofCons _ (G'.comp (toUnitCons hp S.above))⟩)⟩
    | lo =>
      rw [hσ] at hG
      obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩, hV⟩ := exists_isIso_pull_of_isIso_cons hG
      refine .inr ⟨by rw [hσ]; decide, ?_, _, hV, ih _ ⟨_, Coarsening.isIso_id _⟩⟩
      rw [hσ]
      exact Bundle.isHalfOpen_of_coarsenings c hc c' hc'
    | hi =>
      rw [hσ] at hG
      obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩, hV⟩ := exists_isIso_pull_of_isIso_cons hG
      refine .inr ⟨by rw [hσ]; decide, ?_, _, hV, ih _ ⟨_, Coarsening.isIso_id _⟩⟩
      rw [hσ]
      exact Bundle.isHalfOpen_of_coarsenings c hc c' hc'

/-- **Splitting off corners**: `S ≅ 𝕋^σ × U` iff `S` splits off `𝕋^σ` level by level, the
analogue of `exists_isIso_shift` (open corner levels are point-regular) together with constancy
along the half-open levels. -/
theorem cornerSplits_iff {U : LSTower B (m + 1) C} {k : ℕ} {σ : Fin k → Corner}
    {S : LSTower B (m + k + 1) C} :
    CornerSplits U k σ S ↔ ∃ g : Coarsening S (U.cornerShift k σ), g.IsIso :=
  ⟨CornerSplits.exists_isIso k σ S, cornerSplits_of_isIso k σ S⟩

/-- **A corner criterion**: a tower splitting off `𝕋^σ` with a stratified open cone on top is a
corner cone (MD Defn. 2.2.15). -/
theorem CornerSplits.isCornerCone {U : LSTower B (m + 1) C} (hU : U.IsStratOpenCone) {k : ℕ}
    {σ : Fin k → Corner} {S : LSTower B (m + k + 1) C} (h : CornerSplits U k σ S) :
    S.IsCornerCone :=
  .inr ⟨m, k, rfl, σ, U, hU, h.exists_isIso k σ S⟩

end LSTower

end FCT.Truss
