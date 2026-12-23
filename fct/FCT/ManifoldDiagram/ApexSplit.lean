module

public import FCT.ManifoldDiagram.Marked
public import FCT.Tangle.TorusTangle
public import FCT.Tangle.ConeNormal
public import FCT.Tangle.TorusMovieTangle

/-!
# Giving the apex its own label: the cap and the cup as manifold diagrams

MD (arXiv:2208.13758, §3.1, refining tame tangles to manifold diagrams) refines a tangle by
putting its singular points in strata of their own.  We do this for a single greatest cell `t`:
`LSTower.splitAt` relabels in `WithTop P`, sending `t` to `⊤` and every other cell `x` to its old
label.

* `LSTower.isNormal_splitAt`: if the label of `t` is greatest, splitting keeps normality.
* `LSTower.coneCrit_splitAt_iff`: away from `t` the cone criterion is unchanged.
* `LSTower.coneCrit_splitAt_apex`: at `t` only transversality is left to check, and
  **`LSTower.coneCrit_splitAt_apex_of_sing`**: at an apex singular at every level of a normal tower
  the split tower is always conical, whatever the link (the nonstandard link pair check).
* `LSTower.LowerEmb.coneCrit_iff`: the cone criterion is local, preserved and reflected by
  labelled lower embeddings.
* **`LSTower.isCombMDiag_ccs_splitAt`**: let `A` be a fibrewise-open normal `(m, n)`-CMD over a
  point with a marked greatest cell `t`, and suppose every other marked cell has total dimension at
  least `m`.  Then the component splitting of `A.splitAt t` is a combinatorial manifold diagram (MD
  Defn. 2.2.10).
* **`LSTower.isCombMDiag_ccs_splitAt_one`**: for `m = 1`, it is enough that `t` is singular at
  every level.
* **`Torus.isCombMDiag_ccs_splitAt_planar_cap`**, **`Torus.isCombMDiag_ccs_splitAt_planar_cup`**:
  the cap and the cup, with the apex as its own stratum, are combinatorial manifold diagrams.  With
  `not_isCombMDiag_ccs_planar_cap` this shows that the apex label is exactly what was missing.
* **`Torus.not_isCombMDiag_ccs_birth`**, **`Torus.not_isCombMDiag_ccs_movie`**: the birth of the
  torus and the torus movie are Wei tangles that fail the cone criterion at the birth point for
  the Boolean labels.  For the torus, splitting off the critical points is not enough: the fold
  curves (marked cells of transverse dimension one) need strata of their own as well, as in MD's
  refinement of tangles by transversal strata.  This last point is not formalised here.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P]

/-- The cone criterion at `x` only depends on the labels of the cells below `x`. -/
theorem coneCrit_congr_of_le {T : PartOrd.{u}} {S : STower B n T} {L L' : T ⥤ P} (x : T)
    (h : ∀ y ≤ x, L.obj y = L'.obj y) :
    ConeCrit (⟨T, S, L⟩ : LSTower B n P) x ↔ ConeCrit (⟨T, S, L'⟩ : LSTower B n P) x := by
  have e : (OrderHom.iicVal x).monotone.functor ⋙ L =
      (OrderHom.iicVal x).monotone.functor ⋙ L' :=
    StratCoarsening.functor_ext fun y => h y.1 y.2
  let Φ : (PartOrd.of (Set.Iic x) ⥤ P) → Prop := fun F =>
    IsTransversal ((⟨_, S.localBraceOver x _ rfl, F⟩ : LSTower _ n P).nf.tgt.tower.dimSig
      ((⟨_, S.localBraceOver x _ rfl, F⟩ : LSTower _ n P).nf.map.toFun ⟨x, le_rfl⟩)) ∧
    OwnLabel (⟨_, S.localBraceOver x _ rfl, F⟩ : LSTower _ n P).nf ⟨x, le_rfl⟩
  exact iff_of_eq (congrArg Φ e)

/-- A cell that is its own stratum keeps its own label in every coarsening. -/
theorem IsOwnStratum.ownLabel {C : Type*} [Category C] {L : LSTower B n C} {t : L.top}
    (h : L.IsOwnStratum t) (R : Out L) : OwnLabel R t := fun y hy => by
  obtain ⟨s, rfl⟩ := R.map.surjective y
  rw [h s (by rw [← label_obj_eq R.map s, ← label_obj_eq R.map t, hy])]

/-! ### Splitting off a greatest cell -/

open Classical in
/-- The labels of `A` with `t` sent to `⊤`. -/
noncomputable def splitLabel (A : LSTower B n P) (t x : A.top) : WithTop P :=
  if x = t then ⊤ else (A.label.obj x : WithTop P)

lemma splitLabel_self (A : LSTower B n P) (t : A.top) : A.splitLabel t t = ⊤ := by
  simp [splitLabel]

lemma splitLabel_of_ne (A : LSTower B n P) {t x : A.top} (hx : x ≠ t) :
    A.splitLabel t x = (A.label.obj x : WithTop P) := by
  simp [splitLabel, hx]

lemma eq_of_splitLabel_eq_top (A : LSTower B n P) {t x : A.top} (hx : A.splitLabel t x = ⊤) :
    x = t := by
  by_contra h
  rw [A.splitLabel_of_ne h] at hx
  exact WithTop.coe_ne_top hx

lemma ne_of_le_of_ne {A : LSTower B n P} {t x y : A.top} (ht : IsTop t) (hy : y ≤ x)
    (hx : x ≠ t) : y ≠ t := by
  rintro rfl
  exact hx (le_antisymm (ht x) hy)

lemma splitLabel_mono (A : LSTower B n P) {t : A.top} (ht : IsTop t) :
    Monotone (A.splitLabel t) := by
  intro x y hxy
  by_cases hy : y = t
  · rw [hy, splitLabel_self]
    exact le_top
  · rw [A.splitLabel_of_ne hy, A.splitLabel_of_ne (ne_of_le_of_ne ht hxy hy)]
    exact WithTop.coe_le_coe.2 (A.label.map (homOfLE hxy)).le

/-- **The tower `A` with its greatest cell `t` given a label of its own** (`⊤ : WithTop P`). -/
noncomputable def splitAt (A : LSTower B n P) {t : A.top} (ht : IsTop t) :
    LSTower B n (WithTop P) :=
  ⟨A.top, A.tower, (A.splitLabel_mono ht).functor⟩

lemma splitAt_label_obj (A : LSTower B n P) {t : A.top} (ht : IsTop t) (x : A.top) :
    (A.splitAt ht).label.obj x = A.splitLabel t x := rfl

/-- Forgetting the new label: `⊤ ↦ p` for a greatest `p`. -/
def untopHom (p : P) (hp : ∀ q, q ≤ p) : WithTop P →o P where
  toFun q := WithTop.recTopCoe p id q
  monotone' := by
    intro a b h
    induction a using WithTop.recTopCoe with
    | top =>
      induction b using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe b => exact absurd h (WithTop.not_top_le_coe b)
    | coe a =>
      induction b using WithTop.recTopCoe with
      | top => exact hp a
      | coe b => exact WithTop.coe_le_coe.1 h

/-- **Splitting off a greatest cell whose label is greatest keeps normality**: forgetting the new
label gives back `A`. -/
theorem isNormal_splitAt {A : LSTower B n P} (hN : A.IsNormal) {t : A.top} (ht : IsTop t)
    (hp : ∀ q, q ≤ A.label.obj t) : (A.splitAt ht).IsNormal := by
  refine IsNormal.of_relabel (π := untopHom _ hp) ?_
  refine (isNormal_congr (T := A.top) (S := A.tower) (StratCoarsening.functor_ext fun x => ?_)).1 hN
  change A.label.obj x = untopHom _ hp (A.splitLabel t x)
  by_cases hx : x = t
  · rw [hx, splitLabel_self]; rfl
  · rw [A.splitLabel_of_ne hx]; rfl

/-- The inclusion `P → WithTop P`. -/
def coeHom : P →o WithTop P := ⟨WithTop.some, fun _ _ h => WithTop.coe_le_coe.2 h⟩

/-- **Away from the split cell the cone criterion is unchanged.** -/
theorem coneCrit_splitAt_iff (A : LSTower B n P) {t : A.top} (ht : IsTop t) {x : A.top}
    (hx : x ≠ t) : (A.splitAt ht).ConeCrit x ↔ A.ConeCrit x := by
  have h1 : (A.splitAt ht).ConeCrit x ↔ (A.relabel coeHom).ConeCrit x :=
    coneCrit_congr_of_le (T := A.top) (S := A.tower) x fun y hy =>
      A.splitLabel_of_ne (ne_of_le_of_ne ht hy hx)
  exact h1.trans (coneCrit_relabel_iff x fun a b h => WithTop.coe_injective h.label_eq.symm)

/-- **At the split cell only transversality is left.** -/
theorem coneCrit_splitAt_apex (A : LSTower B n P) {t : A.top} (ht : IsTop t)
    (h : IsTransversal ((A.splitAt ht).tdimSig t)) : (A.splitAt ht).ConeCrit t := by
  refine ⟨h, IsOwnStratum.ownLabel (fun y hy => Subtype.ext ?_) _⟩
  change A.splitLabel t y.1 = A.splitLabel t t at hy
  rw [splitLabel_self] at hy
  exact A.eq_of_splitLabel_eq_top hy

/-- **At a split apex singular at every level, the cone criterion does not see the link**: for
any normal tower whose greatest cell carries a greatest label, the split tower is conical at the
apex, whatever the cells below it.  So the cone on a nonstandard link pair (for instance a knotted
sphere pair, where Wei's flatness fails, `FCT.Geometry.not_locallyFlatAt_of_link`) passes MD's
conicality test at its apex. -/
theorem coneCrit_splitAt_apex_of_sing {A : LSTower B (n + 1) P} (hN : A.IsNormal) {t : A.top}
    (ht : IsTop t) (hp : ∀ q, q ≤ A.label.obj t) (hs : ∀ i, A.tower.dimSig t i = 0) :
    (A.splitAt ht).ConeCrit t := by
  refine A.coneCrit_splitAt_apex ht ?_
  rw [tdimSig_eq_of_isNormal _ (isNormal_splitAt hN ht hp) ht]
  exact (funext hs : A.tower.dimSig t = fun _ => 0) ▸ Torus.isTransversal_zero

/-- **A greatest cell singular at every level of a normal tower is not conical** if a cell with a
regular direction carries its label. -/
theorem not_coneCrit_of_isTop {C : Type*} [Category C] {A : LSTower B (n + 1) C} (hN : A.IsNormal)
    {t : A.top} (ht : IsTop t) (hs : ∀ i, A.tower.dimSig t i = 0) {y : A.top}
    (hl : A.label.obj y = A.label.obj t) (hd : 0 < totalDim (A.tower.dimSig y)) :
    ¬ A.ConeCrit t := fun h => by
  have := totalDim_mono (h.dimSig_le (ht y) hl)
  rw [tdimSig_eq_of_isNormal _ hN ht, show totalDim (A.tower.dimSig t) = 0 by
    simp [totalDim, hs]] at this
  omega

/-- The cone criterion read in the local brace over any name of the base point. -/
lemma coneCrit_iff_over {C : Type*} [Category C] (A : LSTower B n C) (x : A.top) (b : B)
    (hb : A.tower.proj x = b) :
    A.ConeCrit x ↔
      IsTransversal (A.tdimSig x) ∧ OwnLabel (A.localBraceOver x b hb).nf (A.apex x) := by
  subst hb; rfl

/-- **The cone criterion is local**: labelled lower embeddings preserve and reflect it. -/
theorem LowerEmb.coneCrit_iff {C : Type*} [Category C] {A A' : LSTower B n C} (q : LowerEmb A A')
    (x : A.top) : A'.ConeCrit (q.toFun x) ↔ A.ConeCrit x := by
  have hb' : A'.tower.proj (q.toFun x) = A.tower.proj x := q.proj_apply x
  set LD := A'.localBraceOver (q.toFun x) _ hb'
  let r : Coarsening (A.localBraceOver x _ rfl) LD := q.localBraceOver x _ rfl hb'
  let R : Out (A.localBraceOver x _ rfl) := ⟨LD.nf.tgt, r.comp LD.nf.map⟩
  have hR : IsTop R :=
    (isTop_iff_isNormal_tgt R).2 (isNormal_tgt_of_isTop (A := LD) LD.isTop_nf)
  rw [coneCrit_iff_over A' (q.toFun x) _ hb', coneCrit_iff_of_isTop A x hR, q.tdimSig_map,
    A.tdimSig_eq_of_isTop x rfl hR]
  exact Iff.rfl

/-! ### Boolean tangles with one singular apex -/

variable [Subsingleton B]

/-- **A CMD with a single singular apex becomes a combinatorial manifold diagram once the apex is
its own stratum.**  `A` is a fibrewise-open normal `(m, n)`-CMD over a point with a marked
greatest cell `t`, and every other marked cell has total dimension at least `m`. -/
theorem isCombMDiag_ccs_splitAt {m : ℕ} {A : LSTower B n Bool} (hO : A.tower.IsFibOpen)
    (hN : A.IsNormal) (hC : A.IsCMDmn m) {t : A.top} (ht : IsTop t) (hlt : A.label.obj t = true)
    (hreg : ∀ x, A.label.obj x = true → x ≠ t → m ≤ totalDim (A.tower.dimSig x)) :
    (A.splitAt ht).ccs.IsCombMDiag := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hC.1; omega⟩
  have hN' : (A.splitAt ht).IsNormal :=
    isNormal_splitAt hN ht fun q => hlt ▸ Bool.le_true q
  refine ((A.splitAt ht).isCombMDiag_ccs_iff hO hN').2 fun x => ?_
  by_cases hx : x = t
  · rw [hx]
    refine A.coneCrit_splitAt_apex ht ?_
    rw [tdimSig_eq_of_isNormal _ hN' ht]
    have := hC.2.1 t
    rwa [tdimSig_eq_of_isNormal _ hN ht] at this
  · rw [A.coneCrit_splitAt_iff ht hx]
    cases hlx : A.label.obj x with
    | false => exact A.coneCrit_of_unmarked hlx
    | true => exact coneCrit_of_isCMDmn hC (le_antisymm (hC.2.2 x hlx)
        ((hreg x hlx hx).trans (totalDim_mono (A.dimSig_le_tdimSig x))))

/-- **For `m = 1` a singular apex is enough**: every other cell has a regular direction. -/
theorem isCombMDiag_ccs_splitAt_one {A : LSTower B n Bool} (hO : A.tower.IsFibOpen)
    (hN : A.IsNormal) (hC : A.IsCMDmn 1) {t : A.top} (ht : IsTop t) (hlt : A.label.obj t = true)
    (hs : ∀ i, A.tower.dimSig t i = 0) : (A.splitAt ht).ccs.IsCombMDiag :=
  isCombMDiag_ccs_splitAt hO hN hC ht hlt fun x _ hx => by
    by_contra h
    exact hx (STower.eq_of_le_of_dimSig_eq_zero A.tower (ht x)
      (eq_zero_of_totalDim_eq_zero (by omega)) hs)

end LSTower

/-! ### The cap and the cup -/

namespace Torus

open Coord Zig LSTower

/-- The apex of the cap is marked. -/
theorem planar_cap_apex_marked : (planar capPiece).label.obj (planarApex 2 0) = true := by
  set y := capModel9.orderIso.symm (Tab.mk ⟨1, by decide⟩)
  have hy : capTower.label.obj y = true := by
    rw [cap_hMe, OrderIso.apply_symm_apply]; decide
  by_contra hx
  have := capTower.label_eq_false_of_le ((apex_planarCone 2 0).1 y) (Bool.eq_false_iff.2 hx)
  rw [hy] at this
  exact Bool.noConfusion this

/-- The apex of the cup is marked. -/
theorem planar_cup_apex_marked : (planar cupPiece).label.obj (planarApex 0 2) = true := by
  set y := cupModel9.orderIso.symm (Tab.mk ⟨5, by decide⟩)
  have hy : cupTower.label.obj y = true := by
    rw [cup_hMe, OrderIso.apply_symm_apply]; decide
  by_contra hx
  have := cupTower.label_eq_false_of_le ((apex_planarCone 0 2).1 y) (Bool.eq_false_iff.2 hx)
  rw [hy] at this
  exact Bool.noConfusion this

/-- **The cap with its apex as its own stratum is a combinatorial manifold diagram** (MD
Defn. 2.2.10). -/
theorem isCombMDiag_ccs_splitAt_planar_cap :
    ((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.IsCombMDiag :=
  isCombMDiag_ccs_splitAt_one (Boundary.isFibOpen_tower (intervals 2 0) capPiece)
    (isNormal_planarCone rfl rfl) isTangle_planar_cap.1 _ planar_cap_apex_marked
    (apex_planarCone 2 0).2

/-- **The cup with its apex as its own stratum is a combinatorial manifold diagram** (MD
Defn. 2.2.10). -/
theorem isCombMDiag_ccs_splitAt_planar_cup :
    ((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.IsCombMDiag :=
  isCombMDiag_ccs_splitAt_one (Boundary.isFibOpen_tower (intervals 0 2) cupPiece)
    (isNormal_planarCone rfl rfl) isTangle_planar_cup.1 _ planar_cup_apex_marked
    (apex_planarCone 0 2).2

/-! ### The birth of the torus -/

/-- The apex of the birth is marked. -/
theorem birth_apex_marked : birth.label.obj birthApex = true := by
  set y := birthModel.orderIso.symm (Tab.mk ⟨11, by decide⟩)
  have hy : (slabTower birthDiagram).label.obj y = true := by
    rw [birth_hMe, OrderIso.apply_symm_apply]; decide
  by_contra hx
  have := (slabTower birthDiagram).label_eq_false_of_le ((apex_slabCone emptySlice circle).1 y)
    (Bool.eq_false_iff.2 hx)
  rw [hy] at this
  exact Bool.noConfusion this

/-- **The birth of the torus is not conical at its apex** for the Boolean labels: a marked surface
cell lies in the stratum of the apex. -/
theorem not_coneCrit_birthApex : ¬ birth.ConeCrit birthApex := by
  set y := birthModel.orderIso.symm (Tab.mk ⟨11, by decide⟩)
  have hy : (slabTower birthDiagram).label.obj y = true := by
    rw [birth_hMe, OrderIso.apply_symm_apply]; decide
  have hd : 0 < totalDim ((slabTower birthDiagram).tower.dimSig y) := by
    rw [birth_hD, OrderIso.apply_symm_apply]; decide
  exact not_coneCrit_of_isTop isNormal_birth (apex_slabCone emptySlice circle).1
    (apex_slabCone emptySlice circle).2 (hy.trans birth_apex_marked.symm) hd

/-- **The birth of the torus is a Wei tangle whose Boolean component splitting is not a
combinatorial manifold diagram.** -/
theorem not_isCombMDiag_ccs_birth : birth.IsTangle 2 ∧ ¬ birth.ccs.IsCombMDiag :=
  ⟨isTangle_birth, fun h => not_coneCrit_birthApex ((isCombMDiag_ccs_iff _
    (Boundary.isFibOpen_tower (slabBoundary _ _) birthDiagram) isNormal_birth).1 h _)⟩

/-- **The torus movie is a Wei tangle that is not combinatorially conical at its birth point**,
for the Boolean labels: the birth lower-embeds into the movie, and the cone criterion is local.  So
the Boolean component splitting of the torus is not a combinatorial manifold diagram. -/
theorem not_isCombMDiag_ccs_movie : movie.IsTangle 2 ∧
    (∃ x : movie.top, movie.label.obj x = true ∧ ¬ movie.ConeCrit x) ∧
    ¬ movie.ccs.IsCombMDiag := by
  obtain ⟨q, -⟩ := exists_movie_cover
  let q₀ : LowerEmb birth movie := q 0
  let a : birth.top := birthApex
  have hx : ¬ movie.ConeCrit (q₀.toFun a) := fun h =>
    not_coneCrit_birthApex ((q₀.coneCrit_iff a).1 h)
  have hl : movie.label.obj (q₀.toFun a) = true :=
    (q₀.label_obj _).trans birth_apex_marked
  refine ⟨isTangle_movie, ⟨_, hl, hx⟩, fun h => hx ?_⟩
  exact (movie.coneCrit_ccs_iff _).1
    ((movie.ccs.isCombConicalAt_iff isFibOpen_movie _).1 (h.2.2.2 _))

end Torus

end FCT.Truss
