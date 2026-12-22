module

public import FCT.Tangle.TorusCriticalLinks
public import FCT.Tangle.TorusBirthCMD
public import FCT.Tangle.ConeNormal
public import FCT.Geometry.TangleLinks

/-!
# Link transport on models; the birth and the death are tangles (Wei's thesis Ex 4.33)

* `TotalModel.TabLink mk p r s`: the lower link of a position `p` of a table, with the positions
  marked by `mk`, is a standard `(r, s)` sphere pair.  It depends only on the table.
* `standardSpherePair_iio_iff_of_orderIso`: lower link pairs depend only on the poset below the
  cell (with its marks); `TotalModel.tabLink_iff_of_model` reads them on a model, and
  `TotalModel.tabLink_of_iso` transports them along a map of tables that is checked by `decide`
  to be an isomorphism of lower links.
* `STower.link_completion_iff`: for a fibrewise open tower, the lower link pair of an old cell in
  the completion is its lower link pair in the tower.
* **`TotalModel.isTangle_of_tabLinks`**: a CMD with a model on which every marked position has a
  standard lower link of the right dimensions is a tangle (Wei Prop 3.12, via `isTangle_of_links`).
* **`Torus.isTangle_birth`**, **`isTangle_death`**, and so `isSingularity_birth`,
  `isSingularity_death`.  The marked cells of the birth and the death other than the apex have
  the lower links of the marked point of `mi 1` or of the apex of the cup.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry FCT.Truss.STower.Completion

namespace FCT.Truss

section Iio

variable {P P' : Type*} [PartialOrder P] [PartialOrder P'] [Finite P] [Finite P']

/-- **Lower link pairs depend only on the cells below** (with their marks). -/
theorem standardSpherePair_iio_iff_of_orderIso {x : P} {x' : P'} (e : Set.Iio x ≃o Set.Iio x')
    {K : Set P} {K' : Set P'} (hK : ∀ s : Set.Iio x, s.1 ∈ K ↔ (e s).1 ∈ K') {r s : ℕ} :
    StandardSpherePair (spanned (Iio x)) (spanned (K ∩ Iio x)) r s ↔
      StandardSpherePair (spanned (Iio x')) (spanned (K' ∩ Iio x')) r s := by
  classical
  let := Fintype.ofFinite P
  let := Fintype.ofFinite P'
  let := Fintype.ofFinite (Set.Iio x)
  let ι : Set.Iio x ↪o P := OrderEmbedding.subtype _
  let ι' : Set.Iio x ↪o P' := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have h1 : Iio x = range ι := (Subtype.range_coe).symm
  have h2 : Iio x' = range ι' := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, by simp [ι']⟩
    · rintro ⟨s, rfl⟩
      exact (e s).2
  rw [h1, h2]
  refine standardSpherePair_spanned_range_iff _ _ ?_
  ext s
  exact hK s

end Iio

namespace STower

variable {B : PartOrd.{0}} [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{0}}

omit [Subsingleton B] in
/-- **Lower links in the completion are lower links in the tower**, for a fibrewise open tower. -/
theorem link_completion_iff (T : STower B n F) (hT : T.IsFibOpen) (Q : Set F) (x : F) {r s : ℕ} :
    StandardSpherePair (spanned (Iio (T.completion.incl x)))
        (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x))) r s ↔
      StandardSpherePair (spanned (Iio x)) (spanned (Q ∩ Iio x)) r s := by
  classical
  have := T.finite_top
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  let := Fintype.ofFinite F
  let := Fintype.ofFinite (Set.Iio x)
  let ι' : Set.Iio x ↪o F := OrderEmbedding.subtype _
  have h1 : range (T.inclBelow x) = Iio (T.completion.incl x) :=
    Set.ext fun p => T.mem_range_inclBelow_iff hT x p
  have h2 : range ι' = Iio x := Subtype.range_coe
  have key := standardSpherePair_spanned_range_iff (T.inclBelow x) ι'
    (K := T.completion.incl '' Q) (K' := Q) (r := r) (s := s) (by
      ext s
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨w, hw, hws⟩
        obtain rfl := T.completion.incl_injective hws
        exact hw
      · intro hs
        exact ⟨s.1, hs, rfl⟩)
  rw [h1, h2] at key
  exact key

end STower

namespace TotalModel

variable {N N' : ℕ} {T T' : ℕ → ℕ → Bool} [Tab.IsPoset N T] [Tab.IsPoset N' T']

/-- **The lower link pair of a position of a table**, with the positions marked by `mk`. -/
def TabLink (mk : Tab N T → Bool) (p : Tab N T) (r s : ℕ) : Prop :=
  StandardSpherePair (spanned (Iio p)) (spanned ({a | mk a = true} ∩ Iio p)) r s

/-- **Lower link pairs read on a model.** -/
theorem tabLink_iff_of_model {P : Type*} [PartialOrder P] (M : TotalModel P N T)
    {Q : Set P} (mk : Tab N T → Bool) (hQ : ∀ a, a ∈ Q ↔ mk (M.orderIso a) = true) (x : P)
    {r s : ℕ} :
    StandardSpherePair (spanned (Iio x)) (spanned (Q ∩ Iio x)) r s ↔
      TabLink mk (M.orderIso x) r s := by
  have := Finite.of_equiv _ M.equiv.symm
  refine standardSpherePair_iio_iff_of_orderIso
    { toFun := fun a => ⟨M.orderIso a, M.orderIso.lt_iff_lt.2 a.2⟩
      invFun := fun b => ⟨M.orderIso.symm b, by
        change _ < x
        rw [← M.orderIso.lt_iff_lt, OrderIso.apply_symm_apply]; exact b.2⟩
      left_inv := fun a => Subtype.ext (M.orderIso.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (M.orderIso.apply_symm_apply b.1)
      map_rel_iff' := fun {a b} => M.orderIso.le_iff_le } fun a => hQ a.1

/-- **Lower link pairs transported along an isomorphism of tables**, checked by `decide`: a map
`g` of the positions below `p` onto those below `p'`, reflecting and preserving the order and the
marks. -/
theorem tabLink_of_iso {mk' : Tab N' T' → Bool} {p' : Tab N' T'} {r s : ℕ}
    (h : TabLink mk' p' r s) (mk : Tab N T → Bool) (p : Tab N T) (g : Tab N T → Tab N' T')
    (hg : ∀ a, a < p → g a < p') (hle : ∀ a, a < p → ∀ b, b < p → (a ≤ b ↔ g a ≤ g b))
    (hs : ∀ b, b < p' → ∃ a, a < p ∧ g a = b) (hm : ∀ a, a < p → mk a = mk' (g a)) :
    TabLink mk p r s := by
  classical
  let φ : Set.Iio p ↪o Set.Iio p' :=
    OrderEmbedding.ofMapLEIff (fun a => ⟨g a.1, hg a.1 a.2⟩) fun a b =>
      (hle a.1 a.2 b.1 b.2).symm
  have hφ : Function.Surjective φ := fun b => by
    obtain ⟨a, ha, hab⟩ := hs b.1 b.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  refine (standardSpherePair_iio_iff_of_orderIso (OrderIso.ofSurjective φ hφ) fun a => ?_).2 h
  change mk a.1 = true ↔ mk' (g a.1) = true
  rw [hm a.1 a.2]

/-- A map of tables from a list of positions. -/
def tabMap (l : List ℕ) [NeZero N'] (a : Tab N T) : Tab N' T' :=
  Tab.mk ⟨l.getD a.val 0 % N', Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N'))⟩

variable {B : PartOrd.{0}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **A CMD whose model has standard lower links at its marked positions is a tangle** (Wei
Prop 3.12, sufficiency).  The marks and the total dimensions of the cells are read off the model
by `mk` and `dm`. -/
theorem isTangle_of_tabLinks (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m) (M : TotalModel A.top N T) (mk : Tab N T → Bool)
    (hMe : ∀ a, A.label.obj a = mk (M.orderIso a)) (dm : Tab N T → ℕ)
    (hD : ∀ a, totalDim (A.tower.dimSig a) = dm (M.orderIso a))
    (h : ∀ p, mk p = true → dm p ≤ m ∧ TabLink mk p (n - dm p) (m - dm p)) :
    A.IsTangle m := by
  have := A.tower.finite_top
  refine A.isTangle_of_links hA hcmd fun x hx => ?_
  have hx' : mk (M.orderIso x) = true := (hMe x).symm.trans hx
  obtain ⟨hd, hl⟩ := h _ hx'
  rw [STower.completion_dimSig_incl, hD x]
  refine ⟨hd, (A.tower.link_completion_iff hA _ x).2 ?_⟩
  exact (tabLink_iff_of_model M mk (fun a => by
    change A.label.obj a = true ↔ _; rw [hMe a]) x).2 hl

end TotalModel

noncomputable section

namespace Torus

open Coord Zig LSTower TotalModel

/-! ### The reference links -/

/-- The marks of the once-marked interval: its odd positions. -/
def miMk (a : Tab 3 (miTab 1)) : Bool := a.val % 2 == 1

/-- The marks of the cup: odd positions in the marked interval. -/
def cupMk (a : Tab 9 (planarTab 1 (coneLen 0 1 2) coneSigma)) : Bool :=
  (Flat.dec (TotalModel.widths (coneLen 0 1 2)) 0 a.val 3).2 % 2 == 1

lemma mi_hMe : ∀ a, (miTower 1).label.obj a = miMk (miOneModel.orderIso a) := by
  rintro ⟨⟨⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  decide +kernel

lemma cup_hMe : ∀ a, cupTower.label.obj a = cupMk (cupModel9.orderIso a) := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

/-- **The `(1, 0)` link pair of the marked point of `mi 1`**, on its table. -/
theorem tabLink_mi_one : TabLink miMk (Tab.mk ⟨1, by decide⟩) 1 0 :=
  (tabLink_iff_of_model miOneModel miMk (fun a => by
    change _ = true ↔ _; rw [mi_hMe a]) _).1 standardSpherePair_mi_one

/-- **The `(2, 1)` link pair of the apex of the cup**, on its table. -/
theorem tabLink_cup : TabLink cupMk (Tab.mk ⟨2, by decide⟩) 2 1 := by
  have h := (tabLink_iff_of_model cupModel9 cupMk (Q := marked cupTower.label)
    (fun a => (cup_hMe a) ▸ Iff.rfl) cupApex).1 standardSpherePair_cup
  rwa [show cupModel9.orderIso cupApex = Tab.mk ⟨2, by decide⟩ from rfl] at h

/-! ### The birth -/

/-- The marks of the birth, on its table. -/
def birthMk (a : Tab 19 birthTab) : Bool := birthMarks.getD a.val false

/-- The total dimensions of the cells of the birth: their numbers of regular positions. -/
def birthDims : List ℕ := [3, 2, 1, 0, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3]

lemma birth_hMe : ∀ a, (slabTower birthDiagram).label.obj a = birthMk (birthModel.orderIso a) := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

lemma birth_hD : ∀ a, totalDim ((slabTower birthDiagram).tower.dimSig a) =
    birthDims.getD (birthModel.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-- **The birth is a `(2, 3)`-tangle** (Wei Ex 4.33). -/
theorem isTangle_birth : birth.IsTangle 2 := by
  refine isTangle_of_tabLinks (slabTower birthDiagram)
    (Boundary.isFibOpen_tower (slabBoundary _ _) birthDiagram) isCMDmn_birth birthModel birthMk
    birth_hMe (fun a => birthDims.getD a.val 0) birth_hD fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 3 ∨ p.val = 8 ∨ p.val = 11 ∨ p.val = 13 ∨ p.val = 16 := by
      revert p hp; decide
    rcases hp' with h | h | h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 19) h
    · have h := (tabLink_iff_of_model birthModel birthMk
        (Q := marked (slabTower birthDiagram).label) (fun a => (birth_hMe a) ▸ Iff.rfl)
        birthApex).1 standardSpherePair_birth
      rwa [show birthModel.orderIso birthApex = Tab.mk ⟨3, by decide⟩ from rfl] at h
    · exact tabLink_of_iso tabLink_cup _ _ (tabMap [0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 4, 5, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_cup _ _
        (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 1, 0, 3])
        (by decide) (by decide) (by decide) (by decide)

/-- **The birth is a singularity.** -/
theorem isSingularity_birth : birth.IsSingularity 2 := (isSingularity_birth_iff 2).2 isTangle_birth

/-! ### The death -/

/-- The marks of the death, on its table. -/
def deathMk (a : Tab 19 deathTab) : Bool := deathMarks.getD a.val false

/-- The total dimensions of the cells of the death. -/
def deathDims : List ℕ := [3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 1, 0, 1, 2, 3]

lemma death_hMe : ∀ a, (slabTower deathDiagram).label.obj a = deathMk (deathModel.orderIso a) := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

lemma death_hD : ∀ a, totalDim ((slabTower deathDiagram).tower.dimSig a) =
    deathDims.getD (deathModel.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-- **The death is a `(2, 3)`-tangle** (Wei Ex 4.33). -/
theorem isTangle_death : death.IsTangle 2 := by
  refine isTangle_of_tabLinks (slabTower deathDiagram)
    (Boundary.isFibOpen_tower (slabBoundary _ _) deathDiagram) isCMDmn_death deathModel deathMk
    death_hMe (fun a => deathDims.getD a.val 0) death_hD fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 15 ∨ p.val = 2 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 10 := by
      revert p hp; decide
    rcases hp' with h | h | h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 19) h
    · have h := (tabLink_iff_of_model deathModel deathMk
        (Q := marked (slabTower deathDiagram).label) (fun a => (death_hMe a) ▸ Iff.rfl)
        deathApex).1 standardSpherePair_death
      rwa [show deathModel.orderIso deathApex = Tab.mk ⟨15, by decide⟩ from rfl] at h
    · exact tabLink_of_iso tabLink_cup _ _ (tabMap [0, 1, 0, 3, 4, 5, 6, 7, 8])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_cup _ _ (tabMap [0, 0, 0, 0, 4, 5, 6, 7, 8, 1, 0, 3])
        (by decide) (by decide) (by decide) (by decide)

/-- **The death is a singularity.** -/
theorem isSingularity_death : death.IsSingularity 2 := (isSingularity_death_iff 2).2 isTangle_death

end Torus

end

end FCT.Truss
