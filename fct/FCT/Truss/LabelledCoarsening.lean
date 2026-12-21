module

public import FCT.Truss.Coarsening

/-!
# Labelled coarsenings and the one-level normal form

A *labelled 1-truss* is a 1-truss `X` on `T` with a functor `L : T ⥤ C` out of its face poset.
A *labelled coarsening* `(X, L) → (Y, L')` is a coarsening `F` with `F ⋙ L' = L` strictly, as an
equality of functors (`docs/ReferenceResults.md` §4, item 5).  The *normal form* of `(X, L)` is the
coarsening that retains exactly the nontrivially labelled singular elements; it is terminal among
labelled coarsenings out of `(X, L)` (`docs/ReferenceResults.md` row CN4; PLAN B3).

Everything holds for **all** 1-trusses, open or closed.

## Main declarations

* `Hom.IsLabelled F L L'`: `F.faceFunctor ⋙ L' = L`; `Hom.IsLabelledCoarsening`.
* `IsIdLabelled L h`: the face arrow `h : a ≤ b` is labelled by an identity, i.e.
  `L.obj a = L.obj b` and `L.map h` is the corresponding `eqToHom` (Wei `NonTriv.lean`
  `IsIdLabelled`).
* `OneTrussStr.NonTriv X L`: the singular elements with an incoming face arrow not labelled by an
  identity (Wei §5.3, `NonTriv`).
* `Hom.nonTriv_subset_ret`: (i) a labelled regular map retains every nontrivially labelled
  singular element.
* `Hom.descend`, `Hom.isLabelled_descend`, `Hom.descend_unique`, `Hom.exists_isLabelled_iff`:
  (ii) **label descent** (Wei Prop. 2.23): a coarsening `F` with `NonTriv X L ⊆ ret F` admits a
  unique `L'` with `F ⋙ L' = L`.
* `Hom.IsNormalising`: terminality among labelled coarsenings (Wei `Terminality.lean`
  `IsNormalising`): for every labelled coarsening `r : X → W` there is a unique labelled
  coarsening `h : W → Y` with `h ∘ r = q`.
* `OneTrussStr.normalMap`, `OneTrussStr.normalLabel`, `OneTrussStr.normalMap_isNormalising`:
  (iii) the normal form exists (Wei Constr. 2.25 `normalise`).
* `Hom.isNormalising_iff`: **a labelled coarsening is normalising iff `ret q = NonTriv X L`**
  (Wei Cor. 2.24 `isNormalising_iff_ret_eq_nonTriv`).
* `OneTrussStr.isNormal_iff`: `(X, L)` is normal (its identity is normalising) iff every singular
  element is nontrivially labelled.

## Design

The terminality quantifier ranges over labelled coarsenings with target carrier in `Type u`, the
universe of `T`, as Wei's `IsNormalising` does; the normal form `RetQuot X (NonTriv X L)` lies
there.  Descent is proved by showing that `L` is constant, with identity arrows, on the fibres of
`F` (`Hom.obj_eq_of_map_eq`), and that every face relation of the target has a lift which is
unique when it is strict (`Hom.lift_unique`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v w u₁ v₁

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w}
  [PartialOrder U] {C : Type u₁} [Category.{v₁} C]

/-- The face arrow `h : a ≤ b` is **labelled by an identity**: `L.obj a = L.obj b` and `L.map h`
is the corresponding `eqToHom`. -/
def IsIdLabelled (L : T ⥤ C) {a b : T} (h : a ≤ b) : Prop :=
  ∃ e : L.obj a = L.obj b, L.map (homOfLE h) = eqToHom e

lemma isIdLabelled_refl (L : T ⥤ C) (a : T) : IsIdLabelled L (le_refl a) :=
  ⟨rfl, by rw [eqToHom_refl, show homOfLE (le_refl a) = 𝟙 a from Subsingleton.elim _ _,
    L.map_id]⟩

namespace OneTrussStr

variable {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-- The **nontrivially labelled** singular elements: those with an incoming face arrow that is
not labelled by an identity. -/
def NonTriv (X : OneTrussStr T) (L : T ⥤ C) : Set T :=
  {s | X.dim s = 0 ∧ ¬ ∀ r (h : r < s), IsIdLabelled L h.le}

/-- The face-order functor of a 1-truss map. -/
abbrev Hom.faceFunctor (F : Hom X Y) : T ⥤ S := F.face_mono.functor

/-- `F` carries the labelling `L` to `L'`, strictly: `F ⋙ L' = L`. -/
def Hom.IsLabelled (F : Hom X Y) (L : T ⥤ C) (L' : S ⥤ C) : Prop := F.faceFunctor ⋙ L' = L

/-- A **labelled coarsening** `(X, L) → (Y, L')`. -/
def Hom.IsLabelledCoarsening (F : Hom X Y) (L : T ⥤ C) (L' : S ⥤ C) : Prop :=
  F.IsCoarsening ∧ F.IsLabelled L L'

namespace Hom

/-- Face functors of maps compose. -/
lemma faceFunctor_comp_eq {F : Hom X Y} {H : Hom Y Z} {G : Hom X Z}
    (e : ∀ a, H.toFun (F.toFun a) = G.toFun a) :
    F.faceFunctor ⋙ H.faceFunctor = G.faceFunctor :=
  CategoryTheory.Functor.ext e (fun _ _ _ => Subsingleton.elim _ _)

lemma isLabelled_id (X : OneTrussStr T) (L : T ⥤ C) : (Hom.id X).IsLabelled L L := by
  have : (Hom.id X).faceFunctor = 𝟭 T :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  rw [IsLabelled, this, Functor.id_comp]

variable {F : Hom X Y} {L : T ⥤ C} {L' : S ⥤ C}

/-! ### (i) Labelled coarsenings retain the nontrivially labelled singulars -/

/-- **(i)** A labelled regular map retains every nontrivially labelled singular element. -/
theorem nonTriv_subset_ret (hF : F.IsRegular) (hL : F.IsLabelled L L') : X.NonTriv L ⊆ F.ret := by
  rintro s ⟨hs, hnt⟩
  by_contra hr
  apply hnt
  intro r h
  have e : F.toFun r = F.toFun s :=
    Y.eq_of_le_of_dim_eq_one (F.face_mono h.le) ((dim_map_eq_one_iff hF).2 hr)
  subst hL
  refine ⟨congrArg L'.obj e, ?_⟩
  change L'.map (F.faceFunctor.map (homOfLE h.le)) = _
  rw [show F.faceFunctor.map (homOfLE h.le) = eqToHom e from Subsingleton.elim _ _, eqToHom_map]

/-! ### Labels on fibres -/

/-- If `NonTriv X L ⊆ ret F`, a face arrow inside a fibre of `F` is labelled by an identity. -/
theorem isIdLabelled_of_map_eq (hF : F.IsRegular) (hN : X.NonTriv L ⊆ F.ret) {a b : T}
    (h : a ≤ b) (e : F.toFun a = F.toFun b) : IsIdLabelled L h := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact isIdLabelled_refl L a
  have hb : b ∉ F.ret := by
    rw [← dim_map_eq_one_iff hF, ← e]
    exact hF a (X.dim_of_lt hlt).1
  have : ¬ ¬ ∀ r (h : r < b), IsIdLabelled L h.le := fun hn =>
    hb (hN ⟨(X.dim_of_lt hlt).2, hn⟩)
  exact (not_not.1 this) a hlt

/-- If `NonTriv X L ⊆ ret F`, then `L` is constant on objects along each fibre of `F`. -/
theorem obj_eq_of_map_eq (hF : F.IsRegular) (hN : X.NonTriv L ⊆ F.ret) {a b : T}
    (e : F.toFun a = F.toFun b) : L.obj a = L.obj b := by
  have key : ∀ {a b : T}, X.FLE a b → F.toFun a = F.toFun b → L.obj a = L.obj b := by
    intro a b hab
    refine X.fLE_induction (b := b)
      (P := fun a => F.toFun a = F.toFun b → L.obj a = L.obj b) (fun _ => rfl) ?_ a hab
    intro a c hac hcb ih e
    have e' : F.toFun c = F.toFun a := map_eq_of_fLE_of_fLE e (X.fLE_of_fLT (X.fLT_of_fCov hac)) hcb
    rw [← ih (e'.trans e)]
    rcases (X.lt_or_gt_iff_fAdj a c).2 (Or.inl hac) with h | h
    · exact (isIdLabelled_of_map_eq hF hN h.le e'.symm).1
    · exact (isIdLabelled_of_map_eq hF hN h.le e').1.symm
  rcases le_total (α := X.Fr) a b with h | h
  · exact key h e
  · exact (key h e.symm).symm

/-- Two face arrows over the same face relation of the target have the same label, up to the
object identifications of `obj_eq_of_map_eq`. -/
theorem map_compat (hF : F.IsRegular) (hN : X.NonTriv L ⊆ F.ret) {a b a' b' : T} (hab : a ≤ b)
    (hab' : a' ≤ b') (ha : F.toFun a = F.toFun a') (hb : F.toFun b = F.toFun b') :
    eqToHom (obj_eq_of_map_eq hF hN ha).symm ≫ L.map (homOfLE hab) ≫
      eqToHom (obj_eq_of_map_eq hF hN hb) = L.map (homOfLE hab') := by
  by_cases hne : F.toFun a = F.toFun b
  · obtain ⟨_, h1⟩ := isIdLabelled_of_map_eq hF hN hab hne
    obtain ⟨_, h2⟩ := isIdLabelled_of_map_eq hF hN hab' (ha.symm.trans (hne.trans hb))
    rw [h1, h2, eqToHom_trans, eqToHom_trans]
  · have hlt : a < b := lt_of_le_of_ne hab fun h => hne (congrArg F.toFun h)
    have hlt' : a' < b' := lt_of_le_of_ne hab' fun h => hne (by rw [ha, hb, h])
    obtain ⟨rfl, rfl⟩ := lift_unique hF hlt hlt' ha hb hne
    simp

/-! ### (ii) Label descent -/

/-- The descended labelling on objects: the label of a chosen preimage. -/
noncomputable def descendObj (hF : F.IsCoarsening) (L : T ⥤ C) (y : S) : C :=
  L.obj (Function.surjInv hF.2 y)

section Descend

variable (hF : F.IsCoarsening) (hN : X.NonTriv L ⊆ F.ret)

/-- A chosen lift `a ≤ b` of a face relation `y ≤ y'` of the target. -/
noncomputable def liftPair {y y' : S} (h : y ≤ y') : T × T :=
  ((exists_lift_le hF h).choose, (exists_lift_le hF h).choose_spec.choose)

lemma liftPair_spec {y y' : S} (h : y ≤ y') :
    (liftPair hF h).1 ≤ (liftPair hF h).2 ∧ F.toFun (liftPair hF h).1 = y ∧
      F.toFun (liftPair hF h).2 = y' :=
  (exists_lift_le hF h).choose_spec.choose_spec

include hN in
lemma descendObj_eq {a : T} {y : S} (h : F.toFun a = y) : descendObj hF L y = L.obj a :=
  obj_eq_of_map_eq hF.1 hN ((Function.surjInv_eq hF.2 y).trans h.symm)

/-- The descended labelling on arrows: the label of a chosen lift. -/
noncomputable def descendMap {y y' : S} (f : y ⟶ y') : descendObj hF L y ⟶ descendObj hF L y' :=
  eqToHom (descendObj_eq hF hN (liftPair_spec hF f.le).2.1) ≫
    L.map (homOfLE (liftPair_spec hF f.le).1) ≫
      eqToHom (descendObj_eq hF hN (liftPair_spec hF f.le).2.2).symm

/-- The descended label of `y ⟶ y'` is the label of **any** lift `a ≤ b`. -/
lemma descendMap_eq {y y' : S} (f : y ⟶ y') {a b : T} (hab : a ≤ b) (ha : F.toFun a = y)
    (hb : F.toFun b = y') :
    descendMap hF hN f = eqToHom (descendObj_eq hF hN ha) ≫ L.map (homOfLE hab) ≫
      eqToHom (descendObj_eq hF hN hb).symm := by
  unfold descendMap
  rw [← map_compat hF.1 hN hab (liftPair_spec hF f.le).1
    (ha.trans (liftPair_spec hF f.le).2.1.symm) (hb.trans (liftPair_spec hF f.le).2.2.symm)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

lemma descendMap_id (y : S) : descendMap hF hN (𝟙 y) = 𝟙 _ := by
  rw [descendMap_eq hF hN (𝟙 y) (le_refl (Function.surjInv hF.2 y)) (Function.surjInv_eq _ _)
    (Function.surjInv_eq _ _),
    show homOfLE (le_refl (Function.surjInv hF.2 y)) = 𝟙 _ from Subsingleton.elim _ _, L.map_id]
  simp

/-- **(ii) Label descent.**  The labelling of `Y` descended from `L` along `F`. -/
noncomputable def descend : S ⥤ C where
  obj := descendObj hF L
  map := descendMap hF hN
  map_id := descendMap_id hF hN
  map_comp := by
    intro y y' y'' f g
    by_cases hyy : y = y'
    · subst hyy
      rw [Subsingleton.elim f (𝟙 _), descendMap_id, Category.id_comp, Category.id_comp]
    · obtain rfl : y' = y'' :=
        Y.eq_of_le_of_dim_eq_zero g.le (Y.dim_of_lt (lt_of_le_of_ne f.le hyy)).2
      rw [Subsingleton.elim g (𝟙 _), descendMap_id, Category.comp_id, Category.comp_id]

/-- **(ii)** The descended labelling satisfies `F ⋙ descend = L`. -/
theorem isLabelled_descend : F.IsLabelled L (descend hF hN) := by
  refine CategoryTheory.Functor.ext (fun a => descendObj_eq hF hN rfl) fun a b f => ?_
  change descendMap hF hN (F.faceFunctor.map f) = _
  rw [descendMap_eq hF hN _ f.le rfl rfl]
  rfl

end Descend

/-- **(ii) Uniqueness of descent.**  Along a coarsening there is at most one descended
labelling. -/
theorem descend_unique (hF : F.IsCoarsening) {L₁ L₂ : S ⥤ C} (h₁ : F.IsLabelled L L₁)
    (h₂ : F.IsLabelled L L₂) : L₁ = L₂ := by
  subst h₁
  refine CategoryTheory.Functor.ext (fun y => ?_) fun y y' f => ?_
  · obtain ⟨a, rfl⟩ := hF.2 y
    exact (Functor.congr_obj h₂ a).symm
  · obtain ⟨a, b, hab, rfl, rfl⟩ := exists_lift_le hF f.le
    rw [show f = F.faceFunctor.map (homOfLE hab) from Subsingleton.elim _ _]
    exact Functor.congr_hom h₂.symm (homOfLE hab)

/-- **Label descent** (Wei Prop. 2.23): a coarsening carries `L` to some labelling iff it retains
every nontrivially labelled singular element. -/
theorem exists_isLabelled_iff (hF : F.IsCoarsening) :
    (∃ L' : S ⥤ C, F.IsLabelled L L') ↔ X.NonTriv L ⊆ F.ret :=
  ⟨fun ⟨_, h⟩ => nonTriv_subset_ret hF.1 h, fun hN => ⟨descend hF hN, isLabelled_descend hF hN⟩⟩

theorem existsUnique_isLabelled (hF : F.IsCoarsening) (hN : X.NonTriv L ⊆ F.ret) :
    ∃! L' : S ⥤ C, F.IsLabelled L L' :=
  ⟨descend hF hN, isLabelled_descend hF hN, fun _ h => descend_unique hF h (isLabelled_descend hF hN)⟩

/-- If `h ∘ r = q` with `r`, `q` labelled and `r` a coarsening, then `h` is labelled. -/
theorem isLabelled_of_comp {D : Type w} [PartialOrder D] {W : OneTrussStr D} {LD : D ⥤ C}
    {r : Hom X W} {q : Hom X Y} {H : Hom W Y} (hr : r.IsLabelledCoarsening L LD)
    (hq : q.IsLabelled L L') (e : ∀ a, H.toFun (r.toFun a) = q.toFun a) : H.IsLabelled LD L' := by
  refine descend_unique hr.1 ?_ hr.2
  change (r.faceFunctor ⋙ H.faceFunctor) ⋙ L' = L
  rw [faceFunctor_comp_eq e]
  exact hq

/-! ### (iii) Terminality and the normal form -/

/-- A labelled coarsening `q : (X, L) → (Y, L')` is **normalising** if it is terminal: every
labelled coarsening `r : (X, L) → (W, L_W)` (with carrier in `Type u`) factors as `h ∘ r = q`
through a unique labelled coarsening `h`. -/
def IsNormalising (q : Hom X Y) (L : T ⥤ C) (L' : S ⥤ C) : Prop :=
  q.IsLabelledCoarsening L L' ∧
    ∀ (D : Type u) [PartialOrder D] (W : OneTrussStr D) (LD : D ⥤ C) (r : Hom X W),
      r.IsLabelledCoarsening L LD →
        ∃! H : Hom W Y, H.IsLabelledCoarsening LD L' ∧ ∀ a, H.toFun (r.toFun a) = q.toFun a

/-- A labelled coarsening retaining exactly the nontrivially labelled singulars is
normalising. -/
theorem isNormalising_of_ret_eq {q : Hom X Y} (hq : q.IsLabelledCoarsening L L')
    (h : q.ret = X.NonTriv L) : q.IsNormalising L L' := by
  refine ⟨hq, fun D _ W LD r hr => ?_⟩
  have hsub : q.ret ⊆ r.ret := h ▸ nonTriv_subset_ret hr.1.1 hr.2
  refine ⟨factor hr.1 hq.1.1 hsub,
    ⟨⟨factor_isCoarsening hr.1 hq.1 hsub,
      isLabelled_of_comp hr hq.2 (factor_apply hr.1 hq.1.1 hsub)⟩, factor_apply hr.1 hq.1.1 hsub⟩,
    fun H hH => factor_unique hr.1.2 hH.2 (factor_apply hr.1 hq.1.1 hsub)⟩

end Hom

variable (X) (L : T ⥤ C)

/-- The **normal form** map of `(X, L)`: the coarsening retaining exactly `NonTriv X L`. -/
noncomputable def normalMap : Hom X (X.retQuotStr (X.NonTriv L)) := X.retQuotMap _

lemma ret_normalMap : (X.normalMap L).ret = X.NonTriv L :=
  ret_retQuotMap_of_subset X _ fun _ hs => hs.1

lemma isCoarsening_normalMap : (X.normalMap L).IsCoarsening := isCoarsening_retQuotMap X _

/-- The labelling of the normal form, descended from `L`. -/
noncomputable def normalLabel : X.RetQuot (X.NonTriv L) ⥤ C :=
  Hom.descend (X.isCoarsening_normalMap L) (X.ret_normalMap L).ge

/-- **(iii) The normal form exists**: `normalMap` is a normalising labelled coarsening. -/
theorem normalMap_isNormalising : (X.normalMap L).IsNormalising L (X.normalLabel L) :=
  Hom.isNormalising_of_ret_eq
    ⟨X.isCoarsening_normalMap L, Hom.isLabelled_descend _ (X.ret_normalMap L).ge⟩
    (X.ret_normalMap L)

variable {X L}

/-- **Wei Cor. 2.24.**  A labelled coarsening is normalising iff it retains exactly the
nontrivially labelled singular elements. -/
theorem Hom.isNormalising_iff {q : Hom X Y} {L' : S ⥤ C} (hq : q.IsLabelledCoarsening L L') :
    q.IsNormalising L L' ↔ q.ret = X.NonTriv L := by
  refine ⟨fun h => ?_, Hom.isNormalising_of_ret_eq hq⟩
  obtain ⟨H, ⟨hH, he⟩, -⟩ := h.2 _ _ _ _ (X.normalMap_isNormalising L).1
  refine le_antisymm ?_ (Hom.nonTriv_subset_ret hq.1.1 hq.2)
  rw [← X.ret_normalMap L]
  exact Hom.ret_subset_of_comp hH.1.1 he

variable (X L)

/-- `(X, L)` is **normal** if its identity is normalising. -/
def IsNormal : Prop := (Hom.id X).IsNormalising L L

/-- `(X, L)` is normal iff every singular element is nontrivially labelled. -/
theorem isNormal_iff : X.IsNormal L ↔ X.NonTriv L = {s | X.dim s = 0} := by
  rw [IsNormal, Hom.isNormalising_iff ⟨Hom.isCoarsening_id X, Hom.isLabelled_id X L⟩, Hom.ret_id,
    eq_comm]

end OneTrussStr

/-! ### Checks: labels in the walking arrow `Fin 2` -/

section Checks

open Coord OneTrussStr

/-- A constant labelling has no nontrivially labelled singular element. -/
lemma nonTriv_constLabel {T : Type u} [PartialOrder T] (X : OneTrussStr T) (i : Fin 2) :
    X.NonTriv (constLabel i) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hs => hs.2 fun _ _ => ⟨rfl, Subsingleton.elim _ _⟩

/-- With constant labels, `collapseOpen : 𝕋(3, 1) → 𝕋(1, 1)` is the normal form. -/
example : collapseOpen.IsNormalising (constLabel 0) (constLabel 0) := by
  have hc : collapseOpen.IsCoarsening :=
    ⟨fun _ _ => rfl, fun y => ⟨⟨0⟩, Coord.ext (Subsingleton.elim _ _)⟩⟩
  refine Hom.isNormalising_of_ret_eq
    ⟨hc, CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _⟩ ?_
  rw [nonTriv_constLabel]
  exact Set.eq_empty_iff_forall_notMem.2 fun _ h => absurd h.2 (by
    change ¬ (str 1 1).dim ⟨0⟩ = 0; decide)

/-- The labelling of `𝕋(5, 1)` by `0` on `r₀` and `1` elsewhere. -/
def stepLabel5 : Coord 5 1 ⥤ Fin 2 :=
  (show Monotone (fun a : Coord 5 1 => if a.idx.val = 0 then (0 : Fin 2) else 1) by
    intro a b; revert a b; decide).functor

/-- The labelling of `𝕋(3, 1)` by `0` on `r₀` and `1` elsewhere. -/
def stepLabel3 : Coord 3 1 ⥤ Fin 2 :=
  (show Monotone (fun a : Coord 3 1 => if a.idx.val = 0 then (0 : Fin 2) else 1) by
    intro a b; revert a b; decide).functor

/-- In `(𝕋(5, 1), stepLabel5)` only `s₀` is nontrivially labelled: the arrow `r₀ → s₀` is
`0 ⟶ 1`, all other arrows are identities of `1`. -/
lemma nonTriv_stepLabel5 : (str 5 1).NonTriv stepLabel5 = {⟨1⟩} := by
  ext a
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hn⟩
    by_contra hne
    refine hn fun r h => ⟨?_, Subsingleton.elim _ _⟩
    clear hn
    revert r a
    decide
  · rintro rfl
    refine ⟨rfl, fun h => ?_⟩
    obtain ⟨e, -⟩ := h ⟨0⟩ (by decide)
    exact absurd e (by decide)

/-- `deleteSecond : 𝕋(5, 1) → 𝕋(3, 1)`, which deletes the trivially labelled `s₁`, is the normal
form of `(𝕋(5, 1), stepLabel5)`. -/
example : deleteSecond.IsNormalising stepLabel5 stepLabel3 := by
  refine Hom.isNormalising_of_ret_eq ⟨deleteSecond_isCoarsening,
    CategoryTheory.Functor.ext (fun a => ?_) fun _ _ _ => Subsingleton.elim _ _⟩ ?_
  · revert a
    decide
  · rw [deleteSecond_ret, nonTriv_stepLabel5]

/-- `(𝕋(3, 1), stepLabel3)` is normal: its only singular element is nontrivially labelled. -/
example : (str 3 1).IsNormal stepLabel3 := by
  rw [isNormal_iff]
  ext a
  constructor
  · exact fun h => h.1
  · intro ha
    obtain rfl : a = ⟨1⟩ := by revert a; decide
    refine ⟨rfl, fun h => ?_⟩
    obtain ⟨e, -⟩ := h ⟨0⟩ (by decide)
    exact absurd e (by decide)

end Checks

end FCT.Truss
