module

public import FCT.Truss.ConcordanceComp
public import FCT.Truss.IsoBordism
public import FCT.Truss.Relabel
public import FCT.Truss.LabelledBundleFunctor
public import Mathlib.Data.ZMod.Defs
public import Mathlib.CategoryTheory.SingleObj

/-!
# Categories of concordances and the classification equivalence (BU3, BU9)

Dorn–Douglas, *Framed combinatorial topology*, Def. 2.1.96, Notn. 2.1.97, Constr. 2.1.93 and
Obs. 2.1.98–2.1.100 (`docs/ReferenceResults.md` row `BU3`), and the labelled analogue,
Def. 2.2.70, Notn. 2.2.71, Rmk 2.2.72 and Obs. 2.2.73 (row `BU9`):
`TrsConc_1(B) ≃ Fun(B, TBord)` and `TrsConc_1(B, 𝒞) ≃ Fun(B, TBord_{/𝒞})`.

## Definitions

DD's 1-truss bundle bordism (here *concordance*) `u : p ⇒ q` is a bundle over `B × [1]` whose
restrictions to the two ends *are*
`p` and `q`.  Total posets are types, so here the ends are identified with `p` and `q` by data.
A concordance (`Conc`) is a bundle over the cylinder `Cyl B` together with natural isomorphisms
`src : cylEnd 0 ⋙ χ u ≅ χ p` and `tgt : cylEnd 1 ⋙ χ u ≅ χ q` of classifying functors.  By
classification (BU2, U3) these are the same as isomorphisms of the restricted bundles.

The morphisms of `TrsConc` are concordances up to **invertible concordance compatible with the
end identifications** (`Conc.Rel`).  Such a concordance is a natural isomorphism `φ` of the
classifying functors over `Cyl B` whose restrictions to the ends carry `src` and `tgt` of one
concordance to those of the other.  This is DD's skeletal reading (Obs. 2.1.98, before
Obs. 2.1.100).  Without labels the compatibility is automatic, because natural isomorphisms into
`TBord` are unique (`TBord.subsingleton_functor_iso`), so the relation is "isomorphic over
`Cyl B`" (`Conc.rel_iff_nonempty_iso`).  With labels it is genuinely needed (Rmk 2.2.72,
`LTBord.not_subsingleton_iso`).

Composition is DD's (Def. 2.1.96, there defined fibrewise).  The two classifying transformations
are glued
over the prism `B × [2]` (`glue₂`, `FCT.Truss.ConcordanceComp`), and the composite is the
totalization of the long edge `0 ≤ 2` (`Conc.comp`).  The identity is the totalization of the
trivial cylinder.

Morphisms are intrinsic: `Conc.homEquiv`, sending a class to its classifying transformation, is a
*theorem*.  Its injectivity (`Conc.rel_of_trans_eq`) glues end isomorphisms into an isomorphism
over the cylinder (`cylIsoMk`), and its surjectivity is totalization.  No hom type is defined by
transport.

The construction is written once for any *classified family* (`Classified`): objects over a base,
a classifying functor, a totalization and the round-trip isomorphism.  It is then instantiated
for 1-truss bundles (into `TBord`) and for labelled bundles (into `LTBord C`).

## Main declarations

* `cylTrans_naturality`, `cylIsoMk`: natural transformations and isomorphisms over the cylinder.
* `Classified`, `Conc`, `Conc.trans`, `Conc.Rel`, `Conc.rel_iff`, `Conc.homEquiv`, `Conc.comp`.
* `TrsConc K₀ K₁` with its category structure, `TrsConc.classify : TrsConc K₀ K₁ ⥤ (B ⥤ D)`,
  `TrsConc.equivalence : TrsConc K₀ K₁ ≌ (B ⥤ D)`.
* **BU3**: `TrsConc₁ B` and `TrsConc₁.equivalence : TrsConc₁ B ≌ (B ⥤ TBord)`.  Invertible
  concordances are unique (`TrsConc₁.subsingleton_iso`), and a concordance is invertible iff its
  classifying transformation is (`TrsConc₁.isIso_iff`).
* **BU9**: `LTrsConc₁ B C` and `LTrsConc₁.equivalence : LTrsConc₁ B C ≌ (B ⥤ LTBord C)`.
* **DD Rmk 2.2.72**: `LTBord.not_subsingleton_iso`, so labelled isomorphisms are not unique.

Wei's development was not consulted.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe w u u₁ v₁

/-! ### Transformations and isomorphisms over the cylinder -/

section Cylinder

variable {B : Type u} [PartialOrder B] {D : Type u₁} [Category.{v₁} D]

/-- `cylTrans` is natural in the cylinder functor. -/
@[reassoc] theorem cylTrans_naturality {F F' : Cyl B ⥤ D} (φ : F ⟶ F') :
    cylTrans F ≫ Functor.whiskerLeft (cylEnd 1) φ =
      Functor.whiskerLeft (cylEnd 0) φ ≫ cylTrans F' := by
  ext x
  exact φ.naturality _

variable {F F' : Cyl B ⥤ D} (a : cylEnd 0 ⋙ F ≅ cylEnd 0 ⋙ F')
  (b : cylEnd 1 ⋙ F ≅ cylEnd 1 ⋙ F')

/-- The components of `cylIsoMk`: `a` on the end `0` and `b` on the end `1`. -/
def cylIsoApp : ∀ z : Cyl B, F.obj z ≅ F'.obj z
  | ⟨x, ⟨0, _⟩⟩ => a.app x
  | ⟨x, ⟨1, _⟩⟩ => b.app x
  | ⟨_, ⟨_ + 2, h⟩⟩ => absurd h (by omega)

/-- **Gluing isomorphisms over the cylinder**: isomorphisms of the two ends that intertwine the
transformations give an isomorphism of cylinder functors. -/
def cylIsoMk (w : cylTrans F ≫ b.hom = a.hom ≫ cylTrans F') : F ≅ F' :=
  NatIso.ofComponents (cylIsoApp a b) <| by
    rintro ⟨x, ⟨_ | _ | n, hn⟩⟩ ⟨y, ⟨_ | _ | m, hm⟩⟩ f
    all_goals try first
      | omega
      | exact absurd (Fin.mk_le_mk.1 (leOfHom f).2) (by omega)
    · exact a.hom.naturality (homOfLE (leOfHom f).1)
    · have hw := congrArg (fun t => t.app y) w
      simp only [NatTrans.comp_app] at hw
      have e : ∀ G : Cyl B ⥤ D, G.map f =
          (cylEnd 0 ⋙ G).map (homOfLE (leOfHom f).1) ≫ (cylTrans G).app y := fun G =>
        (congrArg G.map (Subsingleton.elim _ _)).trans (G.map_comp _ _)
      have key : (cylEnd 0 ⋙ F).map (homOfLE (leOfHom f).1) ≫ (cylTrans F).app y ≫ b.hom.app y =
          a.hom.app x ≫ (cylEnd 0 ⋙ F').map (homOfLE (leOfHom f).1) ≫ (cylTrans F').app y := by
        rw [hw, ← Category.assoc, a.hom.naturality, Category.assoc]
      change F.map f ≫ b.hom.app y = a.hom.app x ≫ F'.map f
      exact ((congrArg (· ≫ b.hom.app y) (e F)).trans ((Category.assoc _ _ _).trans key)).trans
        (congrArg (a.hom.app x ≫ ·) (e F')).symm
    · exact b.hom.naturality (homOfLE (leOfHom f).1)

lemma isoWhiskerLeft_cylEnd_zero_cylIsoMk (w : cylTrans F ≫ b.hom = a.hom ≫ cylTrans F') :
    Functor.isoWhiskerLeft (cylEnd 0) (cylIsoMk a b w) = a := by
  ext x
  rfl

lemma isoWhiskerLeft_cylEnd_one_cylIsoMk (w : cylTrans F ≫ b.hom = a.hom ≫ cylTrans F') :
    Functor.isoWhiskerLeft (cylEnd 1) (cylIsoMk a b w) = b := by
  ext x
  rfl

end Cylinder

/-! ### Concordances in a classified family -/

/-- A **classified family** over a poset `B` with values in `D`: objects (bundles over `B`), a
classifying functor for each, a totalization of each functor, and the round trip
`cl (tot F) ≅ F`. -/
structure Classified (B : Type u) [PartialOrder B] (D : Type u₁) [Category.{v₁} D] where
  /-- The objects: bundles over `B`. -/
  Obj : Type w
  /-- The classifying functor. -/
  cl : Obj → (B ⥤ D)
  /-- The totalization. -/
  tot : (B ⥤ D) → Obj
  /-- Totalization followed by classification. -/
  clTot : ∀ F, cl (tot F) ≅ F

section Conc

variable {B : Type u} [PartialOrder B] {D : Type u₁} [Category.{v₁} D]

/-- A **concordance** `G ⇒ H` (DD Def. 2.1.96): an object over the cylinder with its ends
identified with `G` and `H`. -/
structure Conc (K : Classified.{w} (Cyl B) D) (G H : B ⥤ D) where
  /-- The bundle over the cylinder. -/
  obj : K.Obj
  /-- The end `0` is `G`. -/
  src : cylEnd 0 ⋙ K.cl obj ≅ G
  /-- The end `1` is `H`. -/
  tgt : cylEnd 1 ⋙ K.cl obj ≅ H

namespace Conc

variable {K : Classified.{w} (Cyl B) D} {G H : B ⥤ D}

/-- The **classifying natural transformation** of a concordance (DD Obs 2.1.100). -/
def trans (u : Conc K G H) : G ⟶ H :=
  u.src.inv ≫ cylTrans (K.cl u.obj) ≫ u.tgt.hom

/-- **Invertible concordance compatible with the ends**: an isomorphism over the cylinder that
restricts to the given end identifications. -/
def Rel (u v : Conc K G H) : Prop :=
  ∃ φ : K.cl u.obj ≅ K.cl v.obj, Functor.isoWhiskerLeft (cylEnd 0) φ ≪≫ v.src = u.src ∧
    Functor.isoWhiskerLeft (cylEnd 1) φ ≪≫ v.tgt = u.tgt

theorem trans_eq_of_rel {u v : Conc K G H} (h : Rel u v) : u.trans = v.trans := by
  obtain ⟨uo, us, ut⟩ := u
  obtain ⟨φ, h0, h1⟩ := h
  change us.inv ≫ cylTrans (K.cl uo) ≫ ut.hom = _
  change _ = us at h0
  change _ = ut at h1
  rw [← h0, ← h1]
  ext x
  simp [trans, cylTrans]

theorem rel_of_trans_eq {u v : Conc K G H} (h : u.trans = v.trans) : Rel u v := by
  have w : cylTrans (K.cl u.obj) ≫ (u.tgt ≪≫ v.tgt.symm).hom =
      (u.src ≪≫ v.src.symm).hom ≫ cylTrans (K.cl v.obj) := by
    unfold trans at h
    rw [Iso.inv_comp_eq] at h
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [reassoc_of% h]
    simp
  refine ⟨cylIsoMk _ _ w, ?_, ?_⟩
  · rw [isoWhiskerLeft_cylEnd_zero_cylIsoMk]
    simp
  · rw [isoWhiskerLeft_cylEnd_one_cylIsoMk]
    simp

/-- **Concordances are identified exactly when their classifying transformations agree.** -/
theorem rel_iff {u v : Conc K G H} : Rel u v ↔ u.trans = v.trans :=
  ⟨trans_eq_of_rel, rel_of_trans_eq⟩

instance setoid : Setoid (Conc K G H) where
  r := Rel
  iseqv := ⟨fun _ => rel_iff.2 rfl, fun h => rel_iff.2 (rel_iff.1 h).symm,
    fun h h' => rel_iff.2 ((rel_iff.1 h).trans (rel_iff.1 h'))⟩

/-- The **totalization** of a cylinder functor with strict ends `G` and `H`. -/
def ofCyl (F : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H}) : Conc K G H where
  obj := K.tot F.1
  src := Functor.isoWhiskerLeft (cylEnd 0) (K.clTot F.1) ≪≫ eqToIso F.2.1
  tgt := Functor.isoWhiskerLeft (cylEnd 1) (K.clTot F.1) ≪≫ eqToIso F.2.2

theorem trans_ofCyl (F : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H}) :
    (ofCyl (K := K) F).trans = cylinderEquiv F := by
  simp only [trans, ofCyl, Iso.trans_inv, Iso.trans_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerLeft_hom, eqToIso.inv, eqToIso.hom, Category.assoc,
    cylTrans_naturality_assoc, ← Functor.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Functor.whiskerLeft_id', Category.id_comp]
  rfl

/-- The **concordance of a natural transformation**: the totalization of the glued cylinder. -/
def ofNatTrans (α : G ⟶ H) : Conc K G H := ofCyl (cylinderEquiv.symm α)

theorem trans_ofNatTrans (α : G ⟶ H) : (ofNatTrans (K := K) α).trans = α := by
  rw [ofNatTrans, trans_ofCyl, Equiv.apply_symm_apply]

/-- **Classification of concordances** (DD Obs 2.1.98 and 2.1.100): concordance classes are natural
transformations. -/
def homEquiv : Quotient (setoid (K := K) (G := G) (H := H)) ≃ (G ⟶ H) where
  toFun := Quotient.lift trans fun _ _ h => trans_eq_of_rel h
  invFun α := ⟦ofNatTrans α⟧
  left_inv := Quotient.ind fun u => Quotient.sound (rel_iff.2 (trans_ofNatTrans u.trans))
  right_inv := trans_ofNatTrans

@[simp] lemma homEquiv_mk (u : Conc K G H) : homEquiv ⟦u⟧ = u.trans := rfl

variable {L : B ⥤ D}

/-- **Composition of concordances** (DD Def. 2.1.96): glue the classifying transformations over the
prism `B × [2]` and totalize the long edge `0 ≤ 2`. -/
def comp (u : Conc K G H) (v : Conc K H L) : Conc K G L :=
  ofCyl (cylComp (cylinderEquiv.symm u.trans) (cylinderEquiv.symm v.trans))

theorem trans_comp (u : Conc K G H) (v : Conc K H L) : (u.comp v).trans = u.trans ≫ v.trans := by
  rw [comp, trans_ofCyl, cylinderEquiv_cylComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Composition of concordance classes. -/
def compQ (f : Quotient (setoid (K := K) (G := G) (H := H)))
    (g : Quotient (setoid (K := K) (G := H) (H := L))) :
    Quotient (setoid (K := K) (G := G) (H := L)) :=
  Quotient.map₂ comp (fun _ _ hu _ _ hv => rel_iff.2 (by
    rw [trans_comp, trans_comp, rel_iff.1 hu, rel_iff.1 hv])) f g

theorem homEquiv_compQ (f : Quotient (setoid (K := K) (G := G) (H := H)))
    (g : Quotient (setoid (K := K) (G := H) (H := L))) :
    homEquiv (compQ f g) = homEquiv f ≫ homEquiv g := by
  induction f using Quotient.ind
  induction g using Quotient.ind
  exact trans_comp _ _

end Conc

end Conc

/-! ### The category of concordances and the classification equivalence -/

section TrsConc

variable {B : Type u} [PartialOrder B] {D : Type u₁} [Category.{v₁} D]

/-- The **category of concordances** `TrsConc(B)` (DD Notn. 2.1.97) of a classified family `K₀` over
`B`, with concordances drawn from the family `K₁` over the cylinder. -/
@[nolint unusedArguments]
structure TrsConc (K₀ : Classified.{w} B D) (_K₁ : Classified.{w} (Cyl B) D) : Type w where
  /-- The underlying object over `B`. -/
  obj : K₀.Obj

namespace TrsConc

variable {K₀ : Classified.{w} B D} {K₁ : Classified.{w} (Cyl B) D}

instance category : Category (TrsConc K₀ K₁) where
  Hom p q := Quotient (Conc.setoid (K := K₁) (G := K₀.cl p.obj) (H := K₀.cl q.obj))
  id p := ⟦Conc.ofNatTrans (𝟙 (K₀.cl p.obj))⟧
  comp f g := Conc.compQ f g
  id_comp f := Conc.homEquiv.injective <| by
    rw [Conc.homEquiv_compQ, Conc.homEquiv_mk, Conc.trans_ofNatTrans, Category.id_comp]
  comp_id f := Conc.homEquiv.injective <| by
    rw [Conc.homEquiv_compQ, Conc.homEquiv_mk, Conc.trans_ofNatTrans, Category.comp_id]
  assoc f g h := Conc.homEquiv.injective <| by
    rw [Conc.homEquiv_compQ, Conc.homEquiv_compQ, Conc.homEquiv_compQ, Conc.homEquiv_compQ,
      Category.assoc]

/-- **Classification** `TrsConc(B) ⥤ Fun(B, D)` (DD Obs. 2.1.100): classifying functors and
classifying natural transformations. -/
def classify : TrsConc K₀ K₁ ⥤ (B ⥤ D) where
  obj p := K₀.cl p.obj
  map f := Conc.homEquiv f
  map_id _ := Conc.trans_ofNatTrans _
  map_comp f g := Conc.homEquiv_compQ f g

instance : (classify (K₀ := K₀) (K₁ := K₁)).Full := ⟨fun f => Conc.homEquiv.surjective f⟩

instance : (classify (K₀ := K₀) (K₁ := K₁)).Faithful := ⟨fun h => Conc.homEquiv.injective h⟩

instance : (classify (K₀ := K₀) (K₁ := K₁)).EssSurj :=
  ⟨fun F => ⟨⟨K₀.tot F⟩, ⟨K₀.clTot F⟩⟩⟩

instance : (classify (K₀ := K₀) (K₁ := K₁)).IsEquivalence where

/-- **Classification and totalization are inverse** (DD Obs. 2.1.100): `TrsConc(B) ≌ Fun(B, D)`. -/
noncomputable def equivalence : TrsConc K₀ K₁ ≌ (B ⥤ D) :=
  (classify (K₀ := K₀) (K₁ := K₁)).asEquivalence

end TrsConc

end TrsConc

/-! ### 1-truss bundles: BU3 -/

section Bundles

variable (B : Type u) [PartialOrder B]

/-- A 1-truss bundle over `B` with its total poset. -/
structure BundleOver where
  /-- The total poset. -/
  E : Type u
  [po : PartialOrder E]
  /-- The bundle. -/
  bundle : Bundle B E

attribute [instance] BundleOver.po

/-- 1-truss bundles over `B` as a classified family: `Bundle.toFunctor`, `Bundle.ofFunctor` and
`Bundle.toFunctorOfFunctorIso` (BU2, U3). -/
noncomputable def Bundle.classified : Classified.{u + 1} B TBord.{u} where
  Obj := BundleOver B
  cl p := p.bundle.toFunctor
  tot F := ⟨Bundle.Total F, Bundle.ofFunctor F⟩
  clTot := Bundle.toFunctorOfFunctorIso

/-- **The category `TrsConc_1(B)` of 1-truss bundles over `B` and concordances** (DD Notn. 2.1.97).
-/
abbrev TrsConc₁ := TrsConc (Bundle.classified B) (Bundle.classified (Cyl B))

namespace TrsConc₁

/-- **BU3, DD Obs. 2.1.100**: `TrsConc_1(B) ≌ Fun(B, TBord)`. -/
noncomputable def equivalence : TrsConc₁ B ≌ (B ⥤ TBord.{u}) := TrsConc.equivalence

variable {B}

/-- Without labels the compatibility with the ends is automatic: two concordances are identified
iff their bundles over the cylinder are isomorphic (DD Obs 2.1.98). -/
theorem rel_iff_nonempty_iso {G H : B ⥤ TBord.{u}}
    {u v : Conc (Bundle.classified (Cyl B)) G H} :
    Conc.Rel u v ↔ Nonempty ((Bundle.classified (Cyl B)).cl u.obj ≅
      (Bundle.classified (Cyl B)).cl v.obj) :=
  ⟨fun ⟨φ, _⟩ => ⟨φ⟩, fun ⟨φ⟩ => ⟨φ, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- **Invertible concordances are unique** (DD Obs 2.1.98). -/
instance subsingleton_iso (p q : TrsConc₁ B) : Subsingleton (p ≅ q) :=
  (Functor.FullyFaithful.ofFullyFaithful TrsConc.classify).isoEquiv.subsingleton

/-- A concordance is invertible iff its classifying natural transformation is. -/
theorem isIso_iff {p q : TrsConc₁ B} (f : p ⟶ q) : IsIso f ↔ IsIso (TrsConc.classify.map f) :=
  ⟨fun _ => inferInstance, fun _ => isIso_of_fully_faithful TrsConc.classify f⟩

end TrsConc₁

end Bundles

/-! ### Labelled 1-truss bundles: BU9 -/

section LBundles

variable (B : Type u) [PartialOrder B] (C : Type u₁) [Category.{v₁} C]

/-- A `C`-labelled 1-truss bundle over `B`: a bundle with a strict labelling of its total poset. -/
structure LBundleOver where
  /-- The total poset. -/
  E : Type u
  [po : PartialOrder E]
  /-- The bundle. -/
  bundle : Bundle B E
  /-- The labelling. -/
  label : E ⥤ C

attribute [instance] LBundleOver.po

/-- Labelled 1-truss bundles over `B` as a classified family: `Bundle.toLFunctor`,
`Bundle.ofLFunctor` with `Bundle.ofLFunctorLabel`, and `Bundle.toLFunctorOfLFunctorIso`. -/
noncomputable def Bundle.lclassified : Classified.{max (u + 1) u₁ v₁} B (LTBord.{u} C) where
  Obj := LBundleOver B C
  cl p := p.bundle.toLFunctor p.label
  tot F := ⟨Bundle.Total (F ⋙ LTBord.forget), Bundle.ofLFunctor F, Bundle.ofLFunctorLabel F⟩
  clTot := Bundle.toLFunctorOfLFunctorIso

/-- **The category `TrsConc_1(B, C)` of `C`-labelled 1-truss bundles over `B` and labelled
concordances** (DD Notn. 2.2.71). -/
abbrev LTrsConc₁ := TrsConc (Bundle.lclassified B C) (Bundle.lclassified (Cyl B) C)

/-- **BU9, DD Obs. 2.2.73**: `TrsConc_1(B, C) ≌ Fun(B, TBord_{/C})`. -/
noncomputable def LTrsConc₁.equivalence : LTrsConc₁ B C ≌ (B ⥤ LTBord.{u} C) :=
  TrsConc.equivalence

end LBundles

/-! ### Labelled isomorphisms are not unique (DD Rmk 2.2.72) -/

namespace LTBord

/-- The two-element group, as a one-object category. -/
abbrev Z2 := SingleObj (Multiplicative (ZMod 2))

/-- The point, labelled by the unique object of `Z2`. -/
abbrev pointZ2 : LTBord.{0} Z2 :=
  ⟨TBord.of (Coord.str 1 0), (Functor.const _).obj (SingleObj.star _)⟩

/-- The automorphism of the point given by the generator of `Z2`. -/
noncomputable def pointZ2Aut : pointZ2 ≅ pointZ2 :=
  let g : SingleObj.star (Multiplicative (ZMod 2)) ≅ SingleObj.star _ :=
    { hom := Multiplicative.ofAdd 1, inv := Multiplicative.ofAdd 1,
      hom_inv_id := rfl, inv_hom_id := rfl }
  let β := (Functor.const (Coord 1 0)).mapIso g
  { hom := homOfNatTrans pointZ2 β.hom
    inv := homOfNatTrans pointZ2 β.inv
    hom_inv_id := by rw [homOfNatTrans_comp, β.hom_inv_id, homOfNatTrans_id]
    inv_hom_id := by rw [homOfNatTrans_comp, β.inv_hom_id, homOfNatTrans_id] }

/-- **Labelled isomorphisms are not unique** (DD Rmk 2.2.72): the point labelled in `Z2` has an
automorphism other than the identity. -/
theorem pointZ2Aut_ne_refl : pointZ2Aut ≠ Iso.refl _ := by
  intro h
  have h₁ : (Bordism.id (Coord.str 1 0)).rel ⟨0⟩ ⟨0⟩ := le_refl (α := Coord 1 0) _
  have := crossLabel_congr (congrArg Iso.hom h) h₁ h₁
  change (LBordism.ofNatTrans _).crossLabel h₁ =
    (𝟙 pointZ2 : pointZ2 ⟶ pointZ2).2.crossLabel h₁ at this
  rw [LBordism.ofNatTrans_crossLabel, id_crossLabel] at this
  simp only [Functor.const_obj_map] at this
  have h₂ : Multiplicative.ofAdd (1 : ZMod 2) = 1 := this
  exact absurd h₂ (by decide)

theorem not_subsingleton_iso : ¬ Subsingleton (pointZ2 ≅ pointZ2) :=
  fun _ => pointZ2Aut_ne_refl (Subsingleton.elim _ _)

end LTBord

end FCT.Truss
