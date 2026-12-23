module

public import FCT.Truss.Zigzag
public import FCT.Truss.TrsConc
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Iterated zigzags and the classification of open towers (PLAN B2, TW3)

Dorn–Douglas, *Framed combinatorial topology*, Prop 2.179, Constr. 2.195,
Constr. 2.201 and Obs. 2.202 (`docs/ReferenceResults.md` row `TW3`): `n`-truss bundles over `B` labelled in `C` are
classified by functors into the iterated bordism category.  On the open part this is

  `OLTowers n B C ≌ (B ⥤ ZIter n C)`,

where `ZIter 0 C = C` and `ZIter (n + 1) C = Zig (ZIter n C)` (`FCT.Truss.Zigzag`).

## Definitions

* `zIterCat C n : Cat`, `ZIter n C`: the iterated zigzag category, bundled with its category
  instance.  `ZIter 0 C = C` and `ZIter (n + 1) C = Zig (ZIter n C)` hold by `rfl`.
* `ZIter.map`, `ZIter.mapIso`, `ZIter.mapEquiv`: change of labels along a functor, a natural
  isomorphism and an equivalence, level by level from `Zig.map`, `Zig.mapIso` and
  `Zig.mapEquiv` (explicit unit and counit at every level).
* `Bundle.toLFunctorMap`, `Bundle.toLFunctorIso`: a natural transformation of labels on the total
  poset gives a natural transformation of classifying functors (cylinders fibrewise).
* `Tower.IsOpen`: every fibre of every level of the tower is an open 1-truss (the open
  subcategory, defined recursively at **every** fibre).  `OLTower n B C`: open towers with a
  strict `C`-labelling of the top total poset.
* `OLTower.cl`: the **classifier** `B ⥤ ZIter n C`.  For `n + 1` the lower `n`-tower over the
  total poset `E` of the first bundle is classified first, `E ⥤ ZIter n C`, this labels the
  bundle `E → B`, and the bundle with these labels is classified into
  `LTBord (ZIter n C)` (BU9), lands in open 1-trusses, and is read in `Zig` through
  `Zig.equivalence`.
* `OLTower.tot`: the **reconstruction** of an open tower from `F : B ⥤ ZIter n C`, by
  totalizing the outer level (`Bundle.ofLFunctor`) and recursing on its total poset with the
  label `Bundle.ofLFunctorLabel`.
* `OLTower.clTot : cl (tot F) ≅ F`.
* `OLTowers n B C`: open labelled `n`-towers over `B`, with morphisms open labelled
  `n`-towers over the cylinder `B × [1]` (concordances, DD Def. 2.198) up to compatible
  invertible concordance, composed over the prism (`FCT.Truss.TrsConc`).  **The B2 target**
  `OLTowers.equivalence : OLTowers n B C ≌ (B ⥤ ZIter n C)`.

## Universes

Bases and total posets are in `Type` (towers over `PartOrd.{0}`); labels `C : Type w` with
`[Category.{w} C]`, so that `ZIter n C : Type w` for every `n`.  A category `C : Type u` with
`[Category.{v} C]` is used through `AsSmall`/`ULiftHom` at `w = max u v`.

Wei's `NTruss/Equivalence.lean`, `NTruss/Classification.lean` and TN `IteratedClassifier.lean`
were read for the statements only (Provenance).  In W the category on towers is transported
along the type equivalence `classifyEquiv`; here the morphisms are concordances and
`OLTowers.equivalence` is a theorem.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe w w' u₁ v₁

/-! ### Relabelling a bundle along a natural transformation -/

namespace Bundle

variable {C : Type u₁} [Category.{v₁} C] {B : Type} [PartialOrder B] {E : Type} [PartialOrder E]
  (p : Bundle B E)

/-- **A natural transformation of labels gives a natural transformation of classifying
functors**: over `x` the cylinder of the restriction of `β` to the fibre. -/
noncomputable def toLFunctorMap {L₁ L₂ : E ⥤ C} (β : L₁ ⟶ L₂) :
    p.toLFunctor L₁ ⟶ p.toLFunctor L₂ where
  app x := LTBord.homOfNatTrans ((p.toLFunctor L₁).obj x)
    (Functor.whiskerLeft (p.fibreIncl x).monotone.functor β)
  naturality x y f := by
    refine Sigma.ext ((Bordism.comp_id _).trans (Bordism.id_comp _).symm) ?_
    refine LBordism.heq_of_crossLabel ((Bordism.comp_id _).trans (Bordism.id_comp _).symm)
      fun a c h h' => ?_
    obtain ⟨b, h₁, h₂⟩ : ∃ b, (p.arrowBordism (leOfHom f)).rel a b ∧
        (Bordism.id (p.fibre y)).rel b c := _root_.id h
    obtain ⟨b', h₁', h₂'⟩ : ∃ b', (Bordism.id (p.fibre x)).rel a b' ∧
        (p.arrowBordism (leOfHom f)).rel b' c := _root_.id h'
    refine (LBordism.comp_crossLabel (p.arrowLBordism L₁ (leOfHom f)) (LBordism.ofNatTrans _)
      h h₁ h₂).trans (Eq.trans ?_ (LBordism.comp_crossLabel (LBordism.ofNatTrans _)
        (p.arrowLBordism L₂ (leOfHom f)) h' h₁' h₂').symm)
    erw [LBordism.ofNatTrans_crossLabel, LBordism.ofNatTrans_crossLabel,
      arrowLBordism_crossLabel, arrowLBordism_crossLabel]
    change L₁.map (homOfLE _) ≫ L₁.map (homOfLE _) ≫ β.app c.1 =
      (L₁.map (homOfLE _) ≫ β.app b'.1) ≫ L₂.map (homOfLE _)
    rw [Category.assoc, ← β.naturality, ← L₁.map_comp_assoc, ← L₁.map_comp_assoc]
    rfl

theorem toLFunctorMap_id (L : E ⥤ C) : p.toLFunctorMap (𝟙 L) = 𝟙 (p.toLFunctor L) := by
  ext x
  exact LTBord.homOfNatTrans_id ((p.toLFunctor L).obj x)

theorem toLFunctorMap_comp {L₁ L₂ L₃ : E ⥤ C} (β : L₁ ⟶ L₂) (γ : L₂ ⟶ L₃) :
    p.toLFunctorMap (β ≫ γ) = p.toLFunctorMap β ≫ p.toLFunctorMap γ := by
  ext x
  exact (LTBord.homOfNatTrans_comp ((p.toLFunctor L₁).obj x)
    (Functor.whiskerLeft (p.fibreIncl x).monotone.functor β)
    (Functor.whiskerLeft (p.fibreIncl x).monotone.functor γ)).symm

/-- **A natural isomorphism of labels gives a natural isomorphism of classifying functors.** -/
noncomputable def toLFunctorIso {L₁ L₂ : E ⥤ C} (φ : L₁ ≅ L₂) :
    p.toLFunctor L₁ ≅ p.toLFunctor L₂ where
  hom := p.toLFunctorMap φ.hom
  inv := p.toLFunctorMap φ.inv
  hom_inv_id := by rw [← toLFunctorMap_comp, φ.hom_inv_id, toLFunctorMap_id]
  inv_hom_id := by rw [← toLFunctorMap_comp, φ.inv_hom_id, toLFunctorMap_id]

end Bundle

/-! ### Iterated zigzags -/

/-- The iterated zigzag categories, bundled. -/
noncomputable def zIterCat (C : Type w) [Category.{w} C] : ℕ → Cat.{w, w}
  | 0 => Cat.of C
  | n + 1 =>
    letI := (zIterCat C n).str
    Cat.of (Zig (zIterCat C n).α)

/-- **`ZIter n C`**: `ZIter 0 C = C`, `ZIter (n + 1) C = Zig (ZIter n C)`. -/
def ZIter (n : ℕ) (C : Type w) [Category.{w} C] : Type w := zIterCat C n

namespace ZIter

variable {C : Type w} [Category.{w} C] {D : Type w} [Category.{w} D]
  {E : Type w} [Category.{w} E]

noncomputable instance category (n : ℕ) : Category.{w} (ZIter n C) := (zIterCat C n).str

example : ZIter 0 C = C := rfl
example (n : ℕ) : ZIter (n + 1) C = Zig (ZIter n C) := rfl
example : ZIter 2 C = Zig (Zig C) := rfl

/-- **Change of labels** along `G : C ⥤ D`, level by level. -/
noncomputable def map (G : C ⥤ D) : (n : ℕ) → ZIter n C ⥤ ZIter n D
  | 0 => G
  | n + 1 => Zig.map (map G n)

theorem map_id : ∀ n, map (𝟭 C) n = 𝟭 (ZIter n C)
  | 0 => rfl
  | n + 1 => by
    change Zig.map (map (𝟭 C) n) = _
    rw [map_id n]
    rfl

theorem map_comp (G : C ⥤ D) (H : D ⥤ E) : ∀ n, map (G ⋙ H) n = map G n ⋙ map H n
  | 0 => rfl
  | n + 1 => by
    change Zig.map (map (G ⋙ H) n) = Zig.map (map G n) ⋙ Zig.map (map H n)
    rw [map_comp G H n]
    rfl

/-- Change of labels along a natural isomorphism. -/
noncomputable def mapIso {G G' : C ⥤ D} (α : G ≅ G') : (n : ℕ) → map G n ≅ map G' n
  | 0 => α
  | n + 1 => Zig.mapIso (mapIso α n)

/-- **Change of labels preserves equivalences**: at level `n + 1` the unit and counit are
`Zig.mapIso` of those at level `n`. -/
noncomputable def mapEquiv (e : C ≌ D) : (n : ℕ) → ZIter n C ≌ ZIter n D
  | 0 => e
  | n + 1 => Zig.mapEquiv (mapEquiv e n)

theorem mapEquiv_functor (e : C ≌ D) : ∀ n, (mapEquiv e n).functor = map e.functor n
  | 0 => rfl
  | n + 1 => by
    change Zig.map (mapEquiv e n).functor = Zig.map (map e.functor n)
    rw [mapEquiv_functor e n]

end ZIter

/-! ### Open towers -/

/-- A tower is **open** if every fibre of every level is an open 1-truss. -/
def Tower.IsOpen : {n : ℕ} → {B : PartOrd.{0}} → Tower n B → Prop
  | 0, _, _ => True
  | _ + 1, _, ⟨_, p, t⟩ => (∀ x, (p.fibre x).IsOpen) ∧ t.IsOpen

/-- An **open `C`-labelled tower** of height `n` over `B`. -/
structure OLTower (n : ℕ) (B : PartOrd.{0}) (C : Type w) [Category.{w} C] where
  /-- The tower. -/
  tower : Tower n B
  /-- The labelling of the top total poset. -/
  label : tower.top ⥤ C
  isOpen : tower.IsOpen

namespace OLTower

variable {C : Type w} [Category.{w} C]

/-- **The classifier** `B ⥤ ZIter n C` of an open labelled tower. -/
noncomputable def cl : (n : ℕ) → {B : PartOrd.{0}} → OLTower n B C → (B ⥤ ZIter n C)
  | 0, _, T => T.label
  | n + 1, _, ⟨⟨_, p, t⟩, L, ho⟩ =>
    (LTBord.isOpen.{0} (ZIter n C)).lift (p.toLFunctor (cl n ⟨t, L, ho.2⟩)) ho.1 ⋙
      Zig.equivalence.inverse

/-- **The reconstruction** of an open labelled tower from a functor `B ⥤ ZIter n C`. -/
noncomputable def tot : (n : ℕ) → {B : PartOrd.{0}} → (B ⥤ ZIter n C) → OLTower n B C
  | 0, _, F => ⟨PUnit.unit, F, trivial⟩
  | n + 1, _, F =>
    let G : _ ⥤ LTBord.{0} (ZIter n C) := F ⋙ Zig.incl
    let T := tot n (B := PartOrd.of (Bundle.Total (G ⋙ LTBord.forget)))
      (Bundle.ofLFunctorLabel G)
    ⟨⟨PartOrd.of (Bundle.Total (G ⋙ LTBord.forget)), Bundle.ofLFunctor G, T.tower⟩, T.label,
      ⟨fun x => (Zig.isOpen_toLT (F.obj x)).of_iso (Bundle.fibreTrussIso (G ⋙ LTBord.forget) x),
        T.isOpen⟩⟩

/-- A functor into open labelled 1-trusses, read in `Zig`. -/
noncomputable def liftIso {B : Type} [Category B] {D : Type w} [Category.{w} D]
    (X : B ⥤ LTBord.{0} D) (hX : ∀ x, LTBord.isOpen.{0} D (X.obj x)) (F : B ⥤ Zig D)
    (φ : X ≅ F ⋙ Zig.incl) :
    (LTBord.isOpen.{0} D).lift X hX ⋙ Zig.equivalence.inverse ≅ F :=
  Functor.isoWhiskerRight
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight B).preimageIso
        (((LTBord.isOpen.{0} D).liftCompιIso X hX) ≪≫ φ ≪≫
          (Functor.associator F Zig.toOpen (ObjectProperty.ι _)).symm)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F Zig.equivalence.unitIso.symm ≪≫
    Functor.rightUnitor F

/-- **Reconstruction followed by classification is the identity**, up to isomorphism. -/
noncomputable def clTot : (n : ℕ) → {B : PartOrd.{0}} → (F : B ⥤ ZIter n C) →
    cl n (tot n F) ≅ F
  | 0, _, _ => Iso.refl _
  | n + 1, _, F =>
    let G : _ ⥤ LTBord.{0} (ZIter n C) := F ⋙ Zig.incl
    let L : PartOrd.of (Bundle.Total (G ⋙ LTBord.forget)) ⥤ ZIter n C := Bundle.ofLFunctorLabel G
    liftIso _ _ (D := ZIter n C) F
      ((Bundle.ofLFunctor G).toLFunctorIso (clTot n L) ≪≫ Bundle.toLFunctorOfLFunctorIso G)

end OLTower

/-- Open labelled `n`-towers over `B` as a classified family. -/
noncomputable def OLTower.classified (n : ℕ) (B : Type) [PartialOrder B] (C : Type w)
    [Category.{w} C] : Classified.{max 1 w} B (ZIter n C) where
  Obj := OLTower n (PartOrd.of B) C
  cl := OLTower.cl n (B := PartOrd.of B)
  tot := OLTower.tot n (B := PartOrd.of B)
  clTot := OLTower.clTot n (B := PartOrd.of B)

/-- **The category of open `C`-labelled `n`-towers over `B`**: morphisms are open labelled
`n`-towers over the cylinder `B × [1]` (concordances), up to invertible concordance compatible
with the ends, composed over the prism. -/
abbrev OLTowers (n : ℕ) (B : Type) [PartialOrder B] (C : Type w) [Category.{w} C] :=
  TrsConc (OLTower.classified n B C) (OLTower.classified n (Cyl B) C)

/-- **PLAN B2, DD Prop 2.179 on the open part**: `OLTowers n B C ≌ (B ⥤ ZIter n C)`. -/
noncomputable def OLTowers.equivalence (n : ℕ) (B : Type) [PartialOrder B] (C : Type w)
    [Category.{w} C] : OLTowers n B C ≌ (B ⥤ ZIter n C) :=
  TrsConc.equivalence

/-! ### Checks -/

section Checks

variable (C : Type w) [Category.{w} C]

/-- Height `0`: open towers over `B` are labellings of `B`. -/
noncomputable example (B : Type) [PartialOrder B] : OLTowers 0 B C ≌ (B ⥤ C) :=
  OLTowers.equivalence 0 B C

/-- Height `2`: the target is `Fun(B, Z(Z(C)))` by substitution. -/
noncomputable example (B : Type) [PartialOrder B] : OLTowers 2 B C ≌ (B ⥤ Zig (Zig C)) :=
  OLTowers.equivalence 2 B C

/-- **A base chain of two arrows**: over `0 ≤ 1 ≤ 2` the classified long edge is the composite in
`ZIter n C` of the two short edges, at every height. -/
example (n : ℕ) (T : OLTower n (PartOrd.of (Fin 3)) C) :
    (OLTower.cl n T).map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      (OLTower.cl n T).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        (OLTower.cl n T).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
  rw [← Functor.map_comp]
  rfl

end Checks

end FCT.Truss
