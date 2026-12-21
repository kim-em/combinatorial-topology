module

public import FCT.Truss.BundleFunctor

/-!
# Concordances and natural transformations

Dorn–Douglas, *Framed combinatorial topology*, Def. 2.1.96 and Obs. 2.1.100
(`docs/ReferenceResults.md` row `BU4`): a *concordance* (the book's *1-truss bundle bordism*)
between 1-truss bundles over `B` is a bundle over the cylinder `B × [1]`, and concordances
correspond to natural transformations of the classifying functors.

Classification (`FCT.Truss.BundleFunctor`) reduces this to a statement about functors out of the
cylinder poset `B × Fin 2` (`Cyl B`), which we prove for an arbitrary target category `D`.

* `cylEnd i : B ⥤ Cyl B`: the two ends of the cylinder.
* `cylTrans F : cylEnd 0 ⋙ F ⟶ cylEnd 1 ⋙ F`: the transformation carried by a functor on the
  cylinder (the images of the arrows `(x, 0) ≤ (x, 1)`).
* `glue α : Cyl B ⥤ D` for `α : G ⟶ H`: the cylinder functor with ends `G`, `H` *strictly*
  (`cylEnd_zero_comp_glue`, `cylEnd_one_comp_glue`) and transformation `α` (`cylTrans_glue_app`).
* `glue_cylTrans`: every functor on the cylinder is glued from its transformation.
* **`cylinderEquiv : {F // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H} ≃ (G ⟶ H)`.**
* Bundles: `Bundle.concordanceTrans Q` (the natural transformation of a bundle over `Cyl B`)
  and `Bundle.ofNatTrans α := Bundle.ofFunctor (glue α)`, a bundle over the cylinder whose
  classifying functor is `glue α` (`Bundle.toFunctorOfNatTransIso`), with `cylTrans_glue_app`
  recovering `α`.

Composition of concordances, glued over the prism `B × [2]`, is in `FCT.Truss.ConcordanceComp`.
Wei's development (`Bundle/TotalSpaceBordism.lean`, `CylinderFunctor.lean`) was not consulted.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

section Cylinder

/-- The **cylinder** `B × [1]` on a poset, with the product order.  It is a separate structure,
not `B × Fin 2`, so that its category structure is that of a preorder rather than Mathlib's
product category. -/
structure Cyl (B : Type u) : Type u where
  /-- The point of the base. -/
  base : B
  /-- The level, `0` or `1`. -/
  level : Fin 2

instance (B : Type u) [PartialOrder B] : PartialOrder (Cyl B) where
  le z w := z.base ≤ w.base ∧ z.level ≤ w.level
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h h'
    exact congrArg₂ Cyl.mk (le_antisymm h.1 h'.1) (le_antisymm h.2 h'.2)

variable {B : Type u} [PartialOrder B] {D : Type u₁} [Category.{v₁} D]

/-- The end `B × {i}` of the cylinder. -/
def cylEnd (i : Fin 2) : B ⥤ Cyl B :=
  (show Monotone (fun x : B => (⟨x, i⟩ : Cyl B)) from fun _ _ h => ⟨h, le_rfl⟩).functor

/-- The arrow `(x, 0) ≤ (x, 1)` of the cylinder. -/
lemma cyl_le (x : B) : (⟨x, 0⟩ : Cyl B) ≤ ⟨x, 1⟩ := ⟨le_rfl, Fin.zero_le 1⟩

/-- The natural transformation carried by a functor on the cylinder. -/
def cylTrans (F : Cyl B ⥤ D) : cylEnd 0 ⋙ F ⟶ cylEnd 1 ⋙ F where
  app x := F.map (homOfLE (cyl_le x))
  naturality _ _ _ := by
    simp only [Functor.comp_map, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)

variable {G H : B ⥤ D} (α : G ⟶ H)

/-- The objects of the glued functor: `G` on the end `0` and `H` on the end `1`. -/
def glueObj (G H : B ⥤ D) : Cyl B → D
  | ⟨x, ⟨0, _⟩⟩ => G.obj x
  | ⟨x, ⟨1, _⟩⟩ => H.obj x
  | ⟨x, ⟨_ + 2, _⟩⟩ => G.obj x

/-- The arrows of the glued functor. -/
def glueMap : ∀ z w : Cyl B, z ≤ w → (glueObj G H z ⟶ glueObj G H w)
  | ⟨_, ⟨0, _⟩⟩, ⟨_, ⟨0, _⟩⟩, h => G.map (homOfLE h.1)
  | ⟨_, ⟨0, _⟩⟩, ⟨y, ⟨1, _⟩⟩, h => G.map (homOfLE h.1) ≫ α.app y
  | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨1, _⟩⟩, h => H.map (homOfLE h.1)
  | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨0, _⟩⟩, h => (Nat.not_succ_le_zero 0 h.2).elim
  | ⟨_, ⟨_ + 2, hn⟩⟩, _, _ => absurd hn (by omega)
  | ⟨_, ⟨0, _⟩⟩, ⟨_, ⟨_ + 2, hn⟩⟩, _ => absurd hn (by omega)
  | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨_ + 2, hn⟩⟩, _ => absurd hn (by omega)

/-- **The cylinder functor glued from a natural transformation** `α : G ⟶ H`. -/
def glue : Cyl B ⥤ D where
  obj := glueObj G H
  map f := glueMap α _ _ (leOfHom f)
  map_id := by
    rintro ⟨x, ⟨_ | _ | n, hn⟩⟩
    · exact G.map_id x
    · exact H.map_id x
    · omega
  map_comp := by
    rintro ⟨x, ⟨_ | _ | n, hn⟩⟩ ⟨y, ⟨_ | _ | m, hm⟩⟩ ⟨z, ⟨_ | _ | k, hk⟩⟩ f g
    all_goals try first
      | omega
      | exact absurd (leOfHom f).2 (Nat.not_succ_le_zero 0)
      | exact absurd (leOfHom g).2 (Nat.not_succ_le_zero 0)
    · exact G.map_comp (homOfLE (leOfHom f).1) (homOfLE (leOfHom g).1)
    · change G.map _ ≫ α.app z = G.map _ ≫ G.map _ ≫ α.app z
      rw [← Category.assoc, ← G.map_comp]
      rfl
    · change G.map _ ≫ α.app z = (G.map _ ≫ α.app y) ≫ H.map _
      rw [Category.assoc, ← α.naturality, ← Category.assoc, ← G.map_comp]
      rfl
    · exact H.map_comp (homOfLE (leOfHom f).1) (homOfLE (leOfHom g).1)

/-- The end `0` of `glue α` is `G`, strictly. -/
theorem cylEnd_zero_comp_glue : cylEnd 0 ⋙ glue α = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    change G.map _ = 𝟙 _ ≫ G.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- The end `1` of `glue α` is `H`, strictly. -/
theorem cylEnd_one_comp_glue : cylEnd 1 ⋙ glue α = H :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    change H.map _ = 𝟙 _ ≫ H.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- The transformation of `glue α` is `α`. -/
@[simp] theorem cylTrans_glue_app (x : B) : (cylTrans (glue α)).app x = α.app x := by
  change G.map (𝟙 x) ≫ α.app x = α.app x
  rw [G.map_id, Category.id_comp]

/-- **Every functor on the cylinder is glued from its transformation.** -/
theorem glue_cylTrans (F : Cyl B ⥤ D) : glue (cylTrans F) = F := by
  fapply CategoryTheory.Functor.ext
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩
    · rfl
    · rfl
    · omega
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩ ⟨y, ⟨_ | _ | m, hm⟩⟩ f
    all_goals try first
      | omega
      | exact absurd (leOfHom f).2 (Nat.not_succ_le_zero 0)
    · change _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      rfl
    · change _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact (F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))
    · change _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      rfl

/-- **Functors on the cylinder with prescribed ends are natural transformations** (DD, the
text before Obs 2.1.100, functor side). -/
def cylinderEquiv {G' H' : B ⥤ D} :
    {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G' ∧ cylEnd 1 ⋙ F = H'} ≃ (G' ⟶ H') where
  toFun F := eqToHom F.2.1.symm ≫ cylTrans F.1 ≫ eqToHom F.2.2
  invFun γ := ⟨glue γ, cylEnd_zero_comp_glue γ, cylEnd_one_comp_glue γ⟩
  left_inv := by
    rintro ⟨F, h₀, h₁⟩
    subst h₀ h₁
    exact Subtype.ext (by simpa using glue_cylTrans F)
  right_inv γ := by
    ext x
    simp only [NatTrans.comp_app, eqToHom_app]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact cylTrans_glue_app γ x

end Cylinder

/-! ### Concordances of 1-truss bundles -/

namespace Bundle

variable {B : Type u} [PartialOrder B]

/-- The natural transformation of a **concordance**, a bundle over the cylinder `Cyl B`
(DD Def. 2.1.96), between the classifying functors of its two ends. -/
noncomputable def concordanceTrans {E : Type u} [PartialOrder E] (Q : Bundle (Cyl B) E) :
    cylEnd 0 ⋙ Q.toFunctor ⟶ cylEnd 1 ⋙ Q.toFunctor :=
  cylTrans Q.toFunctor

variable {G H : B ⥤ TBord.{u}} (α : G ⟶ H)

/-- **The concordance of a natural transformation** `α : G ⟶ H` of functors into `TBord`: the
total poset of the glued cylinder functor. -/
def ofNatTrans : Bundle (Cyl B) (Total (glue α)) := ofFunctor (glue α)

/-- The concordance of `α` is classified by `glue α`, whose ends are `G` and `H` and whose
transformation is `α`. -/
noncomputable def toFunctorOfNatTransIso : (ofNatTrans α).toFunctor ≅ glue α :=
  toFunctorOfFunctorIso (glue α)

end Bundle

end FCT.Truss
