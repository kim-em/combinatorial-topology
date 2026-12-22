module

public import FCT.Truss.LabelledComposition

/-!
# Change of labels for labelled 1-trusses

Relabelling along a functor `G : C ⥤ D` (Dorn–Douglas, *Framed combinatorial topology*,
Constr. 2.2.48 and Def. 2.2.50; `docs/ReferenceResults.md` row `LB4`; the corresponding Wei file
`LabeledBordism/Relabel.lean` was not consulted).  A labelled bordism `F : (T, L) ⇸ (S, L')` is
relabelled by post-composing its collage labelling with `G`; on cross labels this is `G.map`.

The construction is strictly functorial in `G` (`LTBord.map_id`, `LTBord.map_comp` are equalities
of functors), and a natural transformation `α : G ⟶ G'` gives a natural transformation
`LTBord.map G ⟶ LTBord.map G'` whose components are *cylinders*: identity bordisms whose cross
labels are `L.map (a ≤ a') ≫ α`.  A natural isomorphism gives a natural isomorphism
(`LTBord.mapIso`).

## Main declarations

* `LBordism.ofCross`: a labelled bordism from a family of cross labels natural in both ends.
* `LBordism.mapLabel`, `LBordism.mapLabel_crossLabel`: relabelling of a labelled bordism.
* `LBordism.ofNatTrans`: the cylinder of a natural transformation of labels; its composites
  (`LBordism.ofNatTrans_comp`) and the identity case (`LBordism.ofNatTrans_id`).
* **`LTBord.map G : LTBord C ⥤ LTBord D`**, `LTBord.map_id`, `LTBord.map_comp`,
  `LTBord.map_comp_forget`.
* **`LTBord.mapNatTrans`, `LTBord.mapIso`**: change of labels along `G ⟶ G'` and `G ≅ G'`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w} [PartialOrder U]
  {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

namespace LBordism

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-! ### Labelled bordisms from cross labels -/

section OfCross

variable {B : Bordism X Y} {L : T ⥤ C} {L' : S ⥤ C}
  (κ : ∀ ⦃a b⦄, B.rel a b → (L.obj a ⟶ L'.obj b))
  (hl : ∀ ⦃a a' b⦄ (f : a ⟶ a') (h : B.rel a' b),
    L.map f ≫ κ h = κ (B.isBordism.mono (leOfHom f) le_rfl h))
  (hr : ∀ ⦃a b b'⦄ (h : B.rel a b) (g : b ⟶ b'),
    κ h ≫ L'.map g = κ (B.isBordism.mono le_rfl (leOfHom g) h))

/-- The objects of the labelling built from cross labels. -/
def ofCrossObj : Collage B → C
  | Sum.inl a => L.obj a
  | Sum.inr b => L'.obj b

/-- The arrows of the labelling built from cross labels. -/
def ofCrossMap : ∀ x y : Collage B, x ≤ y →
    (ofCrossObj (L := L) (L' := L') x ⟶ ofCrossObj (L := L) (L' := L') y)
  | Sum.inl _, Sum.inl _, h => L.map (homOfLE h)
  | Sum.inl _, Sum.inr _, h => κ h
  | Sum.inr _, Sum.inl _, h => (show False from h).elim
  | Sum.inr _, Sum.inr _, h => L'.map (homOfLE h)

/-- The collage labelling built from cross labels natural in both ends. -/
def ofCrossLabel : Collage B ⥤ C where
  obj := ofCrossObj
  map f := ofCrossMap κ _ _ (leOfHom f)
  map_id := by
    intro x
    cases x using Collage.cases with
    | inl a => exact L.map_id a
    | inr b => exact L'.map_id b
  map_comp := by
    intro x y z
    cases x using Collage.cases with
    | inr b =>
      cases y using Collage.cases with
      | inl a' => intro f; exact absurd (leOfHom f) (Collage.not_inr_le_inl _)
      | inr b' =>
        cases z using Collage.cases with
        | inl a'' => intro _ g; exact absurd (leOfHom g) (Collage.not_inr_le_inl _)
        | inr b'' =>
          intro f g
          exact L'.map_comp (homOfLE (show b ≤ b' from (leOfHom f :)))
            (homOfLE (show b' ≤ b'' from (leOfHom g :)))
    | inl a =>
      cases y using Collage.cases with
      | inl a' =>
        cases z using Collage.cases with
        | inl a'' =>
          intro f g
          exact L.map_comp (homOfLE (show a ≤ a' from (leOfHom f :)))
            (homOfLE (show a' ≤ a'' from (leOfHom g :)))
        | inr b'' =>
          intro f g
          exact (hl (homOfLE (show a ≤ a' from (leOfHom f :))) (leOfHom g :)).symm
      | inr b' =>
        cases z using Collage.cases with
        | inl a'' => intro _ g; exact absurd (leOfHom g) (Collage.not_inr_le_inl _)
        | inr b'' =>
          intro f g
          exact (hr (leOfHom f :) (homOfLE (show b' ≤ b'' from (leOfHom g :)))).symm

/-- **A labelled bordism from cross labels** natural in the source and in the target. -/
def ofCross : LBordism B L L' where
  label := ofCrossLabel κ hl hr
  inl_comp := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    change L.map _ = 𝟙 _ ≫ L.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  inr_comp := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    change L'.map _ = 𝟙 _ ≫ L'.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

@[simp] theorem ofCross_crossLabel {a : T} {b : S} (h : B.rel a b) :
    (ofCross κ hl hr).crossLabel h = κ h := by
  change 𝟙 _ ≫ κ h ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end OfCross

/-! ### Relabelling a labelled bordism -/

section MapLabel

variable {B : Bordism X Y} {L : T ⥤ C} {L' : S ⥤ C}

/-- **Relabelling** a labelled bordism along `G : C ⥤ D`. -/
def mapLabel (G : C ⥤ D) (F : LBordism B L L') : LBordism B (L ⋙ G) (L' ⋙ G) where
  label := F.label ⋙ G
  inl_comp := congrArg (· ⋙ G) F.inl_comp
  inr_comp := congrArg (· ⋙ G) F.inr_comp

/-- The cross labels of a relabelling are the images of the cross labels. -/
@[simp] theorem mapLabel_crossLabel (G : C ⥤ D) (F : LBordism B L L') {a : T} {b : S}
    (h : B.rel a b) : (F.mapLabel G).crossLabel h = G.map (F.crossLabel h) := by
  simp only [crossLabel, Functor.map_comp, eqToHom_map]
  rfl

end MapLabel

/-! ### Cylinders of natural transformations -/

section OfNatTrans

variable {L₁ L₂ L₃ : T ⥤ C}

/-- **The cylinder of a natural transformation** `β : L₁ ⟶ L₂`: the identity bordism of `X`, with
cross label `L₁.map (a ≤ a') ≫ β a'`. -/
def ofNatTrans (β : L₁ ⟶ L₂) : LBordism (Bordism.id X) L₁ L₂ :=
  ofCross (fun a a' (h : a ≤ a') => L₁.map (homOfLE h) ≫ β.app a')
    (fun _ _ _ f h => by
      rw [← Category.assoc, ← L₁.map_comp]
      rfl)
    (fun _ _ _ h g => by
      rw [Category.assoc, ← β.naturality, ← Category.assoc, ← L₁.map_comp]
      rfl)

theorem ofNatTrans_crossLabel (β : L₁ ⟶ L₂) {a a' : T} (h : (Bordism.id X).rel a a') :
    (ofNatTrans (X := X) β).crossLabel h =
      L₁.map (homOfLE ((Bordism.id_rel a a').1 h)) ≫ β.app a' :=
  ofCross_crossLabel _ _ _ h

/-- The cylinder of the identity transformation is the identity labelled bordism. -/
theorem ofNatTrans_id (L : T ⥤ C) : ofNatTrans (X := X) (𝟙 L) = LBordism.id L :=
  ext fun a a' h => by
    rw [ofNatTrans_crossLabel, id_crossLabel, NatTrans.id_app, Category.comp_id]

/-- **Cylinders compose**: the composite of the cylinders of `β` and `γ` is the cylinder of
`β ≫ γ`, over `Bordism.id_comp`. -/
theorem ofNatTrans_comp (β : L₁ ⟶ L₂) (γ : L₂ ⟶ L₃) :
    HEq ((ofNatTrans (X := X) β).comp (ofNatTrans γ)) (ofNatTrans (X := X) (β ≫ γ)) :=
  heq_of_crossLabel (Bordism.id_comp _) fun a c h h' => by
    obtain ⟨b, h₁, h₂⟩ : ∃ b, (Bordism.id X).rel a b ∧ (Bordism.id X).rel b c := _root_.id h
    rw [comp_crossLabel _ _ h h₁ h₂, ofNatTrans_crossLabel, ofNatTrans_crossLabel,
      ofNatTrans_crossLabel]
    simp only [Category.assoc, NatTrans.comp_app]
    rw [← β.naturality_assoc, ← L₁.map_comp_assoc]
    rfl

/-- **Relabelling is natural in the label functor**: for `α : G ⟶ G'`, relabelling `F` along `G`
then the cylinder of `α` equals the cylinder of `α` then relabelling along `G'`, over
`B ⨾ id = id ⨾ B`. -/
theorem mapLabel_comp_ofNatTrans {B : Bordism X Y} {L : T ⥤ C} {L' : S ⥤ C}
    (F : LBordism B L L') {G G' : C ⥤ D} (α : G ⟶ G') :
    HEq ((F.mapLabel G).comp (ofNatTrans (X := Y) (Functor.whiskerLeft L' α)))
      ((ofNatTrans (X := X) (Functor.whiskerLeft L α)).comp (F.mapLabel G')) :=
  heq_of_crossLabel ((Bordism.comp_id B).trans (Bordism.id_comp B).symm) fun a c h h' => by
    obtain ⟨b, h₁, h₂⟩ : ∃ b, B.rel a b ∧ (Bordism.id Y).rel b c := _root_.id h
    obtain ⟨b', h₁', h₂'⟩ : ∃ b', (Bordism.id X).rel a b' ∧ B.rel b' c := _root_.id h'
    rw [comp_crossLabel _ _ h h₁ h₂, comp_crossLabel _ _ h' h₁' h₂', ofNatTrans_crossLabel,
      ofNatTrans_crossLabel, mapLabel_crossLabel, mapLabel_crossLabel]
    simp only [Functor.comp_map, Functor.whiskerLeft_app, Category.assoc, ← α.naturality,
      ← G.map_comp_assoc, F.crossLabel_map, F.map_crossLabel]

end OfNatTrans

end LBordism

/-! ### Change of labels on `LTBord` -/

namespace LTBord

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- **Change of labels** along `G : C ⥤ D` (DD Def. 2.2.50): post-compose every labelling with
`G`. -/
noncomputable def map (G : C ⥤ D) : LTBord.{u} C ⥤ LTBord.{u} D where
  obj P := ⟨P.truss, P.label ⋙ G⟩
  map f := ⟨f.1, f.2.mapLabel G⟩
  map_id P := Sigma.ext rfl <| heq_of_eq <| LBordism.ext fun a a' h => by
    change (LBordism.mapLabel G (LBordism.id P.label)).crossLabel h =
      (LBordism.id (P.label ⋙ G)).crossLabel h
    rw [LBordism.mapLabel_crossLabel, LBordism.id_crossLabel, LBordism.id_crossLabel]
    rfl
  map_comp f g := Sigma.ext rfl <| heq_of_eq <| LBordism.ext fun a c h => by
    obtain ⟨b, h₁, h₂⟩ : ∃ b, f.1.rel a b ∧ g.1.rel b c := _root_.id h
    change (LBordism.mapLabel G (f.2.comp g.2)).crossLabel h =
      ((f.2.mapLabel G).comp (g.2.mapLabel G)).crossLabel h
    rw [LBordism.mapLabel_crossLabel, LBordism.comp_crossLabel _ _ h h₁ h₂,
      LBordism.comp_crossLabel _ _ h h₁ h₂, Functor.map_comp, LBordism.mapLabel_crossLabel,
      LBordism.mapLabel_crossLabel]

/-- Relabelling does not change the underlying bordisms. -/
theorem map_comp_forget (G : C ⥤ D) : map.{u} G ⋙ forget = forget := rfl

/-- **Relabelling along the identity** is the identity. -/
theorem map_id : map.{u} (𝟭 C) = 𝟭 (LTBord.{u} C) := rfl

/-- **Relabelling is strictly functorial**: relabelling along `G ⋙ H` is relabelling along `G`,
then along `H`. -/
theorem map_comp (G : C ⥤ D) (H : D ⥤ E) : map.{u} (G ⋙ H) = map G ⋙ map H := rfl

/-- The cylinder `P ⟶ ⟨P.truss, L⟩` of a natural transformation `P.label ⟶ L`. -/
def homOfNatTrans (P : LTBord.{u} C) {L : P.truss.carrier ⥤ C} (β : P.label ⟶ L) :
    P ⟶ ⟨P.truss, L⟩ :=
  ⟨Bordism.id P.truss.str, LBordism.ofNatTrans β⟩

theorem homOfNatTrans_id (P : LTBord.{u} C) : homOfNatTrans P (𝟙 P.label) = 𝟙 P :=
  Sigma.ext rfl (heq_of_eq (LBordism.ofNatTrans_id _))

theorem homOfNatTrans_comp (P : LTBord.{u} C) {L L' : P.truss.carrier ⥤ C} (β : P.label ⟶ L)
    (γ : L ⟶ L') :
    homOfNatTrans P β ≫ homOfNatTrans (⟨P.truss, L⟩ : LTBord.{u} C) γ =
      homOfNatTrans P (β ≫ γ) :=
  Sigma.ext (Bordism.id_comp _) (LBordism.ofNatTrans_comp β γ)

/-- **Change of labels along a natural transformation** `α : G ⟶ G'`: the components are the
cylinders of `P.label ◁ α`. -/
noncomputable def mapNatTrans {G G' : C ⥤ D} (α : G ⟶ G') : map.{u} G ⟶ map.{u} G' where
  app P := homOfNatTrans ((map G).obj P) (Functor.whiskerLeft P.label α)
  naturality _ _ f := Sigma.ext ((Bordism.comp_id f.1).trans (Bordism.id_comp f.1).symm)
    (f.2.mapLabel_comp_ofNatTrans α)

/-- `mapNatTrans` preserves identities. -/
theorem mapNatTrans_id (G : C ⥤ D) : mapNatTrans.{u} (𝟙 G) = 𝟙 (map G) := by
  ext P
  exact homOfNatTrans_id _

/-- `mapNatTrans` preserves composition. -/
theorem mapNatTrans_comp {G G' G'' : C ⥤ D} (α : G ⟶ G') (β : G' ⟶ G'') :
    mapNatTrans.{u} (α ≫ β) = (mapNatTrans α ≫ mapNatTrans β : map.{u} G ⟶ map G'') := by
  ext P
  exact (homOfNatTrans_comp ((map G).obj P) (Functor.whiskerLeft P.label α)
    (Functor.whiskerLeft P.label β)).symm

/-- **A natural isomorphism of label functors gives a natural isomorphism of relabellings.** -/
noncomputable def mapIso {G G' : C ⥤ D} (α : G ≅ G') : map.{u} G ≅ map.{u} G' where
  hom := mapNatTrans α.hom
  inv := mapNatTrans α.inv
  hom_inv_id := by rw [← mapNatTrans_comp, α.hom_inv_id, mapNatTrans_id]
  inv_hom_id := by rw [← mapNatTrans_comp, α.inv_hom_id, mapNatTrans_id]

end LTBord

end FCT.Truss
