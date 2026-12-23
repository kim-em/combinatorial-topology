module

public import FCT.Truss.LabelledBundleFunctor
public import FCT.Truss.Relabel

/-!
# Duality of labelled 1-trusses and labelled bordisms

Dualising a `C`-labelled 1-truss `(T, L)` reverses the face order, exchanges singular and regular
elements and takes the opposite labelling `Tᵒᵈ ⥤ Cᵒᵖ`.  A labelled bordism `(T, L) ⇸ (S, L')`
dualises to a labelled bordism `(S†, L'ᵒᵖ) ⇸ (T†, Lᵒᵖ)` over the converse relation, with the
opposite cross labels.  This is contravariant and involutive (Dorn–Douglas, *Framed combinatorial
topology*, Def. 2.164 and Obs. 2.165 at a point base, the labelled form of Constr. 2.48;
`docs/ReferenceResults.md` row `LB5`).

## Main declarations

* `OneTrussStr.dualLabel L : Tᵒᵈ ⥤ Cᵒᵖ`, the opposite labelling.
* `LBordism.dual`: the dual labelled bordism over `Bordism.dual`, with cross labels
  `LBordism.dual_crossLabel` the opposite arrows.
* **`LTBord.dualFunctor : LTBord C ⥤ (LTBord Cᵒᵖ)ᵒᵖ`**, over `TBord.dualFunctor`
  (`LTBord.dualFunctor_forget`).
* **`LTBord.dualDualIso`**: the double dual, relabelled along `Cᵒᵖᵒᵖ ⥤ C`, is naturally isomorphic
  to the identity, so `dualFunctor` is an equivalence (as for `TBord.dualDualIso`, not packaged as
  `≌`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Opposite

universe u v w u₁ v₁

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w} [PartialOrder U]
  {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}
  {C : Type u₁} [Category.{v₁} C]

/-- **The opposite labelling** `Tᵒᵈ ⥤ Cᵒᵖ` of a labelling `T ⥤ C`. -/
def OneTrussStr.dualLabel (L : T ⥤ C) : Tᵒᵈ ⥤ Cᵒᵖ where
  obj a := op (L.obj (OrderDual.ofDual a))
  map {a a'} f := (L.map (homOfLE (show OrderDual.ofDual a' ≤ OrderDual.ofDual a from leOfHom f))).op
  map_id _ := by rw [← op_id, ← L.map_id]; rfl
  map_comp _ _ := by rw [← op_comp, ← L.map_comp]; rfl

@[simp] lemma OneTrussStr.dualLabel_obj (L : T ⥤ C) (a : Tᵒᵈ) :
    (OneTrussStr.dualLabel L).obj a = op (L.obj (OrderDual.ofDual a)) := rfl

lemma OneTrussStr.dualLabel_map (L : T ⥤ C) {a a' : Tᵒᵈ} (f : a ⟶ a') :
    (OneTrussStr.dualLabel L).map f =
      (L.map (homOfLE (show OrderDual.ofDual a' ≤ OrderDual.ofDual a from leOfHom f))).op := rfl

open OneTrussStr

namespace LBordism

variable {B : Bordism X Y} {L : T ⥤ C} {L' : S ⥤ C}

/-- **The dual labelled bordism** `(S†, L'ᵒᵖ) ⇸ (T†, Lᵒᵖ)` over the converse relation, with the
opposite cross labels. -/
def dual (F : LBordism B L L') : LBordism B.dual (dualLabel L') (dualLabel L) :=
  ofCross (B := B.dual) (fun _ _ h => (F.crossLabel (show B.rel _ _ from h)).op)
    (fun _ b' _ f h => congrArg Quiver.Hom.op
      (F.crossLabel_map (b := OrderDual.ofDual b') h (homOfLE (leOfHom f))))
    (fun _ a _ h g => congrArg Quiver.Hom.op
      (F.map_crossLabel (a' := OrderDual.ofDual a) (homOfLE (leOfHom g)) h))

@[simp] theorem dual_crossLabel (F : LBordism B L L') {b : Sᵒᵈ} {a : Tᵒᵈ} (h : B.dual.rel b a) :
    F.dual.crossLabel h = (F.crossLabel (show B.rel _ _ from h)).op :=
  ofCross_crossLabel _ _ _ h

/-- The dual of an identity labelled bordism is the identity. -/
theorem dual_id (L : T ⥤ C) :
    (LBordism.id (X := X) L).dual = LBordism.id (X := X.dual) (dualLabel L) :=
  ext fun a a' h => by
    rw [dual_crossLabel, id_crossLabel]
    exact (id_crossLabel (X := X.dual) (dualLabel L) h).symm

/-- **Duality reverses composition** of labelled bordisms, over `Bordism.dual_comp`. -/
theorem dual_comp {B' : Bordism Y Z} {L'' : U ⥤ C} (F : LBordism B L L') (G : LBordism B' L' L'') :
    HEq (F.comp G).dual (G.dual.comp F.dual) :=
  heq_of_crossLabel (Bordism.dual_comp B B') fun c a h h' => by
    obtain ⟨b, h₁, h₂⟩ : ∃ b, B'.rel b (OrderDual.ofDual c) ∧ B.rel (OrderDual.ofDual a) b := by
      obtain ⟨b, h₁, h₂⟩ := h'
      exact ⟨OrderDual.ofDual b, h₁, h₂⟩
    rw [dual_crossLabel, comp_crossLabel _ _ _ h₂ h₁,
      comp_crossLabel _ _ h' (b := OrderDual.toDual b) h₁ h₂]
    exact op_comp.trans
      (congrArg₂ (· ≫ ·) (dual_crossLabel G h₁).symm (dual_crossLabel F h₂).symm)

/-- The naturality square of the double-dual comparison, on cross labels. -/
theorem dualDual_comp_ofIso (F : LBordism B L L')
    (he : X.dualDualIso.toOrderIso.monotone.functor ⋙ L = dualLabel (dualLabel L) ⋙ unopUnop C)
    (he' : Y.dualDualIso.toOrderIso.monotone.functor ⋙ L' =
      dualLabel (dualLabel L') ⋙ unopUnop C) {a : Tᵒᵈᵒᵈ} {c : S}
    (h₁ : (B.dual.dual.comp (Bordism.ofIso Y.dualDualIso)).rel a c)
    (h₂ : ((Bordism.ofIso X.dualDualIso).comp B).rel a c) :
    ((F.dual.dual.mapLabel (unopUnop C)).comp (ofIso Y.dualDualIso he')).crossLabel h₁ =
      ((ofIso X.dualDualIso he).comp F).crossLabel h₂ := by
  have hac : B.rel (OrderDual.ofDual (OrderDual.ofDual a)) c := by
    obtain ⟨b', h₁', h₂'⟩ := h₂
    exact B.isBordism.mono h₁' le_rfl h₂'
  have hac' : B.dual.dual.rel a (OrderDual.toDual (OrderDual.toDual c)) := hac
  rw [comp_crossLabel _ _ h₁ hac' ((Bordism.ofIso_rel _).2 le_rfl),
    comp_crossLabel _ _ h₂ (b := OrderDual.ofDual (OrderDual.ofDual a))
      ((Bordism.ofIso_rel _).2 le_rfl) hac,
    ofIso_crossLabel, ofIso_crossLabel, mapLabel_crossLabel, dual_crossLabel]
  erw [dual_crossLabel, L'.map_id, L.map_id]
  erw [Category.comp_id, Category.comp_id, eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

end LBordism

namespace LTBord

/-- The dual of a `C`-labelled 1-truss, a `Cᵒᵖ`-labelled 1-truss. -/
def dual (P : LTBord.{u} C) : LTBord.{u} Cᵒᵖ where
  truss := TBord.of P.truss.str.dual
  label := dualLabel (T := P.truss.carrier) P.label

/-- **Labelled duality** `TBord_{/C} → (TBord_{/Cᵒᵖ})ᵒᵖ` (DD Def. 2.164 and Obs. 2.165 at a point base):
dualise the 1-truss and the bordism, and take opposite labels. -/
noncomputable def dualFunctor : LTBord.{u} C ⥤ (LTBord.{u} Cᵒᵖ)ᵒᵖ where
  obj P := op P.dual
  map {P Q} f := Quiver.Hom.op (show Q.dual ⟶ P.dual from ⟨f.1.dual, f.2.dual⟩)
  map_id P := congrArg Quiver.Hom.op <|
    Sigma.ext (Bordism.dual_id P.truss.str) (heq_of_eq (LBordism.dual_id P.label))
  map_comp f g := congrArg Quiver.Hom.op <|
    Sigma.ext (Bordism.dual_comp f.1 g.1) (LBordism.dual_comp f.2 g.2)

/-- Labelled duality lies over the unlabelled duality, on objects. -/
theorem dualFunctor_obj_truss (P : LTBord.{u} C) :
    (dualFunctor.obj P).unop.truss = (TBord.dualFunctor.obj P.truss).unop := rfl

/-- Labelled duality lies over the unlabelled duality, on morphisms. -/
theorem dualFunctor_map_fst {P Q : LTBord.{u} C} (f : P ⟶ Q) :
    (dualFunctor.map f).unop.1 = Bordism.dual f.1 := rfl

/-- The comparison of the double dual of `P`, relabelled along `Cᵒᵖᵒᵖ ⥤ C`, with `P`. -/
noncomputable def dualDualIsoApp (P : LTBord.{u} C) :
    (map (unopUnop C)).obj P.dual.dual ≅ P :=
  isoOfIso P.truss.str.dualDualIso <| by
    fapply CategoryTheory.Functor.ext
    · intro _; rfl
    · intro a b f
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

/-- **Labelled duality is involutive**: the double dual, relabelled along `Cᵒᵖᵒᵖ ⥤ C`, is
naturally isomorphic to the identity of `LTBord C`, with components `dualDualIsoApp`. -/
noncomputable def dualDualIso :
    dualFunctor.{u} (C := C) ⋙ (dualFunctor.{u} (C := Cᵒᵖ)).op ⋙ unopUnop (LTBord.{u} Cᵒᵖᵒᵖ) ⋙
      map (unopUnop C) ≅ 𝟭 (LTBord.{u} C) :=
  NatIso.ofComponents dualDualIsoApp fun {P Q} f => by
    refine Sigma.ext ?_ ?_
    · exact TBord.dualDualIso.hom.naturality f.1
    · refine LBordism.heq_of_crossLabel (TBord.dualDualIso.hom.naturality f.1) fun a c h h' => ?_
      exact LBordism.dualDual_comp_ofIso f.2 _ _ h h'

end LTBord

end FCT.Truss
