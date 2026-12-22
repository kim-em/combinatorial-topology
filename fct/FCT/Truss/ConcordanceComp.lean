module

public import FCT.Truss.Concordance

/-!
# Composition of concordances

Dorn–Douglas, *Framed combinatorial topology*, Def. 2.1.96 (bundle bordisms, composed fibrewise)
and the resulting rule `χ(v ∘ u) = χ v ∘ χ u` (Obs. 2.1.100)
(`docs/ReferenceResults.md` row `BU4`).  Two cylinder functors with a common end are glued to one
functor on the prism `B × [2]` (`Cyl₂ B`).  Restricting that functor along the face `0 ≤ 2`
gives the composite, and its transformation is the vertical composite of the two transformations.

* `Cyl₂ B`: the prism `B × [2]`, a structure with the product order (as for `Cyl`, so that its
  category is the preorder one).
* `cylFace₀`, `cylFace₁`, `cylFace₂ : Cyl B ⥤ Cyl₂ B`: the faces missing level `0`, `1`, `2`.
* `glue₂ α β : Cyl₂ B ⥤ D` for `α : G₀ ⟶ G₁` and `β : G₁ ⟶ G₂`, with faces
  `cylFace₂_comp_glue₂ : cylFace₂ ⋙ glue₂ α β = glue α`, `cylFace₀_comp_glue₂ : … = glue β` and
  **`cylFace₁_comp_glue₂ : cylFace₁ ⋙ glue₂ α β = glue (α ≫ β)`**.
* `cylComp F F'`: the composite of cylinder functors with strict common end, glued over the prism
  and restricted along `0 ≤ 2`.  `cylinderEquiv_cylComp` says that `cylinderEquiv` takes it to
  vertical composition.  The other two faces of the prism are `F` and `F'`
  (`cylFace₂_comp_glue₂_cylinderEquiv`, `cylFace₀_comp_glue₂_cylinderEquiv`).
* Bundles: `Bundle.compWitness α β := Bundle.ofFunctor (glue₂ α β)`, the bundle over the prism
  that witnesses the composite, and `Bundle.compWitnessFaceIso`.  The latter says that its face
  `0 ≤ 2` is classified by the classifying functor of `Bundle.ofNatTrans (α ≫ β)`.

Wei's development was not consulted.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

section Prism

/-- The **prism** `B × [2]` on a poset, with the product order. -/
structure Cyl₂ (B : Type u) : Type u where
  /-- The point of the base. -/
  base : B
  /-- The level, `0`, `1` or `2`. -/
  level : Fin 3

instance (B : Type u) [PartialOrder B] : PartialOrder (Cyl₂ B) where
  le z w := z.base ≤ w.base ∧ z.level ≤ w.level
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h h'
    exact congrArg₂ Cyl₂.mk (le_antisymm h.1 h'.1) (le_antisymm h.2 h'.2)

variable {B : Type u} [PartialOrder B] {D : Type u₁} [Category.{v₁} D]

/-- The face `{1, 2}` of the prism, missing level `0`. -/
def cylFace₀ : Cyl B ⥤ Cyl₂ B :=
  (show Monotone (fun z : Cyl B => (⟨z.base, z.level.succ⟩ : Cyl₂ B)) from
    fun _ _ h => ⟨h.1, Fin.succ_le_succ_iff.2 h.2⟩).functor

/-- The face `{0, 2}` of the prism, missing level `1`: the long edge `0 ≤ 2`. -/
def cylFace₁ : Cyl B ⥤ Cyl₂ B :=
  (show Monotone (fun z : Cyl B => (⟨z.base, ⟨2 * z.level.val, by omega⟩⟩ : Cyl₂ B)) from
    fun _ _ h => ⟨h.1, show 2 * _ ≤ 2 * _ from Nat.mul_le_mul_left 2 h.2⟩).functor

/-- The face `{0, 1}` of the prism, missing level `2`. -/
def cylFace₂ : Cyl B ⥤ Cyl₂ B :=
  (show Monotone (fun z : Cyl B => (⟨z.base, z.level.castSucc⟩ : Cyl₂ B)) from
    fun _ _ h => ⟨h.1, Fin.castSucc_le_castSucc_iff.2 h.2⟩).functor

variable {G₀ G₁ G₂ : B ⥤ D} (α : G₀ ⟶ G₁) (β : G₁ ⟶ G₂)

/-- The objects of the glued prism functor: `Gᵢ` on level `i`. -/
def glue₂Obj (G₀ G₁ G₂ : B ⥤ D) : Cyl₂ B → D
  | ⟨x, ⟨0, _⟩⟩ => G₀.obj x
  | ⟨x, ⟨1, _⟩⟩ => G₁.obj x
  | ⟨x, ⟨2, _⟩⟩ => G₂.obj x
  | ⟨x, ⟨_ + 3, _⟩⟩ => G₀.obj x

/-- The arrows of the glued prism functor. -/
def glue₂Map : ∀ z w : Cyl₂ B, z ≤ w → (glue₂Obj G₀ G₁ G₂ z ⟶ glue₂Obj G₀ G₁ G₂ w)
  | ⟨_, ⟨0, _⟩⟩, ⟨_, ⟨0, _⟩⟩, h => G₀.map (homOfLE h.1)
  | ⟨_, ⟨0, _⟩⟩, ⟨y, ⟨1, _⟩⟩, h => G₀.map (homOfLE h.1) ≫ α.app y
  | ⟨_, ⟨0, _⟩⟩, ⟨y, ⟨2, _⟩⟩, h => G₀.map (homOfLE h.1) ≫ α.app y ≫ β.app y
  | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨1, _⟩⟩, h => G₁.map (homOfLE h.1)
  | ⟨_, ⟨1, _⟩⟩, ⟨y, ⟨2, _⟩⟩, h => G₁.map (homOfLE h.1) ≫ β.app y
  | ⟨_, ⟨2, _⟩⟩, ⟨_, ⟨2, _⟩⟩, h => G₂.map (homOfLE h.1)
  | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨0, _⟩⟩, h => absurd (show 1 ≤ 0 from h.2) (by omega)
  | ⟨_, ⟨2, _⟩⟩, ⟨_, ⟨0, _⟩⟩, h => absurd (show 2 ≤ 0 from h.2) (by omega)
  | ⟨_, ⟨2, _⟩⟩, ⟨_, ⟨1, _⟩⟩, h => absurd (show 2 ≤ 1 from h.2) (by omega)
  | ⟨_, ⟨_ + 3, hn⟩⟩, _, _ => absurd hn (by omega)
  | ⟨_, ⟨0, _⟩⟩, ⟨_, ⟨_ + 3, hn⟩⟩, _ => absurd hn (by omega)
  | ⟨_, ⟨1, _⟩⟩, ⟨_, ⟨_ + 3, hn⟩⟩, _ => absurd hn (by omega)
  | ⟨_, ⟨2, _⟩⟩, ⟨_, ⟨_ + 3, hn⟩⟩, _ => absurd hn (by omega)

/-- **The prism functor glued from two composable natural transformations** `α : G₀ ⟶ G₁` and
`β : G₁ ⟶ G₂`: the functor `B × [2] ⥤ D` with levels `G₀`, `G₁`, `G₂`. -/
def glue₂ : Cyl₂ B ⥤ D where
  obj := glue₂Obj G₀ G₁ G₂
  map f := glue₂Map α β _ _ (leOfHom f)
  map_id := by
    rintro ⟨x, ⟨_ | _ | _ | n, hn⟩⟩
    · exact G₀.map_id x
    · exact G₁.map_id x
    · exact G₂.map_id x
    · omega
  map_comp := by
    rintro ⟨x, ⟨_ | _ | _ | n, hn⟩⟩ ⟨y, ⟨_ | _ | _ | m, hm⟩⟩ ⟨z, ⟨_ | _ | _ | k, hk⟩⟩ f g
    all_goals try first
      | omega
      | exact absurd (Fin.mk_le_mk.1 (leOfHom f).2) (by omega)
      | exact absurd (Fin.mk_le_mk.1 (leOfHom g).2) (by omega)
    all_goals first
      | (change G₀.map _ = G₀.map _ ≫ G₀.map _; rw [← G₀.map_comp]; rfl)
      | (change G₁.map _ = G₁.map _ ≫ G₁.map _; rw [← G₁.map_comp]; rfl)
      | (change G₂.map _ = G₂.map _ ≫ G₂.map _; rw [← G₂.map_comp]; rfl)
      | (change G₀.map _ ≫ α.app z ≫ β.app z = G₀.map _ ≫ G₀.map _ ≫ α.app z ≫ β.app z
         rw [← G₀.map_comp_assoc]; rfl)
      | (change G₀.map _ ≫ α.app z = G₀.map _ ≫ G₀.map _ ≫ α.app z
         rw [← G₀.map_comp_assoc]; rfl)
      | (change G₁.map _ ≫ β.app z = G₁.map _ ≫ G₁.map _ ≫ β.app z
         rw [← G₁.map_comp_assoc]; rfl)
      | (change G₀.map _ ≫ α.app z = (G₀.map _ ≫ α.app y) ≫ G₁.map _
         rw [Category.assoc, ← α.naturality, ← G₀.map_comp_assoc]; rfl)
      | (change G₁.map _ ≫ β.app z = (G₁.map _ ≫ β.app y) ≫ G₂.map _
         rw [Category.assoc, ← β.naturality, ← G₁.map_comp_assoc]; rfl)
      | (change G₀.map _ ≫ α.app z ≫ β.app z = (G₀.map _ ≫ α.app y) ≫ G₁.map _ ≫ β.app z
         rw [Category.assoc, ← α.naturality_assoc, ← G₀.map_comp_assoc]; rfl)
      | (change G₀.map _ ≫ α.app z ≫ β.app z = (G₀.map _ ≫ α.app y ≫ β.app y) ≫ G₂.map _
         rw [Category.assoc, Category.assoc, ← β.naturality, ← α.naturality_assoc,
           ← G₀.map_comp_assoc]; rfl)

/-- The face `{0, 1}` of `glue₂ α β` is `glue α`. -/
theorem cylFace₂_comp_glue₂ : cylFace₂ ⋙ glue₂ α β = glue α := by
  fapply CategoryTheory.Functor.ext
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩
    · rfl
    · rfl
    · omega
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩ ⟨y, ⟨_ | _ | m, hm⟩⟩ f
    all_goals try first
      | omega
      | exact absurd (Fin.mk_le_mk.1 (leOfHom f).2) (by omega)
    all_goals
      erw [Category.id_comp, Category.comp_id]
      rfl

/-- The face `{1, 2}` of `glue₂ α β` is `glue β`. -/
theorem cylFace₀_comp_glue₂ : cylFace₀ ⋙ glue₂ α β = glue β := by
  fapply CategoryTheory.Functor.ext
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩
    · rfl
    · rfl
    · omega
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩ ⟨y, ⟨_ | _ | m, hm⟩⟩ f
    all_goals try first
      | omega
      | exact absurd (Fin.mk_le_mk.1 (leOfHom f).2) (by omega)
    all_goals
      erw [Category.id_comp, Category.comp_id]
      rfl

/-- **The long edge of the glued prism is the vertical composite**: the face `{0, 2}` of
`glue₂ α β` is `glue (α ≫ β)`. -/
theorem cylFace₁_comp_glue₂ : cylFace₁ ⋙ glue₂ α β = glue (α ≫ β) := by
  fapply CategoryTheory.Functor.ext
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩
    · rfl
    · rfl
    · omega
  · rintro ⟨x, ⟨_ | _ | n, hn⟩⟩ ⟨y, ⟨_ | _ | m, hm⟩⟩ f
    all_goals try first
      | omega
      | exact absurd (Fin.mk_le_mk.1 (leOfHom f).2) (by omega)
    all_goals
      erw [Category.id_comp, Category.comp_id]
      rfl

/-- The transformation of the long edge of `glue₂ α β` is `α ≫ β`. -/
@[simp] theorem cylTrans_cylFace₁_comp_glue₂_app (x : B) :
    (cylTrans (cylFace₁ ⋙ glue₂ α β)).app x = α.app x ≫ β.app x := by
  change G₀.map (𝟙 x) ≫ α.app x ≫ β.app x = _
  rw [G₀.map_id, Category.id_comp]

variable {G H K : B ⥤ D}

/-- **The composite of two cylinder functors with a common end**: glue them over the prism and
restrict along `0 ≤ 2`. -/
def cylComp (F : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H})
    (F' : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = H ∧ cylEnd 1 ⋙ F = K}) :
    {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = K} :=
  ⟨cylFace₁ ⋙ glue₂ (cylinderEquiv F) (cylinderEquiv F'), by
    rw [cylFace₁_comp_glue₂ (cylinderEquiv F) (cylinderEquiv F')]
    exact ⟨cylEnd_zero_comp_glue _, cylEnd_one_comp_glue _⟩⟩

/-- **Composition of concordances is vertical composition** of natural transformations (functor
side). -/
theorem cylinderEquiv_cylComp (F : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H})
    (F' : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = H ∧ cylEnd 1 ⋙ F = K}) :
    cylinderEquiv (cylComp F F') = cylinderEquiv F ≫ cylinderEquiv F' := by
  rw [← Equiv.eq_symm_apply]
  exact Subtype.ext (cylFace₁_comp_glue₂ _ _)

/-- The face `{0, 1}` of the prism glued from `F` and `F'` is `F`. -/
theorem cylFace₂_comp_glue₂_cylinderEquiv
    (F : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H})
    (F' : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = H ∧ cylEnd 1 ⋙ F = K}) :
    cylFace₂ ⋙ glue₂ (cylinderEquiv F) (cylinderEquiv F') = F.1 := by
  rw [cylFace₂_comp_glue₂]
  exact congrArg Subtype.val (cylinderEquiv.symm_apply_apply F)

/-- The face `{1, 2}` of the prism glued from `F` and `F'` is `F'`. -/
theorem cylFace₀_comp_glue₂_cylinderEquiv
    (F : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = G ∧ cylEnd 1 ⋙ F = H})
    (F' : {F : Cyl B ⥤ D // cylEnd 0 ⋙ F = H ∧ cylEnd 1 ⋙ F = K}) :
    cylFace₀ ⋙ glue₂ (cylinderEquiv F) (cylinderEquiv F') = F'.1 := by
  rw [cylFace₀_comp_glue₂]
  exact congrArg Subtype.val (cylinderEquiv.symm_apply_apply F')

end Prism

/-! ### Bundles -/

namespace Bundle

variable {B : Type u} [PartialOrder B] {G₀ G₁ G₂ : B ⥤ TBord.{u}} (α : G₀ ⟶ G₁) (β : G₁ ⟶ G₂)

/-- **The composition witness** of `α` and `β`: the bundle over the prism `B × [2]` totalizing
`glue₂ α β` (DD Def. 2.1.96; compare the proof of Lemma 2.2.43). -/
def compWitness : Bundle (Cyl₂ B) (Total (glue₂ α β)) := ofFunctor (glue₂ α β)

/-- The long edge of the composition witness is classified by the classifying functor of the
concordance of `α ≫ β`. -/
noncomputable def compWitnessFaceIso :
    cylFace₁ ⋙ (compWitness α β).toFunctor ≅ (ofNatTrans (α ≫ β)).toFunctor :=
  Functor.isoWhiskerLeft cylFace₁ (toFunctorOfFunctorIso (glue₂ α β)) ≪≫
    eqToIso (cylFace₁_comp_glue₂ α β) ≪≫ (toFunctorOfNatTransIso (α ≫ β)).symm

end Bundle

end FCT.Truss
