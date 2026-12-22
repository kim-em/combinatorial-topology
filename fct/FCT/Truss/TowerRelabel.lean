module

public import FCT.Truss.SnocClassifier

/-!
# Relabelling labelled snoc towers

A functor `G : C ⥤ D` relabels a labelled snoc tower, keeping its tower (`LSTower.mapLabel`), and
relabels labelled coarsenings (`LSTower.Coarsening.mapLabel`).  If `G` is faithful and injective
on objects, postcomposition with `G` is injective (`Functor.postcomp_injective`), so labelled
coarsenings and isomorphisms of relabelled towers come from the towers themselves
(`LSTower.Coarsening.ofMapLabel`, `LSTower.exists_isIso_of_mapLabel`).  This is used with the
forgetful functors of fixed-boundary categories, which are faithful and injective on objects.

Totalising the last layer (`LSTower.unLast`) preserves isomorphisms
(`LSTower.exists_isIso_unLast`).

## Main declarations

* `Functor.postcomp_injective`.
* `LSTower.mapLabel`, `Coarsening.mapLabel`, `exists_isIso_mapLabel`.
* `Coarsening.ofMapLabel`, **`exists_isIso_of_mapLabel`**.
* `exists_isIso_unLast`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u₁ v₁ u₂ v₂ u₃ v₃

/-- **Postcomposition with a faithful functor that is injective on objects is injective.** -/
theorem Functor.postcomp_injective {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {J : Type u₃} [Category.{v₃} J] (G : C ⥤ D) [G.Faithful]
    (hG : Function.Injective G.obj) {L M : J ⥤ C} (h : L ⋙ G = M ⋙ G) : L = M := by
  have hobj : ∀ j, L.obj j = M.obj j := fun j => hG (Functor.congr_obj h j)
  refine CategoryTheory.Functor.ext hobj fun i j f => G.map_injective ?_
  have := Functor.congr_hom h f
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
  [Category.{v₂} D]

/-- **Relabelling** a labelled tower along `G : C ⥤ D`: the same tower, labelled by `L ⋙ G`. -/
def mapLabel (G : C ⥤ D) (A : LSTower B n C) : LSTower B n D := ⟨A.top, A.tower, A.label ⋙ G⟩

@[simp] lemma mapLabel_top (G : C ⥤ D) (A : LSTower B n C) : (A.mapLabel G).top = A.top := rfl
@[simp] lemma mapLabel_tower (G : C ⥤ D) (A : LSTower B n C) : (A.mapLabel G).tower = A.tower :=
  rfl
@[simp] lemma mapLabel_label (G : C ⥤ D) (A : LSTower B n C) :
    (A.mapLabel G).label = A.label ⋙ G := rfl

variable {A A' : LSTower B n C}

/-- A labelled coarsening of towers relabels. -/
def Coarsening.mapLabel (G : C ⥤ D) (c : Coarsening A A') :
    Coarsening (A.mapLabel G) (A'.mapLabel G) :=
  ⟨c.toFun, c.isCoarsening, by
    change (c.toFun.monotone.functor ⋙ A'.label) ⋙ G = A.label ⋙ G
    rw [c.label]⟩

/-- A labelled coarsening of relabelled towers, along a faithful functor injective on objects,
is a labelled coarsening of the towers. -/
def Coarsening.ofMapLabel (G : C ⥤ D) [G.Faithful] (hG : Function.Injective G.obj)
    (c : Coarsening (A.mapLabel G) (A'.mapLabel G)) : Coarsening A A' :=
  ⟨c.toFun, c.isCoarsening,
    Functor.postcomp_injective (L := c.toFun.monotone.functor ⋙ A'.label) G hG c.label⟩

/-- Relabelling preserves isomorphisms. -/
theorem exists_isIso_mapLabel (G : C ⥤ D) (h : ∃ c : Coarsening A A', c.IsIso) :
    ∃ c : Coarsening (A.mapLabel G) (A'.mapLabel G), c.IsIso := by
  obtain ⟨c, d, -, -⟩ := h
  exact ⟨c.mapLabel G, Coarsening.isIso_of_coarsening _ (d.mapLabel G)⟩

/-- **Isomorphisms of relabelled towers** along a faithful functor injective on objects are
isomorphisms of the towers. -/
theorem exists_isIso_of_mapLabel (G : C ⥤ D) [G.Faithful] (hG : Function.Injective G.obj)
    (h : ∃ c : Coarsening (A.mapLabel G) (A'.mapLabel G), c.IsIso) :
    ∃ c : Coarsening A A', c.IsIso := by
  obtain ⟨c, d, -, -⟩ := h
  exact ⟨c.ofMapLabel G hG, Coarsening.isIso_of_coarsening _ (d.ofMapLabel G hG)⟩

/-- **Totalising the last layer preserves isomorphisms.** -/
theorem exists_isIso_unLast {X Y : LSTower B n (Zig C)} (h : ∃ c : Coarsening X Y, c.IsIso) :
    ∃ c : Coarsening (unLast X) (unLast Y), c.IsIso := by
  obtain ⟨c, d, -, -⟩ := h
  exact ⟨c.unLast, Coarsening.isIso_of_coarsening _ d.unLast⟩

end LSTower

end FCT.Truss
