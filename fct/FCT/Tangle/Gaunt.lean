module

public import FCT.Tangle.FixedBoundary
public import FCT.Truss.ZIter
public import FCT.Tangle.Globular

/-!
# Gaunt label categories and the double-cone tower (Wei Constr 4.21)

A category is **gaunt** if its isomorphisms are identities.  Posets are gaunt, and if `D` is
gaunt then so is `Zig D` (`Zig.gaunt`): an isomorphism of zigzags has a bijective singular map,
so equal lengths and the identity singular map, and its cross labels on the diagonal are
isomorphisms of `D`, hence identities.  So the iterated zigzag categories `ZIter n Bool` that
classify Boolean-labelled open towers are gaunt (`ZIter.gaunt`), and so are the iterated
fixed-boundary categories of `Zig.Boundary` (`Zig.Boundary.gaunt`).  This is what lets W's
equalities of labelled towers (Wei Def 4.20, Prop 4.22, Prop 4.23) be read natively through
isomorphisms of classifiers.

The **classifier** of iterated boundary conditions, `Zig.Boundary.classifier B : C ⥤ ZIter n Bool`
(TT `DoubleConeTower.classifier`), forgets the fixed ends level by level.  The **tower** of an
object `X` of the iterated fixed-boundary category is the open Boolean-labelled snoc tower over
a point classified by `X` (`Zig.Boundary.tower`, through `OLTower.tot`), and the **double-cone
tower** is the tower of the iterated double cone (`Zig.Boundary.doubleCone`, TT
`DoubleConeTower.doubleCone`, Constr 4.21).

## Main declarations

* `Gaunt`, `Gaunt.eq`, `Gaunt.hom_eq`, `Gaunt.functor_eq`, the instance for partial orders.
* **`Zig.gaunt`**, `ZIter.gaunt`, `Zig.Ends.gaunt`, `Zig.Boundary.gaunt`.
* `Zig.Boundary.classifier`, `Zig.Boundary.tower`, **`Zig.Boundary.doubleCone`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

universe u w

/-! ### Gaunt categories -/

/-- A category is **gaunt** if its isomorphisms are identities. -/
class Gaunt (D : Type*) [Category D] : Prop where
  eq_of_iso : ∀ {X Y : D} (f : X ≅ Y), ∃ h : X = Y, f.hom = eqToHom h

namespace Gaunt

variable {D : Type*} [Category D] [Gaunt D]

lemma eq {X Y : D} (f : X ≅ Y) : X = Y := (eq_of_iso f).1

lemma hom_eq {X Y : D} (f : X ≅ Y) : f.hom = eqToHom (eq f) := (eq_of_iso f).2

lemma eq_eqToHom {X Y : D} (f : X ⟶ Y) [IsIso f] : ∃ h : X = Y, f = eqToHom h :=
  eq_of_iso (asIso f)

/-- In a gaunt category, naturally isomorphic functors are equal. -/
lemma functor_eq {J : Type*} [Category J] {F G : J ⥤ D} (α : F ≅ G) : F = G := by
  refine CategoryTheory.Functor.ext (fun j => eq (α.app j)) fun i j f => ?_
  have h := α.hom.naturality f
  have hi := hom_eq (α.app i)
  have hj := hom_eq (α.app j)
  simp only [Iso.app_hom] at hi hj
  rw [hi, hj] at h
  rw [← Category.assoc, ← h]
  simp

/-- Partial orders are gaunt. -/
instance ofPartialOrder (P : Type*) [PartialOrder P] : Gaunt P :=
  ⟨fun f => ⟨le_antisymm (leOfHom f.hom) (leOfHom f.inv), Subsingleton.elim _ _⟩⟩

end Gaunt

/-! ### Zigzags in a gaunt category -/

namespace Zig

variable {D : Type*} [Category D]

open Hom

lemma crossLabel_congr_hom {X Y : Zig D} {f g : X ⟶ Y} (e : f = g) {a : Open X.len}
    {b : Open Y.len} (h : (bord f).rel a b) (h' : (bord g).rel a b) :
    (lab f).crossLabel h = (lab g).crossLabel h' := by
  subst e; rfl

lemma rel_id_iff {X : Zig D} {a b : Open X.len} : (bord (𝟙 X)).rel a b ↔ a ≤ b := Iff.rfl

/-- **Zigzags in a gaunt category form a gaunt category.** -/
instance gaunt [Gaunt D] : Gaunt (Zig D) := by
  refine ⟨fun {X Y} f => ?_⟩
  -- The singular maps are mutually inverse.
  have h₁ : (fs f.inv).comp (fs f.hom) = OrderHom.id := by
    rw [← fs_comp, f.hom_inv_id, fs_id]
  have h₂ : (fs f.hom).comp (fs f.inv) = OrderHom.id := by
    rw [← fs_comp, f.inv_hom_id, fs_id]
  obtain ⟨m, L⟩ := X
  obtain ⟨n, L'⟩ := Y
  have hmn : m = n := Fin.equiv_iff_eq.1 ⟨⟨fs f.hom, fs f.inv, fun j => by
    simpa using DFunLike.congr_fun h₁ j, fun j => by simpa using DFunLike.congr_fun h₂ j⟩⟩
  subst hmn
  have hfs : fs f.hom = OrderHom.id := by
    have := Subsingleton.elim (OrderIso.ofHomInv (fs f.hom) (fs f.inv) h₂ h₁) (OrderIso.refl _)
    ext j
    exact congrArg Fin.val (congrArg (fun e : Fin m ≃o Fin m => e j) this)
  have hfs' : fs f.inv = OrderHom.id := by
    rw [← h₁, hfs]; rfl
  have hb : bord f.hom = bord (𝟙 (⟨m, L⟩ : Zig D)) := by
    rw [bord_eq f.hom, bord_eq (𝟙 _), hfs, fs_id]
  have hb' : bord f.inv = bord (𝟙 (⟨m, L'⟩ : Zig D)) := by
    rw [bord_eq f.inv, bord_eq (𝟙 _), hfs', fs_id]
  have rel : ∀ a b, (bord f.hom).rel a b ↔ a ≤ b := fun a b => by rw [hb]; rfl
  have rel' : ∀ a b, (bord f.inv).rel a b ↔ a ≤ b := fun a b => by rw [hb']; rfl
  -- The diagonal cross labels are isomorphisms, hence identities.
  let c : ∀ a, L.obj a ⟶ L'.obj a := fun a => (lab f.hom).crossLabel ((rel a a).2 le_rfl)
  let d : ∀ a, L'.obj a ⟶ L.obj a := fun a => (lab f.inv).crossLabel ((rel' a a).2 le_rfl)
  have hcd : ∀ a, c a ≫ d a = 𝟙 _ := fun a => by
    refine (crossLabel_comp f.hom f.inv (show (bord (f.hom ≫ f.inv)).rel a a by
      rw [f.hom_inv_id]; exact le_rfl) _ _).symm.trans ?_
    rw [crossLabel_congr_hom f.hom_inv_id _ (show (bord (𝟙 _)).rel a a from le_refl a)]
    exact (crossLabel_id _).trans (map_homOfLE_refl _ _ _)
  have hdc : ∀ a, d a ≫ c a = 𝟙 _ := fun a => by
    refine (crossLabel_comp f.inv f.hom (show (bord (f.inv ≫ f.hom)).rel a a by
      rw [f.inv_hom_id]; exact le_rfl) _ _).symm.trans ?_
    rw [crossLabel_congr_hom f.inv_hom_id _ (show (bord (𝟙 _)).rel a a from le_refl a)]
    exact (crossLabel_id _).trans (map_homOfLE_refl _ _ _)
  let ci : ∀ a, L.obj a ≅ L'.obj a := fun a => ⟨c a, d a, hcd a, hdc a⟩
  have hobj : ∀ a, L.obj a = L'.obj a := fun a => Gaunt.eq (ci a)
  have hc : ∀ a, c a = eqToHom (hobj a) := fun a => Gaunt.hom_eq (ci a)
  -- Off the diagonal the cross labels are the diagonal ones followed by the labels.
  have hcross : ∀ {a b} (h : (bord f.hom).rel a b),
      (lab f.hom).crossLabel h = c a ≫ L'.map (homOfLE ((rel a b).1 h)) := fun h =>
    (LBordism.crossLabel_map (lab f.hom) _ _).symm
  have hL : L = L' := by
    refine CategoryTheory.Functor.ext hobj fun a b g => ?_
    have e₁ := LBordism.map_crossLabel (lab f.hom) g ((rel b b).2 le_rfl)
    have e₂ := hcross ((bord f.hom).isBordism.mono (leOfHom g) le_rfl ((rel b b).2 le_rfl))
    change L.map g ≫ c b = _ at e₁
    rw [e₂, hc, hc, Subsingleton.elim (homOfLE _) g] at e₁
    rw [← Category.assoc, ← e₁]
    simp
  subst hL
  refine ⟨rfl, ?_⟩
  refine Hom.ext' hb fun a b h h' => ?_
  rw [hcross h, hc]
  exact (Category.id_comp _).trans (crossLabel_id h').symm

end Zig

/-- **The iterated zigzag categories on a gaunt category are gaunt.** -/
theorem ZIter.gaunt {C : Type w} [Category.{w} C] [Gaunt C] : ∀ n, Gaunt (ZIter n C)
  | 0 => inferInstanceAs (Gaunt C)
  | n + 1 => by
    have := ZIter.gaunt (C := C) n
    exact inferInstanceAs (Gaunt (Zig (ZIter n C)))

instance ZIter.instGaunt {C : Type w} [Category.{w} C] [Gaunt C] (n : ℕ) : Gaunt (ZIter n C) :=
  ZIter.gaunt n

namespace Zig

variable {D : Type*} [Category D]

/-- **Fixed-boundary categories on a gaunt category are gaunt.** -/
instance Ends.gaunt [Gaunt D] {s t : D} : Gaunt (Ends s t) := by
  refine ⟨fun {X Y} f => ?_⟩
  let g : X.zig ≅ Y.zig := ⟨f.hom.1, f.inv.1, congrArg Subtype.val f.hom_inv_id,
    congrArg Subtype.val f.inv_hom_id⟩
  obtain ⟨X, hX, hX'⟩ := X
  obtain ⟨Y, hY, hY'⟩ := Y
  obtain ⟨h, hg⟩ := Gaunt.eq_of_iso g
  change X = Y at h
  subst h
  exact ⟨rfl, Subtype.ext hg⟩

namespace Boundary

/-- **The iterated fixed-boundary categories are gaunt.** -/
theorem gaunt : ∀ {n : ℕ} {C : Cat.{0, 0}}, Boundary n C → Gaunt C
  | _, _, .point => inferInstanceAs (Gaunt Bool)
  | _, _, .step B s t => by
    have := gaunt B
    exact inferInstanceAs (Gaunt (Ends s t))

/-! ### The double-cone tower -/

/-- **The classifier** of iterated boundary conditions (TT `DoubleConeTower.classifier`): forget
the fixed ends level by level. -/
noncomputable def classifier : {n : ℕ} → {C : Cat.{0, 0}} → Boundary n C → (C ⥤ ZIter n Bool)
  | _, _, .point => 𝟭 Bool
  | _, _, .step B s t => Ends.forget s t ⋙ Zig.map (classifier B)

/-- **The tower** of an object of an iterated fixed-boundary category: the open Boolean-labelled
snoc tower over a point that it classifies (TT `DoubleConeTower.tower`). -/
noncomputable def tower {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C) (X : C) :
    LSTower pointPoset.{0} n Bool :=
  let T := OLTower.tot n ((Functor.const pointPoset.{0}).obj ((classifier B).obj X))
  ⟨T.tower.top, T.tower.toSnoc, T.label⟩

/-- **The double-cone tower** (Wei Constr 4.21; TT `DoubleConeTower.doubleCone`): the tower of
the iterated double cone. -/
noncomputable def doubleCone {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C) :
    LSTower pointPoset.{0} n Bool :=
  tower B (terminal B).1

end Boundary

end Zig

end FCT.Truss
