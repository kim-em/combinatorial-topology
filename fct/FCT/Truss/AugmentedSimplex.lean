module

public import FCT.Truss.Zigzag
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic

/-!
# Open 1-trusses and bordisms form the augmented simplex category

A bordism `Open k ⇸ Open l` of open coordinate 1-trusses is determined by its singular map, an
arbitrary monotone map `Fin k → Fin l` (the endpoint condition of DD Lemma 2.1.53 is vacuous for
open 1-trusses).  So open 1-trusses and bordisms form a category equivalent to Mathlib's
`AugmentedSimplexCategory = WithInitial SimplexCategory`, with `Open 0` the augmentation
(`docs/ReferenceResults.md` row `BD10`; DD do not state it, it is immediate from Lemma 2.1.53).

## Main declarations

* `TBord.isOpen`, `OpenTBord`: the full subcategory of open 1-trusses (in `Type`).
* `AugmentedSimplex.card` (`star ↦ 0`, `[n] ↦ n + 1`) and `AugmentedSimplex.toOrd`, the monotone
  map of a morphism (`toOrd_id`, `toOrd_comp`, `toOrd_injective`).
* `Coord.openBordism_id`, `Coord.openBordism_comp`, `Coord.openBordism_injective`.
* `AugmentedSimplex.toTBord : AugmentedSimplexCategory ⥤ TBord`, `[n] ↦ Open (n + 1)`, on
  morphisms `Coord.openBordism`; full and faithful.
* **`AugmentedSimplex.equivalence : AugmentedSimplexCategory ≌ OpenTBord`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord

/-- The 1-trusses of `TBord` (in `Type`) that are open. -/
def TBord.isOpen : ObjectProperty TBord.{0} := fun X => X.str.IsOpen

/-- **Open 1-trusses and bordisms.** -/
abbrev OpenTBord := TBord.isOpen.FullSubcategory

namespace Coord

/-- The bordism of the identity is the identity. -/
theorem openBordism_id (k : ℕ) : openBordism (OrderHom.id : Fin k →o Fin k) =
    Bordism.id (str (2 * k + 1) 1) :=
  (eq_openBordism _ _ fun _ => le_refl _).symm

/-- `openBordism` is functorial. -/
theorem openBordism_comp {k l m : ℕ} (f : Fin k →o Fin l) (g : Fin l →o Fin m) :
    openBordism (g.comp f) = (openBordism f).comp (openBordism g) :=
  (eq_openBordism _ _ fun j => (Bordism.comp_rel _ _ _ _).2
    ⟨Open.sing (f j), openBordism_sing f j, openBordism_sing g (f j)⟩).symm

/-- `openBordism` is injective. -/
theorem openBordism_injective {k l : ℕ} {f g : Fin k →o Fin l}
    (h : openBordism f = openBordism g) : f = g := by
  ext j
  have h₁ := openBordism_sing g j
  rw [← h] at h₁
  have e := (openBordism f).isBordism.sing_unique _ _ _ (Open.sing_dim (f j)) (Open.sing_dim (g j))
    (openBordism_sing f j) h₁ (Open.sing_dim j)
  have := congrArg (fun b : Open l => b.idx.val) e
  simp only [Open.sing] at this
  omega

end Coord

namespace AugmentedSimplex

/-- The number of singular elements: `star ↦ 0`, `[n] ↦ n + 1`. -/
def card : AugmentedSimplexCategory → ℕ
  | .star => 0
  | .of x => x.len + 1

/-- The monotone map of a morphism of `Δ₊`. -/
def toOrd : {X Y : AugmentedSimplexCategory} → (X ⟶ Y) → (Fin (card X) →o Fin (card Y))
  | .star, _, _ => ⟨fun j => j.elim0, fun j => j.elim0⟩
  | .of _, .of _, f => SimplexCategory.Hom.toOrderHom (show _ ⟶ _ from f)
  | .of _, .star, f => (show PEmpty from f).elim

theorem toOrd_id : ∀ X : AugmentedSimplexCategory, toOrd (𝟙 X) = OrderHom.id
  | .star => OrderHom.ext _ _ (funext fun j => j.elim0)
  | .of _ => rfl

theorem toOrd_comp : ∀ {X Y Z : AugmentedSimplexCategory} (f : X ⟶ Y) (g : Y ⟶ Z),
    toOrd (f ≫ g) = (toOrd g).comp (toOrd f)
  | .star, _, _, _, _ => OrderHom.ext _ _ (funext fun j => j.elim0)
  | .of _, .of _, .of _, _, _ => rfl
  | .of _, .of _, .star, _, g => (show PEmpty from g).elim
  | .of _, .star, _, f, _ => (show PEmpty from f).elim

theorem toOrd_injective : ∀ {X Y : AugmentedSimplexCategory} {f g : X ⟶ Y},
    toOrd f = toOrd g → f = g
  | .star, .star, _, _, _ => rfl
  | .star, .of _, _, _, _ => rfl
  | .of _, .of _, _, _, h => SimplexCategory.Hom.ext _ _ h
  | .of _, .star, f, _, _ => (show PEmpty from f).elim

/-- **`Δ₊` as open 1-trusses and bordisms**: `[n] ↦ Open (n + 1)`, the augmentation `↦ Open 0`. -/
noncomputable def toTBord : AugmentedSimplexCategory ⥤ TBord.{0} where
  obj X := TBord.of (str (2 * card X + 1) 1)
  map f := openBordism (toOrd f)
  map_id X := by
    change openBordism (toOrd (𝟙 X)) = Bordism.id _
    rw [toOrd_id, openBordism_id]
  map_comp f g := by
    change openBordism (toOrd (f ≫ g)) = (openBordism (toOrd f)).comp (openBordism (toOrd g))
    rw [toOrd_comp, openBordism_comp]

/-- The monotone map of singular indices of a bordism of open coordinate 1-trusses. -/
def fsOf {k l : ℕ} (B : Bordism (str (2 * k + 1) 1) (str (2 * l + 1) 1)) : Fin k →o Fin l where
  toFun j := Open.singIdx (B.sing ⟨Open.sing j, Open.sing_dim j⟩).1
    (B.sing ⟨Open.sing j, Open.sing_dim j⟩).2
  monotone' j j' hjj := by
    have h := Bordism.sing_mono B ⟨Open.sing j, Open.sing_dim j⟩ ⟨Open.sing j', Open.sing_dim j'⟩
      (by rw [str_fLE]; show 2 * j.val + 1 ≤ 2 * j'.val + 1; have : j.val ≤ j'.val := hjj; omega)
    rw [str_fLE] at h
    show _ / 2 ≤ _ / 2
    exact Nat.div_le_div_right h

theorem eq_openBordism_fsOf {k l : ℕ} (B : Bordism (str (2 * k + 1) 1) (str (2 * l + 1) 1)) :
    B = openBordism (fsOf B) :=
  eq_openBordism _ B fun j => by
    change B.rel _ (Open.sing (Open.singIdx (B.sing ⟨Open.sing j, Open.sing_dim j⟩).1
      (B.sing ⟨Open.sing j, Open.sing_dim j⟩).2))
    erw [Open.sing_singIdx]
    exact B.rel_sing ⟨Open.sing j, Open.sing_dim j⟩

/-- A morphism of `Δ₊` with a prescribed monotone map. -/
def ofOrd : ∀ {X Y : AugmentedSimplexCategory} (f : Fin (card X) →o Fin (card Y)),
    {g : X ⟶ Y // toOrd g = f}
  | .star, .star, _ => ⟨PUnit.unit, OrderHom.ext _ _ (funext fun j => j.elim0)⟩
  | .star, .of _, _ => ⟨PUnit.unit, OrderHom.ext _ _ (funext fun j => j.elim0)⟩
  | .of _, .of _, f => ⟨SimplexCategory.Hom.mk f, rfl⟩
  | .of _, .star, f => (f ⟨0, Nat.succ_pos _⟩).elim0

instance : toTBord.Faithful where
  map_injective h := toOrd_injective (openBordism_injective h)

instance : toTBord.Full where
  map_surjective {X Y} B := ⟨(ofOrd (fsOf B)).1, by
    change openBordism (toOrd (ofOrd (fsOf B)).1) = B
    rw [(ofOrd (fsOf B)).2]
    exact (eq_openBordism_fsOf B).symm⟩

theorem isOpen_toTBord (X : AugmentedSimplexCategory) : TBord.isOpen (toTBord.obj X) :=
  isOpen_open (card X)

/-- The corestriction to open 1-trusses. -/
noncomputable def toOpen : AugmentedSimplexCategory ⥤ OpenTBord :=
  TBord.isOpen.lift toTBord isOpen_toTBord

instance : toOpen.Full :=
  Functor.Full.of_comp_faithful_iso (F := toOpen) (G := ObjectProperty.ι _)
    (TBord.isOpen.liftCompιIso toTBord isOpen_toTBord)

instance : toOpen.Faithful :=
  Functor.Faithful.of_comp_iso (F := toOpen) (G := ObjectProperty.ι _)
    (TBord.isOpen.liftCompιIso toTBord isOpen_toTBord)

/-- The object of `Δ₊` with `k` singular elements. -/
def ofCard : ℕ → AugmentedSimplexCategory
  | 0 => .star
  | n + 1 => .of (SimplexCategory.mk n)

theorem card_ofCard : ∀ k, card (ofCard k) = k
  | 0 => rfl
  | _ + 1 => rfl

instance : toOpen.EssSurj where
  mem_essImage P := by
    have h : P.obj.str.IsOpen := P.property
    refine ⟨ofCard (P.obj.str.card / 2), ⟨TBord.isOpen.isoMk ?_⟩⟩
    refine TBord.isoOfIso ((castIso (by rw [card_ofCard]) rfl).trans h.iso.symm)

instance : toOpen.IsEquivalence where

/-- **Open 1-trusses and bordisms form the augmented simplex category** (row `BD10`). -/
noncomputable def equivalence : AugmentedSimplexCategory ≌ OpenTBord := toOpen.asEquivalence

end AugmentedSimplex

end FCT.Truss
