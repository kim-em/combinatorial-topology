module

public import FCT.Truss.StratifiedEndPres
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Endpoints, initial and terminal 1-trusses

* **`IsBordism.rel_first`, `IsBordism.rel_last`** (DD Obs 2.1.50): a bordism relates the
  frame-first elements and the frame-last elements; `IsBordism.rel_end` packages both.
* `IsBordism.total_of_initial`, `IsBordism.total_of_terminal` and the uniqueness lemmas
  `IsBordism.rel_of_initial`, `IsBordism.rel_of_terminal`: from a regular point and into a
  singular point the total relation is the only bordism.
* **`TBord.isInitial`, `TBord.isTerminal`** (DD Obs 2.1.62): a regular point is initial and a
  singular point terminal in `TBord`; `TBord.isInitial_open` and `TBord.isTerminal_closed` for the
  coordinate points `Coord 1 1` and `Coord 1 0`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Limits

universe u v

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

namespace IsBordism

/-- **A bordism relates the frame-first elements** (DD Obs 2.1.50). -/
theorem rel_first (h : IsBordism X Y R) {a₀ : T} {b₀ : S} (ha : ∀ a, X.FLE a₀ a)
    (hb : ∀ b, Y.FLE b₀ b) : R a₀ b₀ := by
  obtain ⟨a, ha'⟩ := h.exists_rel_left b₀
  obtain ⟨b, hb'⟩ := h.exists_rel_right a₀
  by_cases e₁ : a = a₀
  · exact e₁ ▸ ha'
  by_cases e₂ : b = b₀
  · exact e₂ ▸ hb'
  exact (h.bimono (X.fLT_of_fLE_of_ne (ha a) (Ne.symm e₁))
    (Y.fLT_of_fLE_of_ne (hb b) (Ne.symm e₂)) hb' ha').elim

/-- **A bordism relates the frame-last elements** (DD Obs 2.1.50). -/
theorem rel_last (h : IsBordism X Y R) {a₀ : T} {b₀ : S} (ha : ∀ a, X.FLE a a₀)
    (hb : ∀ b, Y.FLE b b₀) : R a₀ b₀ := by
  obtain ⟨a, ha'⟩ := h.exists_rel_left b₀
  obtain ⟨b, hb'⟩ := h.exists_rel_right a₀
  by_cases e₁ : a = a₀
  · exact e₁ ▸ ha'
  by_cases e₂ : b = b₀
  · exact e₂ ▸ hb'
  exact (h.bimono (X.fLT_of_fLE_of_ne (ha a) e₁) (Y.fLT_of_fLE_of_ne (hb b) e₂) ha' hb').elim

/-- **Bordisms relate endpoints** (DD Obs 2.1.50; W `Bordism/RelateEndpoints.lean`): both pairs
of frame ends are related. -/
theorem rel_end (h : IsBordism X Y R) {a₀ a₁ : T} {b₀ b₁ : S} (ha₀ : ∀ a, X.FLE a₀ a)
    (hb₀ : ∀ b, Y.FLE b₀ b) (ha₁ : ∀ a, X.FLE a a₁) (hb₁ : ∀ b, Y.FLE b b₁) :
    R a₀ b₀ ∧ R a₁ b₁ :=
  ⟨h.rel_first ha₀ hb₀, h.rel_last ha₁ hb₁⟩

/-! ### Regular and singular points -/

/-- From a regular point the total relation is a bordism. -/
theorem total_of_initial [Subsingleton T] (hX : ∀ a, X.dim a = 1) :
    IsBordism X Y (fun _ _ => True) where
  nonempty := by
    obtain ⟨a⟩ := X.nonempty
    obtain ⟨b⟩ := Y.nonempty
    exact ⟨a, b, trivial⟩
  mono := fun _ _ _ _ _ _ _ => trivial
  sing_exists := fun a ha => absurd ((hX a).symm.trans ha) (by decide)
  sing_unique := fun a _ _ _ _ _ _ ha => absurd ((hX a).symm.trans ha) (by decide)
  reg_exists := fun _ _ => by
    obtain ⟨a⟩ := X.nonempty
    exact ⟨a, hX a, trivial⟩
  reg_unique := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  bimono := fun a a' _ _ haa _ _ _ => X.fLT_irrefl a (Subsingleton.elim a a' ▸ haa)

/-- Into a singular point the total relation is a bordism. -/
theorem total_of_terminal [Subsingleton S] (hY : ∀ b, Y.dim b = 0) :
    IsBordism X Y (fun _ _ => True) where
  nonempty := by
    obtain ⟨a⟩ := X.nonempty
    obtain ⟨b⟩ := Y.nonempty
    exact ⟨a, b, trivial⟩
  mono := fun _ _ _ _ _ _ _ => trivial
  sing_exists := fun _ _ => by
    obtain ⟨b⟩ := Y.nonempty
    exact ⟨b, hY b, trivial⟩
  sing_unique := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  reg_exists := fun b hb => absurd ((hY b).symm.trans hb) (by decide)
  reg_unique := fun _ _ b _ _ _ _ hb => absurd ((hY b).symm.trans hb) (by decide)
  bimono := fun _ _ b b' _ hbb _ _ => Y.fLT_irrefl b (Subsingleton.elim b b' ▸ hbb)

/-- A bordism out of a point relates it to everything. -/
theorem rel_of_initial [Subsingleton T] (h : IsBordism X Y R) (a : T) (b : S) : R a b := by
  obtain ⟨a', h'⟩ := h.exists_rel_left b
  rwa [Subsingleton.elim a' a] at h'

/-- A bordism into a point relates everything to it. -/
theorem rel_of_terminal [Subsingleton S] (h : IsBordism X Y R) (a : T) (b : S) : R a b := by
  obtain ⟨b', h'⟩ := h.exists_rel_right a
  rwa [Subsingleton.elim b' b] at h'

end IsBordism

namespace TBord

/-- **A regular point is initial** in `TBord` (DD Obs 2.1.62). -/
noncomputable def isInitial (X : TBord.{u}) [Subsingleton X.carrier] (hX : ∀ a, X.str.dim a = 1) :
    IsInitial X :=
  IsInitial.ofUniqueHom (fun Y => Bordism.ofIsBordism (IsBordism.total_of_initial (Y := Y.str) hX))
    fun _ m => Bordism.ext <| funext fun a => funext fun b =>
      propext ⟨fun _ => trivial, fun _ => m.isBordism.rel_of_initial a b⟩

/-- **A singular point is terminal** in `TBord` (DD Obs 2.1.62). -/
noncomputable def isTerminal (Y : TBord.{u}) [Subsingleton Y.carrier] (hY : ∀ b, Y.str.dim b = 0) :
    IsTerminal Y :=
  IsTerminal.ofUniqueHom (fun X => Bordism.ofIsBordism (IsBordism.total_of_terminal (X := X.str) hY))
    fun _ m => Bordism.ext <| funext fun a => funext fun b =>
      propext ⟨fun _ => trivial, fun _ => m.isBordism.rel_of_terminal a b⟩

instance (d : Fin 2) : Subsingleton (Coord 1 d) :=
  ⟨fun _ _ => Coord.ext (Subsingleton.elim _ _)⟩

/-- The open point `𝕋(1, 1)` is initial. -/
noncomputable def isInitial_open : IsInitial (of (Coord.str 1 1)) :=
  isInitial _ (by decide)

/-- The closed point `𝕋(1, 0)` is terminal. -/
noncomputable def isTerminal_closed : IsTerminal (of (Coord.str 1 0)) :=
  isTerminal _ (by decide)

end TBord

end FCT.Truss
