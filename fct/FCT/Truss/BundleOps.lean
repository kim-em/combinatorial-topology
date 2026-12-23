module

public import FCT.Truss.Endpoints
public import FCT.Truss.BundleCoarsening
public import Mathlib.Order.Hom.WithTopBot

/-!
# Lifts, duals and suspensions of 1-truss bundles

* `Bundle.exists_lift_out`, `Bundle.exists_lift_in` (DD Obs 2.62): arrows of the base lift.
* **`Bundle.existsUnique_sing_lift`, `Bundle.existsUnique_reg_lift`** (DD Obs 2.61): a singular
  element has a unique singular lift along every arrow out of its base point, and a regular element
  a unique regular lift along every arrow into its base point.  So the singular elements form a
  discrete opfibration over the base and the regular elements a discrete fibration (Obs 2.61).
* **`Bundle.dual`** (DD Def 2.80): the dual bundle `p† : Eᵒᵈ → Bᵒᵈ`, with the base reversed
  explicitly.  Its fibres are the dual 1-trusses (`Bundle.dual_dim`, `Bundle.dual_fLE`), its
  arrow fibres the dual bordisms, and `Bundle.dual_dual_dim` gives the involution on dimensions.
* **`Bundle.susp`** (DD Constr 2.86): the suspension `Σp : ΣE → ΣB`, with `ΣP = WithBot (WithTop P)`.
  The new bottom is regular and the new top singular (`Bundle.susp_dim_bot`, `susp_dim_top`), as
  Rmk 2.87 requires (it sends `⊥` to the initial object, the trivial open 1-truss, and `⊤` to the
  terminal one, the trivial closed 1-truss); Constr 2.86 as printed assigns the opposite
  dimensions.  The old elements keep their
  dimensions and frame orders (`Bundle.susp_dim_coe`, `Bundle.susp_fLE_coe`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u w

namespace Bundle

variable {B : Type w} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

/-! ### Unique lifts -/

/-- The dimension of an element of a fibre, read in the total poset. -/
lemma dim_coe_fibre {x : B} (a : {e : E // p.proj e = x}) : p.dim a.1 = (p.fibre x).dim a := by
  obtain ⟨e, rfl⟩ := a
  rfl

/-- **Arrows lift** (DD Obs 2.62): an arrow `proj e ≤ y` of the base lifts to an arrow out of
`e`. -/
theorem exists_lift_out (e : E) {y : B} (hy : p.proj e ≤ y) : ∃ e', p.proj e' = y ∧ e ≤ e' := by
  obtain ⟨b, hb⟩ := (p.arrow hy).exists_rel_right ⟨e, rfl⟩
  exact ⟨b.1, b.2, hb⟩

/-- **Arrows lift** (DD Obs 2.62): an arrow `x ≤ proj e` of the base lifts to an arrow into
`e`. -/
theorem exists_lift_in (e : E) {x : B} (hx : x ≤ p.proj e) : ∃ e', p.proj e' = x ∧ e' ≤ e := by
  obtain ⟨a, ha⟩ := (p.arrow hx).exists_rel_left ⟨e, rfl⟩
  exact ⟨a.1, a.2, ha⟩

/-- **Singular lifts** (DD Obs 2.61): over `proj e ≤ y`, a singular `e` lies below exactly one
singular element of the fibre over `y`. -/
theorem existsUnique_sing_lift {e : E} (he : p.dim e = 0) {y : B} (hy : p.proj e ≤ y) :
    ∃! e' : E, p.proj e' = y ∧ p.dim e' = 0 ∧ e ≤ e' := by
  have h := p.arrow hy
  obtain ⟨b, hb, hle⟩ := h.sing_exists ⟨e, rfl⟩ he
  refine ⟨b.1, ⟨b.2, (p.dim_coe_fibre b).trans hb, hle⟩, ?_⟩
  rintro e' ⟨he', hd, hle'⟩
  exact congrArg Subtype.val
    (h.sing_unique ⟨e, rfl⟩ ⟨e', he'⟩ b ((p.dim_coe_fibre ⟨e', he'⟩).symm.trans hd) hb hle' hle he)

/-- **Regular lifts** (DD Obs 2.61): over `x ≤ proj e`, a regular `e` lies above exactly one
regular element of the fibre over `x`. -/
theorem existsUnique_reg_lift {e : E} (he : p.dim e = 1) {x : B} (hx : x ≤ p.proj e) :
    ∃! e' : E, p.proj e' = x ∧ p.dim e' = 1 ∧ e' ≤ e := by
  have h := p.arrow hx
  obtain ⟨a, ha, hle⟩ := h.reg_exists ⟨e, rfl⟩ he
  refine ⟨a.1, ⟨a.2, (p.dim_coe_fibre a).trans ha, hle⟩, ?_⟩
  rintro e' ⟨he', hd, hle'⟩
  exact congrArg Subtype.val
    (h.reg_unique ⟨e', he'⟩ a ⟨e, rfl⟩ ((p.dim_coe_fibre ⟨e', he'⟩).symm.trans hd) ha hle' hle he)

/-- Arrows between singular elements over an arrow of the base are unique: the singular part is a
discrete opfibration. -/
theorem eq_of_sing_lift {e e₁ e₂ : E} (he : p.dim e = 0) (h₁ : p.dim e₁ = 0) (h₂ : p.dim e₂ = 0)
    (hp : p.proj e₁ = p.proj e₂) (hle₁ : e ≤ e₁) (hle₂ : e ≤ e₂) : e₁ = e₂ :=
  (p.existsUnique_sing_lift he (p.proj.monotone hle₂)).unique ⟨hp, h₁, hle₁⟩ ⟨rfl, h₂, hle₂⟩

/-- Arrows between regular elements over an arrow of the base are unique: the regular part is a
discrete fibration. -/
theorem eq_of_reg_lift {e e₁ e₂ : E} (he : p.dim e = 1) (h₁ : p.dim e₁ = 1) (h₂ : p.dim e₂ = 1)
    (hp : p.proj e₁ = p.proj e₂) (hle₁ : e₁ ≤ e) (hle₂ : e₂ ≤ e) : e₁ = e₂ :=
  (p.existsUnique_reg_lift he (p.proj.monotone hle₂)).unique ⟨hp, h₁, hle₁⟩ ⟨rfl, h₂, hle₂⟩

/-! ### Duality -/

/-- The fibre of the dual bundle over `x` is the order dual of the fibre over `x`. -/
def dualFibreIso (x : Bᵒᵈ) :
    {e : Eᵒᵈ // p.proj.dual e = x} ≃o {e : E // p.proj e = OrderDual.ofDual x}ᵒᵈ where
  toFun a := OrderDual.toDual ⟨OrderDual.ofDual a.1, a.2⟩
  invFun a := ⟨OrderDual.toDual (OrderDual.ofDual a).1, (OrderDual.ofDual a).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **The dual 1-truss bundle** `p† : Eᵒᵈ → Bᵒᵈ` (DD Def 2.80): reverse the base and the
total poset, and dualise every fibre. -/
def dual : Bundle Bᵒᵈ Eᵒᵈ where
  proj := p.proj.dual
  fibre x := (p.fibre (OrderDual.ofDual x)).dual.ofOrderIso (p.dualFibreIso x)
  arrow x y h :=
    (((p.arrow (x := OrderDual.ofDual y) (y := OrderDual.ofDual x) h).dual).comap
      (p.dualFibreIso x) (p.dualFibreIso y)).congr fun _ _ => Iff.rfl

@[simp] lemma dual_proj (e : Eᵒᵈ) :
    p.dual.proj e = OrderDual.toDual (p.proj (OrderDual.ofDual e)) := rfl

/-- The dual bundle swaps singular and regular elements. -/
@[simp] lemma dual_dim (e : Eᵒᵈ) : p.dual.dim e = 1 - p.dim (OrderDual.ofDual e) := rfl

/-- The dual bundle keeps the frame order of each fibre. -/
lemma dual_fLE {x : Bᵒᵈ} (a b : {e : Eᵒᵈ // p.dual.proj e = x}) :
    (p.dual.fibre x).FLE a b ↔
      (p.fibre (OrderDual.ofDual x)).FLE ⟨OrderDual.ofDual a.1, a.2⟩ ⟨OrderDual.ofDual b.1, b.2⟩ :=
  Iff.rfl

/-- The arrow fibres of the dual bundle are the converse relations. -/
lemma dual_arrow_rel {x y : Bᵒᵈ} (h : x ≤ y) :
    (p.dual.arrowBordism h).rel = fun a b => OrderDual.ofDual b.1 ≤ OrderDual.ofDual a.1 := rfl

/-- **Dualising twice** gives back the dimensions. -/
@[simp] lemma dual_dual_dim (e : Eᵒᵈᵒᵈ) :
    p.dual.dual.dim e = p.dim (OrderDual.ofDual (OrderDual.ofDual e)) := by
  rw [dual_dim, dual_dim]
  rcases OneTrussStr.fin2_eq_zero_or_one (p.dim (OrderDual.ofDual (OrderDual.ofDual e))) with h | h
  · rw [h]; rfl
  · rw [h]; rfl

@[simp] lemma dual_dual_proj (e : Eᵒᵈᵒᵈ) :
    p.dual.dual.proj e = OrderDual.toDual (OrderDual.toDual
      (p.proj (OrderDual.ofDual (OrderDual.ofDual e)))) := rfl

/-! ### Suspension -/

/-- The **suspension** `ΣP` of a poset (DD Constr 2.85): a new bottom and a new top. -/
abbrev Susp (P : Type*) := WithBot (WithTop P)

/-- An old element of the suspension. -/
abbrev Susp.of {P : Type*} (x : P) : Susp P := ((x : WithTop P) : WithBot (WithTop P))

/-- Every element of a suspension is the bottom, the top or an old element. -/
lemma Susp.cases {P : Type*} (e : Susp P) : e = ⊥ ∨ e = ⊤ ∨ ∃ x, e = Susp.of x := by
  induction e using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe a =>
    induction a using WithTop.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe x => exact Or.inr (Or.inr ⟨x, rfl⟩)

@[simp] lemma Susp.of_ne_bot {P : Type*} (x : P) : Susp.of x ≠ ⊥ := WithBot.coe_ne_bot

@[simp] lemma Susp.of_ne_top {P : Type*} (x : P) : Susp.of x ≠ ⊤ := by
  intro h
  exact WithTop.coe_ne_top (WithBot.coe_injective h)

@[simp] lemma Susp.top_ne_bot {P : Type*} [Preorder P] : (⊤ : Susp P) ≠ ⊥ := WithBot.coe_ne_bot

@[simp] lemma Susp.of_inj {P : Type*} {x y : P} : Susp.of x = Susp.of y ↔ x = y := by
  simp [Susp.of]

@[simp] lemma Susp.of_le_of {P : Type*} [Preorder P] {x y : P} :
    Susp.of x ≤ Susp.of y ↔ x ≤ y := by
  simp [Susp.of]

@[simp] lemma Susp.not_top_le_of {P : Type*} [Preorder P] (x : P) : ¬ (⊤ : Susp P) ≤ Susp.of x :=
  fun h => WithTop.not_top_le_coe x (WithBot.coe_le_coe.1 h)

/-- The projection of the suspension bundle. -/
def suspProj : Susp E →o Susp B := p.proj.withTopMap.withBotMap

@[simp] lemma suspProj_bot : p.suspProj ⊥ = ⊥ := rfl

@[simp] lemma suspProj_top : p.suspProj ⊤ = ⊤ := rfl

@[simp] lemma suspProj_of (e : E) : p.suspProj (Susp.of e) = Susp.of (p.proj e) := rfl

lemma eq_bot_of_suspProj {e : Susp E} (h : p.suspProj e = ⊥) : e = ⊥ := by
  obtain rfl | rfl | ⟨e, rfl⟩ := Susp.cases e
  · rfl
  · simp at h
  · simp at h

lemma eq_top_of_suspProj {e : Susp E} (h : p.suspProj e = ⊤) : e = ⊤ := by
  obtain rfl | rfl | ⟨e, rfl⟩ := Susp.cases e
  · simp at h
  · rfl
  · simp at h

/-- The old fibre embeds in the fibre of the suspension. -/
def suspFibreEmb (x : B) : {e : E // p.proj e = x} ↪o {e : Susp E // p.suspProj e = Susp.of x} where
  toFun a := ⟨Susp.of a.1, by simp [a.2]⟩
  inj' a b h := Subtype.ext (Susp.of_inj.1 (congrArg Subtype.val h))
  map_rel_iff' := by
    intro a b
    change Susp.of a.1 ≤ Susp.of b.1 ↔ a.1 ≤ b.1
    simp

lemma suspFibreEmb_surjective (x : B) : Function.Surjective (p.suspFibreEmb x) := by
  rintro ⟨e, he⟩
  obtain rfl | rfl | ⟨e, rfl⟩ := Susp.cases e
  · simp at he
  · simp at he
  · exact ⟨⟨e, Susp.of_inj.1 he⟩, rfl⟩

/-- The fibre of the suspension over an old point is the old fibre. -/
noncomputable def suspFibreIso (x : B) :
    {e : Susp E // p.suspProj e = Susp.of x} ≃o {e : E // p.proj e = x} :=
  (RelIso.ofSurjective (p.suspFibreEmb x) (p.suspFibreEmb_surjective x)).symm

lemma suspFibreIso_symm_apply (x : B) (a : {e : E // p.proj e = x}) :
    (p.suspFibreIso x).symm a = p.suspFibreEmb x a := by
  exact RelIso.ofSurjective_apply (p.suspFibreEmb x) (p.suspFibreEmb_surjective x) a

lemma coe_suspFibreIso (x : B) (a : {e : Susp E // p.suspProj e = Susp.of x}) :
    Susp.of ((p.suspFibreIso x) a).1 = a.1 := by
  conv_rhs => rw [← (p.suspFibreIso x).symm_apply_apply a, suspFibreIso_symm_apply]
  rfl

/-- The point 1-truss of dimension `d` on a one-element poset. -/
def pointStr {P : Type*} [PartialOrder P] [Subsingleton P] (a : P) (d : Fin 2) : OneTrussStr P :=
  (Coord.str 1 d).ofOrderIso
    { toFun := fun _ => ⟨0⟩
      invFun := fun _ => a
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, le_refl, true_iff]
        exact (Subsingleton.elim x y).le }

@[simp] lemma pointStr_dim {P : Type*} [PartialOrder P] [Subsingleton P] (a : P) (d : Fin 2)
    (b : P) : (pointStr a d).dim b = d := by
  change (Coord.str 1 d).dim ⟨0⟩ = d
  rcases OneTrussStr.fin2_eq_zero_or_one d with rfl | rfl <;> rfl

instance subsingleton_bot : Subsingleton {e : Susp E // p.suspProj e = ⊥} :=
  ⟨fun a b => Subtype.ext ((p.eq_bot_of_suspProj a.2).trans (p.eq_bot_of_suspProj b.2).symm)⟩

instance subsingleton_top : Subsingleton {e : Susp E // p.suspProj e = ⊤} :=
  ⟨fun a b => Subtype.ext ((p.eq_top_of_suspProj a.2).trans (p.eq_top_of_suspProj b.2).symm)⟩

/-- The fibres of the suspension: a regular point over `⊥`, a singular point over `⊤`, and the old
fibres elsewhere. -/
noncomputable def suspFibre (x : Susp B) : OneTrussStr {e : Susp E // p.suspProj e = x} :=
  WithBot.recBotCoe (motive := fun x => OneTrussStr {e : Susp E // p.suspProj e = x})
    (pointStr (P := {e : Susp E // p.suspProj e = ⊥}) ⟨⊥, rfl⟩ 1)
    (fun a => WithTop.recTopCoe
      (motive := fun a : WithTop B => OneTrussStr {e : Susp E // p.suspProj e = WithBot.some a})
      (pointStr (P := {e : Susp E // p.suspProj e = ⊤}) ⟨⊤, rfl⟩ 0)
      (fun x => (p.fibre x).ofOrderIso (p.suspFibreIso x)) a) x

lemma suspFibre_bot :
    p.suspFibre ⊥ = pointStr (P := {e : Susp E // p.suspProj e = ⊥}) ⟨⊥, rfl⟩ 1 := rfl

lemma suspFibre_top :
    p.suspFibre ⊤ = pointStr (P := {e : Susp E // p.suspProj e = ⊤}) ⟨⊤, rfl⟩ 0 := rfl

lemma suspFibre_of (x : B) :
    p.suspFibre (Susp.of x) = (p.fibre x).ofOrderIso (p.suspFibreIso x) := rfl

/-- **The suspension of a 1-truss bundle** `Σp : ΣE → ΣB` (DD Constr 2.86). -/
noncomputable def susp : Bundle (Susp B) (Susp E) where
  proj := p.suspProj
  fibre := p.suspFibre
  arrow := by
    intro x y h
    obtain rfl | rfl | ⟨x, rfl⟩ := Susp.cases x
    · rw [suspFibre_bot]
      refine (IsBordism.total_of_initial (fun _ => pointStr_dim _ _ _)).congr ?_
      intro a _
      rw [p.eq_bot_of_suspProj a.2]
      exact iff_of_true trivial bot_le
    all_goals obtain rfl | rfl | ⟨y, rfl⟩ := Susp.cases y
    · exact absurd (le_bot_iff.1 h) Susp.top_ne_bot
    · rw [suspFibre_top]
      refine (IsBordism.total_of_terminal (fun _ => pointStr_dim _ _ _)).congr ?_
      intro _ b
      rw [p.eq_top_of_suspProj b.2]
      exact iff_of_true trivial le_top
    · exact absurd h (Susp.not_top_le_of y)
    · exact absurd (le_bot_iff.1 h) (Susp.of_ne_bot x)
    · rw [suspFibre_top]
      refine (IsBordism.total_of_terminal (fun _ => pointStr_dim _ _ _)).congr ?_
      intro _ b
      rw [p.eq_top_of_suspProj b.2]
      exact iff_of_true trivial le_top
    · rw [suspFibre_of, suspFibre_of]
      refine ((p.arrow (Susp.of_le_of.1 h)).comap (p.suspFibreIso x) (p.suspFibreIso y)).congr ?_
      intro a b
      change _ ↔ a.1 ≤ b.1
      rw [← p.coe_suspFibreIso x a, ← p.coe_suspFibreIso y b, Susp.of_le_of]

@[simp] lemma susp_proj (e : Susp E) : p.susp.proj e = p.suspProj e := rfl

/-- The new bottom is regular. -/
@[simp] lemma susp_dim_bot : p.susp.dim ⊥ = 1 :=
  pointStr_dim (P := {e : Susp E // p.suspProj e = ⊥}) _ _ _

/-- The new top is singular. -/
@[simp] lemma susp_dim_top : p.susp.dim ⊤ = 0 :=
  pointStr_dim (P := {e : Susp E // p.suspProj e = ⊤}) _ _ _

lemma suspFibreIso_of (e : E) :
    p.suspFibreIso (p.proj e) ⟨Susp.of e, rfl⟩ = ⟨e, rfl⟩ := by
  rw [← (p.suspFibreIso (p.proj e)).apply_symm_apply ⟨e, rfl⟩, suspFibreIso_symm_apply]
  rfl

/-- Old elements keep their dimensions. -/
@[simp] lemma susp_dim_coe (e : E) : p.susp.dim (Susp.of e) = p.dim e := by
  change (p.fibre (p.proj e)).dim (p.suspFibreIso (p.proj e) ⟨Susp.of e, rfl⟩) = _
  rw [suspFibreIso_of]
  rfl

/-- Old elements keep their frame order. -/
lemma susp_fLE_coe {x : B} (a b : {e : E // p.proj e = x}) :
    (p.susp.fibre (Susp.of x)).FLE (p.suspFibreEmb x a) (p.suspFibreEmb x b) ↔
      (p.fibre x).FLE a b := by
  change (p.fibre x).FLE (p.suspFibreIso x ((p.suspFibreIso x).symm a))
    (p.suspFibreIso x ((p.suspFibreIso x).symm b)) ↔ _
  simp

end Bundle

end FCT.Truss
