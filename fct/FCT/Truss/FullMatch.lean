module

public import FCT.Truss.SingMap

/-!
# Full matching: functorial bimonotone relations that are bordisms

Dorn–Douglas, *Framed combinatorial topology*, Obs 2.1.55 and Cor 2.1.56
(`docs/ReferenceResults.md` row `BD5`).  A relation `R : T → S → Prop` between 1-trusses that is
functorial (`mono`), bimonotone and fully relating (every element of either side is related to
something) is a bordism as soon as it is functional on singular elements and preserves singular
endpoints (**`IsBordism.of_sing`**), or cofunctional on regular elements and preserves regular
endpoints (**`IsBordism.of_reg`**); and the two conditions are equivalent
(**`IsBordism.sing_iff_reg`**).  The endpoint conditions are needed: relating the one-element
closed 1-truss to every element of `r s r` is functorial, bimonotone, fully relating and
functional on singular elements, but does not preserve singular endpoints and is not a bordism
(checked at the end of the file).

## Proof

Regular cofunctionality only needs singular existence and bimonotonicity: two regular elements
related to the same regular `b` have a singular element between them, whose singular partner
would cross one of them.  Regular existence uses functoriality through a regular frame neighbour,
and, for a one-element `T`, the endpoint condition.  The regular case is the singular case for the
dual relation (`IsBordism.of_dual`).

## Main declarations

* `IsBordism.FullyRelates`, `PreservesSingEnds`, `PreservesRegEnds`.
* `IsBordism.fullyRelates`, `IsBordism.preservesSingEnds`, `IsBordism.preservesRegEnds`: every
  bordism has these properties (Obs 2.1.55, and DD's endpoint observations).
* `IsBordism.of_dual`: the converse of `IsBordism.dual`.
* **`IsBordism.of_sing`**, **`IsBordism.of_reg`**, **`IsBordism.sing_iff_reg`** (Cor 2.1.56).
-/

@[expose] public section

namespace FCT.Truss

universe u v

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop}

namespace IsBordism

open OneTrussStr

variable (X Y R)

/-- `R` **fully relates elements**: every element of either side is related to something. -/
def FullyRelates : Prop := (∀ a, ∃ b, R a b) ∧ ∀ b, ∃ a, R a b

/-- `R` **preserves singular endpoints**: a singular frame end of `T` is related only to
singular elements that are the same frame end of `S`. -/
def PreservesSingEnds : Prop :=
  ∀ a b, X.dim a = 0 → Y.dim b = 0 → R a b →
    ((∀ t, X.FLE a t) → ∀ t, Y.FLE b t) ∧ ((∀ t, X.FLE t a) → ∀ t, Y.FLE t b)

/-- `R` **preserves regular endpoints**: a regular frame end of `S` is related only to regular
elements that are the same frame end of `T`. -/
def PreservesRegEnds : Prop :=
  ∀ a b, X.dim a = 1 → Y.dim b = 1 → R a b →
    ((∀ t, Y.FLE b t) → ∀ t, X.FLE a t) ∧ ((∀ t, Y.FLE t b) → ∀ t, X.FLE t a)

variable {X Y R}

/-- **Bordisms fully relate elements** (DD Obs 2.1.55). -/
theorem fullyRelates (h : IsBordism X Y R) : FullyRelates R :=
  ⟨h.exists_rel_right, h.exists_rel_left⟩

/-- **Bordisms preserve singular endpoints.** -/
theorem preservesSingEnds (h : IsBordism X Y R) : PreservesSingEnds X Y R := by
  intro a b ha hb hab
  let B := Bordism.ofIsBordism h
  have hb' : b = (B.sing ⟨a, ha⟩).1 :=
    h.sing_unique a _ _ hb (B.sing ⟨a, ha⟩).2 hab (B.rel_sing ⟨a, ha⟩) ha
  subst hb'
  exact ⟨fun hs => B.sing_lower ⟨a, ha⟩ hs, fun hs => B.sing_upper ⟨a, ha⟩ hs⟩

/-- **The converse of duality**: a relation whose converse is a bordism of the duals is a
bordism. -/
theorem of_dual (h : IsBordism Y.dual X.dual (fun b a => R (OrderDual.ofDual a) (OrderDual.ofDual b))) :
    IsBordism X Y R where
  nonempty := by
    obtain ⟨b, a, hab⟩ := h.nonempty
    exact ⟨OrderDual.ofDual a, OrderDual.ofDual b, hab⟩
  mono := fun _ _ _ _ ha hb hab => h.mono (a := OrderDual.toDual _) (a' := OrderDual.toDual _)
    (b := OrderDual.toDual _) (b' := OrderDual.toDual _) hb ha hab
  sing_exists := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := h.reg_exists (OrderDual.toDual a) ((X.dual_dim_eq_one).2 ha)
    exact ⟨OrderDual.ofDual b, (Y.dual_dim_eq_one).1 hb, hab⟩
  sing_unique := fun a b b' hb hb' h1 h2 ha =>
    h.reg_unique (OrderDual.toDual b) (OrderDual.toDual b') (OrderDual.toDual a)
      ((Y.dual_dim_eq_one).2 hb) ((Y.dual_dim_eq_one).2 hb') h1 h2 ((X.dual_dim_eq_one).2 ha)
  reg_exists := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := h.sing_exists (OrderDual.toDual b) ((Y.dual_dim_eq_zero).2 hb)
    exact ⟨OrderDual.ofDual a, (X.dual_dim_eq_zero).1 ha, hab⟩
  reg_unique := fun a a' b ha ha' h1 h2 hb =>
    h.sing_unique (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual a')
      ((X.dual_dim_eq_zero).2 ha) ((X.dual_dim_eq_zero).2 ha') h1 h2 ((Y.dual_dim_eq_zero).2 hb)
  bimono := fun _ _ _ _ haa hbb h1 h2 =>
    h.bimono (a := OrderDual.toDual _) (a' := OrderDual.toDual _) (b := OrderDual.toDual _)
      (b' := OrderDual.toDual _) hbb haa h2 h1

/-- **Bordisms preserve regular endpoints**, by duality. -/
theorem preservesRegEnds (h : IsBordism X Y R) : PreservesRegEnds X Y R := fun a b ha hb hab =>
  h.dual.preservesSingEnds (OrderDual.toDual b) (OrderDual.toDual a) ((Y.dual_dim_eq_zero).2 hb)
    ((X.dual_dim_eq_zero).2 ha) hab

/-- An element of a 1-truss with no frame neighbour is the only element. -/
lemma eq_of_no_fAdj {a : T} (h : ∀ c, ¬ X.FAdj c a) (t : T) : t = a := by
  by_contra hne
  rcases X.fLT_or_fLT_of_ne hne with h' | h'
  · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' h'
    exact h c (Or.inl hc)
  · obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT h'
    exact h c (Or.inr hc)

/-- **Full matching, singular case** (DD Cor 2.1.56): a functorial, bimonotone, fully relating
relation that is functional on singular elements and preserves singular endpoints is a bordism. -/
theorem of_sing (hmono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, a' ≤ a → b ≤ b' → R a b → R a' b')
    (hfull : FullyRelates R)
    (hbimono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, X.FLT a a' → Y.FLT b b' → R a b' → R a' b → False)
    (hse : ∀ a, X.dim a = 0 → ∃ b, Y.dim b = 0 ∧ R a b)
    (hsu : ∀ a b b', Y.dim b = 0 → Y.dim b' = 0 → R a b → R a b' → X.dim a = 0 → b = b')
    (hend : PreservesSingEnds X Y R) : IsBordism X Y R where
  nonempty := by
    obtain ⟨a⟩ := X.nonempty
    obtain ⟨b, hb⟩ := hfull.1 a
    exact ⟨a, b, hb⟩
  mono := hmono
  sing_exists := hse
  sing_unique := hsu
  reg_exists := by
    intro b hb
    obtain ⟨a, hab⟩ := hfull.2 b
    rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
    · by_cases hn : ∃ c, X.FAdj c a
      · obtain ⟨c, hc⟩ := hn
        have hc1 : X.dim c = 1 := dim_eq_one_of_ne_zero fun h0 =>
          X.dim_ne_of_fAdj hc (h0.trans ha.symm)
        exact ⟨c, hc1, hmono (lt_of_fAdj_of_dim_eq_zero hc ha).le le_rfl hab⟩
      · push Not at hn
        have hall := eq_of_no_fAdj hn
        obtain ⟨t, ht, hat⟩ := hse a ha
        have e := hend a t ha ht hat
        have h₁ := e.1 (fun s => by rw [hall s]; exact le_refl (α := X.Fr) a) b
        have h₂ := e.2 (fun s => by rw [hall s]; exact le_refl (α := X.Fr) a) b
        have := Y.fLE_antisymm' h₁ h₂
        subst this
        exact absurd (ht.symm.trans hb) (by decide)
    · exact ⟨a, ha, hab⟩
  reg_unique := by
    intro a a' b ha ha' h₁ h₂ hb
    by_contra hne
    have key : ∀ {a a' : T}, X.FLT a a' → X.dim a = 1 → X.dim a' = 1 → R a b → R a' b → False := by
      intro a a' hlt ha ha' h₁ h₂
      obtain ⟨s, hs, has, hsa'⟩ := exists_sing_between hlt ha ha'
      obtain ⟨t, ht, hst⟩ := hse s hs
      have htb : t ≠ b := ne_of_dim_eq_zero_of_dim_eq_one ht hb
      rcases Y.fLT_or_fLT_of_ne htb with h' | h'
      · exact hbimono has h' h₁ hst
      · exact hbimono hsa' h' hst h₂
    rcases X.fLT_or_fLT_of_ne hne with h' | h'
    · exact key h' ha ha' h₁ h₂
    · exact key h' ha' ha h₂ h₁
  bimono := hbimono

/-- **Full matching, regular case** (DD Cor 2.1.56): a functorial, bimonotone, fully relating
relation that is cofunctional on regular elements and preserves regular endpoints is a bordism. -/
theorem of_reg (hmono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, a' ≤ a → b ≤ b' → R a b → R a' b')
    (hfull : FullyRelates R)
    (hbimono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, X.FLT a a' → Y.FLT b b' → R a b' → R a' b → False)
    (hre : ∀ b, Y.dim b = 1 → ∃ a, X.dim a = 1 ∧ R a b)
    (hru : ∀ a a' b, X.dim a = 1 → X.dim a' = 1 → R a b → R a' b → Y.dim b = 1 → a = a')
    (hend : PreservesRegEnds X Y R) : IsBordism X Y R := by
  refine of_dual (of_sing ?_ ⟨fun b => ?_, fun a => ?_⟩ ?_ ?_ ?_ ?_)
  · exact fun _ _ _ _ hb ha hab => hmono ha hb hab
  · obtain ⟨a, h⟩ := hfull.2 (OrderDual.ofDual b)
    exact ⟨OrderDual.toDual a, h⟩
  · obtain ⟨b, h⟩ := hfull.1 (OrderDual.ofDual a)
    exact ⟨OrderDual.toDual b, h⟩
  · exact fun _ _ _ _ hbb haa h1 h2 => hbimono haa hbb h2 h1
  · intro b hb
    obtain ⟨a, ha, hab⟩ := hre (OrderDual.ofDual b) ((Y.dual_dim_eq_zero).1 hb)
    exact ⟨OrderDual.toDual a, (X.dual_dim_eq_zero).2 ha, hab⟩
  · intro b a a' ha ha' h1 h2 hb
    exact congrArg OrderDual.toDual (hru _ _ _ ((X.dual_dim_eq_zero).1 ha)
      ((X.dual_dim_eq_zero).1 ha') h1 h2 ((Y.dual_dim_eq_zero).1 hb))
  · intro b a hb ha hab
    exact hend _ _ ((X.dual_dim_eq_zero).1 ha) ((Y.dual_dim_eq_zero).1 hb) hab

/-- **Correspondence of singular functionality and regular cofunctionality** (DD Cor 2.1.56): for
a functorial, bimonotone, fully relating relation, singular functionality with preservation of
singular endpoints is equivalent to regular cofunctionality with preservation of regular
endpoints, and then the relation is a bordism. -/
theorem sing_iff_reg (hmono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, a' ≤ a → b ≤ b' → R a b → R a' b')
    (hfull : FullyRelates R)
    (hbimono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, X.FLT a a' → Y.FLT b b' → R a b' → R a' b → False) :
    ((∀ a, X.dim a = 0 → ∃ b, Y.dim b = 0 ∧ R a b) ∧
        (∀ a b b', Y.dim b = 0 → Y.dim b' = 0 → R a b → R a b' → X.dim a = 0 → b = b') ∧
        PreservesSingEnds X Y R) ↔
      ((∀ b, Y.dim b = 1 → ∃ a, X.dim a = 1 ∧ R a b) ∧
        (∀ a a' b, X.dim a = 1 → X.dim a' = 1 → R a b → R a' b → Y.dim b = 1 → a = a') ∧
        PreservesRegEnds X Y R) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h := of_sing hmono hfull hbimono h₁ h₂ h₃
    exact ⟨h.reg_exists, h.reg_unique, h.preservesRegEnds⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have h := of_reg hmono hfull hbimono h₁ h₂ h₃
    exact ⟨h.sing_exists, h.sing_unique, h.preservesSingEnds⟩

end IsBordism

/-! ### Checks -/

open Coord in
/-- Relating the point to every element of `r s r` is functional on singular elements but not a
bordism: the endpoint condition in `IsBordism.of_sing` is needed. -/
example : (∀ b b' : Coord 3 1, (str 3 1).dim b = 0 → (str 3 1).dim b' = 0 → b = b') ∧
    ¬ IsBordism (str 1 0) (str 3 1) (fun _ _ => True) := by
  decide

end FCT.Truss
