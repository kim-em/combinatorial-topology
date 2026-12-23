module

public import FCT.Geometry.CombFlatProframing

/-!
# The category of proframed complexes and the gradient framing functor

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.2.  Proframed simplicial
complexes and their proframed maps form a category (Notn 1.151), and the gradient sends it to
framed simplicial complexes (Def 1.154–1.155, Term 1.156).  Combinatorially flat proframings form a full
subcategory (Notn 1.185), sent by the gradient to combinatorially flat framed complexes.

* `CTower.isLadder_id`, `CTower.IsLadder.comp`: ladders compose; `CTower.IsLadder.isMap'`: the
  top map of a ladder is simplicial, also for towers of height zero.
* `CTower.isProframedMap_id`, `CTower.IsProframedMap.comp`.
* `ProfrComplex n`, **the category of `n`-proframed simplicial complexes**, and the full
  subcategory `FlProfrComplex n` of finite nonempty combinatorially flat ones.
* **`ProfrComplex.gradFunctor : ProfrComplex n ⥤ FrComplex n`**, the gradient framing functor,
  and its restriction **`ProfrComplex.flGradFunctor : FlProfrComplex n ⥤ FlFrComplex n`**.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open CategoryTheory

namespace CTower

variable {V W X : Type u} {K : OrdComplex V} {L : OrdComplex W} {M : OrdComplex X}

/-- The identity is a ladder. -/
theorem isLadder_id : {n : ℕ} → {V : Type u} → {K : OrdComplex V} → (T : CTower n V K) →
    IsLadder T T id
  | _, _, _, nil _ _ => trivial
  | _, _, K, cons _ _ _ T => ⟨K.isMap_id, id, rfl, isLadder_id T⟩

/-- **Ladders compose.** -/
theorem IsLadder.comp : {n : ℕ} → {V W X : Type u} → {K : OrdComplex V} → {L : OrdComplex W} →
    {M : OrdComplex X} → {T : CTower n V K} → {T' : CTower n W L} → {T'' : CTower n X M} →
    {f : V → W} → {g : W → X} → IsLadder T T' f → IsLadder T' T'' g → IsLadder T T'' (g ∘ f)
  | _, _, _, _, _, _, _, nil _ _, nil _ _, nil _ _, _, _, _, _ => trivial
  | _, _, _, _, K, _, _, cons p _ _ T, cons p' _ _ T', cons p'' _ _ T'', f, g, hf, hg => by
    obtain ⟨hf, f', ef, hf'⟩ := hf
    obtain ⟨hg, g', eg, hg'⟩ := hg
    refine ⟨OrdComplex.IsMap.comp K hf hg, g' ∘ f', ?_, IsLadder.comp hf' hg'⟩
    rw [← Function.comp_assoc, eg, Function.comp_assoc, ef, Function.comp_assoc]

/-- A simplex of a complex on at most one vertex is a vertex. -/
lemma dim_eq_zero_of_subsingleton [Subsingleton V] {m : ℕ} {x : Fin (m + 1) → V}
    (hx : K.IsSimplex x) : m = 0 := by
  by_contra h
  have := (K.injective hx) (a₁ := 0) (a₂ := 1) (Subsingleton.elim _ _)
  exact h (by simpa [Fin.ext_iff] using this.symm)

/-- **The top map of a ladder is simplicial**, also for towers of height zero, whose complexes
have at most one vertex. -/
theorem IsLadder.isMap' {n : ℕ} {T : CTower n V K} {T' : CTower n W L} {f : V → W}
    (h : IsLadder T T' f) : K.IsMap L f := by
  cases T with
  | nil _ hs =>
    intro m x hx
    obtain rfl := dim_eq_zero_of_subsingleton hx
    exact ⟨0, fun _ => f (x 0), OrderHom.id, L.vertex _, Function.surjective_id,
      funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl⟩
  | cons => cases T' with
    | cons => exact h.1

/-- The identity is a proframed map. -/
theorem isProframedMap_id {n : ℕ} (T : CTower n V K) : IsProframedMap T T id :=
  ⟨isLadder_id T, fun _ _ _ => Or.inr ⟨_, rfl⟩⟩

/-- **Proframed maps compose.** -/
theorem IsProframedMap.comp {n : ℕ} {T : CTower n V K} {T' : CTower n W L} {T'' : CTower n X M}
    {f : V → W} {g : W → X} (hf : IsProframedMap T T' f) (hg : IsProframedMap T' T'' g) :
    IsProframedMap T T'' (g ∘ f) := by
  refine ⟨hf.1.comp hg.1, fun a b hab => ?_⟩
  rcases hf.2 hab with e | ⟨hne, e⟩
  · exact Or.inl (congrArg g e)
  have hab' : L.IsSimplex ![f a, f b] := by
    have hc : f ∘ ![a, b] = ![f a, f b] := by funext i; fin_cases i <;> rfl
    rw [← hc]
    exact hf.1.isMap'.isSimplex_comp hab (by rw [hc]; exact IsLinearStep.injective_pair hne)
  rcases hg.2 hab' with e' | ⟨hne', e'⟩
  · exact Or.inl e'
  · exact Or.inr ⟨hne', e'.trans e⟩

end CTower

/-! ### The category of proframed complexes -/

/-- An **`n`-proframed simplicial complex** (DD Def 1.145): an ordered complex with a
proframing. -/
structure ProfrComplex (n : ℕ) : Type (u + 1) where
  /-- The vertices. -/
  V : Type u
  /-- The ordered simplicial complex. -/
  K : OrdComplex V
  /-- The tower of the proframing. -/
  T : CTower n V K
  isProframing : T.IsProframing

namespace ProfrComplex

/-- **The category of `n`-proframed simplicial complexes** and proframed maps (DD Notn 1.151). -/
instance (n : ℕ) : Category (ProfrComplex.{u} n) where
  Hom X Y := {f : X.V → Y.V // CTower.IsProframedMap X.T Y.T f}
  id X := ⟨id, CTower.isProframedMap_id X.T⟩
  comp f g := ⟨g.1 ∘ f.1, f.2.comp g.2⟩

@[ext] lemma hom_ext {n : ℕ} {X Y : ProfrComplex.{u} n} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- **The gradient framing functor** (DD Term 1.156): a proframed complex goes to its gradient
framing (Def 1.154), a proframed map to itself, a framed map of the gradients (Def 1.155). -/
def gradFunctor (n : ℕ) : ProfrComplex.{u} n ⥤ FrComplex.{u} n where
  obj X := ⟨X.V, X.K, X.T.gradFraming X.isProframing⟩
  map {X Y} f := ⟨f.1, CTower.isMap_gradFraming X.T Y.T X.isProframing Y.isProframing f.2
    f.2.1.isMap'⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma gradFunctor_map {n : ℕ} {X Y : ProfrComplex.{u} n} (f : X ⟶ Y) :
    ((gradFunctor n).map f).1 = f.1 := rfl

/-- The gradient framing functor is faithful. -/
instance (n : ℕ) : (gradFunctor.{u} n).Faithful where
  map_injective {X Y} _ _ h :=
    hom_ext (congrArg (fun φ : (gradFunctor n).obj X ⟶ (gradFunctor n).obj Y => φ.1) h)

end ProfrComplex

/-- **The category of combinatorially flat `n`-proframed complexes** (compare DD Notn 1.185): the full
subcategory of finite nonempty proframed complexes whose proframing is combinatorially flat (Def 1.182). -/
abbrev FlProfrComplex (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : ProfrComplex.{u} n =>
    X.T.IsCombFlat ∧ Finite X.V ∧ Nonempty X.V

namespace ProfrComplex

/-- **The gradient of a combinatorially flat proframing is combinatorially flat**, as a functor to combinatorially flat
framed complexes. -/
def flGradFunctor (n : ℕ) : FlProfrComplex.{u} n ⥤ FlFrComplex.{u} n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ gradFunctor n) fun X => by
    obtain ⟨hc, hfin, hne⟩ := X.2
    have e : X.1.isProframing = CTower.isProframing_of_isCombFlat X.1.T hc := rfl
    change IsCombFlat (X.1.T.gradFraming X.1.isProframing)
    rw [e]
    exact CTower.isCombFlat_gradFraming X.1.T hc

end ProfrComplex

end FCT.Geometry
