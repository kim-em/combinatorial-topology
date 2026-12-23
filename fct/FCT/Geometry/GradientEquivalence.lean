module

public import FCT.Geometry.ContractionLinear
public import FCT.Geometry.ProframedCategory

/-!
# The gradient–integral equivalence

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.2.3 and §3.1.1.  The gradient of combinatorially flat
proframings is an equivalence onto combinatorially flat framings, with the integral as inverse: our analogue, for
the combinatorial combinatorial flatness of `FCT.Geometry.FramedContraction`, of DD Thm 1.190 (with
Prop 1.189 and Constr 3.11).

* `IsLinearStep.reach_fibre`: the fibres of a linear step are connected by fibre `1`-simplices.
* **`CTower.isLadder_of_glab`**: a simplicial map out of a combinatorially flat proframing which keeps the
  step collapsing every vector it does not degenerate is the top of a ladder.  The lower maps are
  induced level by level: the fibres of each projection are connected by vectors of its step,
  which the map degenerates or sends to vectors of the same step.
* **`CTower.isProframedMap_of_isMap`**: framed maps of the gradients of combinatorially flat proframings
  are proframed maps (the integral on morphisms).
* **`CTower.isProframedMap_of_gradFraming_eq`** (compare DD Lemma 3.7, uniqueness): two combinatorially flat
  proframings with the same gradient framing are related by proframed maps over the identity in
  both directions, hence isomorphic.
* `IsCombFlat.finite`, `IsCombFlat.nonempty`.
* **`ProfrComplex.flGradEquivalence`** (compare DD Thm 1.190): the gradient functor from combinatorially flat
  proframed complexes to combinatorially flat framed complexes is an equivalence, being faithful, full by
  `isProframedMap_of_isMap`, and essentially surjective by `IsCombFlat.exists_integral`.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set Relation CategoryTheory

variable {V W : Type u}

/-- Two vertices of one fibre joined by a `1`-simplex in either orientation. -/
def FibAdj (K : OrdComplex V) (p : V → W) (a b : V) : Prop :=
  (K.IsSimplex ![a, b] ∨ K.IsSimplex ![b, a]) ∧ p a = p b

/-- **The fibres of a linear step are connected by fibre `1`-simplices.** -/
theorem IsLinearStep.reach_fibre {K : OrdComplex V} {L : OrdComplex W} {p : V → W} {h : V → ℕ}
    (hL : IsLinearStep K L p h) {a b : V} (e : p a = p b) : ReflTransGen (FibAdj K p) a b := by
  have key : ∀ (d : ℕ) {a b : V}, p a = p b → h a ≤ h b → h b - h a ≤ d →
      ReflTransGen (FibAdj K p) a b := by
    intro d
    induction d with
    | zero =>
      intro a b e hle hd
      rw [hL.inj e (by omega)]
    | succ d ih =>
      intro a b e hle hd
      by_cases hab : a = b
      · rw [hab]
      obtain ⟨a', ha', b', hb', hh, hf, hle'⟩ := hL.step ⟨K.isFace_singleton a, injOn_singleton _ _⟩
        ⟨K.isFace_singleton b, injOn_singleton _ _⟩ (by simp [e])
        (fun x hx y hy _ => by rw [mem_singleton_iff.1 hx, mem_singleton_iff.1 hy]; exact hle)
        (by simpa using hab)
      rw [mem_singleton_iff] at ha'
      subst ha'
      have hb'b : h b' ≤ h b := hle' b' (mem_insert _ _) b rfl (hb'.trans e)
      have hne : b' ≠ a' := fun h' => by rw [h'] at hh; omega
      have hedge := K.isSimplex_pair_of_isFace hf hne
      exact ReflTransGen.head ⟨hedge.symm, hb'.symm⟩ (ih (hb'.trans e) hb'b (by omega))
  have symm : ∀ {x y : V}, ReflTransGen (FibAdj K p) x y → ReflTransGen (FibAdj K p) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hst ih => exact ReflTransGen.head ⟨hst.1.symm, hst.2.symm⟩ ih
  rcases le_total (h a) (h b) with hle | hle
  · exact key _ e hle le_rfl
  · exact symm (key _ e.symm hle le_rfl)

namespace CTower

/-- **Simplicial maps keeping steps are ladders** out of combinatorially flat proframings: a simplicial map
which degenerates every vector or sends it to a vector collapsed at the same step is the top of a
ladder of simplicial maps. -/
theorem isLadder_of_glab : ∀ {n : ℕ} {V W : Type u} {K : OrdComplex V} {L : OrdComplex W}
    (T : CTower n V K) (T' : CTower n W L), T.IsCombFlat → ∀ {f : V → W}, K.IsMap L f →
    (∀ ⦃a b : V⦄ (h : K.IsSimplex ![a, b]),
      f a = f b ∨ ∃ h' : f a ≠ f b, T'.glab h' = T.glab (K.ne_of_isSimplex_pair h)) →
    IsLadder T T' f
  | _, _, _, _, _, nil _ _, nil _ _, _, _, _, _ => trivial
  | _, _, _, K, L, cons (W := V₀) (L := K₀) p hp hs T, cons (W := W₀) (L := L₀) p' hp' hs' T',
      hc, f, hf, hl => by
    obtain ⟨⟨h, hL⟩, hT⟩ := hc
    /- `f` maps fibres into fibres. -/
    have step : ∀ ⦃x y : _⦄ (_ : K.IsSimplex ![x, y]), p x = p y → p' (f x) = p' (f y) := by
      intro x y hxy exy
      rcases hl hxy with e | ⟨h', e⟩
      · rw [e]
      · by_contra hne
        rw [glab_cons_ne _ _ _ _ _ hne, glab_cons_eq _ _ _ _ _ exy] at e
        exact (Fin.castSucc_lt_last _).ne e
    have ker : ∀ ⦃a b : _⦄, p a = p b → p' (f a) = p' (f b) := by
      intro a b e
      have hr := hL.reach_fibre e
      clear e
      induction hr with
      | refl => rfl
      | tail _ hxy ih =>
        obtain ⟨hxy, exy⟩ := hxy
        refine ih.trans ?_
        rcases hxy with hxy | hxy
        · exact step hxy exy
        · exact (step hxy exy.symm).symm
    choose s hs₀ using hL.surjective
    let f₀ : V₀ → W₀ := fun c => p' (f (s c))
    have hf₀ : ∀ a, f₀ (p a) = p' (f a) := fun a => ker (hs₀ (p a))
    have hm₀ : K₀.IsMap L₀ f₀ := by
      intro m y hy
      obtain ⟨x, hx, rfl⟩ := hs hy
      obtain ⟨l, z, t, hz, ht, e⟩ := hf hx
      obtain ⟨l', z', t', hz', ht', e'⟩ := hp' hz
      refine ⟨l', z', t'.comp t, hz', ht'.comp ht, funext fun i => ?_⟩
      change f₀ (p (x i)) = z' (t' (t i))
      rw [hf₀, show f (x i) = z (t i) from congrFun e i]
      exact congrFun e' (t i)
    have hl₀ : ∀ ⦃c d : V₀⦄ (hcd : K₀.IsSimplex ![c, d]), f₀ c = f₀ d ∨
        ∃ h' : f₀ c ≠ f₀ d, T'.glab h' = T.glab (K₀.ne_of_isSimplex_pair hcd) := by
      intro c d hcd
      obtain ⟨x, hx, hxe⟩ := hs hcd
      have hx' : K.IsSimplex ![x 0, x 1] := by rw [← OrdComplex.fin_two_eq x]; exact hx
      have h0 : p (x 0) = c := congrFun hxe 0
      have h1 : p (x 1) = d := congrFun hxe 1
      subst h0 h1
      have hne : p (x 0) ≠ p (x 1) := K₀.ne_of_isSimplex_pair hcd
      rcases hl hx' with e | ⟨h'', e⟩
      · exact Or.inl (by rw [hf₀, hf₀, e])
      · by_cases e' : p' (f (x 0)) = p' (f (x 1))
        · rw [glab_cons_eq _ _ _ _ _ e', glab_cons_ne _ _ _ _ _ hne] at e
          exact absurd e.symm (Fin.castSucc_lt_last _).ne
        · have hne' : f₀ (p (x 0)) ≠ f₀ (p (x 1)) := by rw [hf₀, hf₀]; exact e'
          rw [glab_cons_ne _ _ _ _ _ e', glab_cons_ne _ _ _ _ _ hne] at e
          exact Or.inr ⟨hne', (T'.glab_congr hne' (hf₀ _) (hf₀ _)).trans
            (Fin.castSucc_injective _ e)⟩
    exact ⟨hf, f₀, funext fun a => (hf₀ a).symm, isLadder_of_glab T T' hT hm₀ hl₀⟩

variable {n : ℕ} {K : OrdComplex V} {L : OrdComplex W}

/-- **Framed maps of gradients of combinatorially flat proframings are proframed maps** (the integral on
morphisms). -/
theorem isProframedMap_of_isMap (T : CTower n V K) (T' : CTower n W L) (hT : T.IsCombFlat)
    {hp : T.IsProframing} {hp' : T'.IsProframing} {f : V → W}
    (hf : (T.gradFraming hp).IsMap (T'.gradFraming hp') f) : IsProframedMap T T' f := by
  have hl : ∀ ⦃a b : V⦄ (h : K.IsSimplex ![a, b]),
      f a = f b ∨ ∃ h' : f a ≠ f b, T'.glab h' = T.glab (K.ne_of_isSimplex_pair h) := by
    intro a b h
    by_cases e : f a = f b
    · exact Or.inl e
    · refine Or.inr ⟨e, ?_⟩
      have h' := OrdComplex.isSimplex_pair_image hf.1 h e
      have := hf.lab_eq h h'
      rwa [lab_gradFraming, lab_gradFraming] at this
  exact ⟨isLadder_of_glab T T' hT hf.1 hl, hl⟩

/-- **Integral proframings are unique** (compare DD Lemma 3.7, uniqueness): two combinatorially flat proframings
of one complex with the same gradient framing are related by proframed maps over the identity in
both directions. -/
theorem isProframedMap_of_gradFraming_eq (T T' : CTower n V K) (hT : T.IsCombFlat)
    (hT' : T'.IsCombFlat) {hp : T.IsProframing} {hp' : T'.IsProframing}
    (e : T.gradFraming hp = T'.gradFraming hp') :
    IsProframedMap T T' id ∧ IsProframedMap T' T id := by
  refine ⟨isProframedMap_of_isMap T T' hT (hp := hp) (hp' := hp') ?_,
    isProframedMap_of_isMap T' T hT' (hp := hp') (hp' := hp) ?_⟩
  · rw [e]; exact Framing.isMap_id _
  · rw [e]; exact Framing.isMap_id _

end CTower

/-- **A combinatorially flat framed complex is finite and nonempty.** -/
theorem IsCombFlat.finite_nonempty {n : ℕ} {K : OrdComplex V} {F : Framing K n}
    (hF : IsCombFlat F) : Finite V ∧ Nonempty V := by
  induction hF with
  | point F hs hne => exact ⟨Finite.of_subsingleton, hne⟩
  | @step V W K L F G q k _ hkq _ _ _ _ ih =>
    obtain ⟨hfin, hne⟩ := ih
    have hsurj : Function.Surjective q := fun b => by
      obtain ⟨x, -, hx⟩ := hkq.lift (L.vertex b)
      exact ⟨x 0, congrFun hx 0⟩
    refine ⟨?_, hne.map (Function.surjInv hsurj)⟩
    have : (univ : Set V).Finite := by
      have := Set.Finite.preimage' (f := q) (@Set.finite_univ W hfin) fun b _ =>
        hkq.finite_fibre b
      rwa [preimage_univ] at this
    exact finite_univ_iff.1 this

namespace ProfrComplex

instance (n : ℕ) : (flGradFunctor.{u} n).Faithful where
  map_injective {X Y} f g h := by
    ext1
    exact hom_ext (congrArg (fun φ => φ.hom.1) h)

/-- The gradient of combinatorially flat proframings is full: framed maps integrate. -/
instance (n : ℕ) : (flGradFunctor.{u} n).Full where
  map_surjective {X Y} g := ⟨ObjectProperty.homMk
    ⟨g.hom.1, CTower.isProframedMap_of_isMap X.obj.T Y.obj.T X.property.1 g.hom.2⟩, rfl⟩

/-- The gradient of combinatorially flat proframings is essentially surjective: combinatorially flat framings have
integral combinatorially flat proframings. -/
instance (n : ℕ) : (flGradFunctor.{u} n).EssSurj where
  mem_essImage Y := by
    obtain ⟨⟨V, K, F⟩, hF⟩ := Y
    change IsCombFlat F at hF
    obtain ⟨T, hT, e⟩ := IsCombFlat.exists_integral hF
    subst e
    exact ⟨⟨⟨V, K, T, CTower.isProframing_of_isCombFlat T hT⟩, hT,
      (IsCombFlat.finite_nonempty hF).1, (IsCombFlat.finite_nonempty hF).2⟩, ⟨Iso.refl _⟩⟩

instance (n : ℕ) : (flGradFunctor.{u} n).IsEquivalence where

/-- **The gradient–integral equivalence** (compare DD Thm 1.190): the gradient framing functor is an
equivalence from combinatorially flat proframed complexes to combinatorially flat framed complexes. -/
def flGradEquivalence (n : ℕ) : FlProfrComplex.{u} n ≌ FlFrComplex.{u} n :=
  (flGradFunctor n).asEquivalence

end ProfrComplex

end FCT.Geometry
