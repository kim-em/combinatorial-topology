module

public import FCT.Truss.Endpoints
public import FCT.Geometry.IntervalCompletion
public import FCT.Truss.TowerCoarsening

/-!
# Rigidity of natural transformations between 1-truss maps

A natural transformation between two 1-truss maps `F G : X → Y`, read as functors of face
posets, is a pointwise inequality `F a ≤ G a`.  DD Lemma 2.3.72: in the following cases it is an
identity, that is `F = G`.

* **`Hom.eq_of_le_of_isOpen`**: `X` open, `F` and `G` regular (only `G` is used).
* **`Hom.eq_of_le_of_isClosed`**: `X` closed, `F` and `G` singular (only `F` is used).
* `Hom.eq_of_le_of_isBalanced`: `F` and `G` balanced (only `F` singular and `G` regular are used).
* **`Hom.eq_of_le_of_isCoarsening`**: `F` surjective and `G` a coarsening.
* **`Hom.eq_of_le_of_isDegeneracy`**: `F` a singular surjection and `G` surjective.

The proofs follow DD: the values on one kind of element agree because there are no arrows
between them, and the values on the other kind are pinned by their two frame neighbours
(`Hom.eq_at_of_isRegular`, `Hom.eq_at_of_isSingular`).  In the coarsening and degeneracy cases an
element without two neighbours is a frame end, and surjective maps send frame ends to frame ends
(`Hom.eq_at_of_surjective`).

**`STower.IsCoarsening.eq_of_le`** (DD Lemma 2.3.73, coarsening case) is the `n`-truss version for
coarsenings of towers, by induction through the snoc tower with the 1-truss case fibrewise.
-/

@[expose] public section

namespace FCT.Truss

universe u v

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

lemma dim_eq_one_of_fAdj_of_dim_eq_zero {a b : T} (h : X.FAdj a b) (hb : X.dim b = 0) :
    X.dim a = 1 :=
  dim_eq_one_of_ne_zero fun ha => X.dim_ne_of_fAdj h (ha.trans hb.symm)

lemma dim_eq_zero_of_fAdj_of_dim_eq_one {a b : T} (h : X.FAdj a b) (hb : X.dim b = 1) :
    X.dim a = 0 := by
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · exact ha
  · exact absurd (ha.trans hb.symm) (X.dim_ne_of_fAdj h)

namespace Hom

/-- The open-case argument at one singular element with frame neighbours on both sides. -/
theorem eq_at_of_isRegular {F G : Hom X Y} (hG : G.IsRegular) (h : ∀ a, F.toFun a ≤ G.toFun a)
    {b : T} (hb : X.dim b = 0) (hc : ∃ c, X.FLT c b) (hd : ∃ d, X.FLT b d) :
    F.toFun b = G.toFun b := by
  have hreg : ∀ a, X.dim a = 1 → F.toFun a = G.toFun a := fun a ha =>
    Y.eq_of_le_of_dim_eq_one (h a) (hG a ha)
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  obtain ⟨a₁, ha₁, -⟩ := X.exists_fCov_of_fLT' hc
  obtain ⟨a₂, ha₂, -⟩ := X.exists_fCov_of_fLT hd
  have d₁ := dim_eq_one_of_fAdj_of_dim_eq_zero (Or.inl ha₁) hb
  have d₂ := dim_eq_one_of_fAdj_of_dim_eq_zero (Or.inr ha₂) hb
  have l₁ : a₁ < b := X.lt_of_fAdj_of_dim_eq_one (Or.inl ha₁) d₁
  have l₂ : a₂ < b := X.lt_of_fAdj_of_dim_eq_one (Or.inr ha₂) d₂
  by_contra hne
  have hFb := (Y.dim_of_lt (lt_of_le_of_ne (h b) hne)).1
  have e₁ := Y.eq_of_le_of_dim_eq_one (F.face_mono l₁.le) hFb
  have e₂ := Y.eq_of_le_of_dim_eq_one (F.face_mono l₂.le) hFb
  have f₁ := G.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov ha₁))
  have f₂ := G.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov ha₂))
  rw [← hreg a₁ d₁, e₁] at f₁
  rw [← hreg a₂ d₂, e₂] at f₂
  exact hne (Y.fLE_antisymm' f₁ f₂)

/-- The closed-case argument at one regular element with frame neighbours on both sides. -/
theorem eq_at_of_isSingular {F G : Hom X Y} (hF : F.IsSingular) (h : ∀ a, F.toFun a ≤ G.toFun a)
    {b : T} (hb : X.dim b = 1) (hc : ∃ c, X.FLT c b) (hd : ∃ d, X.FLT b d) :
    F.toFun b = G.toFun b := by
  have hsing : ∀ a, X.dim a = 0 → F.toFun a = G.toFun a := fun a ha =>
    Y.eq_of_le_of_dim_eq_zero (h a) (hF a ha)
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  obtain ⟨s₁, hs₁, -⟩ := X.exists_fCov_of_fLT' hc
  obtain ⟨s₂, hs₂, -⟩ := X.exists_fCov_of_fLT hd
  have d₁ := dim_eq_zero_of_fAdj_of_dim_eq_one (Or.inl hs₁) hb
  have d₂ := dim_eq_zero_of_fAdj_of_dim_eq_one (Or.inr hs₂) hb
  have l₁ : b < s₁ := X.lt_of_fAdj_of_dim_eq_one (Or.inr hs₁) hb
  have l₂ : b < s₂ := X.lt_of_fAdj_of_dim_eq_one (Or.inl hs₂) hb
  by_contra hne
  have hGb := (Y.dim_of_lt (lt_of_le_of_ne (h b) hne)).2
  have e₁ := Y.eq_of_le_of_dim_eq_zero (G.face_mono l₁.le) hGb
  have e₂ := Y.eq_of_le_of_dim_eq_zero (G.face_mono l₂.le) hGb
  have f₁ := F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hs₁))
  have f₂ := F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hs₂))
  rw [hsing s₁ d₁, ← e₁] at f₁
  rw [hsing s₂ d₂, ← e₂] at f₂
  exact hne (Y.fLE_antisymm' f₂ f₁)

/-- **Rigidity, open case** (DD Lemma 2.3.72): between regular maps out of an open 1-truss, every
natural transformation is an identity. -/
theorem eq_of_le_of_isOpen (hX : X.IsOpen) {F G : Hom X Y} (hG : G.IsRegular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · exact eq_at_of_isRegular hG h hb (hX b hb).1 (hX b hb).2
  · exact Y.eq_of_le_of_dim_eq_one (h b) (hG b hb)

/-- **Rigidity, closed case** (DD Lemma 2.3.72): between singular maps out of a closed 1-truss,
every natural transformation is an identity. -/
theorem eq_of_le_of_isClosed (hX : X.IsClosed) {F G : Hom X Y} (hF : F.IsSingular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · exact Y.eq_of_le_of_dim_eq_zero (h b) (hF b hb)
  · exact eq_at_of_isSingular hF h hb (hX b hb).1 (hX b hb).2

/-- A surjective 1-truss map sends frame ends to frame ends: two surjective maps agree on any
element that is frame-first or frame-last. -/
theorem eq_at_of_surjective {F G : Hom X Y} (hF : Function.Surjective F.toFun)
    (hG : Function.Surjective G.toFun) {b : T}
    (hb : (∀ t, X.FLE b t) ∨ ∀ t, X.FLE t b) : F.toFun b = G.toFun b := by
  rcases hb with hb | hb
  · have hF' : ∀ y, Y.FLE (F.toFun b) y := fun y => by
      obtain ⟨a, rfl⟩ := hF y; exact F.frame_mono (hb a)
    have hG' : ∀ y, Y.FLE (G.toFun b) y := fun y => by
      obtain ⟨a, rfl⟩ := hG y; exact G.frame_mono (hb a)
    exact (Y.eq_fmin hF').trans (Y.eq_fmin hG').symm
  · have hF' : ∀ y, Y.FLE y (F.toFun b) := fun y => by
      obtain ⟨a, rfl⟩ := hF y; exact F.frame_mono (hb a)
    have hG' : ∀ y, Y.FLE y (G.toFun b) := fun y => by
      obtain ⟨a, rfl⟩ := hG y; exact G.frame_mono (hb a)
    exact (Y.eq_fmax hF').trans (Y.eq_fmax hG').symm

/-- An element with no frame predecessor is frame-first, and one with no frame successor is
frame-last. -/
lemma fEnd_of_not {b : T} (h : ¬ ((∃ c, X.FLT c b) ∧ ∃ d, X.FLT b d)) :
    (∀ t, X.FLE b t) ∨ ∀ t, X.FLE t b := by
  rw [not_and_or] at h
  rcases h with h | h
  · left; intro t
    by_contra ht
    exact h ⟨t, (not_le (α := X.Fr)).1 ht⟩
  · right; intro t
    by_contra ht
    exact h ⟨t, (not_le (α := X.Fr)).1 ht⟩

/-- **Rigidity, coarsening case** (DD Lemma 2.3.72): between surjective maps with regular target
map (for instance coarsenings), every natural transformation is an identity. -/
theorem eq_of_le_of_isCoarsening {F G : Hom X Y} (hF : Function.Surjective F.toFun)
    (hG : G.IsCoarsening) (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · by_cases hn : (∃ c, X.FLT c b) ∧ ∃ d, X.FLT b d
    · exact eq_at_of_isRegular hG.1 h hb hn.1 hn.2
    · exact eq_at_of_surjective hF hG.2 (fEnd_of_not hn)
  · exact Y.eq_of_le_of_dim_eq_one (h b) (hG.1 b hb)

/-- **Rigidity, degeneracy case** (DD Lemma 2.3.72): between surjective maps with singular source
map (for instance degeneracies), every natural transformation is an identity. -/
theorem eq_of_le_of_isDegeneracy {F G : Hom X Y} (hF : F.IsSingular)
    (hF' : Function.Surjective F.toFun) (hG : Function.Surjective G.toFun)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · exact Y.eq_of_le_of_dim_eq_zero (h b) (hF b hb)
  · by_cases hn : (∃ c, X.FLT c b) ∧ ∃ d, X.FLT b d
    · exact eq_at_of_isSingular hF h hb hn.1 hn.2
    · exact eq_at_of_surjective hF' hG (fEnd_of_not hn)

/-- **Rigidity, balanced case** (DD Lemma 2.3.72). -/
theorem eq_of_le_of_isBalanced {F G : Hom X Y} (hF : F.IsSingular) (hG : G.IsRegular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext a
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · exact Y.eq_of_le_of_dim_eq_zero (h a) (hF a ha)
  · exact Y.eq_of_le_of_dim_eq_one (h a) (hG a ha)

end Hom

end OneTrussStr

/-! ### Rigidity for coarsenings of towers (DD Lemma 2.3.73) -/

namespace STower

variable {B : PartOrd.{u}}

/-- **Rigidity of natural transformations for `n`-truss coarsenings** (DD Lemma 2.3.73,
coarsening case): two coarsenings `f g : T → T'` of towers over `B` with `f ≤ g` pointwise (a
natural transformation of total poset maps) are equal.  By induction on the height, as in DD: the
lower maps are comparable through the projections, hence equal, and then the 1-truss case applies
fibrewise. -/
theorem IsCoarsening.eq_of_le {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f g : F →o F'} (hf : T.IsCoarsening T' f) (hg : T.IsCoarsening T' g)
    (h : ∀ x, f x ≤ g x) : f = g := by
  induction T generalizing F' with
  | base =>
    cases T'
    exact (show f = OrderHom.id from hf).trans (show g = OrderHom.id from hg).symm
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    obtain ⟨b, hb, d, rfl, hd⟩ := hg
    have hab : a = b := ih ha hb fun x => by
      obtain ⟨s⟩ := (p.fibre x).nonempty
      have h₁ := c.proj_toFun s.1
      have h₂ := d.proj_toFun s.1
      rw [s.2] at h₁ h₂
      rw [← h₁, ← h₂]
      exact p'.proj.monotone (h s.1)
    subst hab
    refine OrderHom.ext _ _ (funext fun e => ?_)
    have key := OneTrussStr.Hom.eq_of_le_of_isCoarsening (hc (p.proj e)).2 (hd (p.proj e))
      (fun s => (h s.1 : c.toFun s.1 ≤ d.toFun s.1))
    exact congrArg Subtype.val (congrFun key ⟨e, rfl⟩)

end STower

end FCT.Truss
