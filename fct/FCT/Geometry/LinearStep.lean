module

public import FCT.Geometry.FramedContraction
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Range

/-!
# Linear steps of proframings

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.2.  A proframing is
**combinatorially flat** (our encoding of DD's flat proframings, Def 1.182) when the fibre categories of its projections are linear and their
transition functors are endpoint-preserving.  This file states that condition for one projection
`p : K → L` of ordered complexes in terms of **fibre heights** `h : V → ℕ`, and proves that it is
preserved by every edge contraction of a fibre `1`-simplex.

* Faces, sections and the pointwise height order: `OrdComplex.isFace_of_subset`,
  `OrdComplex.IsMap.isSimplex_comp` (an injective image of a simplex is a simplex),
  `IsSec` (a face on which `p` is injective, a section over its image), `SecLE`.
* **`IsLinearStep K L p h`**: the vertices over a vertex of `L` form a path, ordered by the
  height and oriented by the ordering of `K` (`edge`); every face meets at most one fibre twice
  (`two`); the sections over a face of `L` are totally ordered by their heights (`total`), and
  each section below another is followed, towards it, by a section one step higher, joined to it
  by a spacer (`step`); sections extend over every larger face of `L` (`ext`, from
  endpoint-preservation of the transition functors).  The first three conditions and `total`
  and `step` say that the fibre category over every face of `L` (sections as objects, spacers
  as generating arrows) is a total order.
* `IsLinearStep.linkCond`: **every fibre `1`-simplex satisfies the link condition** (in the sense of `OrdComplex.LinkCond`).
* **`IsLinearStep.contract`**: an edge contraction of a fibre `1`-simplex `u → w` is again a
  linear step, for the heights lowered by one above `u` in its fibre.
* `IsContraction.isFace_iff`: the faces of the target of an edge contraction are the injective
  images of faces.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u v

open Set

/-! ### Faces -/

namespace OrdComplex

variable {V : Type u} {W : Type v} (K : OrdComplex V)

lemma isFace_range {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) : K.IsFace (range x) :=
  ⟨m, x, hx, rfl⟩

lemma IsFace.finite {σ : Set V} (h : K.IsFace σ) : σ.Finite := by
  obtain ⟨m, x, -, rfl⟩ := h
  exact Set.finite_range x

lemma IsFace.nonempty {σ : Set V} (h : K.IsFace σ) : σ.Nonempty := by
  obtain ⟨m, x, -, rfl⟩ := h
  exact range_nonempty x

lemma isFace_singleton (a : V) : K.IsFace {a} :=
  ⟨0, fun _ => a, K.vertex a, range_const⟩

/-- **A nonempty subset of a face is a face.** -/
theorem isFace_of_subset {σ τ : Set V} (hσ : K.IsFace σ) (h : τ ⊆ σ) (hne : τ.Nonempty) :
    K.IsFace τ := by
  classical
  obtain ⟨m, z, hz, rfl⟩ := hσ
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i => z i ∈ τ
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨i, rfl⟩ := h ha
    exact ⟨i, by simp [S, ha]⟩
  obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  let f := S.orderEmbOfFin hj
  refine ⟨j, z ∘ f, K.face hz f, ?_⟩
  rw [range_comp, Finset.range_orderEmbOfFin]
  ext a
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_image, mem_ofPred_eq, S]
  exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun ha => by
    obtain ⟨i, rfl⟩ := h ha
    exact ⟨i, ha, rfl⟩⟩

lemma isFace_pair {a b : V} (h : K.IsSimplex ![a, b]) : K.IsFace {a, b} :=
  ⟨1, _, h, range_pair a b⟩

omit K in
lemma fin_two_eq (x : Fin 2 → V) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

/-- A face with two vertices is spanned by a `1`-simplex in one of its two orders. -/
theorem isSimplex_pair_of_isFace {a b : V} (h : K.IsFace {a, b}) (hab : a ≠ b) :
    K.IsSimplex ![a, b] ∨ K.IsSimplex ![b, a] := by
  obtain ⟨m, x, hx, hr⟩ := h
  have hm : m = 1 := by
    have := K.card_range hx
    rw [hr, Nat.card_coe_set_eq, Set.ncard_pair hab] at this
    omega
  subst hm
  have h0 : x 0 ∈ ({a, b} : Set V) := hr ▸ mem_range_self 0
  have h1 : x 1 ∈ ({a, b} : Set V) := hr ▸ mem_range_self 1
  have hne : x 0 ≠ x 1 := (K.injective hx).ne (by decide)
  rw [fin_two_eq x] at hx
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl (h0 ▸ h1 ▸ hx)
  · exact Or.inr (h0 ▸ h1 ▸ hx)
  · exact absurd (h0.trans h1.symm) hne

variable {K}

/-- **An injective image of a simplex under a simplicial map is a simplex.** -/
theorem IsMap.isSimplex_comp {L : OrdComplex W} {g : V → W} (hg : K.IsMap L g) {m : ℕ}
    {x : Fin (m + 1) → V} (hx : K.IsSimplex x) (hinj : Function.Injective (g ∘ x)) :
    L.IsSimplex (g ∘ x) := by
  obtain ⟨l, y, s, hy, hs, e⟩ := hg hx
  have hsi : Function.Injective s := fun a b h => hinj (by
    rw [e]; exact congrArg y h)
  obtain rfl : l = m := by
    have h₁ := Fintype.card_le_of_injective s hsi
    have h₂ := Fintype.card_le_of_surjective s hs
    simp only [Fintype.card_fin] at h₁ h₂
    omega
  obtain rfl := Proframe.surjective_eq_id s hs
  rw [e]
  exact hy

lemma IsMap.isFace_image {L : OrdComplex W} {g : V → W} (hg : K.IsMap L g) {σ : Set V}
    (h : K.IsFace σ) : L.IsFace (g '' σ) := by
  obtain ⟨m, x, hx, rfl⟩ := h
  obtain ⟨l, y, s, hy, hs, e⟩ := hg hx
  exact ⟨l, y, hy, by rw [← range_comp, e, hs.range_comp]⟩

end OrdComplex

/-! ### Faces of an edge contraction -/

namespace IsContraction

variable {V : Type u} {W : Type u} {K : OrdComplex V} {L : OrdComplex W} {q : V → W} {u w : V}

/-- **The faces of the target of an edge contraction are the injective images of faces.** -/
theorem isFace_iff (hc : IsContraction K L q u w) {σ' : Set W} :
    L.IsFace σ' ↔ ∃ σ, K.IsFace σ ∧ InjOn q σ ∧ q '' σ = σ' := by
  constructor
  · rintro ⟨m, y, hy, rfl⟩
    obtain ⟨hinj, x, hx, rfl⟩ := (hc.isSimplex_iff y).1 hy
    refine ⟨range x, K.isFace_range hx, ?_, (range_comp q x).symm⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    rw [hinj e]
  · rintro ⟨σ, ⟨m, x, hx, rfl⟩, hinj, rfl⟩
    refine ⟨m, q ∘ x, (hc.isSimplex_iff _).2 ⟨fun i j e => K.injective hx
      (hinj (mem_range_self i) (mem_range_self j) e), x, hx, rfl⟩, range_comp q x⟩

/-- An edge contraction descends any function constant on its contracted pair. -/
lemma exists_desc (hc : IsContraction K L q u w) {X : Type v} (f : V → X) (hf : f u = f w) :
    ∃ f' : W → X, ∀ a, f' (q a) = f a := by
  choose s hs using hc.surjective
  refine ⟨fun b => f (s b), fun a => ?_⟩
  change f (s (q a)) = f a
  rcases hc.rel (hs (q a)) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h]
  · rw [h₁, h₂, hf]
  · rw [h₁, h₂, hf]

end IsContraction

/-! ### Sections and linear steps -/

variable {V : Type u} {W : Type u} (K : OrdComplex V) (L : OrdComplex W) (p : V → W) (h : V → ℕ)

/-- A **section** of `p`: a face on which `p` is injective, a section over its image. -/
def IsSec (σ : Set V) : Prop := K.IsFace σ ∧ InjOn p σ

/-- The **pointwise height order** of sets of vertices: over every vertex of `L` met by both,
the element of `σ` is at most as high as that of `σ'`. -/
def SecLE (σ σ' : Set V) : Prop := ∀ a ∈ σ, ∀ b ∈ σ', p a = p b → h a ≤ h b

/-- A **linear step** `p : K → L` with fibre heights `h` (the linearity and endpoint-preservation
conditions of DD Def 1.182 for one projection of a proframing). -/
structure IsLinearStep : Prop where
  isMap : K.IsMap L p
  lift : ∀ ⦃m : ℕ⦄ ⦃y : Fin (m + 1) → W⦄, L.IsSimplex y → ∃ x, K.IsSimplex x ∧ p ∘ x = y
  inj : ∀ ⦃a b : V⦄, p a = p b → h a = h b → a = b
  edge : ∀ ⦃a b : V⦄, p a = p b → (K.IsSimplex ![a, b] ↔ h b = h a + 1)
  two : ∀ ⦃σ : Set V⦄, K.IsFace σ → ∀ ⦃a b c d : V⦄, a ∈ σ → b ∈ σ → c ∈ σ → d ∈ σ → a ≠ b →
    c ≠ d → p a = p b → p c = p d → p a = p c
  total : ∀ ⦃σ σ' : Set V⦄, IsSec K p σ → IsSec K p σ' → p '' σ = p '' σ' →
    SecLE p h σ σ' ∨ SecLE p h σ' σ
  step : ∀ ⦃σ σ' : Set V⦄, IsSec K p σ → IsSec K p σ' → p '' σ = p '' σ' → SecLE p h σ σ' →
    σ ≠ σ' → ∃ a ∈ σ, ∃ b, p b = p a ∧ h b = h a + 1 ∧ K.IsFace (insert b σ) ∧
      SecLE p h (insert b (σ \ {a})) σ'
  ext : ∀ ⦃σ : Set V⦄ ⦃τ : Set W⦄, IsSec K p σ → L.IsFace τ → p '' σ ⊆ τ →
    ∃ σ', σ ⊆ σ' ∧ IsSec K p σ' ∧ p '' σ' = τ

variable {K L p h}

lemma SecLE.image_eq_of_le {σ σ' : Set V}
    (hinj : ∀ ⦃a b : V⦄, p a = p b → h a = h b → a = b) (he : p '' σ = p '' σ')
    (h₁ : SecLE p h σ σ') (h₂ : SecLE p h σ' σ) : σ = σ' := by
  have key : ∀ {σ σ' : Set V}, p '' σ = p '' σ' → SecLE p h σ σ' → SecLE p h σ' σ → σ ⊆ σ' := by
    intro σ σ' he h₁ h₂ a ha
    obtain ⟨b, hb, e⟩ : p a ∈ p '' σ' := he ▸ mem_image_of_mem p ha
    have := hinj e.symm (le_antisymm (h₁ a ha b hb e.symm) (h₂ b hb a ha e))
    exact this ▸ hb
  exact Subset.antisymm (key he h₁ h₂) (key he.symm h₂ h₁)

namespace IsLinearStep

variable (hL : IsLinearStep K L p h)
include hL

/-- Two vertices of a face in one fibre are one step apart. -/
lemma pair {σ : Set V} (hσ : K.IsFace σ) {a b : V} (ha : a ∈ σ) (hb : b ∈ σ) (hab : a ≠ b)
    (e : p a = p b) : h b = h a + 1 ∨ h a = h b + 1 := by
  have hf := K.isFace_of_subset hσ (insert_subset ha (singleton_subset_iff.2 hb))
    (insert_nonempty a {b})
  rcases K.isSimplex_pair_of_isFace hf hab with h' | h'
  · exact Or.inl ((hL.edge e).1 h')
  · exact Or.inr ((hL.edge e.symm).1 h')

/-- No face has three vertices in one fibre. -/
lemma not_three {σ : Set V} (hσ : K.IsFace σ) {a b c : V} (ha : a ∈ σ) (hb : b ∈ σ) (hc : c ∈ σ)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (e₁ : p a = p b) (e₂ : p b = p c) : False := by
  have := hL.pair hσ ha hb hab e₁
  have := hL.pair hσ hb hc hbc e₂
  have := hL.pair hσ ha hc hac (e₁.trans e₂)
  omega

/-- Removing one of the two vertices of a face in one fibre leaves a section. -/
lemma injOn_diff {σ : Set V} (hσ : K.IsFace σ) {c d : V} (hc : c ∈ σ) (hd : d ∈ σ) (hcd : c ≠ d)
    (e : p c = p d) : InjOn p (σ \ {c}) := by
  intro x hx y hy hxy
  by_contra hne
  have h₁ := hL.two hσ hx.1 hy.1 hc hd hne hcd hxy e
  exact hL.not_three hσ hx.1 hy.1 hc hne (fun h => hy.2 h) (fun h => hx.2 h) hxy (hxy ▸ h₁)

/-- **Every simplex of `K` has at most one spine vector collapsed by `p`** (the restriction of
`p` to a simplex is a step of a proframe). -/
theorem spine_unique {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) (i j : Fin m)
    (hi : p (x i.castSucc) = p (x i.succ)) (hj : p (x j.castSucc) = p (x j.succ)) : i = j := by
  by_contra hne
  have hσ := K.isFace_range hx
  have hinj := K.injective hx
  have ne : ∀ {a b : Fin (m + 1)}, a.val ≠ b.val → x a ≠ x b := fun h e =>
    h (congrArg Fin.val (hinj e))
  have hij : i.val ≠ j.val := fun e => hne (Fin.ext e)
  have e₀ := hL.two hσ (mem_range_self i.castSucc) (mem_range_self i.succ)
    (mem_range_self j.castSucc) (mem_range_self j.succ) (ne (by simp)) (ne (by simp)) hi hj
  by_cases h₁ : j.val = i.val + 1
  · refine hL.not_three hσ (mem_range_self i.castSucc) (mem_range_self i.succ)
      (mem_range_self j.succ) (ne (by simp)) (ne (by simp; omega)) (ne (by simp; omega)) hi ?_
    rw [← hi, e₀, hj]
  · refine hL.not_three hσ (mem_range_self i.castSucc) (mem_range_self i.succ)
      (mem_range_self j.castSucc) (ne (by simp)) (ne (by simp; omega)) (ne (by simp; omega)) hi ?_
    rw [← hi, e₀]

/-- **Every fibre `1`-simplex satisfies the link condition** (`OrdComplex.LinkCond`). -/
theorem linkCond {u w : V} (hp : p u = p w) (hw : h w = h u + 1) : K.LinkCond u w := by
  intro σ hu hw' hA hB
  have huw : u ≠ w := fun e => by rw [e] at hw; omega
  -- no vertex of `σ` lies over `p u`
  have hno : ∀ c ∈ σ, p c ≠ p u := by
    intro c hc e
    have h₁ := hL.pair hA (mem_insert_of_mem u hc) (mem_insert u σ) (fun h => hu (h ▸ hc)) e
    have h₂ := hL.pair hB (mem_insert_of_mem w hc) (mem_insert w σ) (fun h => hw' (h ▸ hc))
      (e.trans hp)
    omega
  have hpu : p u ∉ p '' σ := fun ⟨c, hc, e⟩ => hno c hc e
  have hpw : p w ∉ p '' σ := hp ▸ hpu
  by_cases hσ : InjOn p σ
  · have sA : IsSec K p (insert u σ) := ⟨hA, (injOn_insert hu).2 ⟨hσ, hpu⟩⟩
    have sB : IsSec K p (insert w σ) := ⟨hB, (injOn_insert hw').2 ⟨hσ, hpw⟩⟩
    have himg : p '' insert u σ = p '' insert w σ := by rw [image_insert_eq, image_insert_eq, hp]
    have hle : SecLE p h (insert u σ) (insert w σ) := by
      rcases hL.total sA sB himg with h' | h'
      · exact h'
      · have := h' w (mem_insert w σ) u (mem_insert u σ) hp.symm
        omega
    have hne : insert u σ ≠ insert w σ := fun e => by
      have : w ∈ insert u σ := e ▸ mem_insert w σ
      rcases this with h' | h'
      · exact huw h'.symm
      · exact hw' h'
    obtain ⟨a, ha, b, hb, hab, hf, hle'⟩ := hL.step sA sB himg hle hne
    rcases ha with rfl | ha
    · have hb' : b = w := hL.inj (hb.trans hp) (by rw [hab, hw])
      subst hb'
      rwa [insert_comm] at hf
    · have := hle' b (mem_insert b _) a (mem_insert_of_mem w ha) hb
      omega
  · simp only [InjOn, not_forall] at hσ
    obtain ⟨c, hc, d, hd, e, hcd⟩ := hσ
    -- order the doubled pair upwards
    wlog hcd' : h d = h c + 1 generalizing c d
    · exact this d hd c hc e.symm (Ne.symm hcd)
        ((hL.pair hA (mem_insert_of_mem u hc) (mem_insert_of_mem u hd) hcd e).resolve_left hcd')
    have hcu : c ≠ u := fun h' => hu (h' ▸ hc)
    have hdw : d ≠ w := fun h' => hw' (h' ▸ hd)
    have sA : IsSec K p (insert u σ \ {c}) :=
      ⟨K.isFace_of_subset hA sdiff_subset
        ⟨u, mem_insert u σ, fun h' => hcu (mem_singleton_iff.1 h').symm⟩,
        hL.injOn_diff hA (mem_insert_of_mem u hc) (mem_insert_of_mem u hd) hcd e⟩
    have sB : IsSec K p (insert w σ \ {d}) :=
      ⟨K.isFace_of_subset hB sdiff_subset
        ⟨w, mem_insert w σ, fun h' => hdw (mem_singleton_iff.1 h').symm⟩,
        hL.injOn_diff hB (mem_insert_of_mem w hd) (mem_insert_of_mem w hc) (Ne.symm hcd) e.symm⟩
    have himg : ∀ {S : Set V} {c d : V}, c ∈ S → d ∈ S → c ≠ d → p c = p d →
        p '' (S \ {c}) = p '' S := by
      intro S c d hc hd hcd e
      refine Subset.antisymm (image_mono sdiff_subset) ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxc : x = c
      · exact ⟨d, ⟨hd, fun h' => hcd (Set.mem_singleton_iff.1 h').symm⟩, by rw [hxc, e]⟩
      · exact ⟨x, ⟨hx, hxc⟩, rfl⟩
    have hAB : p '' (insert u σ \ {c}) = p '' (insert w σ \ {d}) := by
      rw [himg (mem_insert_of_mem u hc) (mem_insert_of_mem u hd) hcd e,
        himg (mem_insert_of_mem w hd) (mem_insert_of_mem w hc) (Ne.symm hcd) e.symm,
        image_insert_eq, image_insert_eq, hp]
    rcases hL.total sA sB hAB with h' | h'
    · have := h' d ⟨mem_insert_of_mem u hd, fun h'' => hcd (mem_singleton_iff.1 h'').symm⟩ c
        ⟨mem_insert_of_mem w hc, fun h'' => hcd (mem_singleton_iff.1 h'')⟩ e.symm
      omega
    · have := h' w ⟨mem_insert w σ, fun h'' => hdw (mem_singleton_iff.1 h'').symm⟩ u
        ⟨mem_insert u σ, fun h'' => hcu (mem_singleton_iff.1 h'').symm⟩ hp.symm
      omega

/-! ### Contracting a fibre `1`-simplex -/

section Contraction

variable {V' : Type u} {K' : OrdComplex V'} {q : V → V'} {u w : V} {p' : V' → W} {h' : V' → ℕ}
omit hL

lemma injective_pair {X : Type*} {x y : X} (hxy : x ≠ y) : Function.Injective ![x, y] := by
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd e hxy
  · exact absurd e.symm hxy
  · rfl

/-- The **heights after contracting** a fibre `1`-simplex out of `u`: lowered by one above `u` in
its fibre. -/
def lowerHt (p : V → W) (h : V → ℕ) (u a : V) : ℕ :=
  haveI := Classical.propDecidable
  if p a = p u ∧ h u < h a then h a - 1 else h a

lemma lowerHt_of_eq {a : V} (hpa : p a = p u) :
    lowerHt p h u a = if h u < h a then h a - 1 else h a := by
  simp [lowerHt, hpa]

lemma lowerHt_of_ne {a : V} (hpa : p a ≠ p u) : lowerHt p h u a = h a := by
  simp [lowerHt, hpa]

variable (hh : ∀ a, h' (q a) = lowerHt p h u a)
include hh

/-- The lowered heights are monotone along each fibre. -/
lemma coll_mono {a b : V} (e : p a = p b) (hle : h a ≤ h b) : h' (q a) ≤ h' (q b) := by
  rw [hh, hh]
  by_cases hpa : p a = p u
  · have hpb : p b = p u := e ▸ hpa
    rw [lowerHt_of_eq hpa, lowerHt_of_eq hpb]
    split_ifs <;> omega
  · have hpb : p b ≠ p u := e ▸ hpa
    rw [lowerHt_of_ne hpa, lowerHt_of_ne hpb]
    exact hle

include hL in
/-- A fibre `1`-simplex other than `u → w` keeps a height difference of one. -/
lemma coll_succ (hu : p u = p w) (hw : h w = h u + 1) {a b : V} (e : p a = p b)
    (hab : h b = h a + 1) (hne : ¬ (a = u ∧ b = w)) : h' (q b) = h' (q a) + 1 := by
  rw [hh, hh]
  by_cases hpa : p a = p u
  · have hpb : p b = p u := e ▸ hpa
    rw [lowerHt_of_eq hpa, lowerHt_of_eq hpb]
    have key : ¬ (h a ≤ h u ∧ h u < h b) := fun ⟨h₁, h₂⟩ =>
      hne ⟨hL.inj hpa (by omega), hL.inj (hpb.trans hu) (by omega)⟩
    split_ifs <;> omega
  · have hpb : p b ≠ p u := e ▸ hpa
    rw [lowerHt_of_ne hpa, lowerHt_of_ne hpb]
    exact hab

include hL in
/-- The lowered heights separate the vertices of a fibre of the contraction. -/
lemma coll_inj (hc : IsContraction K K' q u w) (hu : p u = p w) (hw : h w = h u + 1) {a b : V}
    (e : p a = p b) (e' : h' (q a) = h' (q b)) : q a = q b := by
  rw [hh, hh] at e'
  by_cases hpa : p a = p u
  · have hpb : p b = p u := e ▸ hpa
    rw [lowerHt_of_eq hpa, lowerHt_of_eq hpb] at e'
    split_ifs at e' with h₁ h₂ h₂
    · rw [hL.inj e (by omega)]
    · rw [hL.inj (hpa.trans hu) (by omega : h a = h w), hL.inj hpb (by omega : h b = h u)]
      exact hc.eq.symm
    · rw [hL.inj hpa (by omega : h a = h u), hL.inj (hpb.trans hu) (by omega : h b = h w)]
      exact hc.eq
    · rw [hL.inj e e']
  · have hpb : p b ≠ p u := e ▸ hpa
    rw [lowerHt_of_ne hpa, lowerHt_of_ne hpb] at e'
    rw [hL.inj e e']

include hL in
/-- Two vertices one step apart after the contraction lift to a fibre `1`-simplex. -/
lemma coll_lift_edge (hc : IsContraction K K' q u w) (hu : p u = p w) (hw : h w = h u + 1)
    {a b : V} (e : p a = p b) (e' : h' (q b) = h' (q a) + 1) :
    ∃ a₀ b₀, q a₀ = q a ∧ q b₀ = q b ∧ p a₀ = p a ∧ p b₀ = p a ∧ h b₀ = h a₀ + 1 := by
  rw [hh, hh] at e'
  by_cases hpa : p a = p u
  · have hpb : p b = p u := e ▸ hpa
    rw [lowerHt_of_eq hpa, lowerHt_of_eq hpb] at e'
    by_cases h₁ : h u < h a <;> by_cases h₂ : h u < h b <;>
      simp only [h₁, h₂, ite_true, ite_false] at e'
    · exact ⟨a, b, rfl, rfl, rfl, e.symm, by omega⟩
    · omega
    · by_cases hbw : h b = h w
      · have hb : b = w := hL.inj (hpb.trans hu) hbw
        refine ⟨a, u, rfl, by rw [hb, hc.eq], rfl, hpa.symm, by omega⟩
      · have ha : a = u := hL.inj hpa (by omega)
        refine ⟨w, b, by rw [ha, hc.eq], rfl, by rw [ha, hu], e.symm, by omega⟩
    · exact ⟨a, b, rfl, rfl, rfl, e.symm, e'⟩
  · have hpb : p b ≠ p u := e ▸ hpa
    rw [lowerHt_of_ne hpa, lowerHt_of_ne hpb] at e'
    exact ⟨a, b, rfl, rfl, rfl, e.symm, e'⟩

omit hh in
lemma image_q (hp : ∀ a, p' (q a) = p a) (σ : Set V) : p' '' (q '' σ) = p '' σ := by
  rw [image_image]
  simp only [hp]

include hh in
lemma secLE_image (hp : ∀ a, p' (q a) = p a) {σ τ : Set V} (H : SecLE p h σ τ) :
    SecLE p' h' (q '' σ) (q '' τ) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
  rw [hp, hp] at e
  exact coll_mono hh e (H a ha b hb e)

omit hh in
/-- The sections of the target of the contraction are the images of sections. -/
lemma isSec_coll_iff (hc : IsContraction K K' q u w) (hp : ∀ a, p' (q a) = p a) {σ' : Set V'} :
    IsSec K' p' σ' ↔ ∃ σ, IsSec K p σ ∧ q '' σ = σ' := by
  constructor
  · rintro ⟨hf, hinj'⟩
    obtain ⟨σ, hσ, hinj, rfl⟩ := hc.isFace_iff.1 hf
    exact ⟨σ, ⟨hσ, fun a ha b hb e => hinj ha hb (hinj' (mem_image_of_mem q ha)
      (mem_image_of_mem q hb) (by rw [hp, hp, e]))⟩, rfl⟩
  · rintro ⟨σ, ⟨hσ, hinj⟩, rfl⟩
    have hq : InjOn q σ := fun a ha b hb e => hinj ha hb (by rw [← hp, ← hp, e])
    refine ⟨hc.isFace_iff.2 ⟨σ, hσ, hq, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hp, hp] at e
    rw [hinj ha hb e]

/-- **An edge contraction of a fibre `1`-simplex `u → w` is again a linear step**, for the
heights lowered by one above `u` in its fibre. -/
theorem contract (hL : IsLinearStep K L p h) (hc : IsContraction K K' q u w) (hu : p u = p w)
    (hw : h w = h u + 1) (hp : ∀ a, p' (q a) = p a) : IsLinearStep K' L p' h' := by
  have huw : u ≠ w := K.ne_of_isSimplex_pair hc.edge
  have inj' : ∀ ⦃a' b' : V'⦄, p' a' = p' b' → h' a' = h' b' → a' = b' := by
    intro a' b' e e'
    obtain ⟨a, rfl⟩ := hc.surjective a'
    obtain ⟨b, rfl⟩ := hc.surjective b'
    rw [hp, hp] at e
    exact coll_inj hL hh hc hu hw e e'
  refine ⟨?_, ?_, inj', ?_, ?_, ?_, ?_, ?_⟩
  · intro m y hy
    obtain ⟨-, x, hx, rfl⟩ := (hc.isSimplex_iff y).1 hy
    obtain ⟨l, z, s, hz, hs, e⟩ := hL.isMap hx
    refine ⟨l, z, s, hz, hs, ?_⟩
    rw [← e]
    funext i
    exact hp (x i)
  · intro m y hy
    obtain ⟨x, hx, rfl⟩ := hL.lift hy
    refine ⟨q ∘ x, (hc.isSimplex_iff _).2 ⟨fun i j e => L.injective hy ?_, x, hx, rfl⟩, ?_⟩
    · change p (x i) = p (x j)
      rw [← hp, ← hp]
      exact congrArg p' e
    · funext i
      exact hp (x i)
  · intro a' b' e
    obtain ⟨a, rfl⟩ := hc.surjective a'
    obtain ⟨b, rfl⟩ := hc.surjective b'
    rw [hp, hp] at e
    constructor
    · intro hs
      obtain ⟨hinj, x, hx, hxe⟩ := (hc.isSimplex_iff _).1 hs
      have h0 : q (x 0) = q a := congrFun hxe 0
      have h1 : q (x 1) = q b := congrFun hxe 1
      rw [OrdComplex.fin_two_eq x] at hx
      have hpx : p (x 0) = p (x 1) := by rw [← hp, ← hp, h0, h1, hp, hp, e]
      have hx' := (hL.edge hpx).1 hx
      rw [← h0, ← h1]
      refine coll_succ hL hh hu hw hpx hx' ?_
      rintro ⟨hx0, hx1⟩
      have : q a = q b := by rw [← h0, ← h1, hx0, hx1, hc.eq]
      exact absurd (hinj (a₁ := 0) (a₂ := 1) (by simpa using this)) (by decide)
    · intro hs
      obtain ⟨a₀, b₀, ha₀, hb₀, hpa₀, hpb₀, hab₀⟩ := coll_lift_edge hL hh hc hu hw e hs
      have hK : K.IsSimplex ![a₀, b₀] := (hL.edge (hpa₀.trans hpb₀.symm)).2 hab₀
      refine (hc.isSimplex_iff _).2 ⟨injective_pair fun e' => by rw [e'] at hs; omega,
        ![a₀, b₀], hK, ?_⟩
      funext i
      fin_cases i
      · exact ha₀
      · exact hb₀
  · intro σ' hσ' a' b' c' d' ha hb hc' hd hab hcd e₁ e₂
    obtain ⟨σ, hσ, -, rfl⟩ := hc.isFace_iff.1 hσ'
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨c, hc'', rfl⟩ := hc'
    obtain ⟨d, hd, rfl⟩ := hd
    rw [hp, hp] at e₁ e₂ ⊢
    exact hL.two hσ ha hb hc'' hd (fun e => hab (congrArg q e)) (fun e => hcd (congrArg q e))
      e₁ e₂
  · intro σ' τ' hσ' hτ' he
    obtain ⟨σ, hσ, rfl⟩ := (isSec_coll_iff hc hp).1 hσ'
    obtain ⟨τ, hτ, rfl⟩ := (isSec_coll_iff hc hp).1 hτ'
    rw [image_q hp, image_q hp] at he
    rcases hL.total hσ hτ he with H | H
    · exact Or.inl (secLE_image hh hp H)
    · exact Or.inr (secLE_image hh hp H)
  · intro σ' τ' hσ' hτ' he hle hne
    obtain ⟨σ₀, hσ₀, rfl⟩ := (isSec_coll_iff hc hp).1 hσ'
    obtain ⟨τ, hτ, rfl⟩ := (isSec_coll_iff hc hp).1 hτ'
    -- choose the lift of `σ'` through `w` when there is one
    obtain ⟨σ, hσ, hqσ, hupper⟩ : ∃ σ, IsSec K p σ ∧ q '' σ = q '' σ₀ ∧
        (u ∈ σ → ¬ IsSec K p (insert w (σ \ {u}))) := by
      by_cases hcase : u ∈ σ₀ ∧ IsSec K p (insert w (σ₀ \ {u}))
      · refine ⟨insert w (σ₀ \ {u}), hcase.2, ?_, fun hu' => absurd hu' ?_⟩
        · rw [image_insert_eq, ← hc.eq, ← image_insert_eq, insert_sdiff_singleton,
            insert_eq_of_mem hcase.1]
        · rintro (h₁ | ⟨-, h₁⟩)
          · exact huw h₁
          · exact h₁ rfl
      · exact ⟨σ₀, hσ₀, rfl, fun hu' hs => hcase ⟨hu', hs⟩⟩
    rw [← hqσ] at he hle hne ⊢
    rw [image_q hp, image_q hp] at he
    have hle' : SecLE p h σ τ := by
      rcases hL.total hσ hτ he with H | H
      · exact H
      · exact absurd (SecLE.image_eq_of_le inj' (by rw [image_q hp, image_q hp, he]) hle
          (secLE_image hh hp H)) hne
    obtain ⟨a, ha, b, hb, hab, hf, hle''⟩ :=
      hL.step hσ hτ he hle' fun e => hne (by rw [e])
    have hnot : ¬ (a = u ∧ b = w) := by
      rintro ⟨rfl, rfl⟩
      refine hupper ha ⟨K.isFace_of_subset hf (insert_subset_insert sdiff_subset)
        (insert_nonempty _ _), (injOn_insert ?_).2 ⟨hσ.2.mono sdiff_subset, ?_⟩⟩
      · rintro ⟨hw', -⟩
        exact huw (hσ.2 ha hw' hu)
      · rintro ⟨x, ⟨hx, hxa⟩, e⟩
        exact hxa (hσ.2 hx ha (e.trans hu.symm))
    have both : ∀ {x y : V}, x ∈ insert b σ → y ∈ insert b σ → x = u → y = w → False := by
      intro x y hx hy hxu hyw
      rw [hxu] at hx
      rw [hyw] at hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact huw (hx.trans hy.symm)
      · have := hσ.2 ha hy (by rw [← hb, ← hx, hu])
        subst this
        rw [hx] at hw
        omega
      · exact hnot ⟨hσ.2 ha hx (by rw [← hb, ← hy, hu]), hy.symm⟩
      · exact huw (hσ.2 hx hy hu)
    have hqinj : InjOn q (insert b σ) := by
      intro x hx y hy e
      rcases hc.rel e with h₁ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h₁
      · exact (both hx hy h₁ h₂).elim
      · exact (both hy hx h₂ h₁).elim
    refine ⟨q a, mem_image_of_mem q ha, q b, by rw [hp, hp, hb],
      coll_succ hL hh hu hw hb.symm hab hnot,
      hc.isFace_iff.2 ⟨insert b σ, hf, hqinj, by rw [image_insert_eq]⟩, ?_⟩
    have hset : insert (q b) (q '' σ \ {q a}) = q '' insert b (σ \ {a}) := by
      rw [image_insert_eq]
      congr 1
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxa⟩
        exact ⟨x, ⟨hx, fun e => hxa (by rw [mem_singleton_iff.1 e]; rfl)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun e => hxa (hqinj (mem_insert_of_mem b hx)
          (mem_insert_of_mem b ha) (mem_singleton_iff.1 e))⟩
    rw [hset]
    exact secLE_image hh hp hle''
  · intro σ' τ hσ' hτ hsub
    obtain ⟨σ, hσ, rfl⟩ := (isSec_coll_iff hc hp).1 hσ'
    rw [image_q hp] at hsub
    obtain ⟨σ₁, hsub₁, hσ₁, he₁⟩ := hL.ext hσ hτ hsub
    exact ⟨q '' σ₁, image_mono hsub₁, (isSec_coll_iff hc hp).2 ⟨σ₁, hσ₁, rfl⟩,
      by rw [image_q hp, he₁]⟩

end Contraction

end IsLinearStep

end FCT.Geometry
