module

public import FCT.Geometry.Proframing
public import FCT.Geometry.FramedContraction
public import FCT.Geometry.BlockShelling

/-!
# The gradient framing of a closed truss

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §3.2.  The proframed complex translation functor
(Constr 3.33) sends a closed `n`-truss to the gradient framing of a proframing of the nerves of
its face-order posets.  The nerves are ordered as in Constr 3.33 (2): a `1`-simplex inside a fibre
of the top bundle is ordered by the frame order of the fibre, any other by its projection.  On
every chain this is the restriction of the **lexicographic frame order** of the truss
(`STower.LexLT`), compare by projections, then by the frame order of the top fibre.  This file
constructs the object part of the gradient functor:

* `OrdComplex.ofOrient`: the ordered complex of a family of faces ordered by a strict total order,
  with `OrdComplex.isMap_ofOrient` for maps weakly preserving the orientations; it uses
  `exists_factor_of_monotone`, the factorization of a monotone map of a simplex through a
  degeneracy onto a chain.
* `STower.cplx`: the ordered nerve of a truss over a point, the chains of the face order ordered
  lexicographically; the top projection is simplicial (`STower.isMap_cplx_snoc`) and every simplex
  lifts through it, by the bottom section of the bundle restricted to the chain
  (`STower.exists_lift_cplx`).
* `STower.toCTower`, **`STower.isProframing_toCTower`**: for a fibrewise closed tower the ordered
  nerves form a proframing, since a closed `1`-truss bundle collapses at most one spine vector of
  each chain (`Bundle.eq_of_collapse`, from `Bundle.card_le_of_isChain`).
* **`STower.gradFraming`**: the gradient framing of a closed truss.  A vector inside a fibre of the
  top bundle has the top label (`STower.lab_gradFraming_snoc_eq`), any other the label of its
  projection (`STower.lab_gradFraming_snoc_ne`).
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Finset FCT.Truss

/-! ### Monotone maps are simplicial maps of nerves -/

/-- **A monotone map of a simplex to a partial order factors through a degeneracy onto a
chain.** -/
theorem exists_factor_of_monotone {Q : Type u} [PartialOrder Q] {m : ℕ} (f : Fin (m + 1) → Q)
    (hf : Monotone f) : ∃ (l : ℕ) (y : Fin (l + 1) → Q) (s : Fin (m + 1) →o Fin (l + 1)),
      StrictMono y ∧ Function.Surjective s ∧ f = y ∘ s := by
  classical
  let σ := univ.image f
  have hσ : IsChain (· ≤ ·) (σ : Set Q) := by
    rintro _ ha _ hb -
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rcases le_total i j with h | h
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)
  have hpos : 0 < σ.card := card_pos.2 ⟨f 0, mem_image_of_mem f (mem_univ 0)⟩
  obtain ⟨l, hl⟩ : ∃ l, σ.card = l + 1 := ⟨σ.card - 1, by omega⟩
  let y : Fin (l + 1) → Q := fun i => chainEnum σ (Fin.cast hl.symm i)
  have hy : StrictMono y := (chainEnum_strictMono hσ).comp (Fin.cast_strictMono _)
  have himg : univ.image y = σ := by
    rw [← image_chainEnum σ]
    ext v
    simp only [mem_image, mem_univ, true_and, y]
    exact ⟨fun ⟨i, e⟩ => ⟨_, e⟩, fun ⟨i, e⟩ => ⟨Fin.cast hl i, by simpa using e⟩⟩
  have hex : ∀ a, ∃ i, y i = f a := fun a => by
    have : f a ∈ univ.image y := himg ▸ mem_image_of_mem f (mem_univ a)
    simpa using this
  choose s hs using hex
  refine ⟨l, y, ⟨s, fun a b hab => ?_⟩, hy, fun i => ?_, funext fun a => (hs a).symm⟩
  · by_contra h
    have := hy (lt_of_not_ge h)
    rw [hs, hs] at this
    exact this.not_ge (hf hab)
  · have : y i ∈ σ := himg ▸ mem_image_of_mem y (mem_univ i)
    obtain ⟨a, -, ha⟩ := mem_image.1 this
    exact ⟨a, hy.injective ((hs a).trans ha)⟩

/-- **A monotone map is a simplicial map of nerves.** -/
theorem OrdComplex.isMap_nerve {P Q : Type u} [PartialOrder P] [PartialOrder Q] (g : P →o Q) :
    (OrdComplex.nerve P).IsMap (OrdComplex.nerve Q) g := by
  intro m x hx
  obtain ⟨l, y, s, hy, hs, e⟩ := exists_factor_of_monotone (g ∘ x) (g.monotone.comp hx.monotone)
  exact ⟨l, y, s, hy, hs, e⟩

/-! ### The tower of nerves of a truss -/

end FCT.Geometry

namespace FCT.Truss.Bundle

open FCT.Geometry Finset

universe u

variable {E F : Type u} [PartialOrder E] [PartialOrder F] (p : FCT.Truss.Bundle E F)

/-- **Every chain of the base lifts to a chain of the total poset**: the bottom section of the
bundle restricted to it. -/
theorem exists_lift_chain {l : ℕ} {y : Fin (l + 1) → E} (hy : StrictMono y) :
    ∃ x : Fin (l + 1) → F, StrictMono x ∧ p.proj ∘ x = y := by
  let G : Fin (l + 1) ↪o E := OrderEmbedding.ofStrictMono y hy
  let K := (p.overFlag G).botSection
  exact ⟨fun i => (K.val i).1.2, FCT.Truss.Bundle.Section.snd_strictMono K,
    funext fun i => FCT.Truss.Bundle.Section.proj_snd_val K i⟩

/-- **A closed `1`-truss bundle collapses at most one spine vector of each chain.** -/
theorem eq_of_collapse (hc : ∀ x, (p.fibre x).IsClosed) {m : ℕ} {x : Fin (m + 1) → F}
    (hx : Function.Injective x) (hch : IsChain (· ≤ ·) (Set.range x)) (i j : Fin m) (hi : p.proj (x i.castSucc) = p.proj (x i.succ))
    (hj : p.proj (x j.castSucc) = p.proj (x j.succ)) : i = j := by
  classical
  by_contra hne
  let M := univ.image x
  have hM : IsChain (· ≤ ·) (M : Set F) := by
    simpa [M, coe_image, Set.image_univ] using hch
  have hcard := p.card_le_of_isChain hc hM
  have hMc : M.card = m + 1 := by
    rw [card_image_of_injective _ hx, card_univ, Fintype.card_fin]
  have hij : i.succ ≠ j.succ := fun e => hne (Fin.succ_injective _ e)
  have rep : ∀ a, ∃ b, b ≠ i.succ ∧ b ≠ j.succ ∧ p.proj (x b) = p.proj (x a) := by
    intro a
    have hiv := Fin.ext_iff (a := i) (b := j)
    by_cases hai : a = i.succ
    · subst hai
      by_cases h' : i.castSucc = j.succ
      · refine ⟨j.castSucc, fun e => ?_, (Fin.castSucc_lt_succ (i := j)).ne, ?_⟩
        · have := congrArg Fin.val e; have := congrArg Fin.val h'
          simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
        · rw [hj, ← h', hi]
      · exact ⟨i.castSucc, (Fin.castSucc_lt_succ (i := i)).ne, h', hi⟩
    by_cases haj : a = j.succ
    · subst haj
      by_cases h' : j.castSucc = i.succ
      · refine ⟨i.castSucc, (Fin.castSucc_lt_succ (i := i)).ne, fun e => ?_, ?_⟩
        · have := congrArg Fin.val e; have := congrArg Fin.val h'
          simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
        · rw [hi, ← h', hj]
      · exact ⟨j.castSucc, h', (Fin.castSucc_lt_succ (i := j)).ne, hj⟩
    · exact ⟨a, hai, haj, rfl⟩
  have hsub : M.image p.proj ⊆ ((univ.erase i.succ).erase j.succ).image (p.proj ∘ x) := by
    intro v hv
    obtain ⟨_, ha, rfl⟩ := mem_image.1 hv
    obtain ⟨a, -, rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb₁, hb₂, hb⟩ := rep a
    exact mem_image.2 ⟨b, by simp [hb₁, hb₂], hb⟩
  have h₁ := card_le_card hsub
  have h₂ := card_image_le (s := (univ.erase i.succ).erase j.succ) (f := p.proj ∘ x)
  rw [card_erase_of_mem (by simp [Ne.symm hij]), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at h₂
  omega

end FCT.Truss.Bundle

namespace FCT.Geometry

universe u

/-! ### Ordered complexes from an orientation -/

namespace OrdComplex

variable {V W : Type u}

/-- The **ordered complex of an orientation**: the faces are the sets satisfying `IsFace` (closed
under subsets, containing the points), each ordered by the strict total order `r`. -/
def ofOrient (IsFace : Set V → Prop) (hsub : ∀ {σ τ : Set V}, IsFace σ → τ ⊆ σ → IsFace τ)
    (hpt : ∀ v, IsFace {v}) (r : V → V → Prop) (hr : IsStrictTotalOrder V r) : OrdComplex V where
  IsSimplex x := IsFace (Set.range x) ∧ ∀ ⦃a b⦄, a < b → r (x a) (x b)
  injective h a b e := by
    have := hr
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact absurd (e ▸ h.2 hab) (irrefl _)
    · rfl
    · exact absurd (e ▸ h.2 hab) (irrefl _)
  face h f := ⟨hsub h.1 (Set.range_comp_subset_range _ _), fun _ _ hab => h.2 (f.lt_iff_lt.2 hab)⟩
  vertex v := ⟨by rw [Set.range_const]; exact hpt v, fun a b h => absurd h (by
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]; exact lt_irrefl _)⟩
  ordered {m x y} hx hy e := by
    classical
    have := hr
    let := linearOrderOfSTO r
    exact (StrictMono.range_inj_of_wellFoundedLT (f := x) (g := y) (fun _ _ h => hx.2 h)
      (fun _ _ h => hy.2 h)).1 e

/-- The faces of the ordered complex of an orientation are its nonempty finite faces. -/
theorem isFace_ofOrient_iff {IsFace : Set V → Prop}
    {hsub : ∀ {σ τ : Set V}, IsFace σ → τ ⊆ σ → IsFace τ} {hpt : ∀ v, IsFace {v}}
    {r : V → V → Prop} {hr : IsStrictTotalOrder V r} (σ : Set V) :
    (ofOrient IsFace hsub hpt r hr).IsFace σ ↔ σ.Nonempty ∧ σ.Finite ∧ IsFace σ := by
  classical
  constructor
  · rintro ⟨m, x, hx, rfl⟩
    exact ⟨Set.range_nonempty _, Set.finite_range _, hx.1⟩
  · rintro ⟨hne, hfin, hf⟩
    have := hr
    let := linearOrderOfSTO r
    obtain ⟨m, hm⟩ : ∃ m, hfin.toFinset.card = m + 1 :=
      ⟨hfin.toFinset.card - 1, by
        have := Finset.card_pos.2 (hfin.toFinset_nonempty.2 hne); omega⟩
    let e := hfin.toFinset.orderEmbOfFin hm
    have he : Set.range e = σ := by rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
    exact ⟨m, e, ⟨he ▸ hf, fun a b hab => e.strictMono hab⟩, he⟩

/-- A map sending faces to faces and weakly preserving the orientations on faces is a simplicial
map of the ordered complexes of the orientations. -/
theorem isMap_ofOrient {IsFace : Set V → Prop} {hsub : ∀ {σ τ : Set V}, IsFace σ → τ ⊆ σ → IsFace τ}
    {hpt : ∀ v, IsFace {v}} {r : V → V → Prop} {hr : IsStrictTotalOrder V r}
    {IsFace' : Set W → Prop} {hsub' : ∀ {σ τ : Set W}, IsFace' σ → τ ⊆ σ → IsFace' τ}
    {hpt' : ∀ w, IsFace' {w}} {r' : W → W → Prop} {hr' : IsStrictTotalOrder W r'} (g : V → W)
    (hface : ∀ σ, IsFace σ → IsFace' (g '' σ))
    (hmono : ∀ ⦃a b : V⦄, IsFace {a, b} → r a b → g a = g b ∨ r' (g a) (g b)) :
    (ofOrient IsFace hsub hpt r hr).IsMap (ofOrient IsFace' hsub' hpt' r' hr') g := by
  classical
  intro m x hx
  have := hr'
  let := linearOrderOfSTO r'
  have hf : Monotone (g ∘ x) := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    have hab' := hx.2 hab
    have hfc : IsFace {x a, x b} := hsub hx.1 (by
      rintro _ (rfl | rfl)
      exacts [⟨a, rfl⟩, ⟨b, rfl⟩])
    rcases hmono hfc hab' with e | e
    · exact le_of_eq e
    · exact le_of_lt e
  obtain ⟨l, y, s, hy, hs, e⟩ := exists_factor_of_monotone (g ∘ x) hf
  refine ⟨l, y, s, ⟨?_, fun _ _ h => hy h⟩, hs, e⟩
  have : Set.range y = g '' Set.range x := by rw [← Set.range_comp, e, hs.range_comp]
  rw [this]
  exact hface _ hx.1

end OrdComplex

/-! ### The lexicographic frame order of a truss -/

end FCT.Geometry

namespace FCT.Truss.Bundle

open FCT.Geometry Finset

universe u

variable {E F : Type u} [PartialOrder E] [PartialOrder F] (p : FCT.Truss.Bundle E F)

/-- The frame order of the fibres of a bundle, as a relation on the total poset. -/
def FibLT (a b : F) : Prop :=
  ∃ (x : E) (ha : p.proj a = x) (hb : p.proj b = x), (p.fibre x).FLT ⟨a, ha⟩ ⟨b, hb⟩

lemma fibLT_irrefl (a : F) : ¬ p.FibLT a a := fun ⟨_, _, _, h⟩ => (p.fibre _).fLT_irrefl _ h

lemma fibLT_trans {a b c : F} (h : p.FibLT a b) (h' : p.FibLT b c) : p.FibLT a c := by
  obtain ⟨x, ha, hb, h⟩ := h
  obtain ⟨x', hb', hc, h'⟩ := h'
  obtain rfl : x = x' := hb.symm.trans hb'
  exact ⟨x, ha, hc, (p.fibre x).fLT_trans h h'⟩

lemma proj_eq_of_fibLT {a b : F} (h : p.FibLT a b) : p.proj a = p.proj b := by
  obtain ⟨x, ha, hb, -⟩ := h
  exact ha.trans hb.symm

lemma fibLT_or_of_proj_eq {a b : F} (e : p.proj a = p.proj b) (hne : a ≠ b) :
    p.FibLT a b ∨ p.FibLT b a := by
  rcases (p.fibre (p.proj b)).fLT_or_fLT_of_ne (a := ⟨a, e⟩) (b := ⟨b, rfl⟩)
    (fun h => hne (congrArg Subtype.val h)) with h | h
  · exact Or.inl ⟨_, e, rfl, h⟩
  · exact Or.inr ⟨_, rfl, e, h⟩

end FCT.Truss.Bundle

namespace FCT.Geometry

end FCT.Geometry

namespace FCT.Truss.STower

open FCT.Geometry Finset

universe u

variable {B : PartOrd.{u}} [Subsingleton B]

/-- The **lexicographic frame order** of the top total poset of a truss over a point: elements
with different projections compare by their projections, elements of one fibre of the top bundle
by its frame order. -/
def LexLT : {n : ℕ} → {F : PartOrd.{u}} → FCT.Truss.STower B n F → F → F → Prop
  | _, _, .base => fun _ _ => False
  | _, _, .snoc T p => fun a b =>
    (p.proj a ≠ p.proj b ∧ LexLT T (p.proj a) (p.proj b)) ∨ p.FibLT a b

theorem isStrictTotalOrder_lexLT : {n : ℕ} → {F : PartOrd.{u}} → (T : FCT.Truss.STower B n F) →
    IsStrictTotalOrder F T.LexLT
  | _, _, .base => { trichotomous := fun a b _ _ => Subsingleton.elim a b
                     irrefl := fun _ h => h
                     trans := fun _ _ _ h _ => h.elim }
  | _, _, .snoc T p => by
    have ih := isStrictTotalOrder_lexLT T
    refine { trichotomous := fun a b => ?_, irrefl := fun a h => ?_, trans := fun a b c h h' => ?_ }
    · intro hab hba
      by_cases e : p.proj a = p.proj b
      · by_contra hne
        rcases p.fibLT_or_of_proj_eq e hne with h | h
        · exact hab (Or.inr h)
        · exact hba (Or.inr h)
      · exact absurd (ih.trichotomous (p.proj a) (p.proj b) (fun h => hab (Or.inl ⟨e, h⟩))
          (fun h => hba (Or.inl ⟨Ne.symm e, h⟩))) e
    · rcases h with ⟨h, -⟩ | h
      · exact h rfl
      · exact p.fibLT_irrefl a h
    · have pe := p.proj_eq_of_fibLT (a := a) (b := b)
      have pe' := p.proj_eq_of_fibLT (a := b) (b := c)
      rcases h with ⟨e₁, h₁⟩ | h₁ <;> rcases h' with ⟨e₂, h₂⟩ | h₂
      · have hac := ih.trans _ _ _ h₁ h₂
        exact Or.inl ⟨fun e => ih.irrefl _ (e ▸ hac), hac⟩
      · rw [pe' h₂] at e₁ h₁
        exact Or.inl ⟨e₁, h₁⟩
      · rw [← pe h₁] at e₂ h₂
        exact Or.inl ⟨e₂, h₂⟩
      · exact Or.inr (p.fibLT_trans h₁ h₂)

/-- The **ordered nerve of a truss** over a point (DD Constr 3.33 (2)): its simplices are the
chains of the face order of the top total poset, ordered by the lexicographic frame order. -/
def cplx {n : ℕ} {F : PartOrd.{u}} (T : FCT.Truss.STower B n F) : OrdComplex F :=
  OrdComplex.ofOrient (fun σ => IsChain (· ≤ ·) σ) (fun h h' => h.mono h')
    (fun _ => Set.subsingleton_singleton.isChain) T.LexLT T.isStrictTotalOrder_lexLT

lemma cplx_isSimplex {n : ℕ} {F : PartOrd.{u}} (T : FCT.Truss.STower B n F) {m : ℕ}
    {x : Fin (m + 1) → F} : T.cplx.IsSimplex x ↔
      IsChain (· ≤ ·) (Set.range x) ∧ ∀ ⦃a b⦄, a < b → T.LexLT (x a) (x b) := Iff.rfl

/-- The top projection is a simplicial map of ordered nerves. -/
theorem isMap_cplx_snoc {n : ℕ} {E F : PartOrd.{u}} (T : FCT.Truss.STower B n E)
    (p : FCT.Truss.Bundle E F) : (snoc T p).cplx.IsMap T.cplx p.proj :=
  OrdComplex.isMap_ofOrient (hsub := fun h h' => h.mono h') (hsub' := fun h h' => h.mono h') _
    (fun σ h => IsChain.image_of_map_rel _ _ p.proj (fun _ _ hab => p.proj.monotone hab) h)
    fun _ _ _ h => by
      rcases h with ⟨_, h⟩ | h
      · exact Or.inr h
      · exact Or.inl (p.proj_eq_of_fibLT h)

/-- **Simplices of the ordered nerve lift through the top projection**: the bottom section of the
bundle restricted to the chain. -/
theorem exists_lift_cplx {n : ℕ} {E F : PartOrd.{u}} (T : FCT.Truss.STower B n E)
    (p : FCT.Truss.Bundle E F) {l : ℕ} {y : Fin (l + 1) → E} (hy : T.cplx.IsSimplex y) :
    ∃ x, (snoc T p).cplx.IsSimplex x ∧ p.proj ∘ x = y := by
  classical
  have hyi := T.cplx.injective hy
  let σ : Finset E := univ.image y
  have hσ : IsChain (· ≤ ·) (σ : Set E) := by simpa [σ, coe_image, Set.image_univ] using hy.1
  have hcard : σ.card = l + 1 := by
    rw [card_image_of_injective _ hyi, card_univ, Fintype.card_fin]
  let G : Fin (l + 1) ↪o E := OrderEmbedding.ofStrictMono
    (fun i => chainEnum σ (Fin.cast hcard.symm i))
    ((chainEnum_strictMono hσ).comp (Fin.cast_strictMono _))
  have hG : ∀ j, ∃ i, G i = y j := fun j => by
    have : y j ∈ univ.image (chainEnum σ) := by
      rw [image_chainEnum]; exact mem_image_of_mem y (mem_univ j)
    obtain ⟨i, -, hi⟩ := mem_image.1 this
    exact ⟨Fin.cast hcard i, by simpa [G] using hi⟩
  choose idx hidx using hG
  let K := (p.overFlag G).botSection
  let x : Fin (l + 1) → F := fun j => (K.val (idx j)).1.2
  have hpx : ∀ j, p.proj (x j) = y j := fun j =>
    (FCT.Truss.Bundle.Section.proj_snd_val K (idx j)).trans (hidx j)
  refine ⟨x, ⟨?_, fun a b hab => Or.inl ⟨?_, ?_⟩⟩, funext hpx⟩
  · have hc := FCT.Truss.Bundle.Section.isChain_carrier K
    refine hc.mono ?_
    rintro _ ⟨j, rfl⟩
    exact FCT.Truss.Bundle.Section.mem_carrier.2 ⟨idx j, rfl⟩
  · rw [hpx, hpx]; exact hyi.ne hab.ne
  · rw [hpx, hpx]; exact hy.2 hab

/-! ### The gradient framing of a closed truss -/

/-- The **tower of ordered nerves** of the total posets of a truss over a point (DD Constr 3.33
(1)–(2)). -/
def toCTower : {n : ℕ} → {F : PartOrd.{u}} → (T : FCT.Truss.STower B n F) → CTower n F T.cplx
  | _, _, .base => CTower.nil _ inferInstance
  | _, _, .snoc T p => CTower.cons p.proj (isMap_cplx_snoc T p)
      (fun _ _ hy => exists_lift_cplx T p hy) (toCTower T)

/-- **The tower of ordered nerves of a closed truss is a proframing.** -/
theorem isProframing_toCTower : {n : ℕ} → {F : PartOrd.{u}} → (T : FCT.Truss.STower B n F) →
    T.IsFibClosed → (toCTower T).IsProframing
  | _, _, .base, _ => trivial
  | _, _, .snoc T p, hT => ⟨fun _ _ hx i j hi hj => p.eq_of_collapse hT.2
      ((snoc T p).cplx.injective hx) hx.1 i j hi hj, isProframing_toCTower T hT.1⟩

/-- **The gradient framing of a closed truss** (DD Constr 3.33 on objects): the gradient framing
of the tower of ordered nerves of its total posets. -/
def gradFraming {n : ℕ} {F : PartOrd.{u}} (T : FCT.Truss.STower B n F) (hT : T.IsFibClosed) :
    Framing T.cplx n :=
  (toCTower T).gradFraming (isProframing_toCTower T hT)

/-- A vector inside a fibre of the top bundle has the top label. -/
theorem lab_gradFraming_snoc_eq {n : ℕ} {E F : PartOrd.{u}} (T : FCT.Truss.STower B n E)
    (p : FCT.Truss.Bundle E F) (hT : (FCT.Truss.STower.snoc T p).IsFibClosed) {a b : F}
    (h : (snoc T p).cplx.IsSimplex ![a, b]) (e : p.proj a = p.proj b) :
    (gradFraming _ hT).lab h = Fin.last n := by
  rw [gradFraming, CTower.lab_gradFraming]
  exact CTower.glab_cons_eq _ _ _ _ _ e

/-- A vector across fibres of the top bundle has the label of its projection. -/
theorem lab_gradFraming_snoc_ne {n : ℕ} {E F : PartOrd.{u}} (T : FCT.Truss.STower B n E)
    (p : FCT.Truss.Bundle E F) (hT : (FCT.Truss.STower.snoc T p).IsFibClosed) {a b : F}
    (h : (snoc T p).cplx.IsSimplex ![a, b]) (e : p.proj a ≠ p.proj b)
    (h' : T.cplx.IsSimplex ![p.proj a, p.proj b]) :
    (gradFraming _ hT).lab h = ((gradFraming T hT.1).lab h').castSucc := by
  rw [gradFraming, CTower.lab_gradFraming, gradFraming, CTower.lab_gradFraming]
  exact CTower.glab_cons_ne _ _ _ _ _ e

end FCT.Truss.STower
