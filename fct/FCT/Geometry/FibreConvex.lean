module

public import FCT.Geometry.CentralBounds

/-!
# The fibres of the top step are convex in closed cells

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Lemma 3.17.  DD asserts that the
integral of the framing restricted to a closed cell `Ici c` is the restriction of the integral.
For the first projection `p` this says that the fibres of `p` meet `Ici c` in fibres of the top
step of `Ici c`.  This module proves the two halves of that statement for the top step of a
combinatorially flat framed regular cell complex.

* **`IsLinearStep.mem_Ici_of_fibre`** (convexity): if two elements of a fibre of `p` lie in `Ici c`,
  so does every element of the fibre between them.
* **`IsLinearStep.exists_lt_of_fibre`**: if `p` is not injective on `Ici c`, then `Ici c` contains
  two comparable elements of one fibre.
* `IsLinearStep.exists_succ`: below another element of its fibre, an element has a successor in
  the fibre, joined to it by a vector.

Both hold for a linear step whose comparable pairs in a common fibre are covering relations.  For
the top step of a framed regular cell complex these pairs are the vectors of top label, so the
hypothesis is the covering theorem of `FCT.Geometry.CentralBounds`
(`FrCellComplex.covBy_of_fibre`).  Hence (`FrCellComplex.mem_Ici_of_fibre`,
`FrCellComplex.injOn_Ici`): the fibres of `p` are convex in every closed cell, and `p` is
injective on every closed cell whose labels are all below the top label.  Otherwise the top step
of the closed cell has the fibres of `p` on it (**`FrCellComplex.fibre_eq_iff`**): this is Lemma 3.17
for the first projection of the integral.

The proof of convexity raises a section.  Let `a` and `a'` lie in `Ici c` over the same vertex,
`a` below `a'`, with `c` in a different fibre.  The sections `{c, a}` and `{c, a'}` have the same
image.  The step axiom of the linear step raises one vertex of `{c, a}` by one, staying below
`{c, a'}`.  The raised vertex cannot be `c`, so it is `a`, raised to its successor `y` on a face
`{y, c, a}`.  If `y` were below `c` then `y < c < a`, against the covering `y ⋖ a`.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

namespace IsLinearStep

/-- **Successors in fibres**: below another element of its fibre, an element has a successor in
the fibre, one step higher and joined to it by a vector. -/
lemma exists_succ {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} {p : V → W} {h : V → ℕ}
    (hL : IsLinearStep K L p h) {a a' : V} (e : p a = p a') (hlt : h a < h a') :
    ∃ y, p y = p a ∧ h y = h a + 1 ∧ K.IsFace {y, a} := by
  have hne : ({a} : Set V) ≠ {a'} := fun h' => by
    rw [singleton_eq_singleton_iff] at h'; rw [h'] at hlt; omega
  obtain ⟨x, hx, y, hy, hhy, hfy, -⟩ := hL.step ⟨K.isFace_singleton a, injOn_singleton _ _⟩
    ⟨K.isFace_singleton a', injOn_singleton _ _⟩ (by rw [image_singleton, image_singleton, e])
    (fun x hx x' hx' _ => by
      rw [mem_singleton_iff] at hx hx'; rw [hx, hx']; exact hlt.le) hne
  rw [mem_singleton_iff] at hx
  subst hx
  exact ⟨y, hy, hhy, hfy⟩

end IsLinearStep

namespace IsLinearStep

variable {X W : Type u} [PartialOrder X] {K : OrdComplex X} {L : OrdComplex W} {p : X → W}
  {h : X → ℕ} (hK : ∀ σ, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ)
  (hcov : ∀ ⦃u v : X⦄, u < v → p u = p v → u ⋖ v) (hL : IsLinearStep K L p h)

include hK hcov hL

/-- In a closed cell `Ici c`, an element of a fibre lying below another element of `Ici c` in that
fibre has its successor in `Ici c`, comparable with it. -/
lemma exists_succ_mem_Ici {c a a' : X} (ha : c ≤ a) (ha' : c ≤ a') (e : p a = p a')
    (hlt : h a < h a') : ∃ y, c ≤ y ∧ p y = p a ∧ h y = h a + 1 ∧ (a ≤ y ∨ y ≤ a) := by
  have hface : ∀ {u v : X}, u ≤ v → K.IsFace {u, v} := fun huv =>
    (hK _).2 ⟨insert_nonempty _ _, IsChain.pair huv⟩
  have hpair : ∀ {u v : X}, u ≤ v → u ≠ v → p u = p v → h v = h u + 1 ∨ h u = h v + 1 :=
    fun huv hne e => hL.pair (hface huv) (mem_insert _ _) (mem_insert_of_mem _ rfl) hne e
  by_cases hca : c = a
  · subst hca
    have hne : c ≠ a' := fun h' => by subst h'; omega
    rcases hpair ha' hne e with d | d
    · exact ⟨a', ha', e.symm, d, Or.inl ha'⟩
    · omega
  by_cases hpc : p c = p a
  · -- `c` lies in the fibre, between `a` and `a'`
    have h₁ := hpair ha hca hpc
    refine ⟨c, le_rfl, hpc, ?_, Or.inr ha⟩
    by_cases hca' : c = a'
    · subst hca'
      rcases h₁ with d | d <;> omega
    have h₂ := hpair ha' hca' (hpc.trans e)
    rcases h₁ with d | d <;> rcases h₂ with d' | d' <;> omega
  -- `c` is off the fibre: raise the section `{c, a}` towards `{c, a'}`
  have hpc' : p c ≠ p a' := e ▸ hpc
  have hsec : ∀ {v}, c ≤ v → p c ≠ p v → IsSec K p {c, v} := fun hv hne =>
    ⟨hface hv, fun x hx y hy hxy => by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact absurd hxy hne
      · exact absurd hxy.symm hne
      · rfl⟩
  have hne : ({c, a} : Set X) ≠ {c, a'} := fun h' => by
    have : a ∈ ({c, a'} : Set X) := h' ▸ mem_insert_of_mem _ rfl
    rcases this with h'' | h''
    · exact hca h''.symm
    · have : a = a' := h''
      rw [this] at hlt; omega
  have himg : p '' {c, a} = p '' {c, a'} := by rw [image_pair, image_pair, e]
  have hle : SecLE p h {c, a} {c, a'} := by
    intro x hx x' hx' hxx
    rcases hx with hx | hx <;> rcases hx' with hx' | hx'
    · rw [hx, hx']
    · rw [hx, hx'] at hxx; exact absurd hxx hpc'
    · rw [hx, hx'] at hxx; exact absurd hxx.symm hpc
    · have hx : x = a := hx
      have hx' : x' = a' := hx'
      rw [hx, hx']; exact hlt.le
  obtain ⟨x, hx, y, hy, hhy, hfy, hley⟩ := hL.step (hsec ha hpc) (hsec ha' hpc') himg hle hne
  rcases hx with hx | hx
  · -- raising `c` would overtake `c`
    rw [hx] at hy hhy
    have := hley y (mem_insert _ _) c (mem_insert _ _) hy
    omega
  have hx : x = a := hx
  rw [hx] at hy hhy
  have hch := ((hK _).1 hfy).2
  have hyc : y ≠ c := fun h' => hpc (by rw [← h', hy])
  rcases hch.total (mem_insert y _) (mem_insert_of_mem _ (mem_insert c _)) with hyc' | hcy
  · -- `y < c < a` against the covering `y ⋖ a`
    have hy_c : y < c := lt_of_le_of_ne hyc' hyc
    have hca' : c < a := lt_of_le_of_ne ha hca
    exact ((hcov (hy_c.trans hca') hy).2 hy_c hca').elim
  · exact ⟨y, hcy, hy, hhy,
      hch.total (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)) (mem_insert y _)⟩

/-- **The fibres of `p` are convex in closed cells** (DD Lemma 3.17): if two elements of a fibre
lie in `Ici c`, so does every element of the fibre between them. -/
theorem mem_Ici_of_fibre {c a a' b : X} (ha : c ≤ a) (ha' : c ≤ a') (hb : p b = p a)
    (e : p a' = p a) (h₁ : h a ≤ h b) (h₂ : h b ≤ h a') : c ≤ b := by
  induction hn : h b - h a generalizing a with
  | zero =>
    have : h b = h a := by omega
    rw [hL.inj hb this]; exact ha
  | succ m ih =>
    obtain ⟨y, hy, hpy, hhy, -⟩ := exists_succ_mem_Ici hK hcov hL ha ha' e.symm (by omega)
    exact ih hy (hb.trans hpy.symm) (e.trans hpy.symm) (by omega) (by omega)

/-- If `p` is not injective on a closed cell `Ici c`, then `Ici c` contains two comparable
elements of one fibre. -/
theorem exists_lt_of_fibre {c a a' : X} (ha : c ≤ a) (ha' : c ≤ a') (e : p a = p a')
    (hne : a ≠ a') : ∃ u v, c ≤ u ∧ c ≤ v ∧ u < v ∧ p u = p v := by
  have key : ∀ {a a' : X}, c ≤ a → c ≤ a' → p a = p a' → h a < h a' →
      ∃ u v, c ≤ u ∧ c ≤ v ∧ u < v ∧ p u = p v := fun ha ha' e hlt => by
    obtain ⟨y, hy, hpy, hhy, hay | hya⟩ := exists_succ_mem_Ici hK hcov hL ha ha' e hlt
    · exact ⟨_, y, ha, hy, lt_of_le_of_ne hay fun h' => by rw [h'] at hhy; omega, hpy.symm⟩
    · exact ⟨y, _, hy, ha, lt_of_le_of_ne hya fun h' => by rw [h'] at hhy; omega, hpy⟩
  rcases lt_trichotomy (h a) (h a') with hlt | heq | hgt
  · exact key ha ha' e hlt
  · exact absurd (hL.inj e heq) hne
  · exact key ha' ha e.symm hgt

end IsLinearStep

/-! ### Framed regular cell complexes -/

namespace FrCellComplex

variable {n : ℕ} (C : FrCellComplex.{u} (n + 1)) {W : Type u} {L : OrdComplex W} {p : C.X → W}
  {h : C.X → ℕ}

/-- For a map `p` collapsing exactly the vectors of top label, **comparable elements of one fibre
are covering relations** (DD Lemma 3.16). -/
theorem covBy_of_fibre
    (hlab : ∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b)
    ⦃u v : C.X⦄ (huv : u < v) (e : p u = p v) : u ⋖ v := by
  refine C.covBy_of_pLab (k := Fin.last n) (fun _ _ _ _ _ => Fin.le_last _) huv.le ?_
  rcases C.K.isSimplex_pair_of_isFace ((C.isFace_iff _).2
      ⟨insert_nonempty _ _, IsChain.pair huv.le⟩) huv.ne with s | s
  · exact Or.inl ⟨s, (hlab s).2 e⟩
  · exact Or.inr ⟨s, (hlab s).2 e.symm⟩

variable (hL : IsLinearStep C.K L p h)
  (hlab : ∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b)
include hL hlab

/-- **The fibres of the top step are convex in closed cells** (DD Lemma 3.17), for a linear step
collapsing exactly the vectors of top label, such as the top step of an integral proframing
(`FrCellComplex.injective_or_spacer`). -/
theorem mem_Ici_of_fibre {c a a' b : C.X} (ha : c ≤ a) (ha' : c ≤ a') (hb : p b = p a)
    (e : p a' = p a) (h₁ : h a ≤ h b) (h₂ : h b ≤ h a') : c ≤ b :=
  hL.mem_Ici_of_fibre (fun σ => C.isFace_iff σ) (C.covBy_of_fibre hlab) ha ha' hb e h₁ h₂

/-- **The top step is injective on closed cells without vectors of top label** (DD Lemma 3.17). -/
theorem injOn_Ici {c : C.X}
    (hc : ∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), c ≤ a → c ≤ b → C.F.lab hab ≠ Fin.last n) :
    InjOn p (Ici c) := fun a ha a' ha' e => by
  by_contra hne
  obtain ⟨u, v, hu, hv, huv, e'⟩ :=
    hL.exists_lt_of_fibre (fun σ => C.isFace_iff σ) (C.covBy_of_fibre hlab) ha ha' e hne
  rcases C.K.isSimplex_pair_of_isFace ((C.isFace_iff _).2
      ⟨insert_nonempty _ _, IsChain.pair huv.le⟩) huv.ne with s | s
  · exact hc s hu hv ((hlab s).2 e')
  · exact hc s hv hu ((hlab s).2 e'.symm)

/-- **The top step of a closed cell is the restriction of the top step** (DD Lemma 3.17, first
projection): a linear step of the closed cell `Ici c` collapsing exactly its vectors of top label
has the fibres of `p` on `Ici c`.  (If `Ici c` has no vector of top label, `p` is injective on it
instead, `FrCellComplex.injOn_Ici`.) -/
theorem fibre_eq_iff {c : C.X} {W' : Type u} {L' : OrdComplex W'} {q : Ici c → W'}
    {h' : Ici c → ℕ} (hq : IsLinearStep (C.K.induce (Ici c)) L' q h')
    (hqlab : ∀ ⦃a b : Ici c⦄ (hab : (C.K.induce (Ici c)).IsSimplex ![a, b]),
      (C.F.induce (Ici c)).lab hab = Fin.last n ↔ q a = q b) (a b : Ici c) :
    q a = q b ↔ p a = p b := by
  have hK := fun σ => C.isFace_iff σ
  have hcomp : ∀ a b : Ici c, (a.1 ≤ b.1 ∨ b.1 ≤ a.1) → a ≠ b → (p a.1 = p b.1 ↔ q a = q b) := by
    intro a b hab hne
    rcases C.K.isSimplex_pair_of_isFace (Framing.isFace_pair hK hab)
        (fun e => hne (Subtype.ext e)) with s | s
    · rw [← hlab s, ← hqlab (OrdComplex.isSimplex_induce_pair.2 s), C.F.lab_induce _ _ s]
    · rw [eq_comm, ← hlab s, eq_comm (a := q a), ← hqlab (OrdComplex.isSimplex_induce_pair.2 s),
        C.F.lab_induce _ _ s]
  have dir₁ : ∀ a b : Ici c, q a = q b → h' a ≤ h' b → p a = p b := by
    intro a b e hle
    induction hn : h' b - h' a generalizing a with
    | zero => rw [hq.inj e (by omega)]
    | succ m ih =>
      obtain ⟨y, hy, hhy, hfy⟩ := hq.exists_succ e (by omega)
      have hya : y ≠ a := fun h'' => by rw [h''] at hhy; omega
      have hch := ((isFace_induce_iff hK _ _).1 hfy).2
      have hcmp := hch.total (mem_insert y _) (mem_insert_of_mem _ rfl)
      have e₁ := (hcomp a y (hcmp.symm.imp id id) hya.symm).2 hy.symm
      exact e₁.trans (ih y (hy.trans e) (by omega) (by omega))
  have dir₂ : ∀ a b : Ici c, p a = p b → h a ≤ h b → q a = q b := by
    intro a b e hle
    induction hn : h b - h a generalizing a with
    | zero => rw [Subtype.ext (hL.inj e (by omega))]
    | succ m ih =>
      obtain ⟨y, hy, hpy, hhy, hay⟩ := hL.exists_succ_mem_Ici hK (C.covBy_of_fibre hlab) a.2 b.2 e
        (by omega)
      have hya : (⟨y, hy⟩ : Ici c) ≠ a := fun h'' => by
        have : y = a.1 := congrArg Subtype.val h''
        rw [this] at hhy; omega
      have e₁ := (hcomp a ⟨y, hy⟩ hay hya.symm).1 hpy.symm
      exact e₁.trans (ih ⟨y, hy⟩ (hpy.trans e) (show h y ≤ h b.1 by omega)
        (show h b.1 - h y = m by omega))
  constructor
  · intro e
    rcases le_total (h' a) (h' b) with hle | hle
    · exact dir₁ a b e hle
    · exact (dir₁ b a e.symm hle).symm
  · intro e
    rcases le_total (h a) (h b) with hle | hle
    · exact dir₂ a b e hle
    · exact (dir₂ b a e.symm hle).symm

end FrCellComplex

end FCT.Geometry
