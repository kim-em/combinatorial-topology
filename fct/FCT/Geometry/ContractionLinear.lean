module

public import FCT.Geometry.ContractionFibres
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.Powerset

/-!
# Framed contractions are linear steps

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.2.3 and §3.1.1.  A combinatorially flat framing has an
**integral combinatorially flat proframing** (compare DD Lemma 3.4 and Prop 1.189 for flat framings): the tower of its framed contractions, each of
which is a linear step (Def 1.182, in the form `IsLinearStep`).  The vertex conditions of a linear
step are our analogue of DD Obs 1.184 on vertices (`IsKContraction.linear`); this file proves the conditions on sections.

* `SecStep K p σ σ'`: a **spacer move** of sections, replacing one vertex of `σ` by the vertex one
  step above it in its fibre, the two spanning a face with the rest; `SecAdj` is its symmetric
  version.  These are the sections and generating spacers of DD's fibre categories.
* **`IsLinearStep.of_secStep`**: the section conditions of a linear step follow from the vertex
  conditions when any two sections over one face are joined by a zigzag of spacer moves, every
  section has at most one outgoing and one incoming move, fibres are finite, and every vertex lies
  on a section over every face containing its image.  Zigzags become directed paths by the
  uniqueness of moves (`reach_or_reach`), which gives the total order and the successor step;
  extension of sections (endpoint preservation, `ext_of_lift`) follows because the restriction
  of sections to a smaller face sends the lowest and highest sections, which consist of the
  lowest and highest vertices of the fibres, to the lowest and highest sections, and sends
  spacer moves to spacer moves or identities.
* For a framed `k`-contraction `q`:
  - `IsKContraction.conn`: sections over one face are joined by zigzags, by induction on the
    contraction, lifting moves through each edge contraction; two lifts of one section are joined
    by a move across the contracted `1`-simplex, by the link condition;
  - `IsKContraction.secStep_out`, `IsKContraction.secStep_in`: uniqueness of moves, from spacer
    uniqueness;
  - `IsKContraction.finite_fibre`; extension through vertices from the lifting condition.
* **`IsKContraction.isLinearStep`** (compare DD Obs 1.184 and Prop 1.189): the framed contraction of a
  combinatorially flat framing is a linear step.
* **`IsCombFlat.exists_tower`**, **`IsCombFlat.exists_integral`** (compare DD Lemma 3.4, existence):
  every combinatorially flat framing is the gradient framing of a combinatorially flat proframing, the tower of its
  framed contractions padded by identities at unused labels.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set Relation

variable {V W : Type u}

/-! ### Spacer moves -/

section SecStep

variable (K : OrdComplex V) (p : V → W)

/-- A **spacer move** of sections of `p`: the vertex `a` of the section `σ` is replaced by a vertex
`b` of its fibre with `a → b` a `1`-simplex, `b` spanning a face with `σ`. -/
def SecStep (σ σ' : Set V) : Prop :=
  IsSec K p σ ∧ ∃ a ∈ σ, ∃ b, p b = p a ∧ K.IsSimplex ![a, b] ∧ K.IsFace (insert b σ) ∧
    σ' = insert b (σ \ {a})

/-- Sections joined by a spacer move in either direction. -/
def SecAdj (σ σ' : Set V) : Prop := SecStep K p σ σ' ∨ SecStep K p σ' σ

variable {K p}

lemma notMem_of_injOn {σ : Set V} (hσ : InjOn p σ) {a b : V} (ha : a ∈ σ) (hab : a ≠ b)
    (e : p b = p a) : b ∉ σ := fun hb => hab (hσ ha hb e.symm)

/-- The target of a spacer move is a section over the same face. -/
lemma SecStep.isSec {σ σ' : Set V} (hs : SecStep K p σ σ') :
    IsSec K p σ' ∧ p '' σ' = p '' σ := by
  obtain ⟨hσ, a, ha, b, hb, hab, hf, rfl⟩ := hs
  exact IsLinearStep.isSec_swap hσ.2 hf ha
    (notMem_of_injOn hσ.2 ha (K.ne_of_isSimplex_pair hab) hb) hb rfl

variable {h : V → ℕ}

/-- A spacer move goes up in the height order. -/
lemma SecStep.secLE (hedge : ∀ ⦃a b : V⦄, p a = p b → (K.IsSimplex ![a, b] ↔ h b = h a + 1))
    {σ σ' : Set V} (hs : SecStep K p σ σ') : SecLE p h σ σ' := by
  obtain ⟨hσ, a, ha, b, hb, hab, -, rfl⟩ := hs
  rintro x hx y (hy | ⟨hy, -⟩) e
  · subst hy
    obtain rfl : x = a := hσ.2 hx ha (e.trans hb)
    have := (hedge hb.symm).1 hab
    omega
  · rw [hσ.2 hx hy e]

lemma secLE_refl {σ : Set V} (hσ : InjOn p σ) : SecLE p h σ σ :=
  fun _ hx _ hy e => (hσ hx hy e) ▸ le_rfl

lemma SecLE.trans' {σ₁ σ₂ σ₃ : Set V} (h₁ : SecLE p h σ₁ σ₂) (h₂ : SecLE p h σ₂ σ₃)
    (he : p '' σ₁ ⊆ p '' σ₂) : SecLE p h σ₁ σ₃ := by
  intro x hx z hz e
  obtain ⟨y, hy, e'⟩ := he (mem_image_of_mem p hx)
  exact (h₁ x hx y hy e'.symm).trans (h₂ y hy z hz (e'.trans e))

/-- A directed path of spacer moves goes up in the height order. -/
lemma secLE_of_reach (hedge : ∀ ⦃a b : V⦄, p a = p b → (K.IsSimplex ![a, b] ↔ h b = h a + 1))
    {σ σ' : Set V} (hσ : IsSec K p σ) (hr : ReflTransGen (SecStep K p) σ σ') :
    SecLE p h σ σ' ∧ p '' σ' = p '' σ ∧ IsSec K p σ' := by
  induction hr with
  | refl => exact ⟨secLE_refl hσ.2, rfl, hσ⟩
  | tail _ hs ih =>
    obtain ⟨h₁, e₁, -⟩ := ih
    obtain ⟨s₂, e₂⟩ := hs.isSec
    exact ⟨h₁.trans' (hs.secLE hedge) e₁.symm.subset, e₂.trans e₁, s₂⟩

/-- **Zigzags of spacer moves are directed paths** when every section has at most one outgoing
and at most one incoming move. -/
theorem reach_or_reach (hout : ∀ ⦃σ σ₁ σ₂ : Set V⦄, SecStep K p σ σ₁ → SecStep K p σ σ₂ → σ₁ = σ₂)
    (hin : ∀ ⦃σ σ₁ σ₂ : Set V⦄, SecStep K p σ₁ σ → SecStep K p σ₂ σ → σ₁ = σ₂) {σ σ' : Set V}
    (hz : ReflTransGen (SecAdj K p) σ σ') :
    ReflTransGen (SecStep K p) σ σ' ∨ ReflTransGen (SecStep K p) σ' σ := by
  induction hz with
  | refl => exact Or.inl .refl
  | @tail A B _ hAB ih =>
    rcases ih with ih | ih <;> rcases hAB with hAB | hAB
    · exact Or.inl (ih.tail hAB)
    · rcases ih.cases_tail with rfl | ⟨C, hC, hCA⟩
      · exact Or.inr (.single hAB)
      · rw [← hin hCA hAB]
        exact Or.inl hC
    · rcases ih.cases_head with rfl | ⟨C, hAC, hC⟩
      · exact Or.inl (.single hAB)
      · rw [← hout hAC hAB]
        exact Or.inr hC
    · exact Or.inr (ih.head hAB)

end SecStep

/-! ### Linear steps from spacer moves -/

section OfSecStep

variable {K : OrdComplex V} {L : OrdComplex W} {p : V → W} {h : V → ℕ}
  (hinj : ∀ ⦃a b : V⦄, p a = p b → h a = h b → a = b)
  (hedge : ∀ ⦃a b : V⦄, p a = p b → (K.IsSimplex ![a, b] ↔ h b = h a + 1))
  (hcmp : ∀ ⦃σ σ' : Set V⦄, IsSec K p σ → IsSec K p σ' → p '' σ = p '' σ' →
    ReflTransGen (SecStep K p) σ σ' ∨ ReflTransGen (SecStep K p) σ' σ)
include hinj hedge hcmp

/-- Below in the height order means reachable by spacer moves. -/
lemma reach_of_secLE {σ σ' : Set V} (hσ : IsSec K p σ) (hσ' : IsSec K p σ')
    (he : p '' σ = p '' σ') (hle : SecLE p h σ σ') : ReflTransGen (SecStep K p) σ σ' := by
  rcases hcmp hσ hσ' he with H | H
  · exact H
  · obtain rfl := SecLE.image_eq_of_le hinj he hle (secLE_of_reach hedge hσ' H).1
    exact .refl

/-- **Extension of sections** (endpoint preservation of the transition functors): sections over a
face extend over every larger face, when every vertex lies on a section over every face
containing its image. -/
theorem ext_of_lift
    (hout : ∀ ⦃σ σ₁ σ₂ : Set V⦄, SecStep K p σ σ₁ → SecStep K p σ σ₂ → σ₁ = σ₂)
    (hfin : ∀ b, (p ⁻¹' {b}).Finite)
    (hsecExt : ∀ ⦃τ : Set W⦄, L.IsFace τ → ∀ a, p a ∈ τ → ∃ σ, a ∈ σ ∧ IsSec K p σ ∧ p '' σ = τ)
    ⦃σ : Set V⦄ ⦃τ : Set W⦄ (hσ : IsSec K p σ) (hτ : L.IsFace τ) (hsub : p '' σ ⊆ τ) :
    ∃ σ', σ ⊆ σ' ∧ IsSec K p σ' ∧ p '' σ' = τ := by
  classical
  let 𝒮 : Set (Set V) := {S | IsSec K p S ∧ p '' S = τ}
  have hPf : (p ⁻¹' τ).Finite := Set.Finite.preimage' hτ.finite fun b _ => hfin b
  have h𝒮f : 𝒮.Finite := (Set.Finite.finite_subsets hPf).subset fun S hS x hx => by
    change p x ∈ τ
    rw [← hS.2]
    exact mem_image_of_mem p hx
  have h𝒮ne : 𝒮.Nonempty := by
    obtain ⟨a, ha⟩ := hσ.1.nonempty
    obtain ⟨S, -, hS, hSτ⟩ := hsecExt hτ a (hsub (mem_image_of_mem p ha))
    exact ⟨S, hS, hSτ⟩
  /- The vertices weakly below a section. -/
  let D : Set V → Set V := fun S => {a | ∃ x ∈ S, p x = p a ∧ h a ≤ h x}
  have hD : ∀ S ∈ 𝒮, (D S).Finite := fun S hS => hPf.subset fun a ⟨x, hx, e, _⟩ => by
    change p a ∈ τ
    rw [← hS.2, ← e]
    exact mem_image_of_mem p hx
  have mono : ∀ {S S' : Set V}, SecLE p h S S' → p '' S ⊆ p '' S' → D S ⊆ D S' := by
    rintro S S' hle hi a ⟨x, hx, e, hax⟩
    obtain ⟨y, hy, e'⟩ := hi (mem_image_of_mem p hx)
    exact ⟨y, hy, e'.trans e, hax.trans (hle x hx y hy e'.symm)⟩
  have back : ∀ {S S' : Set V}, IsSec K p S' → D S ⊆ D S' → SecLE p h S S' := by
    intro S S' hS' hs x hx y hy e
    obtain ⟨y', hy', e', hle⟩ := hs ⟨x, hx, rfl, le_rfl⟩
    rwa [hS'.2 hy' hy (e'.trans e)] at hle
  have total : ∀ {S S'}, S ∈ 𝒮 → S' ∈ 𝒮 → SecLE p h S S' ∨ SecLE p h S' S := by
    intro S S' hS hS'
    rcases hcmp hS.1 hS'.1 (hS.2.trans hS'.2.symm) with H | H
    · exact Or.inl (secLE_of_reach hedge hS.1 H).1
    · exact Or.inr (secLE_of_reach hedge hS'.1 H).1
  /- The lowest and the highest sections. -/
  obtain ⟨Slo, hlo, hlo'⟩ := exists_min_image 𝒮 (fun S => (D S).ncard) h𝒮f h𝒮ne
  obtain ⟨Shi, hhi, hhi'⟩ := exists_max_image 𝒮 (fun S => (D S).ncard) h𝒮f h𝒮ne
  have loLE : ∀ S ∈ 𝒮, SecLE p h Slo S := by
    intro S hS
    rcases total hlo hS with H | H
    · exact H
    · have := eq_of_subset_of_ncard_le (mono H (by rw [hS.2, hlo.2])) (hlo' S hS) (hD Slo hlo)
      exact back hS.1 this.symm.subset
  have hiLE : ∀ S ∈ 𝒮, SecLE p h S Shi := by
    intro S hS
    rcases total hS hhi with H | H
    · exact H
    · have := eq_of_subset_of_ncard_le (mono H (by rw [hS.2, hhi.2])) (hhi' S hS) (hD S hS)
      exact back hhi.1 this.symm.subset
  have loMin : ∀ x ∈ Slo, ∀ a, p a = p x → h x ≤ h a := by
    intro x hx a e
    obtain ⟨S, haS, hS, hSτ⟩ := hsecExt hτ a (by rw [e, ← hlo.2]; exact mem_image_of_mem p hx)
    exact loLE S ⟨hS, hSτ⟩ x hx a haS e.symm
  have hiMax : ∀ x ∈ Shi, ∀ a, p a = p x → h a ≤ h x := by
    intro x hx a e
    obtain ⟨S, haS, hS, hSτ⟩ := hsecExt hτ a (by rw [e, ← hhi.2]; exact mem_image_of_mem p hx)
    exact hiLE S ⟨hS, hSτ⟩ a haS x hx e
  /- Restriction of sections to the face of `σ`. -/
  let res : Set V → Set V := fun S => S ∩ p ⁻¹' (p '' σ)
  have resSec : ∀ S ∈ 𝒮, IsSec K p (res S) ∧ p '' res S = p '' σ := by
    intro S hS
    have himg : p '' res S = p '' σ := by
      apply Subset.antisymm
      · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
        exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ : y ∈ p '' S := hS.2 ▸ hsub hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨⟨K.isFace_of_subset hS.1.1 inter_subset_left ?_, hS.1.2.mono inter_subset_left⟩,
      himg⟩
    obtain ⟨a, ha⟩ := hσ.1.nonempty
    have : p a ∈ p '' res S := himg ▸ mem_image_of_mem p ha
    obtain ⟨x, hx, -⟩ := this
    exact ⟨x, hx⟩
  have resStep : ∀ {S S' : Set V}, S ∈ 𝒮 → SecStep K p S S' →
      res S' = res S ∨ SecStep K p (res S) (res S') := by
    rintro S S' hS ⟨-, a, ha, b, hb, hab, hf, rfl⟩
    by_cases hpa : p a ∈ p '' σ
    · refine Or.inr ⟨(resSec S hS).1, a, ⟨ha, hpa⟩, b, hb, hab,
        K.isFace_of_subset hf (insert_subset_insert inter_subset_left) (insert_nonempty _ _), ?_⟩
      ext x
      simp only [res, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_preimage]
      constructor
      · rintro ⟨hx | ⟨hx, hxa⟩, hx'⟩
        · exact Or.inl hx
        · exact Or.inr ⟨⟨hx, hx'⟩, hxa⟩
      · rintro (hx | ⟨⟨hx, hx'⟩, hxa⟩)
        · exact ⟨Or.inl hx, by rw [hx, hb]; exact hpa⟩
        · exact ⟨Or.inr ⟨hx, hxa⟩, hx'⟩
    · refine Or.inl ?_
      ext x
      simp only [res, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_preimage]
      constructor
      · rintro ⟨hx | ⟨hx, -⟩, hx'⟩
        · rw [hx, hb] at hx'
          exact absurd hx' hpa
        · exact ⟨hx, hx'⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨Or.inr ⟨hx, fun e => hpa (e ▸ hx')⟩, hx'⟩
  /- Walking up from the lowest section, the restrictions pass through every section. -/
  have hit : ∀ {S₁ S₂ : Set V}, ReflTransGen (SecStep K p) S₁ S₂ → S₁ ∈ 𝒮 →
      ReflTransGen (SecStep K p) σ (res S₂) → ReflTransGen (SecStep K p) (res S₁) σ →
      ∃ S ∈ 𝒮, res S = σ := by
    intro S₁ S₂ hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hS h₁ h₂
      have e := SecLE.image_eq_of_le hinj (resSec _ hS).2.symm
        (secLE_of_reach hedge hσ h₁).1 (secLE_of_reach hedge (resSec _ hS).1 h₂).1
      exact ⟨_, hS, e.symm⟩
    | @head A C hs _ ih =>
      intro hA h₁ h₂
      have hC : C ∈ 𝒮 := ⟨hs.isSec.1, hs.isSec.2.trans hA.2⟩
      rcases h₂.cases_head with e | ⟨X, hX, hXσ⟩
      · exact ⟨A, hA, e⟩
      · rcases resStep hA hs with e | e
        · exact ih hC h₁ (by rw [e]; exact h₂)
        · exact ih hC h₁ (by rw [← hout hX e]; exact hXσ)
  have r₁ := reach_of_secLE hinj hedge hcmp hlo.1 hhi.1 (hlo.2.trans hhi.2.symm) (loLE Shi hhi)
  have r₂ := reach_of_secLE hinj hedge hcmp (resSec Slo hlo).1 hσ (resSec Slo hlo).2
    fun x hx y _ e => loMin x hx.1 y e.symm
  have r₃ := reach_of_secLE hinj hedge hcmp hσ (resSec Shi hhi).1 (resSec Shi hhi).2.symm
    fun x _ y hy e => hiMax y hy.1 x e
  obtain ⟨S, hS, hSσ⟩ := hit r₁ hlo r₃ r₂
  refine ⟨S, ?_, hS.1, hS.2⟩
  rw [← hSσ]
  exact inter_subset_left

end OfSecStep

/-- **Linear steps from spacer moves.**  The section conditions of a linear step hold when sections
over one face are joined by zigzags of spacer moves, every section has at most one outgoing and
one incoming move, fibres are finite, and every vertex lies on a section over every face
containing its image. -/
theorem IsLinearStep.of_secStep {K : OrdComplex V} {L : OrdComplex W} {p : V → W} {h : V → ℕ}
    (hmap : K.IsMap L p)
    (hlift : ∀ ⦃m : ℕ⦄ ⦃y : Fin (m + 1) → W⦄, L.IsSimplex y → ∃ x, K.IsSimplex x ∧ p ∘ x = y)
    (hinj : ∀ ⦃a b : V⦄, p a = p b → h a = h b → a = b)
    (hedge : ∀ ⦃a b : V⦄, p a = p b → (K.IsSimplex ![a, b] ↔ h b = h a + 1))
    (htwo : ∀ ⦃σ : Set V⦄, K.IsFace σ → ∀ ⦃a b c d : V⦄, a ∈ σ → b ∈ σ → c ∈ σ → d ∈ σ →
      a ≠ b → c ≠ d → p a = p b → p c = p d → p a = p c)
    (hconn : ∀ ⦃σ σ' : Set V⦄, IsSec K p σ → IsSec K p σ' → p '' σ = p '' σ' →
      ReflTransGen (SecAdj K p) σ σ')
    (hout : ∀ ⦃σ σ₁ σ₂ : Set V⦄, SecStep K p σ σ₁ → SecStep K p σ σ₂ → σ₁ = σ₂)
    (hin : ∀ ⦃σ σ₁ σ₂ : Set V⦄, SecStep K p σ₁ σ → SecStep K p σ₂ σ → σ₁ = σ₂)
    (hfin : ∀ b, (p ⁻¹' {b}).Finite)
    (hsecExt : ∀ ⦃τ : Set W⦄, L.IsFace τ → ∀ a, p a ∈ τ → ∃ σ, a ∈ σ ∧ IsSec K p σ ∧ p '' σ = τ) :
    IsLinearStep K L p h := by
  have hcmp : ∀ ⦃σ σ' : Set V⦄, IsSec K p σ → IsSec K p σ' → p '' σ = p '' σ' →
      ReflTransGen (SecStep K p) σ σ' ∨ ReflTransGen (SecStep K p) σ' σ :=
    fun σ σ' hσ hσ' he => reach_or_reach hout hin (hconn hσ hσ' he)
  refine ⟨hmap, hlift, hinj, hedge, htwo, fun σ σ' hσ hσ' he => ?_, fun σ σ' hσ hσ' he hle hne => ?_,
    ext_of_lift hinj hedge hcmp hout hfin hsecExt⟩
  · rcases hcmp hσ hσ' he with H | H
    · exact Or.inl (secLE_of_reach hedge hσ H).1
    · exact Or.inr (secLE_of_reach hedge hσ' H).1
  · rcases (reach_of_secLE hinj hedge hcmp hσ hσ' he hle).cases_head with e | ⟨σ₁, hs, hr⟩
    · exact absurd e hne
    · have hs₁ := hs.isSec.1
      obtain ⟨-, a, ha, b, hb, hab, hf, rfl⟩ := hs
      exact ⟨a, ha, b, hb, (hedge hb.symm).1 hab, hf, (secLE_of_reach hedge hs₁ hr).1⟩

/-- The identity is a linear step. -/
theorem IsLinearStep.id (K : OrdComplex V) : IsLinearStep K K _root_.id fun _ => 0 where
  isMap := K.isMap_id
  lift _ y hy := ⟨y, hy, rfl⟩
  inj _ _ e _ := e
  edge a b e := by
    subst e
    exact iff_of_false (fun h => K.ne_of_isSimplex_pair h rfl) (by simp)
  two _ _ _ _ _ _ _ _ _ _ hab _ e _ := absurd e hab
  total σ σ' hσ _ he := by
    rw [image_id, image_id] at he
    subst he
    exact Or.inl (secLE_refl hσ.2)
  step σ σ' _ _ he _ hne := by
    rw [image_id, image_id] at he
    exact absurd he hne
  ext σ τ hσ hτ hsub := by
    rw [image_id] at hsub
    exact ⟨τ, hsub, ⟨hτ, injOn_id τ⟩, image_id τ⟩

/-! ### Spacer moves through an edge contraction -/

section Contraction

variable {U : Type u} {K : OrdComplex V} {M : OrdComplex U} {q : V → U} {u w : V} {p : V → W}
  {r : U → W}

/-- Two lifts of one section, through `u` and through `w`, are joined by a spacer move across the
contracted `1`-simplex, by the link condition. -/
lemma IsContraction.secStep_of_cross (hc : IsContraction K M q u w) (hp : ∀ a, r (q a) = p a)
    {S S' : Set V} (hS : IsSec K p S) (hS' : IsSec K p S') (he : q '' S = q '' S') (hu : u ∈ S)
    (hw : w ∈ S') : SecStep K p S S' := by
  have huw : u ≠ w := K.ne_of_isSimplex_pair hc.edge
  have hpuw : p w = p u := by rw [← hp, ← hp, hc.eq]
  have hwS : w ∉ S := notMem_of_injOn hS.2 hu huw hpuw
  have huS' : u ∉ S' := notMem_of_injOn hS'.2 hw huw.symm hpuw.symm
  have key : S' = insert w (S \ {u}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, e⟩ : q x ∈ q '' S := he ▸ mem_image_of_mem q hx
      rcases hc.rel e with h | ⟨-, h⟩ | ⟨h, -⟩
      · subst h
        exact Or.inr ⟨hy, fun h' => huS' (mem_singleton_iff.1 h' ▸ hx)⟩
      · exact Or.inl h
      · exact absurd (h ▸ hy) hwS
    · rintro (h | ⟨hx, hxu⟩)
      · exact h ▸ hw
      · obtain ⟨y, hy, e⟩ : q x ∈ q '' S' := he ▸ mem_image_of_mem q hx
        rcases hc.rel e with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact h ▸ hy
        · exact absurd (h ▸ hx) hwS
        · exact absurd h hxu
  have h1 : insert u (S \ {u}) = S := by rw [insert_sdiff_singleton, insert_eq_of_mem hu]
  have hf := hc.linkCond (S \ {u}) (fun h => h.2 rfl) (fun h => hwS h.1)
    (by rw [h1]; exact hS.1) (by rw [← key]; exact hS'.1)
  refine ⟨hS, u, hu, w, hpuw, hc.edge, ?_, key⟩
  rwa [insert_comm u w, h1] at hf

/-- **Two lifts of one section are equal or joined by a spacer move.** -/
lemma IsContraction.lift_adj (hc : IsContraction K M q u w) (hp : ∀ a, r (q a) = p a) {S S' : Set V}
    (hS : IsSec K p S) (hS' : IsSec K p S') (he : q '' S = q '' S') : S = S' ∨ SecAdj K p S S' := by
  by_cases h₁ : u ∈ S ∧ w ∈ S'
  · exact Or.inr (Or.inl (hc.secStep_of_cross hp hS hS' he h₁.1 h₁.2))
  by_cases h₂ : u ∈ S' ∧ w ∈ S
  · exact Or.inr (Or.inr (hc.secStep_of_cross hp hS' hS he.symm h₂.1 h₂.2))
  left
  have sub : ∀ {S S' : Set V}, q '' S = q '' S' → ¬ (u ∈ S ∧ w ∈ S') → ¬ (u ∈ S' ∧ w ∈ S) →
      S ⊆ S' := by
    intro S S' he h₁ h₂ x hx
    obtain ⟨y, hy, e⟩ : q x ∈ q '' S' := he ▸ mem_image_of_mem q hx
    rcases hc.rel e with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h ▸ hy
    · exact absurd ⟨h ▸ hy, h' ▸ hx⟩ h₂
    · exact absurd ⟨h' ▸ hx, h ▸ hy⟩ h₁
  exact Subset.antisymm (sub he h₁ h₂) (sub he.symm h₂ h₁)

/-- **Spacer moves lift through an edge contraction.** -/
lemma IsContraction.lift_secStep (hc : IsContraction K M q u w) (hp : ∀ a, r (q a) = p a)
    {A A' : Set U} (hs : SecStep M r A A') :
    ∃ S S', IsSec K p S ∧ q '' S = A ∧ q '' S' = A' ∧ SecStep K p S S' := by
  obtain ⟨hA, c, hcA, d, hd, hcd, hf, rfl⟩ := hs
  obtain ⟨B, hB, hBinj, hBe⟩ := hc.isFace_iff.1 hf
  obtain ⟨d', hd'B, rfl⟩ : d ∈ q '' B := hBe ▸ mem_insert d A
  obtain ⟨c', hc'B, rfl⟩ : c ∈ q '' B := hBe ▸ mem_insert_of_mem _ hcA
  have hne : q c' ≠ q d' := M.ne_of_isSimplex_pair hcd
  have hc'd' : c' ≠ d' := fun e => hne (e ▸ rfl)
  have hdA : q d' ∉ A := fun h => hne (hA.2 hcA h hd.symm)
  have hSA : q '' (B \ {d'}) = A := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyd⟩, rfl⟩
      have : q y ∈ insert (q d') A := hBe ▸ mem_image_of_mem q hy
      rcases this with h | h
      · exact absurd (hBinj hy hd'B h) hyd
      · exact h
    · intro hx
      obtain ⟨y, hy, rfl⟩ : x ∈ q '' B := hBe ▸ mem_insert_of_mem _ hx
      exact ⟨y, ⟨hy, fun h => hdA (by rw [mem_singleton_iff.1 h] at hx; exact hx)⟩, rfl⟩
  have hS : IsSec K p (B \ {d'}) := by
    refine ⟨K.isFace_of_subset hB sdiff_subset ⟨c', hc'B, hc'd'⟩, fun x hx y hy e => ?_⟩
    have hx' : q x ∈ A := hSA ▸ mem_image_of_mem q hx
    have hy' : q y ∈ A := hSA ▸ mem_image_of_mem q hy
    exact hBinj hx.1 hy.1 (hA.2 hx' hy' (by rw [hp, hp, e]))
  have hpair : K.IsSimplex ![c', d'] := by
    have hf2 := K.isFace_of_subset hB (insert_subset hc'B (singleton_subset_iff.2 hd'B))
      (insert_nonempty _ _)
    rcases K.isSimplex_pair_of_isFace hf2 hc'd' with h | h
    · exact h
    · exact absurd ((hc.isSimplex_iff _).2 ⟨IsLinearStep.injective_pair hne.symm, _, h,
        OrdComplex.comp_pair q d' c'⟩) (M.not_isSimplex_pair_swap hcd)
  refine ⟨B \ {d'}, insert d' ((B \ {d'}) \ {c'}), hS, hSA, ?_, hS, c', ⟨hc'B, hc'd'⟩, d',
    by rw [← hp, ← hp]; exact hd, hpair,
    by rw [insert_sdiff_singleton, insert_eq_of_mem hd'B]; exact hB, rfl⟩
  rw [image_insert_eq]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
    exact ⟨hSA ▸ mem_image_of_mem q hy, fun h => hyc (hBinj hy.1 hc'B h)⟩
  · rintro ⟨hx, hxc⟩
    obtain ⟨y, hy, rfl⟩ : x ∈ q '' (B \ {d'}) := hSA.symm ▸ hx
    exact ⟨y, ⟨hy, fun h => hxc (by rw [mem_singleton_iff.1 h]; rfl)⟩, rfl⟩

end Contraction

/-! ### Framed `k`-contractions -/

section KContraction

variable {n : ℕ} {k : Fin n}

/-- **Sections of a framed `k`-contraction over one face are joined by zigzags of spacer moves.** -/
theorem IsKContraction.conn {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) :
    ∀ ⦃σ σ' : Set V⦄, IsSec K q σ → IsSec K q σ' → q '' σ = q '' σ' →
      ReflTransGen (SecAdj K q) σ σ' := by
  induction hq with
  | refl F =>
    intro σ σ' _ _ he
    rw [image_id, image_id] at he
    rw [he]
  | @cons V U W K M L F H G q r u w hc hH _ ih =>
    intro σ σ' hσ hσ' he
    have hp : ∀ a, r (q a) = (r ∘ q) a := fun _ => rfl
    have hc' := hc.toIsContraction
    have hσM := (IsLinearStep.isSec_coll_iff hc' hp).2 ⟨σ, hσ, rfl⟩
    have hσ'M := (IsLinearStep.isSec_coll_iff hc' hp).2 ⟨σ', hσ', rfl⟩
    have heM : r '' (q '' σ) = r '' (q '' σ') := by rw [← image_comp, ← image_comp]; exact he
    suffices key : ∀ A, ReflTransGen (SecAdj M r) (q '' σ) A → ∀ S, IsSec K (r ∘ q) S →
        q '' S = A → ReflTransGen (SecAdj K (r ∘ q)) σ S from
      key _ (ih hσM hσ'M heM) σ' hσ' rfl
    intro A hA
    induction hA with
    | refl =>
      intro S hS hSe
      rcases hc'.lift_adj hp hσ hS hSe.symm with h | h
      · rw [h]
      · exact .single h
    | @tail A B _ hAB ih' =>
      intro S hS hSe
      obtain ⟨S₁, S₂, hS₁, h₁, h₂, hst, hS₂⟩ : ∃ S₁ S₂, IsSec K (r ∘ q) S₁ ∧ q '' S₁ = A ∧
          q '' S₂ = B ∧ SecAdj K (r ∘ q) S₁ S₂ ∧ IsSec K (r ∘ q) S₂ := by
        rcases hAB with hAB | hAB
        · obtain ⟨S₁, S₂, h, e₁, e₂, hs⟩ := hc'.lift_secStep hp hAB
          exact ⟨S₁, S₂, h, e₁, e₂, Or.inl hs, hs.isSec.1⟩
        · obtain ⟨S₂, S₁, h, e₂, e₁, hs⟩ := hc'.lift_secStep hp hAB
          exact ⟨S₁, S₂, hs.isSec.1, e₁, e₂, Or.inr hs, h⟩
      have h₀ := (ih' S₁ hS₁ h₁).tail hst
      rcases hc'.lift_adj hp hS₂ hS (h₂.trans hSe.symm) with h | h
      · rw [← h]
        exact h₀
      · exact h₀.tail h

/-- The fibres of a framed `k`-contraction are finite. -/
theorem IsKContraction.finite_fibre {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) : ∀ b, (q ⁻¹' {b}).Finite := by
  induction hq with
  | refl F => exact fun b => finite_singleton b
  | @cons V U W K M L F H G q r u w hc hH _ ih =>
    have hq : ∀ c, (q ⁻¹' {c}).Finite := by
      intro c
      rcases (q ⁻¹' {c}).eq_empty_or_nonempty with h | ⟨a, ha⟩
      · rw [h]
        exact finite_empty
      · refine (((finite_singleton w).insert u).insert a).subset fun x hx => ?_
        rcases hc.rel ((hx : q x = c).trans (ha : q a = c).symm) with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    exact fun b => Set.Finite.preimage' (f := q) (ih b) fun c _ => hq c

variable {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n} {G : Framing L n} {q : V → W}

/-- A section of a framed `k`-contraction has no frame `k`-vectors, when the labels of the target
are below `k`. -/
lemma IsKContraction.label_ne (hq : IsKContraction k F G q)
    (hG : ∀ ⦃a b : W⦄ (h : L.IsSimplex ![a, b]), G.lab h < k) {m : ℕ} {y : Fin (m + 1) → V}
    (hy : K.IsSimplex y) (hinj : InjOn q (range y)) :
    ∀ ⦃a b : Fin (m + 1)⦄ (h : a < b), (F.fr y hy).label h ≠ k := by
  intro a b hab hl
  rw [F.label_eq_lab hy hab] at hl
  have hne : q (y a) ≠ q (y b) := fun e =>
    hab.ne (K.injective hy (hinj (mem_range_self a) (mem_range_self b) e))
  have h' := OrdComplex.isSimplex_pair_image hq.isMap.1 (K.isSimplex_pair hy hab) hne
  have := hG h'
  rw [hq.isMap.lab_eq (K.isSimplex_pair hy hab) h', hl] at this
  exact lt_irrefl _ this

/-- A face with one vertex more than a simplex is spanned by a simplex of one dimension more. -/
lemma OrdComplex.exists_insert (K : OrdComplex V) {m : ℕ} {y : Fin (m + 1) → V}
    (hy : K.IsSimplex y) {b : V} (hb : b ∉ range y) (hf : K.IsFace (insert b (range y))) :
    ∃ z : Fin (m + 2) → V, K.IsSimplex z ∧ range z = insert b (range y) := by
  obtain ⟨m', z, hz, hrz⟩ := hf
  obtain rfl : m' = m + 1 := by
    have h1 := K.card_range hz
    have h2 := K.card_range hy
    rw [hrz, Nat.card_coe_set_eq, ncard_insert_of_notMem hb (toFinite _)] at h1
    rw [Nat.card_coe_set_eq] at h2
    omega
  exact ⟨z, hz, hrz⟩

/-- The spacer of a move of sections out of `range y` is a positive spacer. -/
lemma IsKContraction.posSpacer (hq : IsKContraction k F G q) {m : ℕ} {y : Fin (m + 1) → V}
    (hy : K.IsSimplex y) (hσ : InjOn q (range y)) {a b : V} (ha : a ∈ range y) (hb : q b = q a)
    (hab : K.IsSimplex ![a, b]) (hf : K.IsFace (insert b (range y))) :
    ∃ z, IsPosSpacer F k y z ∧ range z = insert b (range y) := by
  have hbσ : b ∉ range y := notMem_of_injOn hσ ha (K.ne_of_isSimplex_pair hab) hb
  obtain ⟨z, hz, hrz⟩ := K.exists_insert hy hbσ hf
  obtain ⟨i, hi⟩ : a ∈ range z := hrz ▸ mem_insert_of_mem b ha
  obtain ⟨j, hj⟩ : b ∈ range z := hrz ▸ mem_insert b _
  have hij : i < j := K.lt_of_isSimplex_pair hz (by rw [hi, hj]; exact hab)
    fun e => K.ne_of_isSimplex_pair hab (by rw [← hi, ← hj, e])
  refine ⟨z, ⟨hz, hrz ▸ subset_insert b _, i, j, hij, by rw [hi]; exact ha,
    by rw [hj]; exact hbσ, ?_⟩, hrz⟩
  rw [F.label_eq_lab hz hij, F.lab_congr _ hi hj]
  exact hq.lab_eq_of_eq hab hb.symm

/-- The spacer of a move of sections into `range y` is a negative spacer. -/
lemma IsKContraction.negSpacer (hq : IsKContraction k F G q) {m : ℕ} {y : Fin (m + 1) → V}
    (hy : K.IsSimplex y) {a b : V} (ha : a ∉ range y) (hb' : b ∈ range y) (hb : q b = q a)
    (hab : K.IsSimplex ![a, b]) (hf : K.IsFace (insert a (range y))) :
    ∃ z, IsNegSpacer F k y z ∧ range z = insert a (range y) := by
  obtain ⟨z, hz, hrz⟩ := K.exists_insert hy ha hf
  obtain ⟨i, hi⟩ : a ∈ range z := hrz ▸ mem_insert a _
  obtain ⟨j, hj⟩ : b ∈ range z := hrz ▸ mem_insert_of_mem a hb'
  have hij : i < j := K.lt_of_isSimplex_pair hz (by rw [hi, hj]; exact hab)
    fun e => K.ne_of_isSimplex_pair hab (by rw [← hi, ← hj, e])
  refine ⟨z, ⟨hz, hrz ▸ subset_insert a _, i, j, hij, by rw [hi]; exact ha,
    by rw [hj]; exact hb', ?_⟩, hrz⟩
  rw [F.label_eq_lab hz hij, F.lab_congr _ hi hj]
  exact hq.lab_eq_of_eq hab hb.symm

lemma insert_diff_swap {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    insert a (insert b (S \ {a}) \ {b}) = S := by
  ext x
  simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro (h | ⟨h | ⟨hx, -⟩, hxb⟩)
    · exact h ▸ ha
    · exact absurd h hxb
    · exact hx
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr ⟨Or.inr ⟨hx, hxa⟩, fun h => hb (h ▸ hx)⟩

variable (hq : IsKContraction k F G q) (hG : ∀ ⦃a b : W⦄ (h : L.IsSimplex ![a, b]), G.lab h < k)
  (hfu : SpacerUnique F k)
include hq hG hfu

/-- **A section has at most one outgoing spacer move**, by spacer uniqueness. -/
theorem IsKContraction.secStep_out ⦃σ σ₁ σ₂ : Set V⦄ (h₁ : SecStep K q σ σ₁)
    (h₂ : SecStep K q σ σ₂) : σ₁ = σ₂ := by
  obtain ⟨hσ, a, ha, b, hb, hab, hf, rfl⟩ := h₁
  obtain ⟨-, a', ha', b', hb', hab', hf', rfl⟩ := h₂
  obtain ⟨m, y, hy, rfl⟩ := hσ.1
  obtain ⟨z, hz, hrz⟩ := hq.posSpacer hy hσ.2 ha hb hab hf
  obtain ⟨z', hz', hrz'⟩ := hq.posSpacer hy hσ.2 ha' hb' hab' hf'
  have e := (hfu hy (hq.label_ne hG hy hσ.2)).1 z z' hz hz'
  have hbb : b = b' := by
    have : b ∈ insert b' (range y) := by rw [← hrz', ← e, hrz]; exact mem_insert b _
    rcases this with h | h
    · exact h
    · exact absurd h (notMem_of_injOn hσ.2 ha (K.ne_of_isSimplex_pair hab) hb)
  subst hbb
  obtain rfl : a = a' := hσ.2 ha ha' (hb.symm.trans hb')
  rfl

/-- **A section has at most one incoming spacer move**, by spacer uniqueness. -/
theorem IsKContraction.secStep_in ⦃σ σ₁ σ₂ : Set V⦄ (h₁ : SecStep K q σ₁ σ)
    (h₂ : SecStep K q σ₂ σ) : σ₁ = σ₂ := by
  have hσ := h₁.isSec.1
  obtain ⟨hσ₁, a, ha, b, hb, hab, hf, e₁⟩ := h₁
  obtain ⟨hσ₂, a', ha', b', hb', hab', hf', e₂⟩ := h₂
  obtain ⟨m, y, hy, hr⟩ := hσ.1
  /- the removed vertex is not in `σ`, and the face of the move is `insert a σ` -/
  have prep : ∀ {σ₁ : Set V} {a b : V}, IsSec K q σ₁ → a ∈ σ₁ → q b = q a →
      K.IsSimplex ![a, b] → K.IsFace (insert b σ₁) → range y = insert b (σ₁ \ {a}) →
      a ∉ range y ∧ b ∈ range y ∧ K.IsFace (insert a (range y)) ∧ b ∉ σ₁ := by
    intro σ₁ a b hσ₁ ha hb hab hf hr
    have hne := K.ne_of_isSimplex_pair hab
    refine ⟨?_, hr ▸ mem_insert b _, ?_, notMem_of_injOn hσ₁.2 ha hne hb⟩
    · rw [hr]
      rintro (h | ⟨-, h⟩)
      · exact hne h
      · exact h rfl
    · rw [hr, insert_comm a b, insert_sdiff_singleton, insert_eq_of_mem ha]
      exact hf
  obtain ⟨ha₁, hb₁, hf₁, hbσ₁⟩ := prep hσ₁ ha hb hab hf (hr.trans e₁)
  obtain ⟨ha₂, hb₂, hf₂, hbσ₂⟩ := prep hσ₂ ha' hb' hab' hf' (hr.trans e₂)
  obtain ⟨z, hz, hrz⟩ := hq.negSpacer hy ha₁ hb₁ hb hab hf₁
  obtain ⟨z', hz', hrz'⟩ := hq.negSpacer hy ha₂ hb₂ hb' hab' hf₂
  have e := (hfu hy (hq.label_ne hG hy (hr ▸ hσ.2))).2 z z' hz hz'
  have haa : a = a' := by
    have : a ∈ insert a' (range y) := by rw [← hrz', ← e, hrz]; exact mem_insert a _
    rcases this with h | h
    · exact h
    · exact absurd h ha₁
  subst haa
  have hbb : b = b' := (hr ▸ hσ.2) hb₁ hb₂ (hb.trans hb'.symm)
  subst hbb
  rw [← insert_diff_swap ha hbσ₁, ← insert_diff_swap ha' hbσ₂, ← e₁, ← e₂]

end KContraction

/-- The lifting condition lifts a face through every vertex over it to a section. -/
lemma exists_isSec_of_liftExists {K : OrdComplex V} {L : OrdComplex W} {q : V → W}
    (hfe : LiftExists (K := K) (L := L) q) ⦃τ : Set W⦄ (hτ : L.IsFace τ) (a : V) (ha : q a ∈ τ) :
    ∃ σ, a ∈ σ ∧ IsSec K q σ ∧ q '' σ = τ := by
  obtain ⟨m, y, hy, rfl⟩ := hτ
  obtain ⟨x, hx, hxy, hax⟩ := hfe hy a ha
  refine ⟨range x, hax, ⟨K.isFace_range hx, ?_⟩, by rw [← range_comp, hxy]⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
  have : y i = y j := by rw [← hxy]; exact e
  rw [L.injective hy this]

/-- **The framed contraction of a combinatorially flat framing is a linear step** (compare DD Obs 1.184 and Prop 1.189):
its fibre categories are total orders and its transition functors preserve endpoints. -/
theorem IsKContraction.isLinearStep {n : ℕ} {k : Fin n} {K : OrdComplex V} {L : OrdComplex W}
    {F : Framing K n} {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) (hk : F.IsBelow k)
    (hG : ∀ ⦃a b : W⦄ (h : L.IsSimplex ![a, b]), G.lab h < k)
    (hfe : LiftExists (K := K) (L := L) q) (hfu : SpacerUnique F k) :
    ∃ h, IsLinearStep K L q h := by
  obtain ⟨h, hmap, hlift, hinj, hedge, htwo⟩ := hq.linear hk hfu
  exact ⟨h, IsLinearStep.of_secStep hmap hlift hinj hedge htwo hq.conn (hq.secStep_out hG hfu)
    (hq.secStep_in hG hfu) hq.finite_fibre (exists_isSec_of_liftExists hfe)⟩

/-! ### Integral proframings -/

/-- **A combinatorially flat framing with labels below `m` is the gradient of a combinatorially flat tower of `m`
steps** (compare DD Lemma 3.4): the tower of its framed contractions, with identity steps at the labels
not used. -/
theorem IsCombFlat.exists_tower {n : ℕ} : ∀ (m : ℕ) {V : Type u} {K : OrdComplex V}
    (F : Framing K n), IsCombFlat F → (∀ ⦃a b : V⦄ (h : K.IsSimplex ![a, b]), (F.lab h : ℕ) < m) →
    ∃ T : CTower m V K, T.IsCombFlat ∧ ∀ ⦃a b : V⦄ (h : K.IsSimplex ![a, b]),
      (T.glab (K.ne_of_isSimplex_pair h) : ℕ) = F.lab h
  | 0, V, K, F, hF, hb => by
    cases hF with
    | point _ hs _ => exact ⟨.nil K hs, trivial, fun _ _ h => absurd (hb h) (Nat.not_lt_zero _)⟩
    | step _ _ _ _ htop =>
      obtain ⟨-, a, b, h, -⟩ := htop
      exact absurd (hb h) (Nat.not_lt_zero _)
  | m + 1, V, K, F, hF, hb => by
    by_cases hm : ∃ (a b : V) (h : K.IsSimplex ![a, b]), (F.lab h : ℕ) = m
    · obtain ⟨a₀, b₀, h₀, e₀⟩ := hm
      cases hF with
      | point _ hs _ => exact absurd (Subsingleton.elim a₀ b₀) (K.ne_of_isSimplex_pair h₀)
      | @step _ W _ L _ G q k htop hkq hGk hGc hfe hfu =>
        have hk : (k : ℕ) = m := by
          obtain ⟨hbel, a, b, h, hl⟩ := htop
          have h₁ := hb h
          have h₂ : (F.lab h₀ : ℕ) ≤ k := hbel h₀
          rw [hl] at h₁
          omega
        obtain ⟨T, hT, hTl⟩ := exists_tower m G hGc fun a b h => by
          rw [← hk]; exact hGk h
        refine ⟨.cons q hkq.isMap.1 hkq.lift T, ⟨hkq.isLinearStep htop.1 hGk hfe hfu, hT⟩,
          fun a b h => ?_⟩
        by_cases e : q a = q b
        · rw [CTower.glab_cons_eq _ _ _ _ _ e, hkq.lab_eq_of_eq h e, Fin.val_last, hk]
        · rw [CTower.glab_cons_ne _ _ _ _ _ e, Fin.val_castSucc,
            hTl (OrdComplex.isSimplex_pair_image hkq.isMap.1 h e),
            hkq.isMap.lab_eq h (OrdComplex.isSimplex_pair_image hkq.isMap.1 h e)]
    · obtain ⟨T, hT, hTl⟩ := exists_tower m F hF fun a b h => by
        have := hb h
        have : (F.lab h : ℕ) ≠ m := fun e => hm ⟨a, b, h, e⟩
        omega
      refine ⟨.cons _root_.id K.isMap_id (fun _ y hy => ⟨y, hy, rfl⟩) T,
        ⟨⟨_, IsLinearStep.id K⟩, hT⟩, fun a b h => ?_⟩
      rw [CTower.glab_cons_ne _ _ _ _ _ (K.ne_of_isSimplex_pair h), Fin.val_castSucc, hTl h]

/-- **Integral proframings** (compare DD Lemma 3.4, existence): every combinatorially flat framing is the gradient
framing of a combinatorially flat proframing. -/
theorem IsCombFlat.exists_integral {n : ℕ} {K : OrdComplex V} {F : Framing K n}
    (hF : IsCombFlat F) :
    ∃ (T : CTower n V K) (hT : T.IsCombFlat),
      T.gradFraming (CTower.isProframing_of_isCombFlat T hT) = F := by
  obtain ⟨T, hT, hTl⟩ := IsCombFlat.exists_tower n F hF fun _ _ h => (F.lab h).isLt
  exact ⟨T, hT, Framing.ext_lab _ fun a b h => Fin.ext (by rw [CTower.lab_gradFraming, hTl h])⟩

end FCT.Geometry
