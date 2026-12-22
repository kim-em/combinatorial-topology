module

public import FCT.Geometry.CellThin
public import FCT.Geometry.CollapseLinear

/-!
# Section cells and spacer cells

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), §3.3.1.  Let `X` be a finite poset
with a bottom element `x₀` (a cell, in the entrance convention), whose strict upper closure
`Ioi x₀` is a pseudomanifold of rank `r` (`ChainPseudomanifold`, true for PL cellular posets by
`IsPLCellular.chainPseudomanifold`), and let `p : K → L` be a linear step out of an ordered
complex `K` on `X` whose faces are the nonempty chains, with fibre heights `h`.  This is the top
projection of the integral proframing of a framed regular cell.

* `IsLinearStep.exists_extreme`: over every face of `L` there are a lowest and a highest section,
  made of fibre minima, respectively fibre maxima.
* **`IsLinearStep.injective_or_spacer`** (DD Lemma 3.3.4): either `p` is injective (a **section
  cell**), or the fibre over `p x₀` is `x₀⁻ → x₀ → x₀⁺`, one step below and one step above `x₀`
  (a **spacer cell**; `IsLinearStep.fibre_bot` bounds that fibre).
* **`IsLinearStep.facet_spacer`**: in a spacer cell every facet (a chain with `r + 1` elements)
  meets some fibre twice.
* Central section cells (DD Lemma 3.3.6, in part): in a spacer cell with bounds `x₀⁻` and `x₀⁺`,
  the faces of `x₀⁻` are fibre minima and those of `x₀⁺` fibre maxima
  (**`IsLinearStep.fibreMin_of_le`**, **`IsLinearStep.fibreMax_of_le`**); when `x₀⁻` (or `x₀⁺`)
  is a facet of `x₀`, conversely every fibre minimum (maximum) is a face of it
  (`IsLinearStep.le_of_fibreMin`, `IsLinearStep.le_of_fibreMax`).  The covering `x₀ ⋖ x₀^±`
  itself is not proved here: it needs the restriction of the integral to closed subcells
  (DD Obs 3.3.9), see below.
* **`FrCellComplex.injective_or_spacer`**: the statement for framed regular cells, through the top
  step of an integral proframing (P189), which collapses exactly the vectors of top label.

The proof of the dichotomy uses thinness.  If a facet `x` meets a fibre twice, its image is a
maximal face of `L` (`IsLinearStep.image_maximal`).  The lowest (or highest) section over that
image contains `x₀` in the two excluded cases, and is a ridge through `x₀`.  Every facet through
it is then a spacer over the same face going up (or down) from it, and two such spacers would
give incomparable sections (`IsLinearStep.not_extreme`).  So the ridge lies in at most one facet.

For the central section cells, a facet through `x₀⁻` is a spacer from a section `D ∋ x₀⁻` to
`D` with `x₀` in place of `x₀⁻`; comparing with the lowest section over the same face, which also
contains `x₀⁻`, shows that `D` is that lowest section.

The covering `x₀ ⋖ x₀⁻` cannot come from the top step alone.  Consider the vertical bigon: a
`2`-cell `x₀` with vertices `x₀⁻` below and `x₀⁺` above it (vectors of label `2`), and two edges,
one on each side (vectors of label `1` to both vertices).  It is PL cellular and its framing is
collapsible, with a top step as above, yet `x₀⁻` is not a facet of `x₀`.  It fails to be a framed
regular cell only because the framing of each edge, with two vectors of label `1` leaving its
centre, is not collapsible.  So the proof must use collapsibility on the closed subcells, through
their own integrals; DD's Obs 3.3.9 (integrals of closed subcells are the restrictions of the
integral) is the missing ingredient, and amounts to the fibres of each step being convex in every
closed subcell.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

/-! ### Lowest and highest sections -/

namespace IsLinearStep

variable {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} {p : V → W} {h : V → ℕ}

/-- **Extreme sections**: over every face of `L` there are a lowest and a highest section; the
first consists of fibre minima, the second of fibre maxima. -/
theorem exists_extreme [Finite V] (hL : IsLinearStep K L p h) {τ : Set W} (hτ : L.IsFace τ) :
    (∃ γ, IsSec K p γ ∧ p '' γ = τ ∧ (∀ σ, IsSec K p σ → p '' σ = τ → SecLE p h γ σ) ∧
      ∀ x ∈ γ, ∀ a, p a = p x → h x ≤ h a) ∧
    (∃ γ, IsSec K p γ ∧ p '' γ = τ ∧ (∀ σ, IsSec K p σ → p '' σ = τ → SecLE p h σ γ) ∧
      ∀ x ∈ γ, ∀ a, p a = p x → h a ≤ h x) := by
  classical
  let 𝒮 : Set (Set V) := {S | IsSec K p S ∧ p '' S = τ}
  have h𝒮f : 𝒮.Finite := Set.toFinite _
  have h𝒮ne : 𝒮.Nonempty := by
    obtain ⟨m, y, hy, rfl⟩ := hτ
    obtain ⟨x, hx, hxy⟩ := hL.lift hy
    refine ⟨range x, ⟨K.isFace_range hx, ?_⟩, by rw [← range_comp, hxy]⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    have : y i = y j := by rw [← hxy]; exact e
    rw [L.injective hy this]
  let D : Set V → Set V := fun S => {a | ∃ x ∈ S, p x = p a ∧ h a ≤ h x}
  have hD : ∀ S, (D S).Finite := fun S => Set.toFinite _
  have mono : ∀ {S S' : Set V}, SecLE p h S S' → p '' S ⊆ p '' S' → D S ⊆ D S' := by
    rintro S S' hle hi a ⟨x, hx, e, hax⟩
    obtain ⟨y, hy, e'⟩ := hi (mem_image_of_mem p hx)
    exact ⟨y, hy, e'.trans e, hax.trans (hle x hx y hy e'.symm)⟩
  have back : ∀ {S S' : Set V}, IsSec K p S' → D S ⊆ D S' → SecLE p h S S' := by
    intro S S' hS' hs x hx y hy e
    obtain ⟨y', hy', e', hle⟩ := hs ⟨x, hx, rfl, le_rfl⟩
    rwa [hS'.2 hy' hy (e'.trans e)] at hle
  have total : ∀ {S S'}, S ∈ 𝒮 → S' ∈ 𝒮 → SecLE p h S S' ∨ SecLE p h S' S :=
    fun hS hS' => hL.total hS.1 hS'.1 (hS.2.trans hS'.2.symm)
  obtain ⟨Slo, hlo, hlo'⟩ := Set.exists_min_image 𝒮 (fun S => (D S).ncard) h𝒮f h𝒮ne
  obtain ⟨Shi, hhi, hhi'⟩ := Set.exists_max_image 𝒮 (fun S => (D S).ncard) h𝒮f h𝒮ne
  have loLE : ∀ S ∈ 𝒮, SecLE p h Slo S := by
    intro S hS
    rcases total hlo hS with H | H
    · exact H
    · have := eq_of_subset_of_ncard_le (mono H (by rw [hS.2, hlo.2])) (hlo' S hS) (hD Slo)
      exact back hS.1 this.symm.subset
  have hiLE : ∀ S ∈ 𝒮, SecLE p h S Shi := by
    intro S hS
    rcases total hS hhi with H | H
    · exact H
    · have := eq_of_subset_of_ncard_le (mono H (by rw [hS.2, hhi.2])) (hhi' S hS) (hD S)
      exact back hhi.1 this.symm.subset
  -- every vertex over `τ` lies on a section over `τ`
  have hflow : ∀ x ∈ Slo ∪ Shi, ∀ a, p a = p x → ∃ S ∈ 𝒮, a ∈ S := by
    intro x hx a e
    have hxτ : p x ∈ τ := by
      rcases hx with hx | hx
      · rw [← hlo.2]; exact mem_image_of_mem p hx
      · rw [← hhi.2]; exact mem_image_of_mem p hx
    obtain ⟨S, haS, hS, hSτ⟩ := hL.ext (σ := {a}) ⟨K.isFace_singleton a, injOn_singleton _ _⟩ hτ
      (by rw [image_singleton, singleton_subset_iff, e]; exact hxτ)
    exact ⟨S, ⟨hS, hSτ⟩, haS rfl⟩
  refine ⟨⟨Slo, hlo.1, hlo.2, fun σ hσ hστ => loLE σ ⟨hσ, hστ⟩, fun x hx a e => ?_⟩,
    ⟨Shi, hhi.1, hhi.2, fun σ hσ hστ => hiLE σ ⟨hσ, hστ⟩, fun x hx a e => ?_⟩⟩
  · obtain ⟨S, hS, haS⟩ := hflow x (Or.inl hx) a e
    exact loLE S hS x hx a haS e.symm
  · obtain ⟨S, hS, haS⟩ := hflow x (Or.inr hx) a e
    exact hiLE S hS a haS x hx e

end IsLinearStep

/-! ### Linear steps out of a cell -/

variable {X W : Type u} [PartialOrder X] [Finite X] {K : OrdComplex X} {L : OrdComplex W}
  {p : X → W} {h : X → ℕ} {x₀ : X} {r : ℕ}

namespace IsLinearStep

omit [PartialOrder X] [Finite X] in
/-- A vertex of a section over a face containing `p x₀` lies over `p x₀`. -/
lemma exists_mem_fibre_bot {γ : Set X} {x : Set X} (hγx : p '' γ = p '' x) (hx₀x : x₀ ∈ x) :
    ∃ c ∈ γ, p c = p x₀ := by
  have : p x₀ ∈ p '' γ := hγx ▸ mem_image_of_mem p hx₀x
  obtain ⟨c, hc, e⟩ := this
  exact ⟨c, hc, e⟩

variable (hK : ∀ σ, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ) (hx₀ : ∀ y, x₀ ≤ y)
  (hP : ChainPseudomanifold (Ioi x₀) r)

include hK hx₀

omit [Finite X] in
lemma isFace_insert_bot {σ : Set X} (hσ : K.IsFace σ) : K.IsFace (insert x₀ σ) := by
  rw [hK] at hσ ⊢
  exact ⟨insert_nonempty _ _, hσ.2.insert fun y _ _ => Or.inl (hx₀ y)⟩

omit [Finite X] hK in
lemma diff_bot_subset {σ : Set X} : σ \ {x₀} ⊆ Ioi x₀ :=
  fun y hy => lt_of_le_of_ne (hx₀ y) (Ne.symm hy.2)

include hP

/-- Faces have at most `r + 1` vertices. -/
lemma ncard_le {σ : Set X} (hσ : K.IsFace σ) : σ.ncard ≤ r + 1 := by
  have h₁ := hP.ncard_le _ (diff_bot_subset hx₀) (((hK σ).1 hσ).2.mono sdiff_subset)
  have h₂ : σ ⊆ insert x₀ (σ \ {x₀}) := fun y hy => by
    by_cases e : y = x₀
    · exact Or.inl e
    · exact Or.inr ⟨hy, e⟩
  have := (ncard_le_ncard h₂ (toFinite _)).trans (ncard_insert_le _ _)
  omega

/-- A facet contains the bottom element. -/
lemma bot_mem {σ : Set X} (hσ : K.IsFace σ) (hr : σ.ncard = r + 1) : x₀ ∈ σ := by
  by_contra hx
  have := ncard_le hK hx₀ hP (isFace_insert_bot hK hx₀ hσ)
  rw [ncard_insert_of_notMem hx (toFinite σ)] at this
  omega

/-- Every face lies in a facet, a face with `r + 1` vertices. -/
lemma exists_facet {σ : Set X} (hσ : K.IsFace σ) :
    ∃ x, σ ⊆ x ∧ K.IsFace x ∧ x.ncard = r + 1 := by
  obtain ⟨D, hD, hDM, hDc, hDr⟩ := hP.exists_superset (diff_bot_subset hx₀)
    (((hK σ).1 hσ).2.mono sdiff_subset)
  have hx : x₀ ∉ D := fun h => lt_irrefl _ (hDM h)
  refine ⟨insert x₀ D, fun y hy => ?_, (hK _).2 ⟨insert_nonempty _ _,
    hDc.insert fun y _ _ => Or.inl (hx₀ y)⟩, by rw [ncard_insert_of_notMem hx (toFinite D), hDr]⟩
  by_cases e : y = x₀
  · exact Or.inl e
  · exact Or.inr (hD ⟨hy, e⟩)

/-- A ridge through the bottom element lies in exactly two facets. -/
lemma ncard_ridge {y : Set X} (hy : K.IsFace y) (hx₀y : x₀ ∈ y) (hr : y.ncard = r) :
    {w | w ∉ y ∧ K.IsFace (insert w y)}.ncard = 2 := by
  have hc := ((hK y).1 hy).2
  have hR : (y \ {x₀}).ncard + 1 = r := by
    rw [ncard_sdiff_singleton_of_mem hx₀y]
    have : 0 < y.ncard := (ncard_pos (toFinite y)).2 ⟨x₀, hx₀y⟩
    omega
  rw [← hP.ncard_ridge _ (diff_bot_subset hx₀) (hc.mono sdiff_subset) hR]
  congr 1
  ext w
  simp only [mem_ofPred_eq, mem_Ioi, mem_sdiff, mem_singleton_iff, not_and, not_not]
  constructor
  · rintro ⟨hwy, hwf⟩
    have hw : w ≠ x₀ := fun e => hwy (e ▸ hx₀y)
    exact ⟨lt_of_le_of_ne (hx₀ w) (Ne.symm hw), fun h => absurd h hwy,
      ((hK _).1 hwf).2.mono (insert_subset_insert sdiff_subset)⟩
  · rintro ⟨hw, hwy, hch⟩
    have hwy' : w ∉ y := fun h => hw.ne' (hwy h)
    refine ⟨hwy', (hK _).2 ⟨insert_nonempty _ _, ?_⟩⟩
    have := hch.insert (a := x₀) fun z _ _ => Or.inl (hx₀ z)
    rw [insert_comm, insert_sdiff_singleton] at this
    exact this.mono (insert_subset_insert (subset_insert _ _))

variable (hL : IsLinearStep K L p h)
include hL

omit [PartialOrder X] [Finite X] hK hx₀ hP hL in
/-- The image of a section. -/
lemma ncard_image_isSec {σ : Set X} (hσ : IsSec K p σ) : (p '' σ).ncard = σ.ncard :=
  hσ.2.ncard_image

omit [PartialOrder X] [Finite X] hK hx₀ hP in
/-- Removing a vertex of a doubled fibre from a face leaves a section over the same image. -/
lemma isSec_diff {x : Set X} (hx : K.IsFace x) {c d : X} (hc : c ∈ x) (hd : d ∈ x) (hcd : c ≠ d)
    (e : p c = p d) : IsSec K p (x \ {d}) ∧ p '' (x \ {d}) = p '' x := by
  refine ⟨⟨K.isFace_of_subset hx sdiff_subset ⟨c, hc, hcd⟩,
    hL.injOn_diff hx hd hc hcd.symm e.symm⟩, ?_⟩
  refine Subset.antisymm (image_mono sdiff_subset) ?_
  rintro _ ⟨a, ha, rfl⟩
  by_cases had : a = d
  · subst had; exact ⟨c, ⟨hc, hcd⟩, e⟩
  · exact ⟨a, ⟨ha, had⟩, rfl⟩

/-- **The image of a facet meeting a fibre twice is a maximal face.** -/
theorem image_maximal {x : Set X} (hx : K.IsFace x) (hr : x.ncard = r + 1) {c d : X} (hc : c ∈ x)
    (hd : d ∈ x) (hcd : c ≠ d) (e : p c = p d) {τ : Set W} (hτ : L.IsFace τ) (hsub : p '' x ⊆ τ) :
    τ = p '' x := by
  by_contra hne
  have hlt : (p '' x).ncard < τ.ncard :=
    ncard_lt_ncard (ssubset_of_subset_of_ne hsub (Ne.symm hne)) hτ.finite
  obtain ⟨hsd, hsde⟩ := isSec_diff hL hx hc hd hcd e
  obtain ⟨hsc, hsce⟩ := isSec_diff hL hx hd hc hcd.symm e.symm
  have hxd : (p '' x).ncard = r := by
    rw [← hsde, ncard_image_isSec hsd, ncard_sdiff_singleton_of_mem hd]; omega
  obtain ⟨σ₁, h₁, hσ₁, e₁⟩ := hL.ext hsd hτ (hsde ▸ hsub)
  obtain ⟨σ₂, h₂, hσ₂, e₂⟩ := hL.ext hsc hτ (hsce ▸ hsub)
  have hn₁ : σ₁.ncard = τ.ncard := by rw [← e₁, ncard_image_isSec hσ₁]
  have hn₂ : σ₂.ncard = τ.ncard := by rw [← e₂, ncard_image_isSec hσ₂]
  -- the two extensions are distinct, so one is followed by a spacer, too large a face
  have hne' : σ₁ ≠ σ₂ := by
    rintro rfl
    exact hcd (hσ₁.2 (h₁ ⟨hc, hcd⟩) (h₂ ⟨hd, hcd.symm⟩) e)
  have big : ∀ {σ σ' : Set X}, IsSec K p σ → IsSec K p σ' → p '' σ = p '' σ' →
      SecLE p h σ σ' → σ ≠ σ' → σ.ncard = τ.ncard → False := by
    intro σ σ' hσ hσ' he hle hne hn
    obtain ⟨a, ha, b, hba, hb, hf, -⟩ := hL.step hσ hσ' he hle hne
    have hbσ : b ∉ σ := fun hbσ => by
      have := hσ.2 hbσ ha hba
      subst this; omega
    have := ncard_le hK hx₀ hP hf
    rw [ncard_insert_of_notMem hbσ (toFinite σ)] at this
    omega
  rcases hL.total hσ₁ hσ₂ (e₁.trans e₂.symm) with H | H
  · exact big hσ₁ hσ₂ (e₁.trans e₂.symm) H hne' hn₁
  · exact big hσ₂ hσ₁ (e₂.trans e₁.symm) H hne'.symm hn₂

/-- **No ridge through `x₀` is an extreme section over a maximal face**: the facets through it would
all be spacers over that face going the same way, and there are two of them. -/
theorem not_extreme {τ : Set W} (hτm : ∀ τ', L.IsFace τ' → τ ⊆ τ' → τ' = τ) {y : Set X}
    (hy : IsSec K p y) (hyτ : p '' y = τ) (hx₀y : x₀ ∈ y) (hr : y.ncard = r)
    (hext : (∀ σ, IsSec K p σ → p '' σ = τ → SecLE p h y σ) ∨
      (∀ σ, IsSec K p σ → p '' σ = τ → SecLE p h σ y)) : False := by
  have h2 := ncard_ridge hK hx₀ hP hy.1 hx₀y hr
  obtain ⟨w₁, w₂, hw, hset⟩ := ncard_eq_two.1 h2
  have hmem : ∀ w, w = w₁ ∨ w = w₂ → w ∉ y ∧ K.IsFace (insert w y) := fun w hw' => by
    have : w ∈ ({w₁, w₂} : Set X) := by rcases hw' with rfl | rfl <;> simp
    rw [← hset] at this
    exact this
  -- each extension is a spacer over `τ`
  have spacer : ∀ w, w ∉ y → K.IsFace (insert w y) → ∃ a ∈ y, p a = p w ∧
      IsSec K p (insert w (y \ {a})) ∧ p '' insert w (y \ {a}) = τ ∧
      (h w = h a + 1 ∨ h a = h w + 1) := by
    intro w hwy hf
    have himg : p '' insert w y = τ := by
      refine hτm _ (hL.isMap.isFace_image hf) ?_
      rw [← hyτ]; exact image_mono (subset_insert _ _)
    obtain ⟨a, ha, e⟩ : p w ∈ p '' y := by
      rw [hyτ, ← himg]; exact mem_image_of_mem p (mem_insert _ _)
    have haw : a ≠ w := fun h => hwy (h ▸ ha)
    refine ⟨a, ha, e, ⟨K.isFace_of_subset hf (insert_subset_insert sdiff_subset)
      (insert_nonempty _ _), ?_⟩, ?_, hL.pair hf (mem_insert_of_mem _ ha) (mem_insert _ _) haw e⟩
    · rintro u (rfl | ⟨hu, hua⟩) v (rfl | ⟨hv, hva⟩) huv
      · rfl
      · exact absurd (hy.2 hv ha (huv.symm.trans e.symm)) hva
      · exact absurd (hy.2 hu ha (huv.trans e.symm)) hua
      · exact hy.2 hu hv huv
    · rw [image_insert_eq, ← e, ← image_insert_eq, insert_sdiff_singleton,
        insert_eq_of_mem ha, hyτ]
  obtain ⟨hw₁y, hf₁⟩ := hmem w₁ (Or.inl rfl)
  obtain ⟨hw₂y, hf₂⟩ := hmem w₂ (Or.inr rfl)
  obtain ⟨a₁, ha₁, e₁, hs₁, hi₁, hd₁⟩ := spacer w₁ hw₁y hf₁
  obtain ⟨a₂, ha₂, e₂, hs₂, hi₂, hd₂⟩ := spacer w₂ hw₂y hf₂
  -- the direction is forced by extremality
  have dir : (h w₁ = h a₁ + 1 ∧ h w₂ = h a₂ + 1) ∨ (h a₁ = h w₁ + 1 ∧ h a₂ = h w₂ + 1) := by
    rcases hext with H | H
    · have l₁ := H _ hs₁ hi₁ a₁ ha₁ w₁ (mem_insert _ _) e₁
      have l₂ := H _ hs₂ hi₂ a₂ ha₂ w₂ (mem_insert _ _) e₂
      left; omega
    · have l₁ := H _ hs₁ hi₁ w₁ (mem_insert _ _) a₁ ha₁ e₁.symm
      have l₂ := H _ hs₂ hi₂ w₂ (mem_insert _ _) a₂ ha₂ e₂.symm
      right; omega
  by_cases ha : a₁ = a₂
  · subst ha
    exact hw (hL.inj (e₁.symm.trans e₂) (by omega))
  · have m₁ : a₁ ∈ insert w₂ (y \ {a₂}) := Or.inr ⟨ha₁, ha⟩
    have m₂ : a₂ ∈ insert w₁ (y \ {a₁}) := Or.inr ⟨ha₂, Ne.symm ha⟩
    rcases hL.total hs₁ hs₂ (hi₁.trans hi₂.symm) with H | H
    · have l₁ := H w₁ (mem_insert _ _) a₁ m₁ e₁.symm
      have l₂ := H a₂ m₂ w₂ (mem_insert _ _) e₂
      omega
    · have l₁ := H w₂ (mem_insert _ _) a₂ m₂ e₂.symm
      have l₂ := H a₁ m₁ w₁ (mem_insert _ _) e₁
      omega

omit [Finite X] hP in
/-- The fibre over the image of the bottom element lies within one step of it. -/
lemma fibre_bot {c : X} (hc : p c = p x₀) (hne : c ≠ x₀) :
    h c = h x₀ + 1 ∨ h x₀ = h c + 1 := by
  have hf : K.IsFace {x₀, c} := (hK _).2 ⟨insert_nonempty _ _, IsChain.pair (hx₀ c)⟩
  exact hL.pair hf (mem_insert _ _) (mem_insert_of_mem _ rfl) (Ne.symm hne) hc.symm

/-- A facet with a doubled fibre and an extreme section through `x₀` over its image is
impossible. -/
lemma not_facet_extreme {x : Set X} (hx : K.IsFace x) (hr : x.ncard = r + 1) {c d : X}
    (hc : c ∈ x) (hd : d ∈ x) (hcd : c ≠ d) (e : p c = p d)
    (H : (∀ γ, IsSec K p γ → p '' γ = p '' x →
        (∀ σ, IsSec K p σ → p '' σ = p '' x → SecLE p h γ σ) →
        (∀ y ∈ γ, ∀ a, p a = p y → h y ≤ h a) → x₀ ∈ γ) ∨
      (∀ γ, IsSec K p γ → p '' γ = p '' x →
        (∀ σ, IsSec K p σ → p '' σ = p '' x → SecLE p h σ γ) →
        (∀ y ∈ γ, ∀ a, p a = p y → h a ≤ h y) → x₀ ∈ γ)) : False := by
  have hτ := hL.isMap.isFace_image hx
  obtain ⟨hsd, hsde⟩ := isSec_diff hL hx hc hd hcd e
  have hxd : (p '' x).ncard = r := by
    rw [← hsde, ncard_image_isSec hsd, ncard_sdiff_singleton_of_mem hd]; omega
  have hmax : ∀ τ', L.IsFace τ' → p '' x ⊆ τ' → τ' = p '' x := fun τ' hτ' hs =>
    image_maximal hK hx₀ hP hL hx hr hc hd hcd e hτ' hs
  obtain ⟨⟨γ₁, hγ₁, hi₁, hl₁, hm₁⟩, ⟨γ₂, hγ₂, hi₂, hl₂, hm₂⟩⟩ := hL.exists_extreme hτ
  rcases H with H | H
  · refine not_extreme hK hx₀ hP hL hmax hγ₁ hi₁ (H γ₁ hγ₁ hi₁ hl₁ hm₁) ?_ (Or.inl hl₁)
    rw [← ncard_image_isSec hγ₁, hi₁, hxd]
  · refine not_extreme hK hx₀ hP hL hmax hγ₂ hi₂ (H γ₂ hγ₂ hi₂ hl₂ hm₂) ?_ (Or.inr hl₂)
    rw [← ncard_image_isSec hγ₂, hi₂, hxd]

/-- **Framed cells are sections or spacers** (DD Lemma 3.3.4): either `p` is injective, or the
fibre over `p x₀` has an element one step below `x₀` and an element one step above it. -/
theorem injective_or_spacer :
    Function.Injective p ∨ ∃ a b, p a = p x₀ ∧ p b = p x₀ ∧ h x₀ = h a + 1 ∧ h b = h x₀ + 1 := by
  by_cases hsing : ∀ c, p c = p x₀ → c = x₀
  · -- one element over `p x₀`: no fibre meets a face twice
    left
    intro a b e
    by_contra hab
    have key : ∀ a b, p a = p b → a ≠ b → SecLE p h {a} {b} → False := by
      intro a b e hab hle
      obtain ⟨a', ha', b', hb', hbh, hf, -⟩ := hL.step (σ := {a}) (σ' := {b})
        ⟨K.isFace_singleton a, injOn_singleton _ _⟩ ⟨K.isFace_singleton b, injOn_singleton _ _⟩
        (by rw [image_singleton, image_singleton, e]) hle (by simpa using hab)
      rw [mem_singleton_iff] at ha'
      subst ha'
      have hab' : a' ≠ b' := fun h => by subst h; omega
      obtain ⟨x, hx, hxf, hxr⟩ := exists_facet hK hx₀ hP (isFace_insert_bot hK hx₀ hf)
      refine not_facet_extreme hK hx₀ hP hL hxf hxr (hx (mem_insert_of_mem _ (mem_insert _ _)))
        (hx (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))) (Ne.symm hab') hb'
        (Or.inl fun γ _ hγ _ _ => ?_)
      obtain ⟨c, hc, ec⟩ := exists_mem_fibre_bot hγ (hx (mem_insert _ _))
      exact hsing c ec ▸ hc
    rcases hL.total (σ := {a}) (σ' := {b}) ⟨K.isFace_singleton a, injOn_singleton _ _⟩
      ⟨K.isFace_singleton b, injOn_singleton _ _⟩ (by rw [image_singleton, image_singleton, e])
      with H | H
    · exact key a b e hab H
    · exact key b a e.symm (Ne.symm hab) H
  · push Not at hsing
    obtain ⟨e₀, he₀, hne₀⟩ := hsing
    have hf₀ : K.IsFace {x₀, e₀} := (hK _).2 ⟨insert_nonempty _ _, IsChain.pair (hx₀ e₀)⟩
    by_cases hthree : ∃ e₁, p e₁ = p x₀ ∧ e₁ ≠ x₀ ∧ e₁ ≠ e₀
    · obtain ⟨e₁, he₁, hne₁, hne₀₁⟩ := hthree
      right
      have d₀ := fibre_bot hK hx₀ hL he₀ hne₀
      have d₁ := fibre_bot hK hx₀ hL he₁ hne₁
      have hh : h e₁ ≠ h e₀ := fun hh => hne₀₁ (hL.inj (he₁.trans he₀.symm) hh)
      rcases d₀ with d₀ | d₀ <;> rcases d₁ with d₁ | d₁
      · omega
      · exact ⟨e₁, e₀, he₁, he₀, d₁, d₀⟩
      · exact ⟨e₀, e₁, he₀, he₁, d₀, d₁⟩
      · omega
    · -- two elements over `p x₀`: the extreme section on the side of `x₀` contains it
      push Not at hthree
      exfalso
      obtain ⟨x, hx, hxf, hxr⟩ := exists_facet hK hx₀ hP hf₀
      have hx₀x : x₀ ∈ x := hx (mem_insert _ _)
      have he₀x : e₀ ∈ x := hx (mem_insert_of_mem _ rfl)
      obtain ⟨hsd, hsde⟩ := isSec_diff hL hxf hx₀x he₀x hne₀.symm he₀.symm
      have hmid : ∀ γ, p '' γ = p '' x → ∀ c ∈ γ, p c = p x₀ → c = x₀ ∨ c = e₀ := by
        intro γ _ c _ ec
        by_cases h₁ : c = x₀
        · exact Or.inl h₁
        · exact Or.inr (hthree c ec h₁)
      rcases fibre_bot hK hx₀ hL he₀ hne₀ with d | d
      · refine not_facet_extreme hK hx₀ hP hL hxf hxr hx₀x he₀x hne₀.symm he₀.symm
          (Or.inl fun γ hγ hγi H _ => ?_)
        obtain ⟨c, hc, ec⟩ := exists_mem_fibre_bot hγi hx₀x
        rcases hmid γ hγi c hc ec with rfl | rfl
        · exact hc
        · have := H _ hsd hsde c hc x₀ ⟨hx₀x, hne₀.symm⟩ ec
          omega
      · refine not_facet_extreme hK hx₀ hP hL hxf hxr hx₀x he₀x hne₀.symm he₀.symm
          (Or.inr fun γ hγ hγi H _ => ?_)
        obtain ⟨c, hc, ec⟩ := exists_mem_fibre_bot hγi hx₀x
        rcases hmid γ hγi c hc ec with rfl | rfl
        · exact hc
        · have := H _ hsd hsde x₀ ⟨hx₀x, hne₀.symm⟩ c hc ec.symm
          omega

/-- **In a spacer cell every facet meets some fibre twice.** -/
theorem facet_spacer {a : X} (ha : p a = p x₀) (hax : a ≠ x₀) {x : Set X} (hx : K.IsFace x)
    (hr : x.ncard = r + 1) : ∃ c ∈ x, ∃ d ∈ x, c ≠ d ∧ p c = p d := by
  by_contra hno
  push Not at hno
  have hinj : InjOn p x := fun c hc d hd e => by_contra fun hcd => hno c hc d hd hcd e
  have hτ := hL.isMap.isFace_image hx
  have hx₀x := bot_mem hK hx₀ hP hx hr
  obtain ⟨σ, haσ, hσ, hστ⟩ := hL.ext (σ := {a}) ⟨K.isFace_singleton a, injOn_singleton _ _⟩ hτ
    (by rw [image_singleton, singleton_subset_iff, ha]; exact mem_image_of_mem p hx₀x)
  have hx₀σ : x₀ ∉ σ := fun h => hax (hσ.2 (haσ rfl) h ha)
  have hn : σ.ncard = r + 1 := by
    rw [← ncard_image_isSec hσ, hστ, hinj.ncard_image, hr]
  have := ncard_le hK hx₀ hP (isFace_insert_bot hK hx₀ hσ.1)
  rw [ncard_insert_of_notMem hx₀σ (toFinite σ)] at this
  omega

/-! ### Central section cells -/

/-- In a spacer cell, **the faces of the lower central bound `a` are fibre minima** (one half of
DD Lemma 3.3.6): every facet through `a` is the lowest section over its image, with `x₀`
added. -/
theorem fibreMin_of_le {a : X} (ha : p a = p x₀) (hah : h x₀ = h a + 1) {y : X} (hy : a ≤ y)
    {c : X} (hc : p c = p y) : h y ≤ h c := by
  have hax : a ≠ x₀ := fun e => by subst e; omega
  have hyx : y ≠ x₀ := fun e => hax (le_antisymm (e ▸ hy) (hx₀ a))
  have hf : K.IsFace {x₀, a, y} := (hK _).2 ⟨insert_nonempty _ _,
    (IsChain.pair hy).insert fun z _ _ => Or.inl (hx₀ z)⟩
  obtain ⟨F, hF, hFf, hFr⟩ := exists_facet hK hx₀ hP hf
  have hx₀F : x₀ ∈ F := hF (mem_insert _ _)
  have haF : a ∈ F := hF (mem_insert_of_mem _ (mem_insert _ _))
  have hyF : y ∈ F := hF (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
  obtain ⟨hD, hDi⟩ := isSec_diff hL hFf haF hx₀F hax ha
  obtain ⟨⟨γ, hγ, hγi, hγl, hγm⟩, -⟩ := hL.exists_extreme (hL.isMap.isFace_image hFf)
  -- the lowest section contains `a`
  obtain ⟨g, hg, eg⟩ := exists_mem_fibre_bot hγi hx₀F
  have hga : g = a := by
    have h₁ := hγl _ hD hDi g hg a ⟨haF, hax⟩ (eg.trans ha.symm)
    rcases eq_or_ne g x₀ with rfl | hgx
    · omega
    · rcases fibre_bot hK hx₀ hL eg hgx with h₂ | h₂
      · omega
      · exact hL.inj (eg.trans ha.symm) (by omega)
  subst hga
  -- raising `a` to `x₀` gives a section above `F \ {x₀}`
  have hγ' : IsSec K p (insert x₀ (γ \ {g})) := by
    refine ⟨K.isFace_of_subset (isFace_insert_bot hK hx₀ hγ.1)
      (insert_subset_insert sdiff_subset) (insert_nonempty _ _), ?_⟩
    rintro u (rfl | ⟨hu, hug⟩) v (rfl | ⟨hv, hvg⟩) huv
    · rfl
    · exact absurd (hγ.2 hv hg (huv.symm.trans ha.symm)) hvg
    · exact absurd (hγ.2 hu hg (huv.trans ha.symm)) hug
    · exact hγ.2 hu hv huv
  have hγ'i : p '' insert x₀ (γ \ {g}) = p '' F := by
    rw [image_insert_eq, ← ha, ← image_insert_eq, insert_sdiff_singleton,
      insert_eq_of_mem hg, hγi]
  have hle : SecLE p h (F \ {x₀}) (insert x₀ (γ \ {g})) := by
    rcases hL.total hD hγ' (hDi.trans hγ'i.symm) with H | H
    · exact H
    · have := H x₀ (mem_insert _ _) g ⟨haF, hax⟩ ha.symm
      omega
  -- so `F \ {x₀}` is the lowest section, and `y` a fibre minimum
  have hyγ : y ∈ γ := by
    by_cases hyg : y = g
    · exact hyg ▸ hg
    · have hpy : p y ∈ p '' γ := hγi ▸ mem_image_of_mem p hyF
      obtain ⟨g', hg', eg'⟩ := hpy
      have hg'g : g' ≠ g := fun e => hyg (hD.2 ⟨hyF, hyx⟩ ⟨haF, hax⟩ (e ▸ eg').symm)
      have h₁ := hγl _ hD hDi g' hg' y ⟨hyF, hyx⟩ eg'
      have h₂ := hle y ⟨hyF, hyx⟩ g' (mem_insert_of_mem _ ⟨hg', hg'g⟩) eg'.symm
      exact hL.inj eg' (by omega) ▸ hg'
  exact hγm y hyγ c hc

/-- In a spacer cell, **the faces of the upper central bound `b` are fibre maxima** (the other
half of DD Lemma 3.3.6). -/
theorem fibreMax_of_le {b : X} (hb : p b = p x₀) (hbh : h b = h x₀ + 1) {y : X} (hy : b ≤ y)
    {c : X} (hc : p c = p y) : h c ≤ h y := by
  have hbx : b ≠ x₀ := fun e => by subst e; omega
  have hyx : y ≠ x₀ := fun e => hbx (le_antisymm (e ▸ hy) (hx₀ b))
  have hf : K.IsFace {x₀, b, y} := (hK _).2 ⟨insert_nonempty _ _,
    (IsChain.pair hy).insert fun z _ _ => Or.inl (hx₀ z)⟩
  obtain ⟨F, hF, hFf, hFr⟩ := exists_facet hK hx₀ hP hf
  have hx₀F : x₀ ∈ F := hF (mem_insert _ _)
  have hbF : b ∈ F := hF (mem_insert_of_mem _ (mem_insert _ _))
  have hyF : y ∈ F := hF (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
  obtain ⟨hD, hDi⟩ := isSec_diff hL hFf hbF hx₀F hbx hb
  obtain ⟨-, ⟨γ, hγ, hγi, hγl, hγm⟩⟩ := hL.exists_extreme (hL.isMap.isFace_image hFf)
  obtain ⟨g, hg, eg⟩ := exists_mem_fibre_bot hγi hx₀F
  have hgb : g = b := by
    have h₁ := hγl _ hD hDi b ⟨hbF, hbx⟩ g hg (hb.trans eg.symm)
    rcases eq_or_ne g x₀ with rfl | hgx
    · omega
    · rcases fibre_bot hK hx₀ hL eg hgx with h₂ | h₂
      · exact hL.inj (eg.trans hb.symm) (by omega)
      · omega
  subst hgb
  have hγ' : IsSec K p (insert x₀ (γ \ {g})) := by
    refine ⟨K.isFace_of_subset (isFace_insert_bot hK hx₀ hγ.1)
      (insert_subset_insert sdiff_subset) (insert_nonempty _ _), ?_⟩
    rintro u (rfl | ⟨hu, hug⟩) v (rfl | ⟨hv, hvg⟩) huv
    · rfl
    · exact absurd (hγ.2 hv hg (huv.symm.trans hb.symm)) hvg
    · exact absurd (hγ.2 hu hg (huv.trans hb.symm)) hug
    · exact hγ.2 hu hv huv
  have hγ'i : p '' insert x₀ (γ \ {g}) = p '' F := by
    rw [image_insert_eq, ← hb, ← image_insert_eq, insert_sdiff_singleton,
      insert_eq_of_mem hg, hγi]
  have hle : SecLE p h (insert x₀ (γ \ {g})) (F \ {x₀}) := by
    rcases hL.total hD hγ' (hDi.trans hγ'i.symm) with H | H
    · have := H g ⟨hbF, hbx⟩ x₀ (mem_insert _ _) hb
      omega
    · exact H
  have hyγ : y ∈ γ := by
    by_cases hyg : y = g
    · exact hyg ▸ hg
    · have hpy : p y ∈ p '' γ := hγi ▸ mem_image_of_mem p hyF
      obtain ⟨g', hg', eg'⟩ := hpy
      have hg'g : g' ≠ g := fun e => hyg (hD.2 ⟨hyF, hyx⟩ ⟨hbF, hbx⟩ (e ▸ eg').symm)
      have h₁ := hγl _ hD hDi y ⟨hyF, hyx⟩ g' hg' eg'.symm
      have h₂ := hle g' (mem_insert_of_mem _ ⟨hg', hg'g⟩) y ⟨hyF, hyx⟩ eg'
      exact hL.inj eg' (by omega) ▸ hg'
  exact hγm y hyγ c hc

/-- If the lower central bound `a` is a facet of `x₀` (`x₀ ⋖ a`), **every fibre minimum is a face
of `a`**, so the faces of `a` are exactly the fibre minima (DD Lemma 3.3.6). -/
theorem le_of_fibreMin {a : X} (ha : p a = p x₀) (hah : h x₀ = h a + 1) (hcov : x₀ ⋖ a)
    {m : X} (hm : ∀ c, p c = p m → h m ≤ h c) : a ≤ m := by
  by_cases hmo : p m = p x₀
  · have := hm a (ha.trans hmo.symm)
    rcases eq_or_ne m x₀ with rfl | hmx
    · omega
    · rcases fibre_bot hK hx₀ hL hmo hmx with h₂ | h₂
      · omega
      · exact (hL.inj (hmo.trans ha.symm) (by omega)).ge
  · have hf : K.IsFace {x₀, m} := (hK _).2 ⟨insert_nonempty _ _, IsChain.pair (hx₀ m)⟩
    obtain ⟨⟨γ, hγ, hγi, -, hγm⟩, -⟩ := hL.exists_extreme (hL.isMap.isFace_image hf)
    obtain ⟨g, hg, eg⟩ : p m ∈ p '' γ := hγi ▸ mem_image_of_mem p (mem_insert_of_mem _ rfl)
    have hgm : g = m := hL.inj eg (le_antisymm (hγm g hg m eg.symm) (hm g eg))
    obtain ⟨g₀, hg₀, eg₀⟩ := exists_mem_fibre_bot hγi (mem_insert x₀ {m})
    have hg₀a : g₀ = a := by
      have h₁ := hγm g₀ hg₀ a (ha.trans eg₀.symm)
      rcases eq_or_ne g₀ x₀ with rfl | hgx
      · omega
      · rcases fibre_bot hK hx₀ hL eg₀ hgx with h₂ | h₂
        · omega
        · exact hL.inj (eg₀.trans ha.symm) (by omega)
    subst hgm hg₀a
    rcases ((hK γ).1 hγ.1).2.total hg₀ hg with H | H
    · exact H
    · exfalso
      have hne : g ≠ g₀ := fun e => hmo (e ▸ eg₀)
      have hgx : g ≠ x₀ := fun e => hmo (e ▸ rfl)
      exact hcov.2 (lt_of_le_of_ne (hx₀ g) (Ne.symm hgx)) (lt_of_le_of_ne H hne)

/-- If the upper central bound `b` is a facet of `x₀`, every fibre maximum is a face of `b`. -/
theorem le_of_fibreMax {b : X} (hb : p b = p x₀) (hbh : h b = h x₀ + 1) (hcov : x₀ ⋖ b)
    {m : X} (hm : ∀ c, p c = p m → h c ≤ h m) : b ≤ m := by
  by_cases hmo : p m = p x₀
  · have := hm b (hb.trans hmo.symm)
    rcases eq_or_ne m x₀ with rfl | hmx
    · omega
    · rcases fibre_bot hK hx₀ hL hmo hmx with h₂ | h₂
      · exact (hL.inj (hmo.trans hb.symm) (by omega)).ge
      · omega
  · have hf : K.IsFace {x₀, m} := (hK _).2 ⟨insert_nonempty _ _, IsChain.pair (hx₀ m)⟩
    obtain ⟨-, ⟨γ, hγ, hγi, -, hγm⟩⟩ := hL.exists_extreme (hL.isMap.isFace_image hf)
    obtain ⟨g, hg, eg⟩ : p m ∈ p '' γ := hγi ▸ mem_image_of_mem p (mem_insert_of_mem _ rfl)
    have hgm : g = m := hL.inj eg (le_antisymm (hm g eg) (hγm g hg m eg.symm))
    obtain ⟨g₀, hg₀, eg₀⟩ := exists_mem_fibre_bot hγi (mem_insert x₀ {m})
    have hg₀b : g₀ = b := by
      have h₁ := hγm g₀ hg₀ b (hb.trans eg₀.symm)
      rcases eq_or_ne g₀ x₀ with rfl | hgx
      · omega
      · rcases fibre_bot hK hx₀ hL eg₀ hgx with h₂ | h₂
        · exact hL.inj (eg₀.trans hb.symm) (by omega)
        · omega
    subst hgm hg₀b
    rcases ((hK γ).1 hγ.1).2.total hg₀ hg with H | H
    · exact H
    · exfalso
      have hne : g ≠ g₀ := fun e => hmo (e ▸ eg₀)
      have hgx : g ≠ x₀ := fun e => hmo (e ▸ rfl)
      exact hcov.2 (lt_of_le_of_ne (hx₀ g) (Ne.symm hgx)) (lt_of_le_of_ne H hne)

end IsLinearStep

/-! ### Framed regular cells -/

namespace FrCellComplex

variable {n : ℕ} (C : FrCellComplex.{u} n)

/-- **Framed cells are sections or spacers** (DD Lemma 3.3.4) for a collapsible framed regular
cell `C` with bottom `x₀`: the top step `p` of an integral proframing collapses exactly the
vectors of top label, and either it is injective, or the fibre over `p x₀` has an element one
step below `x₀` and one step above it. -/
theorem injective_or_spacer {n : ℕ} (C : FrCellComplex.{u} (n + 1)) (hC : C.IsCollapsible)
    {x₀ : C.X} (hx₀ : ∀ y, x₀ ≤ y) :
    ∃ (W : Type u) (L : OrdComplex W) (p : C.X → W) (h : C.X → ℕ), IsLinearStep C.K L p h ∧
      (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b) ∧
      (Function.Injective p ∨
        ∃ a b, p a = p x₀ ∧ p b = p x₀ ∧ h x₀ = h a + 1 ∧ h b = h x₀ + 1) := by
  obtain ⟨T, hT, hTF⟩ := IsCollapsible.exists_integral hC
  obtain ⟨r, hr⟩ := C.plCellular.chainPseudomanifold x₀
  revert hT hTF
  cases T with
  | cons p hp hs T' =>
    intro hT hTF
    obtain ⟨h, hL⟩ := hT.1
    refine ⟨_, _, p, h, hL, fun a b hab => ?_,
      hL.injective_or_spacer (fun σ => C.isFace_iff σ) hx₀ hr⟩
    rw [← hTF, CTower.lab_gradFraming]
    by_cases e : p a = p b
    · simp only [CTower.glab_cons_eq _ _ _ _ _ e, e]
    · simp only [CTower.glab_cons_ne _ _ _ _ _ e, e, iff_false]
      exact Fin.castSucc_lt_last _ |>.ne

end FrCellComplex

end FCT.Geometry
