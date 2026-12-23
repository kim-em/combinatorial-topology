module

public import FCT.Geometry.FlagScaffold
public import FCT.Geometry.ShellingList
public import FCT.Geometry.BlockDepth

/-!
# Shellings of truss block boundaries (DD Lemma 3.27, purity and shellability)

The boundary of a truss block, the order complex of the strict faces `Set.Ioi x` of its initial
element `x`, is pure and shellable (Dorn–Douglas, *Framed combinatorial topology*, the purity
and shellability steps of the proof of Lemma 3.27).  The shelling is built level by level, as in DD's proof.  For a top bundle
`p : Bundle B E` with closed fibres whose initial element `e₀` is regular, the fibre over the
initial element `b₀` of the base is `e⁻ ≺ e₀ ≺ e⁺`, and a shelling `K₁, …, K_t` of the boundary of
the base gives the shelling of the boundary of `E` in three blocks:

1. the **lower sections**: the cone from `e⁻` on the frame-first elements over each `Kᵢ`
   (`lowerFacet`);
2. the **side spacers**: the spacers over `K₁`, then over `K₂`, …, each block in the scaffold
   order of `FCT.Truss.Scaffold` (`sideList`);
3. the **upper sections**: the cone from `e⁺` on the frame-last elements over each `Kᵢ`
   (`upperFacet`).

DD states that this list is a shelling.  Here every clause is proved (`isFacetList_step`):

* **Coverage**: a chain through `e⁻` (or `e⁺`) consists of frame-first (frame-last) elements, so
  lies in a lower (upper) section; any other chain fills (`Bundle.exists_isChain_superset`) to a
  section or a spacer over a base facet (`Bundle.card_le_of_isChain`: only one fibre meets a chain
  twice); a section other than the top one lies in a spacer, and the top one in an upper
  section.
* **Purity**: every facet has `#Kᵢ + 1` elements.
* **Facet intersections**: a lower or upper section meets the earlier ones in cones on the base
  ridges; a spacer meets the lower sections and the earlier spacers over the same `Kᵢ` inside its
  lower boundary section (`Spacer.inter_subset_lower`), which an earlier facet cuts out exactly;
  and it meets the spacers over an earlier `Kᵢ'` inside the ridge over a base ridge `Kᵢ ∩ Y`,
  which is cut out by a spacer over `Y` (filling that ridge over `Y`) unless the removed vertex
  is the doubled one, when it again lies in the lower boundary.

If `e₀` is singular the bundle is an isomorphism of total posets (`bijective_proj_of_sing`) and
the shelling is transported.  Over a one-point base this gives **`STower.isShellable_boundary`**:
for a block over the point (a fibrewise closed tower with initial element `x`) of dimension
`totalDim (dimSig x) = d + 1`, the order complex of `Set.Ioi x` is pure of dimension `d` and
shellable.

## Main declarations

* `Bundle.exists_isChain_insert`, `Bundle.exists_isChain_superset`, `Bundle.card_le_of_isChain`.
* `Bundle.flagOf`, `Bundle.sideList`, `Bundle.lowerFacet`, `Bundle.upperFacet`,
  `Bundle.facetList`.
* **`Bundle.isFacetList_step`**, `Bundle.isFacetList_step_zero` (a base point with no strict
  faces), `Bundle.exists_isFacetList_of_sing`.
* **`STower.exists_isFacetList_boundary`**, **`STower.isShellable_boundary`**.
-/

@[expose] public section

noncomputable section

namespace FCT.Truss

open Finset

universe u

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

/-! ### Chains in the total poset -/

/-- **Interpolation**: over `proj u ≤ b ≤ proj w`, an arrow `u ≤ w` factors through the fibre
over `b`. -/
theorem exists_between_of_le {u w : E} (h : u ≤ w) {b : B} (hub : p.proj u ≤ b)
    (hbw : b ≤ p.proj w) : ∃ y, p.proj y = b ∧ u ≤ y ∧ y ≤ w := by
  obtain ⟨c, h1, h2⟩ := (p.arrow_comp hub hbw ⟨u, rfl⟩ ⟨w, rfl⟩).1 h
  exact ⟨c.1, c.2, h1, h2⟩

/-! ### Frame ends -/

/-- The frame-first element of the fibre over `b`. -/
def fminPt (b : B) : E := ((p.fibre b).fmin).1

/-- The frame-last element of the fibre over `b`. -/
def fmaxPt (b : B) : E := ((p.fibre b).fmax).1

@[simp] lemma proj_fminPt (b : B) : p.proj (p.fminPt b) = b := ((p.fibre b).fmin).2

@[simp] lemma proj_fmaxPt (b : B) : p.proj (p.fmaxPt b) = b := ((p.fibre b).fmax).2

/-- **The bottom section is monotone** (DD Lemma 2.50). -/
lemma fminPt_mono : Monotone p.fminPt := fun _ _ h =>
  (p.arrow h).rel_first (p.fibre _).fmin_fLE (p.fibre _).fmin_fLE

/-- **The top section is monotone** (DD Lemma 2.50). -/
lemma fmaxPt_mono : Monotone p.fmaxPt := fun _ _ h =>
  (p.arrow h).rel_last (p.fibre _).fLE_fmax (p.fibre _).fLE_fmax

variable {p} in
/-- An element of the image of a section `φ` of `p` is the value of `φ` at its projection. -/
lemma eq_of_mem_image [DecidableEq E] {φ : B → E} (hφ : Function.LeftInverse p.proj φ)
    {S : Finset B} {y : E} (hy : y ∈ S.image φ) : y = φ (p.proj y) ∧ p.proj y ∈ S := by
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
  rw [hφ b]
  exact ⟨rfl, hb⟩

variable [DecidableEq E]

omit [DecidableEq E] in
/-- **Filling a chain over one more base point**: if `b` is comparable with, and different
from, the projection of every element of a chain `N`, then some `y` over `b` extends `N`. -/
theorem exists_isChain_insert {N : Finset E} (hN : IsChain (· ≤ ·) (N : Set E)) {b : B}
    (hne : ∀ y ∈ N, p.proj y ≠ b) (hcmp : ∀ y ∈ N, p.proj y ≤ b ∨ b ≤ p.proj y) :
    ∃ y, p.proj y = b ∧ IsChain (· ≤ ·) (insert y N : Set E) := by
  classical
  set Lo := N.filter fun y => p.proj y ≤ b
  set Hi := N.filter fun y => b ≤ p.proj y
  have hLoHi (z) (hz : z ∈ N) : z ∈ Lo ∨ z ∈ Hi := by
    rcases hcmp z hz with h | h
    · exact Or.inl (mem_filter.2 ⟨hz, h⟩)
    · exact Or.inr (mem_filter.2 ⟨hz, h⟩)
  have hLoN : Lo ⊆ N := filter_subset _ _
  have hHiN : Hi ⊆ N := filter_subset _ _
  -- an element `y` over `b`, above all of `Lo` and below all of `Hi`
  suffices h : ∃ y, p.proj y = b ∧ (∀ z ∈ Lo, z ≤ y) ∧ ∀ z ∈ Hi, y ≤ z by
    obtain ⟨y, hy, hlo, hhi⟩ := h
    refine ⟨y, hy, ?_⟩
    refine hN.insert fun z hz _ => ?_
    rcases hLoHi z hz with h | h
    · exact Or.inr (hlo z h)
    · exact Or.inl (hhi z h)
  by_cases hLo : Lo.Nonempty <;> by_cases hHi : Hi.Nonempty
  · obtain ⟨u, hu, humax⟩ := exists_greatest_of_isChain (B := E) hN hLoN hLo
    obtain ⟨w, hw, hwmin⟩ := exists_least_of_isChain (B := E) hN hHiN hHi
    have huw : u ≤ w := by
      rcases eq_or_ne u w with rfl | hne'
      · exact le_rfl
      rcases hN (hLoN hu) (hHiN hw) hne' with h | h
      · exact h
      · exfalso
        have h1 := (mem_filter.1 hu).2
        have h2 := (mem_filter.1 hw).2
        exact hne u (hLoN hu) (le_antisymm h1 (h2.trans (p.proj.monotone h)))
    obtain ⟨y, hy, huy, hyw⟩ :=
      p.exists_between_of_le huw (mem_filter.1 hu).2 (mem_filter.1 hw).2
    exact ⟨y, hy, fun z hz => (humax z hz).trans huy, fun z hz => hyw.trans (hwmin z hz)⟩
  · obtain ⟨u, hu, humax⟩ := exists_greatest_of_isChain (B := E) hN hLoN hLo
    obtain ⟨y, hy, huy⟩ := p.exists_lift_out u (mem_filter.1 hu).2
    refine ⟨y, hy, fun z hz => (humax z hz).trans huy, fun z hz => ?_⟩
    exact absurd ⟨z, hz⟩ hHi
  · obtain ⟨w, hw, hwmin⟩ := exists_least_of_isChain (B := E) hN hHiN hHi
    obtain ⟨y, hy, hyw⟩ := p.exists_lift_in w (mem_filter.1 hw).2
    refine ⟨y, hy, fun z hz => absurd ⟨z, hz⟩ hLo, fun z hz => hyw.trans (hwmin z hz)⟩
  · obtain ⟨y, hy⟩ := p.proj_surjective b
    exact ⟨y, hy, fun z hz => absurd ⟨z, hz⟩ hLo, fun z hz => absurd ⟨z, hz⟩ hHi⟩

/-- **Filling a chain over a chain of the base**: a chain of `E` over a finite chain `Q` of the
base extends to a chain over `Q` meeting every fibre over `Q`. -/
theorem exists_isChain_superset [DecidableEq B] {Q : Finset B}
    (hQ : IsChain (· ≤ ·) (Q : Set B)) :
    ∀ (n : ℕ) (N : Finset E), (Q.filter fun b => ∀ y ∈ N, p.proj y ≠ b).card = n →
      IsChain (· ≤ ·) (N : Set E) → (∀ y ∈ N, p.proj y ∈ Q) →
      ∃ M : Finset E, N ⊆ M ∧ IsChain (· ≤ ·) (M : Set E) ∧ (∀ y ∈ M, p.proj y ∈ Q) ∧
        ∀ b ∈ Q, ∃ y ∈ M, p.proj y = b
  | 0, N, hn, hN, hNQ => by
    refine ⟨N, subset_rfl, hN, hNQ, fun b hb => ?_⟩
    by_contra h
    push Not at h
    have : b ∈ Q.filter fun b => ∀ y ∈ N, p.proj y ≠ b := mem_filter.2 ⟨hb, h⟩
    rw [card_eq_zero] at hn
    simp [hn] at this
  | n + 1, N, hn, hN, hNQ => by
    obtain ⟨b, hb⟩ : (Q.filter fun b => ∀ y ∈ N, p.proj y ≠ b).Nonempty :=
      card_pos.1 (by omega)
    obtain ⟨hbQ, hbN⟩ := mem_filter.1 hb
    obtain ⟨y, hy, hyN⟩ := p.exists_isChain_insert hN hbN fun z hz => by
      rcases eq_or_ne (p.proj z) b with h | h
      · exact Or.inl h.le
      · exact hQ (hNQ z hz) hbQ h
    have hsub : (Q.filter fun b => ∀ z ∈ insert y N, p.proj z ≠ b) =
        (Q.filter fun b => ∀ y ∈ N, p.proj y ≠ b).erase b := by
      ext c
      simp only [mem_filter, mem_insert, forall_eq_or_imp, mem_erase]
      constructor
      · rintro ⟨hc, hyc, hNc⟩
        exact ⟨fun e => hyc (e ▸ hy), hc, hNc⟩
      · rintro ⟨hcb, hc, hNc⟩
        exact ⟨hc, fun e => hcb (e ▸ hy), hNc⟩
    obtain ⟨M, hM, hMc, hMQ, hMcov⟩ := exists_isChain_superset hQ n (insert y N)
      (by rw [hsub, card_erase_of_mem hb, hn]; rfl) (by exact_mod_cast hyN)
      (by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · rw [hy]; exact hbQ
        · exact hNQ z hz)
    exact ⟨M, (subset_insert _ _).trans hM, hMc, hMQ, hMcov⟩

/-- A chain of `E` over the finite chain `Q` extends to one over all of `Q`. -/
theorem exists_isChain_image_eq [DecidableEq B] {Q : Finset B}
    (hQ : IsChain (· ≤ ·) (Q : Set B)) {N : Finset E} (hN : IsChain (· ≤ ·) (N : Set E))
    (hNQ : ∀ y ∈ N, p.proj y ∈ Q) :
    ∃ M : Finset E, N ⊆ M ∧ IsChain (· ≤ ·) (M : Set E) ∧ (∀ y ∈ M, p.proj y ∈ Q) ∧
      ∀ b ∈ Q, ∃ y ∈ M, p.proj y = b :=
  p.exists_isChain_superset hQ _ N rfl hN hNQ

/-- **Only one fibre meets a chain twice**: with closed fibres, a chain has at most one more
element than its projection. -/
theorem card_le_of_isChain [DecidableEq B] (hc : ∀ x, (p.fibre x).IsClosed) {M : Finset E}
    (hM : IsChain (· ≤ ·) (M : Set E)) : M.card ≤ (M.image p.proj).card + 1 := by
  classical
  set R := M.filter fun y => p.dim y = 1
  set S := M.filter fun y => ¬ p.dim y = 1
  have hdim0 {y : E} (h : ¬ p.dim y = 1) : p.dim y = 0 := by
    rcases OneTrussStr.fin2_eq_zero_or_one (p.dim y) with h' | h'
    · exact h'
    · exact absurd h' h
  -- two comparable elements of one fibre are a regular one below a singular one
  have hfib {y y' : E} (hy : y ∈ M) (hy' : y' ∈ M) (hne : y ≠ y')
      (hp : p.proj y = p.proj y') :
      (p.dim y = 1 ∧ p.dim y' = 0) ∨ (p.dim y' = 1 ∧ p.dim y = 0) := by
    rcases hM hy hy' hne with h | h
    · exact Or.inl (p.dim_of_lt_of_proj_eq (lt_of_le_of_ne h hne) hp)
    · exact Or.inr (p.dim_of_lt_of_proj_eq (lt_of_le_of_ne h hne.symm) hp.symm)
  have hR : Set.InjOn p.proj (R : Set E) := by
    intro y hy y' hy' hp
    by_contra hne
    have h1 := (mem_filter.1 hy).2
    have h2 := (mem_filter.1 hy').2
    rcases hfib (mem_filter.1 hy).1 (mem_filter.1 hy').1 hne hp with h | h
    · rw [h2] at h; exact absurd h.2 (by decide)
    · rw [h1] at h; exact absurd h.2 (by decide)
  have hS : Set.InjOn p.proj (S : Set E) := by
    intro y hy y' hy' hp
    by_contra hne
    have h1 := hdim0 (mem_filter.1 hy).2
    have h2 := hdim0 (mem_filter.1 hy').2
    rcases hfib (mem_filter.1 hy).1 (mem_filter.1 hy').1 hne hp with h | h
    · rw [h1] at h; exact absurd h.1 (by decide)
    · rw [h2] at h; exact absurd h.1 (by decide)
  -- a regular and a singular element over the same base point: the regular one is below
  have hrs {r s : E} (hr : r ∈ R) (hs : s ∈ S) (hp : p.proj r = p.proj s) : r ≤ s := by
    have h1 := (mem_filter.1 hr).2
    have h2 := hdim0 (mem_filter.1 hs).2
    have hne : r ≠ s := fun e => by rw [e, h2] at h1; exact absurd h1 (by decide)
    rcases hM (mem_filter.1 hr).1 (mem_filter.1 hs).1 hne with h | h
    · exact h
    · have := (p.dim_of_lt_of_proj_eq (lt_of_le_of_ne h hne.symm) hp.symm).1
      rw [h2] at this; exact absurd this (by decide)
  have hinter : ((R.image p.proj) ∩ (S.image p.proj)).card ≤ 1 := by
    refine card_le_one.2 fun b hb b' hb' => ?_
    obtain ⟨hbR, hbS⟩ := mem_inter.1 hb
    obtain ⟨hbR', hbS'⟩ := mem_inter.1 hb'
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hbR
    obtain ⟨s, hs, hsr⟩ := mem_image.1 hbS
    obtain ⟨r', hr', rfl⟩ := mem_image.1 hbR'
    obtain ⟨s', hs', hsr'⟩ := mem_image.1 hbS'
    by_contra hne
    -- the singular element over the lower base point lies below the regular one over the other
    have key {r s r' : E} (hr : r ∈ R) (hs : s ∈ S) (hr' : r' ∈ R)
        (hsr : p.proj s = p.proj r) (hlt : p.proj r < p.proj r') : False := by
      have hsr'' : s ≠ r' := fun e => by rw [e] at hsr; exact hlt.ne hsr.symm
      rcases hM (mem_filter.1 hs).1 (mem_filter.1 hr').1 hsr'' with h | h
      · have := p.dim_eq_zero_of_le hc (hdim0 (mem_filter.1 hs).2) h
        rw [(mem_filter.1 hr').2] at this; exact absurd this (by decide)
      · have := p.proj.monotone h
        rw [hsr] at this; exact absurd this (not_le_of_gt hlt)
    have hrr' : r ≠ r' := fun e => hne (by rw [e])
    rcases hM (mem_filter.1 hr).1 (mem_filter.1 hr').1 hrr' with h | h
    · exact key hr hs hr' hsr (lt_of_le_of_ne (p.proj.monotone h) hne)
    · exact key hr' hs' hr hsr' (lt_of_le_of_ne (p.proj.monotone h) (Ne.symm hne))
  have hcard : M.card = R.card + S.card := (card_filter_add_card_filter_not _).symm
  have hsub : R.image p.proj ∪ S.image p.proj ⊆ M.image p.proj :=
    union_subset (image_subset_image (filter_subset _ _)) (image_subset_image (filter_subset _ _))
  have := card_union_add_card_inter (R.image p.proj) (S.image p.proj)
  rw [card_image_of_injOn hR, card_image_of_injOn hS] at this
  have := card_le_card hsub
  omega

/-! ### Flags of the base and side lists -/

section Side

/-- A finite chain of `l + 1` base points, listed in order as a flag. -/
def flagOf {K : Finset B} (hK : IsChain (· ≤ ·) (K : Set B)) {l : ℕ} (hc : K.card = l + 1) :
    Fin (l + 1) ↪o B :=
  OrderEmbedding.ofStrictMono (fun i => chainEnum K (Fin.cast hc.symm i))
    ((chainEnum_strictMono hK).comp (Fin.cast_strictMono _))

omit [DecidableEq E] in
lemma mem_iff_flagOf [DecidableEq B] {K : Finset B} (hK : IsChain (· ≤ ·) (K : Set B)) {l : ℕ}
    (hc : K.card = l + 1) {b : B} : b ∈ K ↔ ∃ i, flagOf hK hc i = b := by
  constructor
  · intro hb
    have : b ∈ univ.image (chainEnum K) := (image_chainEnum K).symm ▸ hb
    obtain ⟨k, -, rfl⟩ := mem_image.1 this
    exact ⟨Fin.cast hc k, by simp [flagOf]⟩
  · rintro ⟨i, rfl⟩
    exact chainEnum_mem K _

open Classical in
/-- The **side spacers** over a base facet `K` with `l + 1` points: the carriers of the spacers of
the restriction of `p` to `K`, in the scaffold order. -/
def sideList (l : ℕ) (K : Finset B) : List (Finset E) :=
  if h : IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1 then
    (List.finRange (p.overFlag (flagOf h.1 h.2)).topSection.norm).map fun s =>
      ((p.overFlag (flagOf h.1 h.2)).spacerEquiv.symm s).carrier
  else []

lemma sideList_of {l : ℕ} {K : Finset B} (h : IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1) :
    p.sideList l K = (List.finRange (p.overFlag (flagOf h.1 h.2)).topSection.norm).map fun s =>
      ((p.overFlag (flagOf h.1 h.2)).spacerEquiv.symm s).carrier := by
  unfold sideList
  split_ifs
  rfl

lemma sideList_of_not {l : ℕ} {K : Finset B}
    (h : ¬ (IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1)) : p.sideList l K = [] := by
  unfold sideList
  split_ifs
  rfl

omit [DecidableEq E] in
lemma norm_spacerEquiv_symm {l : ℕ} {G : Fin (l + 1) ↪o B}
    (s : Fin (p.overFlag G).topSection.norm) : ((p.overFlag G).spacerEquiv.symm s).norm = s :=
  congrArg Fin.val ((p.overFlag G).spacerEquiv.apply_symm_apply s)

lemma mem_sideList {l : ℕ} {K : Finset B} (h : IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1)
    {σ : Finset E} :
    σ ∈ p.sideList l K ↔ ∃ L : (p.overFlag (flagOf h.1 h.2)).Spacer, L.carrier = σ := by
  rw [sideList_of p h]
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨L, hL⟩ => ⟨(p.overFlag _).spacerEquiv L, by simp [hL]⟩⟩

lemma exists_of_mem_sideList {l : ℕ} {K : Finset B} {σ : Finset E} (hσ : σ ∈ p.sideList l K) :
    ∃ h : IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1,
      ∃ L : (p.overFlag (flagOf h.1 h.2)).Spacer, L.carrier = σ := by
  by_cases h : IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1
  · exact ⟨h, (mem_sideList p h).1 hσ⟩
  · simp [sideList_of_not p h] at hσ

lemma proj_mem_of_mem_sideList [DecidableEq B] {l : ℕ} {K : Finset B} {σ : Finset E}
    (hσ : σ ∈ p.sideList l K)
    {y : E} (hy : y ∈ σ) : p.proj y ∈ K := by
  obtain ⟨h, L, rfl⟩ := p.exists_of_mem_sideList hσ
  obtain ⟨i, hi⟩ := Spacer.proj_mem_carrier hy
  exact (mem_iff_flagOf h.1 h.2).2 ⟨i, hi.symm⟩

lemma image_proj_of_mem_sideList [DecidableEq B] {l : ℕ} {K : Finset B} {σ : Finset E}
    (hσ : σ ∈ p.sideList l K) : σ.image p.proj = K := by
  refine Subset.antisymm (fun b hb => ?_) fun b hb => ?_
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    exact p.proj_mem_of_mem_sideList hσ hy
  · obtain ⟨h, L, rfl⟩ := p.exists_of_mem_sideList hσ
    obtain ⟨i, rfl⟩ := (mem_iff_flagOf h.1 h.2).1 hb
    exact mem_image.2 ⟨_, L.lower_carrier_subset (Section.mem_carrier.2 ⟨i, rfl⟩),
      Section.proj_snd_val _ i⟩

lemma card_of_mem_sideList {l : ℕ} {K : Finset B} {σ : Finset E} (hσ : σ ∈ p.sideList l K) :
    σ.card = l + 2 := by
  obtain ⟨h, L, rfl⟩ := p.exists_of_mem_sideList hσ
  exact L.card_carrier

lemma isChain_of_mem_sideList {l : ℕ} {K : Finset B} {σ : Finset E} (hσ : σ ∈ p.sideList l K) :
    IsChain (· ≤ ·) (σ : Set E) := by
  obtain ⟨h, L, rfl⟩ := p.exists_of_mem_sideList hσ
  exact L.isChain_carrier

lemma nodup_sideList (l : ℕ) (K : Finset B) : (p.sideList l K).Nodup := by
  by_cases h : IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1
  · rw [sideList_of p h]
    exact (List.nodup_finRange _).map
      (Spacer.carrier_injective.comp (p.overFlag _).spacerEquiv.symm.injective)
  · simp [sideList_of_not p h]

/-- **The side list in scaffold order**: its `s`-th entry is the spacer of norm `s`, and the
entries before it are the spacers of smaller norm. -/
lemma sideList_spec {l : ℕ} {K : Finset B} (h : IsChain (· ≤ ·) (K : Set B) ∧ K.card = l + 1) :
    ∀ s (hs : s < (p.sideList l K).length),
      ∃ L : (p.overFlag (flagOf h.1 h.2)).Spacer, (p.sideList l K)[s] = L.carrier ∧
        L.norm = s ∧
        (∀ τ ∈ (p.sideList l K).take s,
          ∃ L' : (p.overFlag (flagOf h.1 h.2)).Spacer, L'.norm < s ∧ L'.carrier = τ) ∧
        ∀ L' : (p.overFlag (flagOf h.1 h.2)).Spacer, L'.norm < s →
          L'.carrier ∈ (p.sideList l K).take s := by
  rw [sideList_of p h]
  intro s hs
  simp only [List.length_map, List.length_finRange] at hs
  refine ⟨(p.overFlag _).spacerEquiv.symm ⟨s, hs⟩, by simp, p.norm_spacerEquiv_symm _,
    fun τ hτ => ?_, fun L' hL' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hτ
    simp only [List.length_map, List.length_finRange, lt_min_iff] at hi
    exact ⟨(p.overFlag _).spacerEquiv.symm ⟨i, hi.2⟩, by rw [p.norm_spacerEquiv_symm]; exact hi.1,
      by simp⟩
  · have hL'N : L'.norm < (p.overFlag (flagOf h.1 h.2)).topSection.norm := by omega
    refine List.mem_take_iff_getElem.2 ⟨L'.norm, by simp [hL', hL'N], ?_⟩
    have : (p.overFlag (flagOf h.1 h.2)).spacerEquiv.symm ⟨L'.norm, hL'N⟩ = L' :=
      (p.overFlag _).spacerEquiv.symm_apply_eq.2 rfl
    simp [this]

end Side

/-! ### Cones on base facets -/

section Cone

variable [DecidableEq B]

/-- The **lower section** over a base facet `K`: the frame-first elements over `insert b₀ K`. -/
def lowerFacet (b₀ : B) (K : Finset B) : Finset E := (insert b₀ K).image p.fminPt

/-- The **upper section** over a base facet `K`: the frame-last elements over `insert b₀ K`. -/
def upperFacet (b₀ : B) (K : Finset B) : Finset E := (insert b₀ K).image p.fmaxPt

/-- **The facet list of a block boundary**: lower sections, side spacers, upper sections. -/
def facetList (l : ℕ) (b₀ : B) (Kl : List (Finset B)) : List (Finset E) :=
  Kl.map (p.lowerFacet b₀) ++ Kl.flatMap (p.sideList l) ++ Kl.map (p.upperFacet b₀)

variable {p}

omit [DecidableEq B] [DecidableEq E] in
lemma leftInverse_fminPt : Function.LeftInverse p.proj p.fminPt := p.proj_fminPt

omit [DecidableEq B] [DecidableEq E] in
lemma leftInverse_fmaxPt : Function.LeftInverse p.proj p.fmaxPt := p.proj_fmaxPt

/-- **Cones shell**: coning a shelling step of the base from `b₀` with a section `φ` gives a
shelling step. -/
lemma shellsAfter_cone {φ : B → E} (hφ : Function.LeftInverse p.proj φ) {b₀ : B} {l : ℕ}
    {l₀ : List (Finset B)} {K : Finset B} (hsh : FCT.Geometry.ShellsAfter (l + 1) l₀ K)
    (hb : b₀ ∉ K) :
    FCT.Geometry.ShellsAfter (l + 2) (l₀.map fun K => (insert b₀ K).image φ)
      ((insert b₀ K).image φ) := by
  intro τ hτ
  obtain ⟨K', hK', rfl⟩ := List.mem_map.1 hτ
  obtain ⟨ρ, hρ, hsub, hcard⟩ := hsh K' hK'
  refine ⟨_, List.mem_map_of_mem hρ, ?_, ?_⟩
  · rw [← image_inter _ _ hφ.injective, ← image_inter _ _ hφ.injective,
      ← insert_inter_distrib, ← insert_inter_distrib]
    exact image_subset_image (insert_subset_insert _ hsub)
  · rw [← image_inter _ _ hφ.injective, ← insert_inter_distrib,
      card_image_of_injective _ hφ.injective,
      card_insert_of_notMem fun h => hb (mem_inter.1 h).2]
    omega

lemma isChain_cone {φ : B → E} (hφ : Monotone φ) {b₀ : B} (hb₀ : ∀ b, b₀ ≤ b)
    {K : Finset B} (hK : IsChain (· ≤ ·) (K : Set B)) :
    IsChain (· ≤ ·) (((insert b₀ K).image φ : Finset E) : Set E) := by
  rw [coe_image, coe_insert]
  exact hφ.isChain_image (hK.insert fun b _ _ => Or.inl (hb₀ b))

lemma card_cone {φ : B → E} (hφ : Function.LeftInverse p.proj φ) {b₀ : B} {K : Finset B}
    (hb : b₀ ∉ K) : ((insert b₀ K).image φ).card = K.card + 1 := by
  rw [card_image_of_injective _ hφ.injective, card_insert_of_notMem hb]

lemma image_proj_cone {φ : B → E} (hφ : Function.LeftInverse p.proj φ) (b₀ : B)
    (K : Finset B) : ((insert b₀ K).image φ).image p.proj = insert b₀ K := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := insert b₀ K)]
  exact image_congr fun b _ => hφ b

end Cone

/-! ### The initial fibre -/

section Initial

variable {p}

omit [DecidableEq E] in
lemma proj_le_of_initial {e₀ : E} (he₀ : ∀ y, e₀ ≤ y) (b : B) : p.proj e₀ ≤ b := by
  obtain ⟨y, rfl⟩ := p.proj_surjective b
  exact p.proj.monotone (he₀ y)

omit [DecidableEq E] in
lemma dim_fminPt (hc : ∀ b, (p.fibre b).IsClosed) (b : B) : p.dim (p.fminPt b) = 0 :=
  (p.dim_coe_fibre _).trans ((OneTrussStr.isClosed_iff _).1 (hc b)).1

omit [DecidableEq E] in
lemma dim_fmaxPt (hc : ∀ b, (p.fibre b).IsClosed) (b : B) : p.dim (p.fmaxPt b) = 0 :=
  (p.dim_coe_fibre _).trans ((OneTrussStr.isClosed_iff _).1 (hc b)).2

omit [DecidableEq E] in
/-- Over the initial point, a regular initial element lies frame-strictly between the frame
ends. -/
lemma fLT_fmin_fmax (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (hd : p.dim e₀ = 1) :
    (p.fibre (p.proj e₀)).FLT (p.fibre _).fmin ⟨e₀, rfl⟩ ∧
      (p.fibre (p.proj e₀)).FLT ⟨e₀, rfl⟩ (p.fibre _).fmax := by
  set X := p.fibre (p.proj e₀)
  have ha : X.dim ⟨e₀, rfl⟩ = 1 := (p.dim_coe_fibre ⟨e₀, rfl⟩).symm.trans hd
  have h1 : X.fmin ≠ ⟨e₀, rfl⟩ := fun h => by
    have := ((OneTrussStr.isClosed_iff X).1 (hc _)).1
    rw [h, ha] at this
    exact absurd this (by decide)
  have h2 : X.fmax ≠ ⟨e₀, rfl⟩ := fun h => by
    have := ((OneTrussStr.isClosed_iff X).1 (hc _)).2
    rw [h, ha] at this
    exact absurd this (by decide)
  exact ⟨lt_of_le_of_ne (α := X.Fr) (X.fmin_fLE _) h1,
    lt_of_le_of_ne (α := X.Fr) (X.fLE_fmax _) (Ne.symm h2)⟩

omit [DecidableEq E] in
lemma fminPt_ne_fmaxPt (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (hd : p.dim e₀ = 1) :
    p.fminPt (p.proj e₀) ≠ p.fmaxPt (p.proj e₀) := by
  intro h
  have h' : (p.fibre (p.proj e₀)).fmin = (p.fibre (p.proj e₀)).fmax := Subtype.ext h
  obtain ⟨h1, h2⟩ := fLT_fmin_fmax hc hd
  rw [h'] at h1
  exact lt_asymm (α := (p.fibre (p.proj e₀)).Fr) h1 h2

omit [DecidableEq E] in
lemma fminPt_ne (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (hd : p.dim e₀ = 1) (b : B) :
    p.fminPt b ≠ e₀ := fun h => by
  have := dim_fminPt hc b
  rw [h, hd] at this
  exact absurd this (by decide)

omit [DecidableEq E] in
lemma fmaxPt_ne (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (hd : p.dim e₀ = 1) (b : B) :
    p.fmaxPt b ≠ e₀ := fun h => by
  have := dim_fmaxPt hc b
  rw [h, hd] at this
  exact absurd this (by decide)

omit [DecidableEq E] in
/-- **The initial fibre**: the strict faces of a regular initial element over its own base point
are the two frame ends of its fibre. -/
lemma eq_ends (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (he₀ : ∀ y, e₀ ≤ y) (hd : p.dim e₀ = 1)
    {y : E} (hy : e₀ < y) (hp : p.proj y = p.proj e₀) :
    y = p.fminPt (p.proj e₀) ∨ y = p.fmaxPt (p.proj e₀) := by
  set X := p.fibre (p.proj e₀)
  set a : {e : E // p.proj e = p.proj e₀} := ⟨e₀, rfl⟩
  have ha : X.dim a = 1 := (p.dim_coe_fibre a).symm.trans hd
  obtain ⟨c, c', hca, hac', -⟩ := OneTrussStr.exists_neighbours (hc (p.proj e₀)) ha
  have key (t : {e : E // p.proj e = p.proj e₀}) (ht : a < t) : t = c ∨ t = c' := by
    rcases (X.lt_or_gt_iff_fAdj a t).1 (Or.inl ht) with h | h
    · exact Or.inr (CovBy.unique_right (α := X.Fr) hac' h).symm
    · exact Or.inl (CovBy.unique_left (α := X.Fr) hca h).symm
  have hlt (t : {e : E // p.proj e = p.proj e₀}) (ht : t ≠ a) : a < t :=
    lt_of_le_of_ne (he₀ t.1) (Ne.symm ht)
  obtain ⟨hmin, hmax⟩ := fLT_fmin_fmax hc hd
  have hmin' : X.fmin = c := by
    rcases key _ (hlt _ (ne_of_lt (α := X.Fr) hmin)) with h | h
    · exact h
    · exfalso
      rw [← h] at hac'
      exact (X.not_fLT_of_fLE (X.fmin_fLE a)) (X.fLT_of_fCov hac')
  have hmax' : X.fmax = c' := by
    rcases key _ (hlt _ (ne_of_lt (α := X.Fr) hmax).symm) with h | h
    · exfalso
      rw [← h] at hca
      exact (X.not_fLT_of_fLE (X.fLE_fmax a)) (X.fLT_of_fCov hca)
    · exact h
  rcases key ⟨y, hp⟩ hy with h | h
  · left
    exact congrArg Subtype.val (h.trans hmin'.symm)
  · right
    exact congrArg Subtype.val (h.trans hmax'.symm)

end Initial

/-! ### Intersections with spacers -/

section Inter

variable [DecidableEq B] {p}

/-- A lower section meets a spacer inside its lower boundary section. -/
lemma lowerFacet_inter_subset {l : ℕ} {G : Fin (l + 1) ↪o B} (b₀ : B) (K' : Finset B)
    (S : (p.overFlag G).Spacer) : p.lowerFacet b₀ K' ∩ S.carrier ⊆ S.lower.carrier := by
  intro y hy
  obtain ⟨hyA, hyS⟩ := mem_inter.1 hy
  obtain ⟨i, hi⟩ := Spacer.proj_mem_carrier hyS
  refine S.mem_lower_of_eq_fmin hyS hi ?_
  have := (eq_of_mem_image leftInverse_fminPt hyA).1
  rw [hi] at this
  exact this

lemma carrier_botSection_eq {K : Finset B} (hK : IsChain (· ≤ ·) (K : Set B)) {l : ℕ}
    (hc : K.card = l + 1) :
    (p.overFlag (flagOf hK hc)).botSection.carrier = K.image p.fminPt := by
  rw [carrier_botSection]
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (mem_iff_flagOf hK hc).2 ⟨i, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_iff_flagOf hK hc).1 hb
    exact ⟨i, rfl⟩

lemma carrier_topSection_eq {K : Finset B} (hK : IsChain (· ≤ ·) (K : Set B)) {l : ℕ}
    (hc : K.card = l + 1) :
    (p.overFlag (flagOf hK hc)).topSection.carrier = K.image p.fmaxPt := by
  rw [carrier_topSection]
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (mem_iff_flagOf hK hc).2 ⟨i, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_iff_flagOf hK hc).1 hb
    exact ⟨i, rfl⟩

/-- **The ridge cut out below a spacer**: the lower boundary section of a spacer is its
intersection with the lower section (norm `0`) or with the spacer of norm one less. -/
lemma exists_inter_eq_lower {K : Finset B} (hK : IsChain (· ≤ ·) (K : Set B)) {l : ℕ}
    (hc : K.card = l + 1) (b₀ : B) (S : (p.overFlag (flagOf hK hc)).Spacer) :
    (S.norm = 0 ∧ p.lowerFacet b₀ K ∩ S.carrier = S.lower.carrier) ∨
      ∃ S' : (p.overFlag (flagOf hK hc)).Spacer, S'.norm < S.norm ∧
        S'.carrier ∩ S.carrier = S.lower.carrier := by
  by_cases h0 : S.norm = 0
  · refine Or.inl ⟨h0, Subset.antisymm (lowerFacet_inter_subset b₀ K S) fun y hy => ?_⟩
    have hbot : S.lower = (p.overFlag _).botSection := Section.eq_botSection_of_norm_eq_zero h0
    refine mem_inter.2 ⟨?_, S.lower_carrier_subset hy⟩
    rw [hbot, carrier_botSection_eq] at hy
    exact image_subset_image (subset_insert _ _) hy
  · right
    have hS : S.norm < (p.overFlag (flagOf hK hc)).topSection.norm :=
      ((p.overFlag _).spacerEquiv S).2
    set S' := (p.overFlag (flagOf hK hc)).spacerEquiv.symm ⟨S.norm - 1, by omega⟩
    have hS' : S'.norm = S.norm - 1 := p.norm_spacerEquiv_symm _
    have hup : S'.upper = S.lower := Section.norm_injective (by
      rw [Spacer.norm_upper]
      show S'.norm + 1 = S.norm
      omega)
    refine ⟨S', by omega, Subset.antisymm (Spacer.inter_subset_lower (by omega)) fun y hy => ?_⟩
    exact mem_inter.2 ⟨S'.upper_carrier_subset (hup ▸ hy), S.lower_carrier_subset hy⟩

/-- **The ridge cut out below an upper section**: the top section over `K` is the intersection
of the upper section with the last spacer, or with the lower section when there is none. -/
lemma exists_inter_eq_top (hc' : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (hd : p.dim e₀ = 1)
    {K : Finset B} (hK : IsChain (· ≤ ·) (K : Set B)) {l : ℕ} (hc : K.card = l + 1) :
    (∃ S : (p.overFlag (flagOf hK hc)).Spacer,
      S.carrier ∩ p.upperFacet (p.proj e₀) K = K.image p.fmaxPt) ∨
      p.lowerFacet (p.proj e₀) K ∩ p.upperFacet (p.proj e₀) K = K.image p.fmaxPt := by
  by_cases hN : (p.overFlag (flagOf hK hc)).topSection.norm = 0
  · right
    have htb : (p.overFlag (flagOf hK hc)).topSection = (p.overFlag _).botSection :=
      Section.eq_botSection_of_norm_eq_zero hN
    have hcar := carrier_topSection_eq (p := p) hK hc
    rw [htb, carrier_botSection_eq] at hcar
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨hyA, hyC⟩ := mem_inter.1 hy
      obtain ⟨h1, hb1⟩ := eq_of_mem_image leftInverse_fminPt hyA
      obtain ⟨h2, hb2⟩ := eq_of_mem_image leftInverse_fmaxPt hyC
      rcases mem_insert.1 hb2 with hb | hb
      · exact absurd (h1.symm.trans h2) (by rw [hb]; exact fminPt_ne_fmaxPt hc' hd)
      · rw [h2]
        exact mem_image_of_mem _ hb
    · refine mem_inter.2 ⟨?_, image_subset_image (subset_insert _ _) hy⟩
      rw [← hcar] at hy
      exact image_subset_image (subset_insert _ _) hy
  · left
    set S := (p.overFlag (flagOf hK hc)).spacerEquiv.symm
      ⟨(p.overFlag (flagOf hK hc)).topSection.norm - 1, by omega⟩
    have hS : S.norm = (p.overFlag (flagOf hK hc)).topSection.norm - 1 :=
      p.norm_spacerEquiv_symm _
    have hup : S.upper = (p.overFlag (flagOf hK hc)).topSection := Section.norm_injective (by
      rw [Spacer.norm_upper]
      show S.norm + 1 = _
      omega)
    refine ⟨S, Subset.antisymm (fun y hy => ?_) fun y hy => ?_⟩
    · obtain ⟨hyS, hyC⟩ := mem_inter.1 hy
      obtain ⟨i, hi⟩ := Spacer.proj_mem_carrier hyS
      have h2 := (eq_of_mem_image leftInverse_fmaxPt hyC).1
      rw [hi] at h2
      have := S.mem_upper_of_eq_fmax hyS hi h2
      rwa [hup, carrier_topSection_eq] at this
    · refine mem_inter.2 ⟨?_, image_subset_image (subset_insert _ _) hy⟩
      rw [← carrier_topSection_eq (p := p) hK hc, ← hup] at hy
      exact S.upper_carrier_subset hy

/-- **The ridge cut out by a spacer over a neighbouring facet.**  If the base facet `ρ₀` meets
`K` in `K` minus a point `b` which is not the doubled point of the spacer `S` over `K`, then the
part of `S` away from `b` fills to a spacer over `ρ₀`, which meets `S` exactly in that part. -/
lemma exists_side_inter (hc' : ∀ b, (p.fibre b).IsClosed) {K ρ₀ : Finset B}
    (hK : IsChain (· ≤ ·) (K : Set B)) {l : ℕ} (hc : K.card = l + 1)
    (hρ : IsChain (· ≤ ·) (ρ₀ : Set B)) (hρc : ρ₀.card = l + 1)
    (S : (p.overFlag (flagOf hK hc)).Spacer) {b : B} (hb : b ∈ K) (hbρ : b ∉ ρ₀)
    (hsub : K.erase b ⊆ ρ₀) (hbj : b ≠ flagOf hK hc S.j) :
    ∃ M ∈ p.sideList l ρ₀, M ∩ S.carrier = S.carrier.filter (fun y => p.proj y ≠ b) ∧
      (S.carrier.filter (fun y => p.proj y ≠ b)).card = l + 1 := by
  set R := S.carrier.filter (fun y => p.proj y ≠ b)
  have hRS : R ⊆ S.carrier := filter_subset _ _
  have hRρ : ∀ y ∈ R, p.proj y ∈ ρ₀ := by
    intro y hy
    obtain ⟨hyS, hyb⟩ := mem_filter.1 hy
    obtain ⟨i, hi⟩ := Spacer.proj_mem_carrier hyS
    refine hsub (mem_erase.2 ⟨hyb, ?_⟩)
    rw [hi]
    exact (mem_iff_flagOf hK hc).2 ⟨i, rfl⟩
  have hRc : IsChain (· ≤ ·) (R : Set E) := S.isChain_carrier.mono (by exact_mod_cast hRS)
  obtain ⟨M, hRM, hM, hMρ, hMcov⟩ := p.exists_isChain_image_eq hρ hRc hRρ
  have himg : M.image p.proj = ρ₀ := Subset.antisymm
    (fun c hc => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hc; exact hMρ y hy)
    (fun c hc => by obtain ⟨y, hy, hyc⟩ := hMcov c hc; exact mem_image.2 ⟨y, hy, hyc⟩)
  -- the two elements of `S` over the doubled point lie in `R`
  have hlo : (S.lower.val S.j).1.2 ∈ R := mem_filter.2 ⟨S.lower_carrier_subset
    (Section.mem_carrier.2 ⟨_, rfl⟩), by rw [Section.proj_snd_val]; exact Ne.symm hbj⟩
  have hhi : (S.upper.val S.j).1.2 ∈ R := mem_filter.2 ⟨S.upper_carrier_subset
    (Section.mem_carrier.2 ⟨_, rfl⟩), by rw [Section.proj_snd_val]; exact Ne.symm hbj⟩
  have hne : (S.lower.val S.j).1.2 ≠ (S.upper.val S.j).1.2 := fun h =>
    S.lower_val_ne_upper_val (flag_ext h)
  have hninj : ¬ Set.InjOn p.proj (M : Set E) := fun hinj =>
    hne (hinj (hRM hlo) (hRM hhi) (by rw [Section.proj_snd_val, Section.proj_snd_val]))
  have hlt : (M.image p.proj).card < M.card :=
    lt_of_le_of_ne card_image_le fun h => hninj (card_image_iff.1 h)
  have hle := p.card_le_of_isChain hc' hM
  rw [himg, hρc] at hle hlt
  have hMc : M.card = l + 2 := by omega
  have hGimg : ∀ y ∈ M, ∃ i, p.proj y = flagOf hρ hρc i := fun y hy => by
    obtain ⟨i, hi⟩ := (mem_iff_flagOf hρ hρc).1 (hMρ y hy)
    exact ⟨i, hi.symm⟩
  have hGsurj : ∀ i, ∃ y ∈ M, p.proj y = flagOf hρ hρc i := fun i =>
    hMcov _ ((mem_iff_flagOf hρ hρc).2 ⟨i, rfl⟩)
  obtain ⟨L, hL⟩ := p.exists_spacer_carrier_eq hM hMc hGimg hGsurj
  have hMS : M ∩ S.carrier = R := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => mem_inter.2 ⟨hRM hy, hRS hy⟩
    obtain ⟨hyM, hyS⟩ := mem_inter.1 hy
    exact mem_filter.2 ⟨hyS, fun h => hbρ (h ▸ hMρ y hyM)⟩
  refine ⟨M, (p.mem_sideList ⟨hρ, hρc⟩).2 ⟨L, hL⟩, hMS, ?_⟩
  -- exactly one element of `S` lies over `b`
  obtain ⟨i, rfl⟩ := (mem_iff_flagOf hK hc).1 hb
  have hij : i ≠ S.j := fun h => hbj (by rw [h])
  have hone : (S.carrier.filter fun y => ¬ p.proj y ≠ flagOf hK hc i).card = 1 := by
    refine card_eq_one.2 ⟨(S.lower.val i).1.2, ?_⟩
    ext y
    simp only [mem_filter, not_not, mem_singleton]
    constructor
    · rintro ⟨hyS, hyi⟩
      exact Section.eq_of_mem_carrier (S.mem_lower_of_ne hyS hyi hij).1 hyi
    · rintro rfl
      exact ⟨S.lower_carrier_subset (Section.mem_carrier.2 ⟨_, rfl⟩), Section.proj_snd_val _ _⟩
  have := card_filter_add_card_filter_not (s := S.carrier) (fun y => p.proj y ≠ flagOf hK hc i)
  rw [hone, S.card_carrier] at this
  exact (by omega : (S.carrier.filter fun y => p.proj y ≠ flagOf hK hc i).card = l + 1)

end Inter

/-! ### The step -/

section Step

open FCT.Geometry

variable [DecidableEq B] {p}

omit [DecidableEq E] in
lemma notMem_of_facet {e₀ : E} {c : ℕ} {Kl : List (Finset B)}
    (hK : IsFacetList (Set.Ioi (p.proj e₀)) c Kl) {K : Finset B} (hK' : K ∈ Kl) :
    p.proj e₀ ∉ K := fun h => lt_irrefl _ (hK.subset K hK' h)

/-- **Coverage** (DD Lemma 3.27, purity step): every chain of the boundary of the block lies in a
lower section, a side spacer or an upper section. -/
theorem cover_facetList (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (he₀ : ∀ y, e₀ ≤ y)
    (hd : p.dim e₀ = 1) {l : ℕ} {Kl : List (Finset B)}
    (hK : IsFacetList (Set.Ioi (p.proj e₀)) (l + 1) Kl) (τ : Finset E)
    (hτ : IsChain (· ≤ ·) (τ : Set E)) (hτS : (τ : Set E) ⊆ Set.Ioi e₀) :
    ∃ σ ∈ p.facetList l (p.proj e₀) Kl, τ ⊆ σ := by
  have hb₀ := proj_le_of_initial (p := p) he₀
  have hbase : ∀ Q : Finset B, IsChain (· ≤ ·) (Q : Set B) → (∀ b ∈ Q, b ≠ p.proj e₀) →
      ∃ K ∈ Kl, Q ⊆ K := fun Q hQ hQ0 =>
    hK.cover Q hQ fun b hb => lt_of_le_of_ne (hb₀ b) (Ne.symm (hQ0 b hb))
  have hτimg : IsChain (· ≤ ·) ((τ.image p.proj : Finset B) : Set B) := by
    rw [coe_image]
    exact p.proj.monotone.isChain_image hτ
  -- an end of the initial fibre in `τ` lies below all of `τ`
  have hend : ∀ m ∈ τ, p.proj m = p.proj e₀ → ∀ y ∈ τ, m ≤ y := by
    intro m hm hmb y hy
    rcases eq_or_ne m y with rfl | hne
    · exact le_rfl
    rcases hτ hm hy hne with h | h
    · exact h
    · exfalso
      have hlt : y < m := lt_of_le_of_ne h hne.symm
      have hpy : p.proj y = p.proj e₀ := le_antisymm (hmb ▸ p.proj.monotone h) (hb₀ _)
      have h1 := (p.dim_of_lt_of_proj_eq hlt (hpy.trans hmb.symm)).1
      have h2 := (p.dim_of_lt_of_proj_eq (hτS hy) hpy.symm).2
      rw [h1] at h2
      exact absurd h2 (by decide)
  -- chains along a section lie in a cone
  have hcone : ∀ φ : B → E, Function.LeftInverse p.proj φ → (∀ y ∈ τ, y = φ (p.proj y)) →
      ∃ K ∈ Kl, τ ⊆ (insert (p.proj e₀) K).image φ := by
    intro φ hφ hτφ
    obtain ⟨K, hK', hQK⟩ := hbase ((τ.image p.proj).erase (p.proj e₀))
      (hτimg.mono (by rw [coe_erase]; exact Set.sdiff_subset)) fun b hb => (mem_erase.1 hb).1
    refine ⟨K, hK', fun y hy => ?_⟩
    rw [hτφ y hy]
    refine mem_image_of_mem φ ?_
    by_cases h : p.proj y = p.proj e₀
    · rw [h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hQK (mem_erase.2 ⟨h, mem_image_of_mem _ hy⟩))
  by_cases hmin : p.fminPt (p.proj e₀) ∈ τ
  · obtain ⟨K, hK', hsub⟩ := hcone _ leftInverse_fminPt fun y hy => by
      have hle := hend _ hmin (p.proj_fminPt _) y hy
      exact (existsUnique_up hc (dim_fminPt hc _) (p.proj.monotone hle)).unique ⟨rfl, hle⟩
        ⟨p.proj_fminPt _, p.fminPt_mono (hb₀ _)⟩
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hK')), hsub⟩
  by_cases hmax : p.fmaxPt (p.proj e₀) ∈ τ
  · obtain ⟨K, hK', hsub⟩ := hcone _ leftInverse_fmaxPt fun y hy =>
      eq_fmax_of_fmax_le hc (hend _ hmax (p.proj_fmaxPt _) y hy)
    exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hK'), hsub⟩
  -- no element over the initial point: fill over a base facet
  have hne : ∀ y ∈ τ, p.proj y ≠ p.proj e₀ := fun y hy h => by
    rcases eq_ends hc he₀ hd (hτS hy) h with rfl | rfl
    exacts [hmin hy, hmax hy]
  obtain ⟨K, hK', hτK⟩ := hbase (τ.image p.proj) hτimg fun b hb => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    exact hne y hy
  have hKc := hK.isChain K hK'
  have hKcard := hK.card K hK'
  obtain ⟨M, hτM, hM, hMK, hMcov⟩ :=
    p.exists_isChain_image_eq hKc hτ fun y hy => hτK (mem_image_of_mem _ hy)
  have himg : M.image p.proj = K := Subset.antisymm
    (fun b hb => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hb; exact hMK y hy)
    (fun b hb => by obtain ⟨y, hy, hyb⟩ := hMcov b hb; exact mem_image.2 ⟨y, hy, hyb⟩)
  have hle := p.card_le_of_isChain hc hM
  have hge : (M.image p.proj).card ≤ M.card := card_image_le
  rw [himg, hKcard] at hle hge
  have hGimg : ∀ y ∈ M, ∃ i, p.proj y = flagOf hKc hKcard i := fun y hy => by
    obtain ⟨i, hi⟩ := (mem_iff_flagOf hKc hKcard).1 (hMK y hy)
    exact ⟨i, hi.symm⟩
  have hGsurj : ∀ i, ∃ y ∈ M, p.proj y = flagOf hKc hKcard i := fun i =>
    hMcov _ ((mem_iff_flagOf hKc hKcard).2 ⟨i, rfl⟩)
  have hSmem : ∀ L : (p.overFlag (flagOf hKc hKcard)).Spacer,
      L.carrier ∈ p.facetList l (p.proj e₀) Kl := fun L =>
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨K, hK', (p.mem_sideList ⟨hKc, hKcard⟩).2 ⟨L, rfl⟩⟩))
  rcases (by omega : M.card = l + 1 ∨ M.card = l + 2) with h1 | h2
  · obtain ⟨K', hK'M⟩ := p.exists_section_carrier_eq hM h1 hGimg hGsurj
    by_cases htop : K' = (p.overFlag (flagOf hKc hKcard)).topSection
    · refine ⟨p.upperFacet (p.proj e₀) K, List.mem_append_right _ (List.mem_map_of_mem hK'),
        hτM.trans ?_⟩
      rw [← hK'M, htop, carrier_topSection_eq]
      exact image_subset_image (subset_insert _ _)
    · obtain ⟨K'', hs⟩ := K'.exists_isSucc htop
      obtain ⟨L, hL⟩ := Spacer.exists_lower_eq hs
      refine ⟨L.carrier, hSmem L, hτM.trans ?_⟩
      rw [← hK'M, ← hL]
      exact L.lower_carrier_subset
  · obtain ⟨L, hL⟩ := p.exists_spacer_carrier_eq hM h2 hGimg hGsurj
    exact ⟨L.carrier, hSmem L, hL ▸ hτM⟩

lemma injOn_cone {φ : B → E} (hφ : Function.LeftInverse p.proj φ) {e₀ : E} {c : ℕ}
    {Kl : List (Finset B)} (hK : IsFacetList (Set.Ioi (p.proj e₀)) c Kl) :
    ∀ K ∈ Kl, ∀ K' ∈ Kl, (insert (p.proj e₀) K).image φ = (insert (p.proj e₀) K').image φ →
      K = K' := by
  intro K hK' K' hK'' h
  have := congrArg (Finset.image p.proj) h
  rw [image_proj_cone hφ, image_proj_cone hφ] at this
  rw [← erase_insert (notMem_of_facet hK hK'), this, erase_insert (notMem_of_facet hK hK'')]

/-- **The facets are distinct.** -/
theorem nodup_facetList (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (hd : p.dim e₀ = 1) {l : ℕ}
    {Kl : List (Finset B)} (hK : IsFacetList (Set.Ioi (p.proj e₀)) (l + 1) Kl) :
    (p.facetList l (p.proj e₀) Kl).Nodup := by
  have hA := hK.nodup.map_on (injOn_cone leftInverse_fminPt hK)
  have hC := hK.nodup.map_on (injOn_cone leftInverse_fmaxPt hK)
  have hS : (Kl.flatMap (p.sideList l)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun K _ => p.nodup_sideList l K, hK.nodup.imp fun hne => ?_⟩
    intro σ h1 h2
    exact hne ((p.image_proj_of_mem_sideList h1).symm.trans (p.image_proj_of_mem_sideList h2))
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hA, hS, ?_⟩, hC, ?_⟩
  · intro a ha b hb hab
    obtain ⟨K, hK', rfl⟩ := List.mem_map.1 ha
    obtain ⟨K', hK'', hb⟩ := List.mem_flatMap.1 hb
    have : p.fminPt (p.proj e₀) ∈ b := hab ▸ mem_image_of_mem _ (mem_insert_self _ _)
    have := p.proj_mem_of_mem_sideList hb this
    rw [p.proj_fminPt] at this
    exact notMem_of_facet hK hK'' this
  · intro a ha b hb hab
    obtain ⟨K, hK', rfl⟩ := List.mem_map.1 hb
    have hmem : p.fmaxPt (p.proj e₀) ∈ a := hab ▸ mem_image_of_mem _ (mem_insert_self _ _)
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨K', -, rfl⟩ := List.mem_map.1 ha
      have h := eq_of_mem_image leftInverse_fminPt hmem
      rw [p.proj_fmaxPt] at h
      exact fminPt_ne_fmaxPt hc hd h.1.symm
    · obtain ⟨K', hK'', ha⟩ := List.mem_flatMap.1 ha
      have := p.proj_mem_of_mem_sideList ha hmem
      rw [p.proj_fmaxPt] at this
      exact notMem_of_facet hK hK'' this

/-- **The shelling order** (DD Lemma 3.27, shellability step): lower sections, side spacers in scaffold order over
each base facet in turn, then upper sections. -/
theorem isShellingList_facetList (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (hd : p.dim e₀ = 1)
    {l : ℕ} {Kl : List (Finset B)} (hK : IsFacetList (Set.Ioi (p.proj e₀)) (l + 1) Kl) :
    IsShellingList (l + 2) (p.facetList l (p.proj e₀) Kl) := by
  set b₀ := p.proj e₀ with hb₀def
  have hmapTake (f : Finset B → Finset E) (i : ℕ) : (Kl.map f).take i = (Kl.take i).map f :=
    List.map_take.symm
  have hKa (a : ℕ) (ha : a < Kl.length) :
      IsChain (· ≤ ·) (Kl[a] : Set B) ∧ Kl[a].card = l + 1 :=
    ⟨hK.isChain _ (List.getElem_mem ha), hK.card _ (List.getElem_mem ha)⟩
  -- the lower sections
  have hA : IsShellingList (l + 2) (Kl.map (p.lowerFacet b₀)) := by
    intro i hi
    have hi' : i < Kl.length := by simpa using hi
    rw [hmapTake, List.getElem_map]
    exact shellsAfter_cone leftInverse_fminPt (hK.shell i hi')
      (notMem_of_facet hK (List.getElem_mem hi'))
  -- the side spacers
  have hS : ∀ a (ha : a < Kl.length) s (hs : s < (p.sideList l Kl[a]).length),
      ShellsAfter (l + 2) (Kl.map (p.lowerFacet b₀) ++ (Kl.take a).flatMap (p.sideList l) ++
        (p.sideList l Kl[a]).take s) (p.sideList l Kl[a])[s] := by
    intro a ha s hs
    obtain ⟨hKc, hKcard⟩ := hKa a ha
    obtain ⟨S, hSeq, hSn, htake, htake'⟩ := p.sideList_spec ⟨hKc, hKcard⟩ s hs
    rw [hSeq]
    set P := Kl.map (p.lowerFacet b₀) ++ (Kl.take a).flatMap (p.sideList l) ++
      (p.sideList l Kl[a]).take s
    -- the ridge cut out below `S`
    obtain ⟨ρl, hρl, hρlS⟩ : ∃ ρ ∈ P, ρ ∩ S.carrier = S.lower.carrier := by
      rcases exists_inter_eq_lower hKc hKcard b₀ S with ⟨-, h⟩ | ⟨S', hS', h⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.getElem_mem ha))), h⟩
      · exact ⟨_, List.mem_append_right _ (htake' S' (hSn ▸ hS')), h⟩
    have hlow : ∀ τ : Finset E, τ ∩ S.carrier ⊆ S.lower.carrier →
        ∃ ρ ∈ P, τ ∩ S.carrier ⊆ ρ ∩ S.carrier ∧ (ρ ∩ S.carrier).card + 1 = l + 2 :=
      fun τ h => ⟨ρl, hρl, hρlS ▸ h, by rw [hρlS, Section.card_carrier]⟩
    intro τ hτ
    rcases List.mem_append.1 hτ with hτ | hτ
    · rcases List.mem_append.1 hτ with hτ | hτ
      · -- a lower section
        obtain ⟨K', -, rfl⟩ := List.mem_map.1 hτ
        exact hlow _ (lowerFacet_inter_subset b₀ K' S)
      · -- a spacer over an earlier base facet
        obtain ⟨K', hK', hτK'⟩ := List.mem_flatMap.1 hτ
        obtain ⟨ρ₀, hρ₀, hsub, hcard⟩ := hK.shell a ha K' hK'
        have hρ₀mem : ρ₀ ∈ Kl := List.mem_of_mem_take hρ₀
        obtain ⟨b, hbK, hbρ⟩ : ∃ b ∈ Kl[a], b ∉ ρ₀ := by
          by_contra h
          push Not at h
          rw [inter_eq_right.2 h, hKcard] at hcard
          omega
        have hρK : ρ₀ ∩ Kl[a] = Kl[a].erase b := by
          refine eq_of_subset_of_card_le (fun c hc => mem_erase.2
            ⟨fun e => hbρ (e ▸ (mem_inter.1 hc).1), (mem_inter.1 hc).2⟩) ?_
          rw [card_erase_of_mem hbK, hKcard]
          omega
        have hτσ : ∀ y ∈ τ ∩ S.carrier, p.proj y ≠ b ∧ p.proj y ∈ ρ₀ := by
          intro y hy
          obtain ⟨hyτ, hyS⟩ := mem_inter.1 hy
          obtain ⟨i, hi⟩ := Spacer.proj_mem_carrier hyS
          have h1 := p.proj_mem_of_mem_sideList hτK' hyτ
          have h2 : p.proj y ∈ Kl[a] := by rw [hi]; exact (mem_iff_flagOf hKc hKcard).2 ⟨i, rfl⟩
          have := (mem_inter.1 (hsub (mem_inter.2 ⟨h1, h2⟩))).1
          exact ⟨fun e => hbρ (e ▸ this), this⟩
        by_cases hbj : b = flagOf hKc hKcard S.j
        · refine hlow _ fun y hy => ?_
          obtain ⟨i, hi⟩ := Spacer.proj_mem_carrier (mem_inter.1 hy).2
          refine (S.mem_lower_of_ne (mem_inter.1 hy).2 hi fun e => ?_).1
          exact (hτσ y hy).1 (by rw [hi, e, hbj])
        · obtain ⟨M, hM, hMS, hRc⟩ := exists_side_inter hc hKc hKcard (hK.isChain _ hρ₀mem)
            (hK.card _ hρ₀mem) S hbK hbρ (fun c hc => (mem_inter.1 (hρK ▸ hc)).1) hbj
          refine ⟨M, List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨ρ₀, hρ₀, hM⟩)), ?_, by rw [hMS, hRc]⟩
          rw [hMS]
          intro y hy
          exact mem_filter.2 ⟨(mem_inter.1 hy).2, (hτσ y hy).1⟩
    · -- an earlier spacer over the same base facet
      obtain ⟨L', hL', rfl⟩ := htake τ hτ
      exact hlow _ (Spacer.inter_subset_lower (hSn ▸ hL'))
  -- the upper sections
  have hC : ∀ i (hi : i < (Kl.map (p.upperFacet b₀)).length),
      ShellsAfter (l + 2) (Kl.map (p.lowerFacet b₀) ++ Kl.flatMap (p.sideList l) ++
        (Kl.map (p.upperFacet b₀)).take i) (Kl.map (p.upperFacet b₀))[i] := by
    intro i hi
    have hi' : i < Kl.length := by simpa using hi
    obtain ⟨hKc, hKcard⟩ := hKa i hi'
    rw [hmapTake, List.getElem_map]
    refine shellsAfter_append (fun τ hτ => ?_) (shellsAfter_cone leftInverse_fmaxPt
      (hK.shell i hi') (notMem_of_facet hK (List.getElem_mem hi')))
    -- the ridge cut out below the upper section
    obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ ∈ Kl.map (p.lowerFacet b₀) ++ Kl.flatMap (p.sideList l),
        ρ ∩ p.upperFacet b₀ Kl[i] = Kl[i].image p.fmaxPt := by
      rcases exists_inter_eq_top hc hd hKc hKcard with ⟨S, h⟩ | h
      · exact ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hi',
          (p.mem_sideList ⟨hKc, hKcard⟩).2 ⟨S, rfl⟩⟩), h⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi')), h⟩
    refine ⟨ρ, List.mem_append_left _ hρ, ?_, ?_⟩
    · rw [hρC]
      intro y hy
      obtain ⟨hyτ, hyC⟩ := mem_inter.1 hy
      obtain ⟨h1, h2⟩ := eq_of_mem_image leftInverse_fmaxPt hyC
      rcases mem_insert.1 h2 with h | h
      · exfalso
        rw [h] at h1
        rcases List.mem_append.1 hτ with hτ | hτ
        · obtain ⟨K', -, rfl⟩ := List.mem_map.1 hτ
          have h3 := eq_of_mem_image leftInverse_fminPt hyτ
          rw [h] at h3
          exact fminPt_ne_fmaxPt hc hd (h3.1.symm.trans h1)
        · obtain ⟨K', hK', hτK'⟩ := List.mem_flatMap.1 hτ
          have := p.proj_mem_of_mem_sideList hτK' hyτ
          rw [h] at this
          exact notMem_of_facet hK hK' this
      · rw [h1]
        exact mem_image_of_mem _ h
    · rw [hρC, card_image_of_injective _ leftInverse_fmaxPt.injective, hKcard]
  exact isShellingList_append (isShellingList_append hA
    (shellsAfter_flatMap (p.sideList l) Kl _ hS)) hC

/-- **The boundary of a block over a shelled base** (DD Lemma 3.27, purity and shellability steps): for a bundle with
closed fibres and a regular initial element `e₀`, a facet list of the boundary of the base with
`l + 1` vertices per facet gives a facet list of the boundary of `E` with `l + 2`. -/
theorem isFacetList_step (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (he₀ : ∀ y, e₀ ≤ y)
    (hd : p.dim e₀ = 1) {l : ℕ} {Kl : List (Finset B)}
    (hK : IsFacetList (Set.Ioi (p.proj e₀)) (l + 1) Kl) :
    IsFacetList (Set.Ioi e₀) (l + 2) (p.facetList l (p.proj e₀) Kl) := by
  have hb₀ := proj_le_of_initial (p := p) he₀
  have hIoi : ∀ y, y ≠ e₀ → y ∈ Set.Ioi e₀ := fun y hy => lt_of_le_of_ne (he₀ y) (Ne.symm hy)
  have hcone : ∀ φ : B → E, Function.LeftInverse p.proj φ → Monotone φ → φ (p.proj e₀) ≠ e₀ →
      ∀ K ∈ Kl, IsChain (· ≤ ·) (((insert (p.proj e₀) K).image φ : Finset E) : Set E) ∧
        (((insert (p.proj e₀) K).image φ : Finset E) : Set E) ⊆ Set.Ioi e₀ ∧
        ((insert (p.proj e₀) K).image φ).card = l + 2 := by
    intro φ hφ hm hne K hK'
    refine ⟨isChain_cone hm hb₀ (hK.isChain K hK'), fun y hy => hIoi y fun e => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      rcases mem_insert.1 hb with rfl | hb
      · exact hne e
      · have := congrArg p.proj e
        rw [hφ b] at this
        exact notMem_of_facet hK hK' (this ▸ hb)
    · rw [card_cone hφ (notMem_of_facet hK hK'), hK.card K hK']
  have hA := hcone _ leftInverse_fminPt p.fminPt_mono (fminPt_ne hc hd _)
  have hC := hcone _ leftInverse_fmaxPt p.fmaxPt_mono (fmaxPt_ne hc hd _)
  have hmem : ∀ σ ∈ p.facetList l (p.proj e₀) Kl,
      IsChain (· ≤ ·) (σ : Set E) ∧ (σ : Set E) ⊆ Set.Ioi e₀ ∧ σ.card = l + 2 := by
    intro σ hσ
    rcases List.mem_append.1 hσ with hσ | hσ
    · rcases List.mem_append.1 hσ with hσ | hσ
      · obtain ⟨K, hK', rfl⟩ := List.mem_map.1 hσ
        exact hA K hK'
      · obtain ⟨K, hK', hσK⟩ := List.mem_flatMap.1 hσ
        refine ⟨p.isChain_of_mem_sideList hσK, fun y hy => hIoi y fun e => ?_,
          p.card_of_mem_sideList hσK⟩
        have := p.proj_mem_of_mem_sideList hσK hy
        rw [e] at this
        exact notMem_of_facet hK hK' this
    · obtain ⟨K, hK', rfl⟩ := List.mem_map.1 hσ
      exact hC K hK'
  exact ⟨nodup_facetList hc hd hK, fun σ hσ => (hmem σ hσ).1, fun σ hσ => (hmem σ hσ).2.1,
    fun σ hσ => (hmem σ hσ).2.2, cover_facetList hc he₀ hd hK,
    isShellingList_facetList hc hd hK⟩

/-- **The boundary of a block over a point** (the case of an empty base boundary): with a regular
initial element over a base point with no strict faces, the boundary of `E` is the two frame
ends of the initial fibre. -/
theorem isFacetList_step_zero (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (he₀ : ∀ y, e₀ ≤ y)
    (hd : p.dim e₀ = 1) {Kl : List (Finset B)} (hK : IsFacetList (Set.Ioi (p.proj e₀)) 0 Kl) :
    IsFacetList (Set.Ioi e₀) 1 [{p.fminPt (p.proj e₀)}, {p.fmaxPt (p.proj e₀)}] := by
  have hb₀ := proj_le_of_initial (p := p) he₀
  have hne := fminPt_ne_fmaxPt hc hd
  -- the base has no strict faces
  have hbase : ∀ y, e₀ < y → p.proj y = p.proj e₀ := by
    intro y _
    by_contra h
    have hlt : p.proj e₀ < p.proj y := lt_of_le_of_ne (hb₀ _) (Ne.symm h)
    obtain ⟨σ, hσ, hsub⟩ := hK.cover {p.proj y} (by simp) (by simpa using hlt)
    have := hK.card σ hσ
    rw [card_eq_zero] at this
    rw [this] at hsub
    exact absurd (hsub (mem_singleton_self _)) (notMem_empty _)
  have hends : ∀ y, e₀ < y → y = p.fminPt (p.proj e₀) ∨ y = p.fmaxPt (p.proj e₀) :=
    fun y hy => eq_ends hc he₀ hd hy (hbase y hy)
  -- the two ends are incomparable
  have hinc : ¬ p.fminPt (p.proj e₀) ≤ p.fmaxPt (p.proj e₀) ∧
      ¬ p.fmaxPt (p.proj e₀) ≤ p.fminPt (p.proj e₀) := by
    constructor <;> intro h
    · have := (p.dim_of_lt_of_proj_eq (lt_of_le_of_ne h hne) (by simp)).1
      rw [dim_fminPt hc] at this
      exact absurd this (by decide)
    · have := (p.dim_of_lt_of_proj_eq (lt_of_le_of_ne h (Ne.symm hne)) (by simp)).1
      rw [dim_fmaxPt hc] at this
      exact absurd this (by decide)
  have hIoi : ∀ y, y ≠ e₀ → y ∈ Set.Ioi e₀ := fun y hy => lt_of_le_of_ne (he₀ y) (Ne.symm hy)
  refine ⟨by simpa using hne, by simp, ?_, by simp, ?_, ?_⟩
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · simpa using hIoi _ (fminPt_ne hc hd _)
    · simpa using hIoi _ (fmaxPt_ne hc hd _)
  · intro τ hτ hτS
    by_cases hm : p.fminPt (p.proj e₀) ∈ τ
    · refine ⟨_, List.mem_cons_self, fun y hy => ?_⟩
      rcases hends y (hτS hy) with rfl | rfl
      · exact mem_singleton_self _
      · exfalso
        rcases hτ hm hy hne with h | h
        exacts [hinc.1 h, hinc.2 h]
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun y hy => ?_⟩
      rcases hends y (hτS hy) with rfl | rfl
      · exact absurd hy hm
      · exact mem_singleton_self _
  · rw [show [({p.fminPt (p.proj e₀)} : Finset E), {p.fmaxPt (p.proj e₀)}] =
      [{p.fminPt (p.proj e₀)}] ++ [{p.fmaxPt (p.proj e₀)}] from rfl]
    refine isShellingList_append (isShellingList_singleton _ _) fun i hi τ hτ => ?_
    obtain rfl : i = 0 := by simpa using hi
    simp only [List.take_zero, List.append_nil, List.mem_singleton] at hτ
    subst hτ
    refine ⟨_, List.mem_append_left _ List.mem_cons_self, subset_rfl, ?_⟩
    simp [hne]

omit [DecidableEq B] [DecidableEq E] in
/-- **A singular initial element**: the bundle is an isomorphism of total posets. -/
theorem bijective_proj_of_sing (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (he₀ : ∀ y, e₀ ≤ y)
    (hd : p.dim e₀ = 0) : Function.Bijective p.proj := by
  refine ⟨fun y y' h => ?_, p.proj_surjective⟩
  exact p.eq_of_sing_lift hd (dim_eq_zero_of_le hc hd (he₀ y)) (dim_eq_zero_of_le hc hd (he₀ y'))
    h (he₀ y) (he₀ y')

omit [DecidableEq B] in
/-- The projection of a bundle with closed fibres and a singular initial element, as an order
isomorphism. -/
noncomputable def projIsoOfSing (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E} (he₀ : ∀ y, e₀ ≤ y)
    (hd : p.dim e₀ = 0) : E ≃o B where
  toEquiv := Equiv.ofBijective _ (bijective_proj_of_sing hc he₀ hd)
  map_rel_iff' {y y'} := by
    refine ⟨fun h => ?_, fun h => p.proj.monotone h⟩
    obtain ⟨z, hz, hyz⟩ := p.exists_lift_out y h
    rwa [(bijective_proj_of_sing hc he₀ hd).1 hz] at hyz

/-- **The boundary of a block with singular initial element** is that of the base. -/
theorem exists_isFacetList_of_sing (hc : ∀ b, (p.fibre b).IsClosed) {e₀ : E}
    (he₀ : ∀ y, e₀ ≤ y) (hd : p.dim e₀ = 0) {c : ℕ} {Kl : List (Finset B)}
    (hK : IsFacetList (Set.Ioi (p.proj e₀)) c Kl) : ∃ L, IsFacetList (Set.Ioi e₀) c L := by
  set e := projIsoOfSing hc he₀ hd
  have h := hK.map_orderIso e.symm
  have : e.symm '' Set.Ioi (p.proj e₀) = Set.Ioi e₀ := by
    rw [OrderIso.image_Ioi]
    congr 1
    exact e.symm_apply_apply e₀
  rw [this] at h
  exact ⟨_, h⟩

end Step

end Bundle

namespace STower

open FCT.Geometry TauCeti.AbstractSimplicialComplex

variable {B : PartOrd.{u}}

/-- **Shellings of block boundaries** (DD Lemma 3.27, purity and shellability steps): in a fibrewise closed tower over
a one-point base, the boundary `Set.Ioi x` of the block of an initial element `x` has a facet list
with `totalDim (dimSig x)` vertices per facet. -/
theorem exists_isFacetList_boundary [Subsingleton B] : {n : ℕ} → {F : PartOrd.{u}} →
    (T : STower B n F) → [DecidableEq F] → T.IsFibClosed → ∀ x : F, (∀ y, x ≤ y) →
    ∃ L : List (Finset F), IsFacetList (Set.Ioi x) (totalDim (T.dimSig x)) L
  | 0, _, base, _, _, x, _ => by
    have : Set.Ioi x = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
      (ne_of_gt hy) (Subsingleton.elim _ _)
    refine ⟨[∅], ?_⟩
    rw [this]
    exact isFacetList_empty
  | _ + 1, _, snoc T p, _, hT, x, hx => by
    classical
    obtain ⟨L₀, hL₀⟩ := exists_isFacetList_boundary T hT.1 (p.proj x)
      (Bundle.proj_le_of_initial hx)
    have hsum : totalDim ((snoc T p).dimSig x) = totalDim (T.dimSig (p.proj x)) + p.dim x := by
      simp [totalDim, Fin.sum_univ_castSucc]
    rw [hsum]
    rcases OneTrussStr.fin2_eq_zero_or_one (p.dim x) with h0 | h1
    · rw [h0]
      exact Bundle.exists_isFacetList_of_sing hT.2 hx h0 hL₀
    · rw [h1]
      rcases hk : totalDim (T.dimSig (p.proj x)) with _ | l
      · rw [hk] at hL₀
        exact ⟨_, Bundle.isFacetList_step_zero hT.2 hx h1 hL₀⟩
      · rw [hk] at hL₀
        exact ⟨_, Bundle.isFacetList_step hT.2 hx h1 hL₀⟩

/-- **The boundary of a block is pure and shellable** (DD Lemma 3.27, purity and shellability steps): for a block of
dimension `d + 1` over a point (a fibrewise closed tower with initial element `x` and
`totalDim (dimSig x) = d + 1`), the order complex of `Set.Ioi x` is pure of dimension `d` and
shellable. -/
theorem isShellable_boundary [Subsingleton B] {n : ℕ} {F : PartOrd.{u}} (T : STower B n F)
    [DecidableEq F] (hT : T.IsFibClosed) {x : F} (hx : ∀ y, x ≤ y) {d : ℕ}
    (hd : totalDim (T.dimSig x) = d + 1) :
    PreAbstractSimplicialComplex.IsPure
        (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex d ∧
      IsShellable (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex d := by
  obtain ⟨L, hL⟩ := exists_isFacetList_boundary T hT x hx
  rw [hd] at hL
  exact hL.isShellable

end STower

end FCT.Truss
