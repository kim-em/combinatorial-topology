module

public import FCT.Coarsening.JoinFamily

/-!
# The join family of 1-meshes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering): Notn 5.2.17 and Lemma 5.2.18
(joined strata are bounded by continuous sections) and the family part of Lemma 5.2.14 (the join
of two 1-mesh bundles over sufficiently nice bases is a family of 1-meshes over the join of the
bases); `docs/ReferenceResults.md` row DD10.

## Main declarations

* `FCT.Mesh.rk`, `FCT.Mesh.nth`: rank in, and enumeration of, a finite set of reals.
* `MeshJoin.jcutAt j b`: the `j`-th join cut over `b`.  Over a stratum of either base it is a cut
  of that family of a fixed index (`IsGen.exists_jcutAt_eq`).
* **`MeshJoin.continuousOn_jcutAt`** (Lemma 5.2.18): each join cut is continuous on each base join
  stratum, when both families are 1-mesh bundles with singular limits over finite,
  boundary-constructible bases, the first of which has no cycles.
* **`MeshJoin.family`**: the join as a family of 1-meshes over `join σ σ'`, and
  **`MeshJoin.tot_family`**: its total stratification is the join height.  With
  `MeshJoin.T_eq_iff` this gives **`MeshJoin.T_eq_iff_family`**: the join of the total
  stratifications is the total stratification of the join family.

## The continuity argument

As in the book, call a point of a base join stratum `R` good when the join cut is continuous at
it within `R`.  Over a stratum `v` of either base meeting `R`, the join cut is a cut of fixed
index, so near a point `b` of the closure of `v` it converges to the extension of that cut, which
lands in a cut of fixed index along the whole stratum of `b` (`IsBundle.extendCut_eq_of_eq`).
By finiteness and frontier-constructibility, being good is therefore constant on base strata of
both families (`IsGen.continuousWithinAt_of_eq`), hence on `R` (saturation).  A stratum of `R`
that is minimal for the closure relation has a neighbourhood meeting `R` only in itself, so its
points are good (`exists_continuousWithinAt`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Relation

namespace FCT.Mesh

/-! ### Ranks in a finite set of reals -/

/-- The rank of `c` in `s`: the number of elements below it. -/
def rk (s : Finset ℝ) (c : ℝ) : ℕ := (s.filter (· < c)).card

lemma rk_lt_rk {s : Finset ℝ} {a c : ℝ} (ha : a ∈ s) (hac : a < c) : rk s a < rk s c :=
  MeshJoin.card_filter_lt_lt ha hac

lemma rk_mono {s : Finset ℝ} {a c : ℝ} (hac : a ≤ c) : rk s a ≤ rk s c :=
  MeshJoin.card_filter_lt_mono hac

lemma rk_lt_card {s : Finset ℝ} {c : ℝ} (hc : c ∈ s) : rk s c < s.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h ↦ by
    have := h hc
    simp at this⟩

lemma eq_of_rk_eq {s : Finset ℝ} {a c : ℝ} (ha : a ∈ s) (hc : c ∈ s) (h : rk s a = rk s c) :
    a = c := by
  rcases lt_trichotomy a c with hac | rfl | hac
  · exact absurd h (rk_lt_rk ha hac).ne
  · rfl
  · exact absurd h (rk_lt_rk hc hac).ne'

lemma exists_rk {s : Finset ℝ} {j : ℕ} (hj : j < s.card) : ∃ c ∈ s, rk s c = j := by
  obtain ⟨c, hc, he⟩ := Finset.surj_on_of_inj_on_of_card_le (t := Finset.range s.card)
    (fun c _ ↦ rk s c) (fun c hc ↦ Finset.mem_range.2 (rk_lt_card hc))
    (fun a c ha hc h ↦ eq_of_rk_eq ha hc h) (by simp) j (Finset.mem_range.2 hj)
  exact ⟨c, hc, he.symm⟩

open Classical in
/-- The `j`-th element of `s`, from below (`0` past the end). -/
def nth (s : Finset ℝ) (j : ℕ) : ℝ := if h : ∃ c ∈ s, rk s c = j then h.choose else 0

lemma nth_spec {s : Finset ℝ} {j : ℕ} (hj : j < s.card) : nth s j ∈ s ∧ rk s (nth s j) = j := by
  have h := exists_rk hj
  unfold nth
  split_ifs
  exact h.choose_spec

lemma nth_eq {s : Finset ℝ} {c : ℝ} (hc : c ∈ s) : nth s (rk s c) = c := by
  have := nth_spec (rk_lt_card hc)
  exact eq_of_rk_eq this.1 hc this.2

lemma nth_lt {s : Finset ℝ} {i j : ℕ} (hij : i < j) (hj : j < s.card) : nth s i < nth s j := by
  have hi := nth_spec (hij.trans hj)
  have hj' := nth_spec hj
  by_contra h
  have := rk_mono (s := s) (not_lt.1 h)
  omega

lemma mem_iff_exists_nth {s : Finset ℝ} {c : ℝ} : c ∈ s ↔ ∃ j < s.card, nth s j = c :=
  ⟨fun hc ↦ ⟨rk s c, rk_lt_card hc, nth_eq hc⟩, fun ⟨_, hj, he⟩ ↦ he ▸ (nth_spec hj).1⟩

/-- The rank of a point among the first elements: counting `nth` below it. -/
lemma card_nth_lt (s : Finset ℝ) (y : ℝ) :
    ((Finset.range s.card).filter fun j ↦ nth s j < y).card = rk s y := by
  classical
  unfold rk
  refine Finset.card_bij (fun j _ ↦ nth s j) (fun j hj ↦ ?_) (fun i hi j hj h ↦ ?_)
    (fun c hc ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨(nth_spec hj.1).1, hj.2⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    rw [← (nth_spec hi.1).2, ← (nth_spec hj.1).2, h]
  · simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
    exact ⟨rk s c, ⟨rk_lt_card hc.1, (nth_eq hc.1).symm ▸ hc.2⟩, nth_eq hc.1⟩

namespace MeshJoin

variable {B : Type*} [TopologicalSpace B] {S S' : Type*} {σ : B → S} {σ' : B → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'}

variable (F F') in
/-- **The `j`-th join cut** over `b` (DD Notn 5.2.17: the fibre bounds of the regular joined
strata are these sections and the realization bounds). -/
def jcutAt (j : ℕ) (b : B) : ℝ := nth (jcut F F' b) j

section Generator

variable {K : Type*} {κ : B → K} {G : MeshFamily κ} (hG : IsGen F F' G)
include hG

/-- **Over a stratum of either base, the `j`-th join cut is a cut of fixed index.** -/
theorem IsGen.exists_jcutAt_eq {b : B} {j : ℕ} (hj : j < (jcut F F' b).card) :
    ∃ i < G.ncut (κ b), ∀ b', κ b' = κ b → j < (jcut F F' b').card →
      jcutAt F F' j b' = G.cut (κ b) i b' := by
  classical
  obtain ⟨hmem, hrk⟩ := nth_spec hj
  obtain ⟨i, hi, hgood, he⟩ := hG.mem_jcut_iff.1 hmem
  refine ⟨i, hi, fun b' hbb' hj' ↦ ?_⟩
  have hi' : i < G.ncut (κ b') := hbb' ▸ hi
  have hmem' : G.cut (κ b) i b' ∈ jcut F F' b' :=
    hG.mem_jcut_iff.2 ⟨i, hi', hbb' ▸ hgood, by rw [hbb']⟩
  have hrk' : rk (jcut F F' b') (G.cut (κ b) i b') = j := by
    rw [← hrk]
    unfold rk
    rw [hG.card_filter_jcut_lt, hG.card_filter_jcut_lt, he, hbb']
    congr 1
    apply Finset.filter_congr
    intro k _
    rw [show G.height b' (G.cut (κ b) i b') = 2 * i + 1 from hbb' ▸ MeshFamily.height_cut hi',
      show G.height b (G.cut (κ b) i b) = 2 * i + 1 from MeshFamily.height_cut hi]
  have := nth_eq hmem'
  rw [hrk'] at this
  exact this

/-- **Being a point of continuity of a join cut is constant on strata of either base**
(the propagation step of DD Lemma 5.2.18). -/
theorem IsGen.continuousWithinAt_of_eq (hB : G.IsBundle) (hL : G.HasSingularLimits)
    (hfin : (range κ).Finite) (hfc : IsBoundaryConstructible κ) {R : Set B} (hR : IsSat κ R)
    {j : ℕ} (hj : ∀ b ∈ R, j < (jcut F F' b).card) {b b' : B} (hb : b ∈ R) (hbb' : κ b' = κ b)
    (hc : ContinuousWithinAt (jcutAt F F' j) R b) :
    ContinuousWithinAt (jcutAt F F' j) R b' := by
  have hb' : b' ∈ R := hR b b' hbb'.symm hb
  have hRU : R = ⋃ v ∈ range κ, R ∩ κ ⁻¹' {v} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_range,
      exists_prop]
    exact ⟨fun hx ↦ ⟨κ x, ⟨x, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  rw [ContinuousWithinAt, hRU, nhdsWithin_biUnion hfin, tendsto_iSup]
  intro v
  rw [tendsto_iSup]
  rintro ⟨a, rfl⟩
  -- the piece over the stratum of `a`
  by_cases ha : a ∈ R
  · have hsub : κ ⁻¹' {κ a} ⊆ R := fun x hx ↦ hR a x (hx : κ x = κ a).symm ha
    rw [inter_eq_right.2 hsub]
    by_cases hcl : b' ∈ closure (κ ⁻¹' {κ a})
    · have hcl' : b ∈ closure (κ ⁻¹' {κ a}) :=
        hfc (κ a) (κ b') ⟨b', hcl, rfl⟩ (show κ b = κ b' from hbb'.symm)
      obtain ⟨i, hi, hfi⟩ := hG.exists_jcutAt_eq (hj a ha)
      have hon : ∀ x ∈ κ ⁻¹' {κ a}, jcutAt F F' j x = G.cut (κ a) i x :=
        fun x hx ↦ hfi x hx (hj x (hsub hx))
      -- the limit at `b` lands on the join cut over the stratum of `b`
      obtain ⟨k, hk, he, htb⟩ := hL.extendCut_eq hi hcl'
      obtain ⟨i₀, hi₀, hf₀⟩ := hG.exists_jcutAt_eq (hj b hb)
      have hNe : NeBot (𝓝[κ ⁻¹' {κ a}] b) := mem_closure_iff_nhdsWithin_neBot.1 hcl'
      have hfb : jcutAt F F' j b = G.cut (κ b) k b :=
        tendsto_nhds_unique (hc.mono_left (nhdsWithin_mono _ hsub))
          (htb.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hon x hx).symm))
      have hik : i₀ = k := G.cut_injective hi₀ hk ((hf₀ b rfl (hj b hb)).symm.trans hfb)
      subst hik
      -- so it lands on the same join cut over `b'`
      have he' := hB.extendCut_eq_of_eq hL hi hcl' hcl rfl hbb' hi₀ he
      obtain ⟨k', -, he'', htb'⟩ := hL.extendCut_eq hi hcl
      rw [← he'', he', ← hf₀ b' hbb' (hj b' hb')] at htb'
      exact htb'.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hon x hx).symm)
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact tendsto_bot
  · have : R ∩ κ ⁻¹' {κ a} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hx hxa ↦ ha (hR x a hxa hx)
    rw [this, nhdsWithin_empty]
    exact tendsto_bot

end Generator

/-! ### Lemma 5.2.18 -/

/-- **A minimal stratum gives points of continuity** (DD Lemma 5.2.18, the start of the
propagation): in a finite stratification without cycles, a union of strata has a stratum that
meets the closure of no other, and near its points the join cut is a single continuous cut. -/
theorem exists_continuousWithinAt (hfin : (range σ).Finite) (hanti : IsEntrAntisymm σ)
    {R : Set B} {a : B} (ha : a ∈ R) {j : ℕ}
    (hj : ∀ b ∈ R, j < (jcut F F' b).card) :
    ∃ b ∈ R, ContinuousWithinAt (jcutAt F F' j) R b := by
  classical
  have hVfin : (σ '' R).Finite := hfin.subset (image_subset_range σ R)
  set V := hVfin.toFinset
  have hmemV : ∀ {v}, v ∈ V ↔ v ∈ σ '' R := fun {v} ↦ hVfin.mem_toFinset
  let pred : S → ℕ := fun u ↦ (V.filter fun v ↦ Entr σ v u).card
  obtain ⟨u, hu, hmin⟩ := V.exists_min_image pred ⟨σ a, hmemV.2 ⟨a, ha, rfl⟩⟩
  -- no other stratum of `R` has `u` in its closure
  have hnot : ∀ v ∈ V, v ≠ u → ¬ ClosureMeets σ v u := by
    intro v hv hvu hcm
    have hlt : pred v < pred u := by
      refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hw.2.tail hcm⟩
      · have := hsub (Finset.mem_filter.2 ⟨hu, ReflTransGen.refl⟩)
        exact hvu (hanti (ReflTransGen.single hcm) (Finset.mem_filter.1 this).2)
    exact absurd (hmin v hv) (not_le.2 hlt)
  obtain ⟨b, hbR, hbu⟩ := hmemV.1 hu
  set N := (⋃ v ∈ V.erase u, closure (σ ⁻¹' {v}))ᶜ
  have hNo : IsOpen N := (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl
  have hbN : b ∈ N := by
    simp only [N, mem_compl_iff, mem_iUnion, not_exists]
    intro v hv hcl
    exact hnot v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv) ⟨b, hcl, hbu⟩
  have hRN : R ∩ N ⊆ σ ⁻¹' {u} := by
    rintro x ⟨hxR, hxN⟩
    by_contra hxu
    simp only [N, mem_compl_iff, mem_iUnion, not_exists] at hxN
    exact hxN (σ x) (Finset.mem_erase.2 ⟨hxu, hmemV.2 ⟨x, hxR, rfl⟩⟩)
      (subset_closure rfl)
  obtain ⟨i, hi, hfi⟩ := (isGen_left F F').exists_jcutAt_eq (hj b hbR)
  refine ⟨b, hbR, ?_⟩
  rw [ContinuousWithinAt, nhdsWithin_restrict R hbN hNo]
  have hcont : ContinuousWithinAt (F.cut (σ b) i) (R ∩ N) b :=
    ((F.continuousOn_cut _ i hi) b rfl).mono (hbu ▸ hRN)
  refine (hcont.congr (fun x hx ↦ ?_) ?_).tendsto
  · exact hfi x ((hRN hx).trans hbu.symm) (hj x hx.1)
  · exact hfi b rfl (hj b hbR)

/-- **Joined strata are bounded by continuous sections** (DD Lemma 5.2.18): each join cut is
continuous on each base join stratum. -/
theorem continuousOn_jcutAt (hs : ∀ b, F'.supp b = F.supp b) (hB : F.IsBundle)
    (hL : F.HasSingularLimits) (hB' : F'.IsBundle) (hL' : F'.HasSingularLimits)
    (hfin : (range σ).Finite) (hfin' : (range σ').Finite) (hfc : IsBoundaryConstructible σ)
    (hfc' : IsBoundaryConstructible σ') (hanti : IsEntrAntisymm σ) (l : JoinLab σ σ')
    {j : ℕ} (hj : ∀ b, join σ σ' b = l → j < (jcut F F' b).card) :
    ContinuousOn (jcutAt F F' j) (join σ σ' ⁻¹' {l}) := by
  set R := join σ σ' ⁻¹' {l}
  rcases R.eq_empty_or_nonempty with hR | ⟨a, ha⟩
  · rw [hR]; exact continuousOn_empty _
  have hRσ : IsSat σ R := fun x y hxy hx ↦ ((join_eq_of_left hxy).symm.trans hx :)
  have hRσ' : IsSat σ' R := fun x y hxy hx ↦ ((join_eq_of_right hxy).symm.trans hx :)
  have hj' : ∀ b ∈ R, j < (jcut F F' b).card := fun b hb ↦ hj b hb
  obtain ⟨b₀, hb₀, hc₀⟩ := exists_continuousWithinAt hfin hanti ha hj'
  set Good := {b | b ∈ R ∧ ContinuousWithinAt (jcutAt F F' j) R b}
  have h₁ : IsSat σ Good := fun x y hxy ⟨hx, hcx⟩ ↦
    ⟨hRσ x y hxy hx, (isGen_left F F').continuousWithinAt_of_eq hB hL hfin hfc hRσ hj' hx
      hxy.symm hcx⟩
  have h₂ : IsSat σ' Good := fun x y hxy ⟨hx, hcx⟩ ↦
    ⟨hRσ' x y hxy hx, (isGen_right hs).continuousWithinAt_of_eq hB' hL' hfin' hfc' hRσ' hj' hx
      hxy.symm hcx⟩
  intro b hb
  exact (h₁.mem_of_join_eq h₂ ((hb₀ : _ = l).trans (hb : _ = l).symm) ⟨hb₀, hc₀⟩).2

/-! ### The join family -/

section Family

variable (hs : ∀ b, F'.supp b = F.supp b)
include hs

omit hs in
lemma _root_.FCT.Mesh.MeshFamily.loClosed_iff_mem {K : Type*} {κ : B → K} (G : MeshFamily κ)
    (b : B) : G.loClosed (κ b) ↔ G.lo b ∈ G.supp b := by
  constructor
  · intro h
    refine ⟨Or.inr ⟨h, rfl⟩, ?_⟩
    rcases (G.lo_le_hi b).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨(G.closed_of_eq b heq).2, heq⟩
  · intro h
    rcases h.1 with h | ⟨h, -⟩
    · exact absurd h (lt_irrefl _)
    · exact h

omit hs in
lemma _root_.FCT.Mesh.MeshFamily.hiClosed_iff_mem {K : Type*} {κ : B → K} (G : MeshFamily κ)
    (b : B) : G.hiClosed (κ b) ↔ G.hi b ∈ G.supp b := by
  constructor
  · intro h
    refine ⟨?_, Or.inr ⟨h, rfl⟩⟩
    rcases (G.lo_le_hi b).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨(G.closed_of_eq b heq).1, heq.symm⟩
  · intro h
    rcases h.2 with h | ⟨h, -⟩
    · exact absurd h (lt_irrefl _)
    · exact h

omit hs in
/-- A support containing another has a smaller lower bound. -/
lemma _root_.FCT.Mesh.MeshFamily.lo_le_of_supp_subset {K K' : Type*} {κ : B → K} {κ' : B → K'}
    {G : MeshFamily κ} {G' : MeshFamily κ'} {b : B} (h : G.supp b ⊆ G'.supp b) :
    G'.lo b ≤ G.lo b := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hy, hyl⟩ : ∃ y ∈ G.supp b, y < G'.lo b := by
    by_cases hc : G.loClosed (κ b)
    · exact ⟨G.lo b, (G.loClosed_iff_mem b).1 hc, hlt⟩
    · have hlh : G.lo b < G.hi b := (G.lo_le_hi b).lt_of_ne fun he ↦ hc (G.closed_of_eq b he).1
      refine ⟨(G.lo b + min (G.hi b) (G'.lo b)) / 2, G.mem_supp_of_lt ?_ ?_, ?_⟩
      · have := lt_min hlh hlt; linarith
      · have := min_le_left (G.hi b) (G'.lo b); have := lt_min hlh hlt; linarith
      · have := min_le_right (G.hi b) (G'.lo b); have := lt_min hlh hlt; linarith
  exact hyl.not_ge (G'.lo_le_of_mem (h hy))

omit hs in
/-- A support containing another has a larger upper bound. -/
lemma _root_.FCT.Mesh.MeshFamily.le_hi_of_supp_subset {K K' : Type*} {κ : B → K} {κ' : B → K'}
    {G : MeshFamily κ} {G' : MeshFamily κ'} {b : B} (h : G.supp b ⊆ G'.supp b) :
    G.hi b ≤ G'.hi b := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hy, hyl⟩ : ∃ y ∈ G.supp b, G'.hi b < y := by
    by_cases hc : G.hiClosed (κ b)
    · exact ⟨G.hi b, (G.hiClosed_iff_mem b).1 hc, hlt⟩
    · have hlh : G.lo b < G.hi b := (G.lo_le_hi b).lt_of_ne fun he ↦ hc (G.closed_of_eq b he).2
      refine ⟨(G.hi b + max (G.lo b) (G'.hi b)) / 2, G.mem_supp_of_lt ?_ ?_, ?_⟩
      · have := le_max_left (G.lo b) (G'.hi b); have := max_lt hlh hlt; linarith
      · have := max_lt hlh hlt; linarith
      · have := le_max_right (G.lo b) (G'.hi b); have := max_lt hlh hlt; linarith
  exact hyl.not_ge (G'.le_hi_of_mem (h hy))

lemma lo_eq (b : B) : F'.lo b = F.lo b :=
  le_antisymm (MeshFamily.lo_le_of_supp_subset (hs b).ge)
    (MeshFamily.lo_le_of_supp_subset (hs b).le)

lemma hi_eq (b : B) : F'.hi b = F.hi b :=
  le_antisymm (MeshFamily.le_hi_of_supp_subset (hs b).le)
    (MeshFamily.le_hi_of_supp_subset (hs b).ge)

lemma loClosed_iff (b : B) : F'.loClosed (σ' b) ↔ F.loClosed (σ b) := by
  rw [F'.loClosed_iff_mem, F.loClosed_iff_mem, lo_eq hs, hs]

lemma hiClosed_iff (b : B) : F'.hiClosed (σ' b) ↔ F.hiClosed (σ b) := by
  rw [F'.hiClosed_iff_mem, F.hiClosed_iff_mem, hi_eq hs, hs]

/-- The end types are constant on base join strata. -/
lemma loClosed_eq_of_join {b b' : B} (h : join σ σ' b = join σ σ' b') :
    F.loClosed (σ b) ↔ F.loClosed (σ b') :=
  eq_of_join_eq (P := fun x ↦ F.loClosed (σ x)) (fun x y hxy ↦ by rw [hxy])
    (fun x y hxy ↦ by rw [← loClosed_iff hs, ← loClosed_iff hs, hxy]) h

lemma hiClosed_eq_of_join {b b' : B} (h : join σ σ' b = join σ σ' b') :
    F.hiClosed (σ b) ↔ F.hiClosed (σ b') :=
  eq_of_join_eq (P := fun x ↦ F.hiClosed (σ x)) (fun x y hxy ↦ by rw [hxy])
    (fun x y hxy ↦ by rw [← hiClosed_iff hs, ← hiClosed_iff hs, hxy]) h

omit [TopologicalSpace B] hs in
lemma join_out (b : B) : join σ σ' (join σ σ' b).out = join σ σ' b := Quotient.out_eq _

/-- **A closed lower end is a join cut.** -/
theorem lo_mem_jcut {b : B} (hc : F.loClosed (σ b)) : F.lo b ∈ jcut F F' b := by
  set A : Set F.total := {r | F.loClosed (σ r.1.1) ∧ r.1.2 = F.lo r.1.1}
  have hlo1 : ∀ x, F.loClosed (σ x) → F.height x (F.lo x) = 1 := fun x hx ↦ by
    have := (F.lo_cut x hx).2
    rw [← this]; exact MeshFamily.height_cut (F.lo_cut x hx).1
  have hlo1' : ∀ x, F'.loClosed (σ' x) → F'.height x (F.lo x) = 1 := fun x hx ↦ by
    have := (F'.lo_cut x hx).2
    rw [← lo_eq hs, ← this]; exact MeshFamily.height_cut (F'.lo_cut x hx).1
  have h₁ : IsSat (τ₁ F) A := by
    rintro r r' hrr' ⟨hr, hry⟩
    have hσ : σ r'.1.1 = σ r.1.1 := (congrArg Prod.fst hrr').symm
    have hh : F.height r'.1.1 r'.1.2 = 2 * 0 + 1 := by
      have := (congrArg Prod.snd hrr').symm
      simp only [τ₁, MeshFamily.lab] at this
      rw [this, hry, hlo1 _ hr]
    refine ⟨hσ ▸ hr, ?_⟩
    rw [(F.height_eq_odd_iff.1 hh).2]
    exact (F.lo_cut _ (hσ ▸ hr)).2
  have h₂ : IsSat (τ₂ F F') A := by
    rintro r r' hrr' ⟨hr, hry⟩
    have hσ : σ' r'.1.1 = σ' r.1.1 := (congrArg Prod.fst hrr').symm
    have hr' : F'.loClosed (σ' r.1.1) := (loClosed_iff hs _).2 hr
    have hh : F'.height r'.1.1 r'.1.2 = 2 * 0 + 1 := by
      have := (congrArg Prod.snd hrr').symm
      simp only [τ₂, MeshFamily.lab] at this
      rw [this, hry, hlo1' _ hr']
    have hr'' : F'.loClosed (σ' r'.1.1) := hσ ▸ hr'
    refine ⟨(loClosed_iff hs _).1 hr'', ?_⟩
    rw [(F'.height_eq_odd_iff.1 hh).2, (F'.lo_cut _ hr'').2, lo_eq hs]
  have hb : (b, F.lo b) ∈ F.total := (F.loClosed_iff_mem b).1 hc
  refine mem_jcut_iff.2 ⟨hb, fun r hr ↦ ?_⟩
  obtain ⟨hrc, hry⟩ := h₁.mem_of_join_eq h₂ (show T F F' ⟨_, hb⟩ = T F F' r from hr.symm)
    ⟨hc, rfl⟩
  have hrc' : F'.loClosed (σ' r.1.1) := (loClosed_iff hs _).2 hrc
  refine ⟨F.mem_cutSet.2 ⟨0, (F.lo_cut _ hrc).1, (F.lo_cut _ hrc).2.trans hry.symm⟩,
    F'.mem_cutSet.2 ⟨0, (F'.lo_cut _ hrc').1, ?_⟩⟩
  rw [(F'.lo_cut _ hrc').2, lo_eq hs, hry]

/-- **A closed upper end is a join cut.** -/
theorem hi_mem_jcut {b : B} (hc : F.hiClosed (σ b)) : F.hi b ∈ jcut F F' b := by
  set A : Set F.total := {r | F.hiClosed (σ r.1.1) ∧ r.1.2 = F.hi r.1.1}
  have hhi1 : ∀ x, F.hiClosed (σ x) →
      F.height x (F.hi x) = 2 * (F.ncut (σ x) - 1) + 1 := fun x hx ↦ by
    have := (F.hi_cut x hx).2
    rw [← this]; exact MeshFamily.height_cut (by have := (F.hi_cut x hx).1; omega)
  have hhi1' : ∀ x, F'.hiClosed (σ' x) →
      F'.height x (F.hi x) = 2 * (F'.ncut (σ' x) - 1) + 1 := fun x hx ↦ by
    have := (F'.hi_cut x hx).2
    rw [← hi_eq hs, ← this]; exact MeshFamily.height_cut (by have := (F'.hi_cut x hx).1; omega)
  have h₁ : IsSat (τ₁ F) A := by
    rintro r r' hrr' ⟨hr, hry⟩
    have hσ : σ r'.1.1 = σ r.1.1 := (congrArg Prod.fst hrr').symm
    have hr' : F.hiClosed (σ r'.1.1) := hσ ▸ hr
    have hh : F.height r'.1.1 r'.1.2 = 2 * (F.ncut (σ r'.1.1) - 1) + 1 := by
      have := (congrArg Prod.snd hrr').symm
      simp only [τ₁, MeshFamily.lab] at this
      rw [this, hry, hhi1 _ hr, hσ]
    refine ⟨hr', ?_⟩
    rw [(F.height_eq_odd_iff.1 hh).2]
    exact (F.hi_cut _ hr').2
  have h₂ : IsSat (τ₂ F F') A := by
    rintro r r' hrr' ⟨hr, hry⟩
    have hσ : σ' r'.1.1 = σ' r.1.1 := (congrArg Prod.fst hrr').symm
    have hr' : F'.hiClosed (σ' r.1.1) := (hiClosed_iff hs _).2 hr
    have hr'' : F'.hiClosed (σ' r'.1.1) := hσ ▸ hr'
    have hh : F'.height r'.1.1 r'.1.2 = 2 * (F'.ncut (σ' r'.1.1) - 1) + 1 := by
      have := (congrArg Prod.snd hrr').symm
      simp only [τ₂, MeshFamily.lab] at this
      rw [this, hry, hhi1' _ hr', hσ]
    refine ⟨(hiClosed_iff hs _).1 hr'', ?_⟩
    rw [(F'.height_eq_odd_iff.1 hh).2, (F'.hi_cut _ hr'').2, hi_eq hs]
  have hb : (b, F.hi b) ∈ F.total := (F.hiClosed_iff_mem b).1 hc
  refine mem_jcut_iff.2 ⟨hb, fun r hr ↦ ?_⟩
  obtain ⟨hrc, hry⟩ := h₁.mem_of_join_eq h₂ (show T F F' ⟨_, hb⟩ = T F F' r from hr.symm)
    ⟨hc, rfl⟩
  have hrc' : F'.hiClosed (σ' r.1.1) := (hiClosed_iff hs _).2 hrc
  refine ⟨F.mem_cutSet.2 ⟨_, by have := (F.hi_cut _ hrc).1; omega,
      (F.hi_cut _ hrc).2.trans hry.symm⟩,
    F'.mem_cutSet.2 ⟨F'.ncut (σ' r.1.1) - 1, by have := (F'.hi_cut _ hrc').1; omega, ?_⟩⟩
  rw [(F'.hi_cut _ hrc').2, hi_eq hs, hry]

omit hs in
lemma mem_supp_of_mem_jcut {b : B} {c : ℝ} (hc : c ∈ jcut F F' b) : c ∈ F.supp b :=
  (mem_jcut_iff.1 hc).1

variable (F F') in
/-- **The join family** (DD Lemma 5.2.14): the family of 1-meshes over the join of the bases
whose cuts are the join cuts.  The continuity of the join cuts on base join strata is a
hypothesis, given by `continuousOn_jcutAt`. -/
def family (hcut : ∀ l j, j < (jcut F F' l.out).card →
      ContinuousOn (jcutAt F F' j) (join σ σ' ⁻¹' {l}))
    (hlo : Continuous F.lo) (hhi : Continuous F.hi) : MeshFamily (join σ σ') where
  lo := F.lo
  hi := F.hi
  loClosed l := F.loClosed (σ l.out)
  hiClosed l := F.hiClosed (σ l.out)
  ncut l := (jcut F F' l.out).card
  cut _ j b := jcutAt F F' j b
  lo_le_hi := F.lo_le_hi
  closed_of_eq b h := ⟨(loClosed_eq_of_join hs (join_out b)).2 (F.closed_of_eq b h).1,
    (hiClosed_eq_of_join hs (join_out b)).2 (F.closed_of_eq b h).2⟩
  cut_lt b _ _ hij hj := nth_lt hij (card_jcut_eq hs (join_out b) ▸ hj)
  cut_mem b i hi := by
    have hi' : i < (jcut F F' b).card := card_jcut_eq hs (join_out b) ▸ hi
    have hmem := (nth_spec hi').1
    obtain ⟨_, hsg⟩ := mem_jcut_iff.1 hmem
    obtain ⟨k, hk, he⟩ := F.mem_cutSet.1 (hsg _ rfl).1
    change F.cut (σ b) k b = nth (jcut F F' b) i at he
    have := F.cut_mem b hk
    rw [he] at this
    simp only [jcutAt, loClosed_eq_of_join hs (join_out b), hiClosed_eq_of_join hs (join_out b)]
    exact this
  lo_cut b h := by
    have hc : F.loClosed (σ b) := (loClosed_eq_of_join hs (join_out b)).1 h
    have hmem := lo_mem_jcut hs hc
    have hrk : rk (jcut F F' b) (F.lo b) = 0 := by
      unfold rk
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun c hc' ↦ not_lt.2 (F.lo_le_of_mem (mem_supp_of_mem_jcut hc'))
    rw [card_jcut_eq hs (join_out b)]
    refine ⟨Finset.card_pos.2 ⟨_, hmem⟩, ?_⟩
    have := nth_eq hmem
    rw [hrk] at this
    exact this
  hi_cut b h := by
    have hc : F.hiClosed (σ b) := (hiClosed_eq_of_join hs (join_out b)).1 h
    have hmem := hi_mem_jcut hs hc
    have hrk : rk (jcut F F' b) (F.hi b) = (jcut F F' b).card - 1 := by
      unfold rk
      rw [show (jcut F F' b).filter (· < F.hi b) = (jcut F F' b).erase (F.hi b) from ?_,
        Finset.card_erase_of_mem hmem]
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hc', hlt⟩ ↦ ⟨hlt.ne, hc'⟩, fun ⟨hne, hc'⟩ ↦
        ⟨hc', lt_of_le_of_ne (F.le_hi_of_mem (mem_supp_of_mem_jcut hc')) hne⟩⟩
    rw [card_jcut_eq hs (join_out b)]
    refine ⟨Finset.card_pos.2 ⟨_, hmem⟩, ?_⟩
    have := nth_eq hmem
    rw [hrk] at this
    exact this
  continuousOn_lo _ := hlo.continuousOn
  continuousOn_hi _ := hhi.continuousOn
  continuousOn_cut l j hj := hcut l j hj

variable {hcut : ∀ l j, j < (jcut F F' l.out).card →
      ContinuousOn (jcutAt F F' j) (join σ σ' ⁻¹' {l})}
  {hlo : Continuous F.lo} {hhi : Continuous F.hi}

lemma supp_family (b : B) : (family F F' hs hcut hlo hhi).supp b = F.supp b := by
  simp only [MeshFamily.supp, family, loClosed_eq_of_join hs (join_out b),
    hiClosed_eq_of_join hs (join_out b)]

lemma mem_total_family {p : B × ℝ} :
    p ∈ (family F F' hs hcut hlo hhi).total ↔ p ∈ F.total := by
  show p.2 ∈ (family F F' hs hcut hlo hhi).supp p.1 ↔ p.2 ∈ F.supp p.1
  rw [supp_family]

lemma cutSet_family (b : B) : (family F F' hs hcut hlo hhi).cutSet b = jcut F F' b := by
  ext c
  rw [MeshFamily.mem_cutSet, mem_iff_exists_nth]
  simp only [family, jcutAt]
  rw [card_jcut_eq hs (join_out b)]

/-- **The total stratification of the join family is the join height.** -/
theorem lab_family (p : F.total) :
    (family F F' hs hcut hlo hhi).lab p.1 = (join σ σ' p.1.1, jh F F' p) := by
  classical
  refine Prod.ext rfl ?_
  change 2 * _ + (if _ ∈ _ then 1 else 0) = _
  rw [cutSet_family]
  unfold jh MeshFamily.below
  congr 2
  simp only [family, jcutAt]
  rw [card_jcut_eq hs (join_out _)]
  convert card_nth_lt (jcut F F' p.1.1) p.1.2 using 2
  · ext i
    simp only [Finset.mem_filter]
    exact Finset.mem_filter
  · rfl

/-- **The join of the total stratifications is the total stratification of the join family**
(DD Lemma 5.2.14: the join of 1-mesh bundles is a family of 1-meshes over the join of the bases,
with the joined total stratification). -/
theorem T_eq_iff_family {p q : F.total} :
    T F F' p = T F F' q ↔
      (family F F' hs hcut hlo hhi).lab p.1 = (family F F' hs hcut hlo hhi).lab q.1 := by
  rw [T_eq_iff hs, lab_family, lab_family, Prod.ext_iff]

/-- **Join stability of 1-mesh bundles, family part** (DD Lemma 5.2.14): the join of two 1-mesh
bundles with singular limits and the same support, over finite boundary-constructible bases the
first of which has no cycles, is a family of 1-meshes over the join of the bases. -/
def bundleFamily (hB : F.IsBundle) (hL : F.HasSingularLimits) (hB' : F'.IsBundle)
    (hL' : F'.HasSingularLimits) (hfin : (range σ).Finite) (hfin' : (range σ').Finite)
    (hfc : IsBoundaryConstructible σ) (hfc' : IsBoundaryConstructible σ')
    (hanti : IsEntrAntisymm σ) : MeshFamily (join σ σ') :=
  family F F' hs (fun l j hj ↦ continuousOn_jcutAt hs hB hL hB' hL' hfin hfin' hfc hfc' hanti l
      fun b hb ↦ by
        rwa [card_jcut_eq hs (show join σ σ' b = join σ σ' l.out from
          (hb : _ = l).trans (Quotient.out_eq l).symm)])
    hB.continuous_lo hB.continuous_hi

end Family

/-! ### Joining a family with itself -/

/-- Joining a family with itself does not change its total stratification. -/
theorem T_self_eq_iff {p q : F.total} : T F F p = T F F q ↔ F.lab p.1 = F.lab q.1 := by
  refine ⟨fun h ↦ ?_, T_eq_of_τ₁⟩
  have hsat : IsSat (τ₁ F) {r : F.total | F.lab r.1 = F.lab p.1} :=
    fun x y hxy hx ↦ (show F.lab y.1 = F.lab p.1 from
      (show F.lab x.1 = F.lab y.1 from hxy).symm.trans hx)
  exact (hsat.mem_of_join_eq hsat h rfl : F.lab q.1 = F.lab p.1).symm

/-- **Joining a family with itself keeps all its cuts.** -/
theorem jcut_self (b : B) : jcut F F b = F.cutSet b := by
  ext c
  rw [mem_jcut_iff]
  refine ⟨fun ⟨_, hs⟩ ↦ (hs _ rfl).1, fun hc ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 hc
  refine ⟨MeshFamily.cut_mem_supp hi, fun r hr ↦ ?_⟩
  have hlab := T_self_eq_iff.1 hr
  have hh : F.height r.1.1 r.1.2 = 2 * i + 1 := by
    have := congrArg Prod.snd hlab
    simp only [MeshFamily.lab] at this
    rw [this, MeshFamily.height_cut hi]
  obtain ⟨hi', he⟩ := F.height_eq_odd_iff.1 hh
  have hm : r.1.2 ∈ F.cutSet r.1.1 := F.mem_cutSet.2 ⟨i, hi', he.symm⟩
  exact ⟨hm, hm⟩

end MeshJoin

end FCT.Mesh
