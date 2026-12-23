module

public import FCT.ManifoldDiagram.FramedLocal

/-!
# Entrance path posets of open stars (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2)

MD's Lemma 2.3.1 and Obs. 2.3.2 compare a stratification near a stratum with its stratified truss
neighbourhood, the open star of the cell.  On the poset side the open star of `x` is the down-set
`Set.Iic x` (faces ordered generic `≤` special).  This file proves the topological half: the
entrance path poset of the stratification restricted to the open star of `x` is `Set.Iic x`.

* `restrStrat τ U`: the restriction of a stratification to a subset.
* **`closureMeets_restrStrat_iff`**: on an open subset, formal entrance paths into strata contained
  in the subset are those of the ambient stratification (the closure of a stratum in the subset is
  its closure intersected with the subset).
* `starSet x`: the open star of a stratum `x`, the union of the strata below it.  It is open for
  finitely many strata (`isOpen_starSet`, from `isOpen_setOf_fpos_le`).
* **`entr_starStrat_iff`**: entrance paths in the open star ending below `x` are entrance paths in
  the ambient stratification; chains stay below their endpoint, hence in the star.
* **`starFPosIso`**: `FPos (τ|star x) ≃o Set.Iic x`.

Over a base stratum, the part of a fibre of an open 1-mesh family lying in an open star is an open
interval between two cuts (or the ends), with the cuts in between.  `MeshFamily.band` is that
restricted family, given stratumwise by the index `a` of the first cut kept and the number `c` of
cuts kept:

* `MeshFamily.BandData`, `bandLo`, `bandHi`, **`MeshFamily.band`**: the band family, open, with
  framing bounds the cuts `a - 1` and `a + c` (or the old bounds), and cuts `a, …, a + c - 1`.
* **`MeshFamily.height_band`**: heights in the band are heights in `F` shifted by `2 a` (the
  stratum-dependent height offset), and `band_supp_subset` (the band lies in `F`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace FCT.Mesh

variable {X : Type*} [TopologicalSpace X] {J : Type*} {τ : X → J}

/-- The restriction of a stratification to a subset. -/
def restrStrat (τ : X → J) (U : Set X) (p : U) : J := τ p.1

/-- **Formal entrance paths in an open subset**: if the stratum `s` lies in the open set `U`, then
the closure of the stratum `r` of `τ|U` meets `s` iff the closure of the stratum `r` of `τ` does. -/
theorem closureMeets_restrStrat_iff {U : Set X} (hU : IsOpen U) {r s : J} (hs : τ ⁻¹' {s} ⊆ U) :
    ClosureMeets (restrStrat τ U) r s ↔ ClosureMeets τ r s := by
  constructor
  · exact fun h => ClosureMeets.map (τ := restrStrat τ U) (τ' := τ) (ψ := id)
      continuous_subtypeVal (fun _ => rfl) h
  · rintro ⟨x, hx, hxs⟩
    have hxU : x ∈ U := hs hxs
    refine ⟨⟨x, hxU⟩, ?_, hxs⟩
    rw [closure_subtype]
    have e : ((↑) : U → X) '' (restrStrat τ U ⁻¹' {r}) = U ∩ τ ⁻¹' {r} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, hp⟩
      · rintro ⟨hyU, hy⟩
        exact ⟨⟨y, hyU⟩, hy, rfl⟩
    rw [e]
    exact hU.inter_closure ⟨hxU, hx⟩

lemma Entr.of_restrStrat {U : Set X} {r s : J} (h : Entr (restrStrat τ U) r s) : Entr τ r s :=
  Entr.map (τ := restrStrat τ U) (τ' := τ) (ψ := id) continuous_subtypeVal (fun _ => rfl) h

lemma isEntrAntisymm_restrStrat (hτ : IsEntrAntisymm τ) (U : Set X) :
    IsEntrAntisymm (restrStrat τ U) :=
  fun _ _ h h' => hτ h.of_restrStrat h'.of_restrStrat

instance [h : Fact (IsEntrAntisymm τ)] (U : Set X) : Fact (IsEntrAntisymm (restrStrat τ U)) :=
  ⟨isEntrAntisymm_restrStrat h.out U⟩

variable [Fact (IsEntrAntisymm τ)]

/-! ### Open stars -/

/-- **The open star of a stratum**: the points whose stratum lies below it. -/
def starSet (x : FPos τ) : Set X := {p | FPos.of τ p ≤ x}

lemma isOpen_starSet (hfin : (range τ).Finite) (x : FPos τ) : IsOpen (starSet x) :=
  isOpen_setOf_fpos_le hfin x

lemma preimage_subset_starSet {x t : FPos τ} (ht : t ≤ x) : τ ⁻¹' {t.1} ⊆ starSet x :=
  fun p hp => by
    have e : FPos.of τ p = t := Subtype.ext hp
    change FPos.of τ p ≤ x
    rw [e]
    exact ht

/-- **Entrance paths in the open star**: an entrance path of `τ` ending at a stratum below `x` is an
entrance path of `τ` restricted to the open star of `x`. -/
theorem entr_starStrat_iff (hfin : (range τ).Finite) (x : FPos τ) {r : J} {t : FPos τ}
    (ht : t ≤ x) : Entr (restrStrat τ (starSet x)) r t.1 ↔ Entr τ r t.1 := by
  refine ⟨Entr.of_restrStrat, fun h => ?_⟩
  suffices H : ∀ s, Entr τ r s → ∀ t : FPos τ, t.1 = s → t ≤ x →
      Entr (restrStrat τ (starSet x)) r s from H _ h t rfl ht
  intro s hs
  induction hs with
  | refl => exact fun _ _ _ => .refl
  | @tail v w _ hvw ih =>
    intro t htw htx
    let tv : FPos τ := ⟨v, hvw.nonempty_left⟩
    have hvt : tv ≤ t := by
      change Entr τ v t.1
      rw [htw]
      exact .single hvw
    refine (ih tv rfl (hvt.trans htx)).tail ?_
    rw [← htw] at hvw ⊢
    exact (closureMeets_restrStrat_iff (isOpen_starSet hfin x) (preimage_subset_starSet htx)).2 hvw

/-- **The entrance path poset of the open star of `x` is `Set.Iic x`** (for finitely many strata).
-/
def starFPosIso (hfin : (range τ).Finite) (x : FPos τ) :
    FPos (restrStrat τ (starSet x)) ≃o Iic x where
  toFun t := ⟨⟨t.1, (FPos.rep t).1, FPos.strat_rep t⟩, by
    have e : FPos.of τ (FPos.rep t).1 = ⟨t.1, (FPos.rep t).1, FPos.strat_rep t⟩ :=
      Subtype.ext (FPos.strat_rep t)
    change _ ≤ x
    rw [← e]
    exact (FPos.rep t).2⟩
  invFun t := ⟨t.1.1, ⟨t.1.rep, by
    change FPos.of τ t.1.rep ≤ x
    rw [FPos.of_rep]
    exact t.2⟩, t.1.strat_rep⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change Entr τ a.1 b.1 ↔ Entr (restrStrat τ (starSet x)) a.1 b.1
    let tb : FPos τ := ⟨b.1, (FPos.rep b).1, FPos.strat_rep b⟩
    have htb : tb ≤ x := by
      have e : FPos.of τ (FPos.rep b).1 = tb := Subtype.ext (FPos.strat_rep b)
      change _ ≤ x
      rw [← e]
      exact (FPos.rep b).2
    exact (entr_starStrat_iff hfin x (t := tb) htb).symm

@[simp] lemma starFPosIso_val (hfin : (range τ).Finite) (x : FPos τ)
    (t : FPos (restrStrat τ (starSet x))) : (starFPosIso hfin x t).1.1 = t.1 := rfl

/-! ### Bands of open 1-mesh families -/

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} (F : MeshFamily σ)

/-- **Data of a band**: over each base stratum `s`, the index `a s` of the first cut kept and the
number `c s` of cuts kept. -/
structure BandData where
  /-- The index of the first cut kept. -/
  a : S → ℕ
  /-- The number of cuts kept. -/
  c : S → ℕ
  le : ∀ s, a s + c s ≤ F.ncut s

variable {F} (D : F.BandData)

/-- The lower bound of a band: the cut below the first cut kept, or the lower bound. -/
def bandLo (b : B) : ℝ := if D.a (σ b) = 0 then F.lo b else F.cut (σ b) (D.a (σ b) - 1) b

/-- The upper bound of a band: the cut above the last cut kept, or the upper bound. -/
def bandHi (b : B) : ℝ :=
  if D.a (σ b) + D.c (σ b) = F.ncut (σ b) then F.hi b else F.cut (σ b) (D.a (σ b) + D.c (σ b)) b

variable (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b))
include hF

lemma lo_lt_cut_of_open {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) : F.lo b < F.cut (σ b) i b :=
  (F.cut_mem b hi).1.resolve_right fun h => (hF b).1 h.1

lemma cut_lt_hi_of_open {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) : F.cut (σ b) i b < F.hi b :=
  (F.cut_mem b hi).2.resolve_right fun h => (hF b).2 h.1

lemma lo_lt_hi_of_open (b : B) : F.lo b < F.hi b :=
  (F.lo_le_hi b).lt_of_ne fun h => (hF b).1 (F.closed_of_eq b h).1

lemma bandLo_lt_cut {b : B} {j : ℕ} (h₁ : D.a (σ b) ≤ j) (h₂ : j < F.ncut (σ b)) :
    bandLo D b < F.cut (σ b) j b := by
  unfold bandLo
  split_ifs with h
  · exact lo_lt_cut_of_open hF h₂
  · exact F.cut_lt b (by omega) h₂

lemma cut_lt_bandHi {b : B} {j : ℕ} (h : j < D.a (σ b) + D.c (σ b)) :
    F.cut (σ b) j b < bandHi D b := by
  have hle := D.le (σ b)
  unfold bandHi
  split_ifs with he
  · exact cut_lt_hi_of_open hF (by omega)
  · exact F.cut_lt b h (by omega)

lemma lo_le_bandLo (b : B) : F.lo b ≤ bandLo D b := by
  unfold bandLo
  split_ifs with h
  · exact le_rfl
  · exact (lo_lt_cut_of_open hF (by have := D.le (σ b); omega)).le

lemma bandHi_le_hi (b : B) : bandHi D b ≤ F.hi b := by
  unfold bandHi
  split_ifs with h
  · exact le_rfl
  · exact (cut_lt_hi_of_open hF (by have := D.le (σ b); omega)).le

lemma bandLo_lt_bandHi (b : B) : bandLo D b < bandHi D b := by
  have hle := D.le (σ b)
  rcases Nat.eq_zero_or_pos (D.c (σ b)) with hc | hc
  · unfold bandLo bandHi
    split_ifs with h₁ h₂ h₂
    · exact lo_lt_hi_of_open hF b
    · exact lo_lt_cut_of_open hF (by omega)
    · exact cut_lt_hi_of_open hF (by omega)
    · exact F.cut_lt b (by omega) (by omega)
  · exact (bandLo_lt_cut D hF le_rfl (by omega)).trans (cut_lt_bandHi D hF (by omega))

/-- **The band of an open 1-mesh family**: over the stratum `s`, the open interval between the cuts
`a s - 1` and `a s + c s` (or the old bounds), with the cuts `a s, …, a s + c s - 1`. -/
def band : MeshFamily σ where
  lo := bandLo D
  hi := bandHi D
  loClosed _ := False
  hiClosed _ := False
  ncut := D.c
  cut s i b := F.cut s (D.a s + i) b
  lo_le_hi b := (bandLo_lt_bandHi D hF b).le
  closed_of_eq b h := absurd h (bandLo_lt_bandHi D hF b).ne
  cut_lt b i j hij hj := F.cut_lt b (by omega) (by have := D.le (σ b); omega)
  cut_mem b i hi := ⟨Or.inl (bandLo_lt_cut D hF (by omega) (by have := D.le (σ b); omega)),
    Or.inl (cut_lt_bandHi D hF (by omega))⟩
  lo_cut _ h := h.elim
  hi_cut _ h := h.elim
  continuousOn_lo s := by
    by_cases h : D.a s = 0
    · refine (F.continuousOn_lo s).congr fun b hb => ?_
      rw [mem_preimage, mem_singleton_iff] at hb
      simp [bandLo, hb, h]
    · have hlt : D.a s - 1 < F.ncut s := by have := D.le s; omega
      refine (F.continuousOn_cut s _ hlt).congr fun b hb => ?_
      rw [mem_preimage, mem_singleton_iff] at hb
      simp [bandLo, hb, h]
  continuousOn_hi s := by
    by_cases h : D.a s + D.c s = F.ncut s
    · refine (F.continuousOn_hi s).congr fun b hb => ?_
      rw [mem_preimage, mem_singleton_iff] at hb
      simp [bandHi, hb, h]
    · have hlt : D.a s + D.c s < F.ncut s := by have := D.le s; omega
      refine (F.continuousOn_cut s _ hlt).congr fun b hb => ?_
      rw [mem_preimage, mem_singleton_iff] at hb
      simp [bandHi, hb, h]
  continuousOn_cut s i hi := F.continuousOn_cut s _ (by have := D.le s; omega)

lemma mem_supp_band {b : B} {y : ℝ} : y ∈ (band D hF).supp b ↔ y ∈ Ioo (bandLo D b) (bandHi D b) := by
  simp [supp, band]

/-- **The band lies in the family.** -/
lemma band_supp_subset (b : B) : (band D hF).supp b ⊆ F.supp b := fun y hy => by
  obtain ⟨h₁, h₂⟩ := (mem_supp_band D hF).1 hy
  exact ⟨Or.inl ((lo_le_bandLo D hF b).trans_lt h₁), Or.inl (h₂.trans_le (bandHi_le_hi D hF b))⟩

/-- **Heights in the band are heights in the family shifted by `2 a`.** -/
theorem height_band {b : B} {y : ℝ} (hy : y ∈ (band D hF).supp b) :
    F.height b y = (band D hF).height b y + 2 * D.a (σ b) := by
  obtain ⟨hy₁, hy₂⟩ := (mem_supp_band D hF).1 hy
  set G := band D hF
  set k := G.height b y + 2 * D.a (σ b)
  have hle := D.le (σ b)
  have hG : G.height b y ≤ 2 * D.c (σ b) := height_le_two_ncut (F := G) b y
  have hcmp : ∀ j < F.ncut (σ b), (F.cut (σ b) j b ≤ y ↔ 2 * j + 1 ≤ k) ∧
      (y ≤ F.cut (σ b) j b ↔ k ≤ 2 * j + 1) := by
    intro j hj
    rcases Nat.lt_or_ge j (D.a (σ b)) with hja | hja
    · have hlt : F.cut (σ b) j b < y := by
        refine lt_of_le_of_lt ?_ hy₁
        unfold bandLo
        split_ifs with h
        · omega
        · exact F.cut_le (by omega) (by omega)
      exact ⟨⟨fun _ => by omega, fun _ => hlt.le⟩, ⟨fun h => absurd h (not_le.2 hlt),
        fun h => by omega⟩⟩
    rcases Nat.lt_or_ge j (D.a (σ b) + D.c (σ b)) with hjc | hjc
    · obtain ⟨i, rfl⟩ : ∃ i, j = D.a (σ b) + i := ⟨j - D.a (σ b), by omega⟩
      have hi : i < G.ncut (σ b) := by change i < D.c (σ b); omega
      have e₁ := G.cut_le_iff_height (b := b) (y := y) hi
      have e₂ := G.le_cut_iff_height (b := b) (y := y) hi
      change F.cut (σ b) (D.a (σ b) + i) b ≤ y ↔ _ at e₁
      change y ≤ F.cut (σ b) (D.a (σ b) + i) b ↔ _ at e₂
      exact ⟨e₁.trans (by omega), e₂.trans (by omega)⟩
    · have hlt : y < F.cut (σ b) j b := by
        refine hy₂.trans_le ?_
        unfold bandHi
        split_ifs with h
        · omega
        · exact F.cut_le hjc hj
      exact ⟨⟨fun h => absurd h (not_le.2 hlt), fun h => by omega⟩, ⟨fun _ => by omega,
        fun _ => hlt.le⟩⟩
  refine F.height_eq_of_cuts (by omega) (fun j hj h => (hcmp j hj).1.2 h)
    (fun j hj h => lt_of_not_ge fun h' => by have := (hcmp j hj).2.1 h'; omega)
    (fun j hj h => (hcmp j hj).2.2 h)
    (fun j hj h => lt_of_not_ge fun h' => by have := (hcmp j hj).1.1 h'; omega)

end MeshFamily

end FCT.Mesh
