module

public import FCT.ManifoldDiagram.OpenStar

/-!
# Bands of mixed 1-mesh families (MD arXiv:2208.13758, Lemma 2.3.1 and Obs. 2.3.2, compact case)

Over a base stratum, the part of a fibre of a 1-mesh family lying in an open star is an interval
between two cuts, or the ends (`MeshFamily.band`, for open families).  For closed and mixed
families an end of the fibre can be a cut: then the open star of the end cell contains the end,
and the band is half-open there.  This file builds the band of a family of any endpoint type, the
first piece of the star theory for closed meshes (the open stars of MD's corner neighbourhoods).

* `MeshFamily.BandData.LoClosed`, `HiClosed`: the band keeps a closed end of the family exactly
  when it starts at the first cut (resp. stops at the last cut).
* `MeshFamily.BandData.Proper`: a band with a closed end keeps at least one cut.  Without it the
  band over a closed end could be the empty interval below the first cut.  Bands of open families
  are proper (`BandData.proper_of_open`), and there `mband` has the supports of `band`
  (`mband_supp_eq_band`).
* `bandLo_cut_mem`, `cut_bandHi_mem`, `bandLo_le_bandHi`, `closed_of_eq_band`: the mesh family
  axioms for bands.
* **`MeshFamily.mband`**: the band of a family of any endpoint type, with framing bounds the cuts
  `a - 1` and `a + c` (or the old bounds), cuts `a, …, a + c - 1`, and the closed ends of the
  family that it reaches.
* **`MeshFamily.mband_supp_subset`** (the band lies in the family) and
  **`MeshFamily.height_mband`** (heights in the band are heights in the family shifted by `2 a`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}

/-! ### Cuts against the ends -/

/-- A cut at the lower end makes the lower end closed. -/
lemma loClosed_of_cut_eq {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) (h : F.cut (σ b) i b = F.lo b) :
    F.loClosed (σ b) := by
  rcases (F.cut_mem b hi).1 with h' | ⟨h', -⟩
  · exact absurd h h'.ne'
  · exact h'

/-- A cut at the upper end makes the upper end closed. -/
lemma hiClosed_of_cut_eq {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) (h : F.cut (σ b) i b = F.hi b) :
    F.hiClosed (σ b) := by
  rcases (F.cut_mem b hi).2 with h' | ⟨h', -⟩
  · exact absurd h h'.ne
  · exact h'

/-! ### Closed ends of bands -/

variable (D : F.BandData)

/-- The band is **closed below** over `s` if the family is and the band starts at the first cut. -/
def BandData.LoClosed (s : S) : Prop := F.loClosed s ∧ D.a s = 0

/-- The band is **closed above** over `s` if the family is and the band stops at the last cut. -/
def BandData.HiClosed (s : S) : Prop := F.hiClosed s ∧ D.a s + D.c s = F.ncut s

/-- A band is **proper** if it keeps a cut wherever it has a closed end. -/
def BandData.Proper : Prop :=
  ∀ b, (D.LoClosed (σ b) → 0 < D.c (σ b)) ∧ (D.HiClosed (σ b) → 0 < D.c (σ b))

/-- Bands of open families are proper. -/
lemma BandData.proper_of_open (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) : D.Proper :=
  fun b => ⟨fun h => absurd h.1 (hF b).1, fun h => absurd h.1 (hF b).2⟩

lemma lo_le_bandLo' (b : B) : F.lo b ≤ bandLo D b := by
  unfold bandLo
  split_ifs with h
  · exact le_rfl
  · exact lo_le_cut (F := F) b (by have := D.le (σ b); omega)

lemma bandHi_le_hi' (b : B) : bandHi D b ≤ F.hi b := by
  unfold bandHi
  split_ifs with h
  · exact le_rfl
  · exact cut_le_hi (F := F) b (by have := D.le (σ b); omega)

lemma bandLo_le_cut {b : B} {j : ℕ} (h₁ : D.a (σ b) ≤ j) (h₂ : j < F.ncut (σ b)) :
    bandLo D b ≤ F.cut (σ b) j b := by
  unfold bandLo
  split_ifs with h
  · exact lo_le_cut (F := F) b h₂
  · exact F.cut_le (by omega) h₂

lemma cut_le_bandHi {b : B} {j : ℕ} (h : j < D.a (σ b) + D.c (σ b)) :
    F.cut (σ b) j b ≤ bandHi D b := by
  have hle := D.le (σ b)
  unfold bandHi
  split_ifs with he
  · exact cut_le_hi (F := F) b (by omega)
  · exact F.cut_le (by omega) (by omega)

/-- **The cuts of a band lie above its lower bound**, strictly unless the band is closed below. -/
lemma bandLo_cut_mem {b : B} {j : ℕ} (h₁ : D.a (σ b) ≤ j) (h₂ : j < F.ncut (σ b)) :
    bandLo D b < F.cut (σ b) j b ∨ (D.LoClosed (σ b) ∧ F.cut (σ b) j b = bandLo D b) := by
  rcases (bandLo_le_cut D h₁ h₂).lt_or_eq with h | h
  · exact .inl h
  · have ha : D.a (σ b) = 0 := by
      by_contra ha
      unfold bandLo at h
      simp only [ha, ↓reduceIte] at h
      exact (F.cut_lt b (by omega) h₂).ne h
    refine .inr ⟨⟨?_, ha⟩, h.symm⟩
    unfold bandLo at h
    simp only [ha, ↓reduceIte] at h
    exact loClosed_of_cut_eq h₂ h.symm

/-- **The cuts of a band lie below its upper bound**, strictly unless the band is closed above. -/
lemma cut_bandHi_mem {b : B} {j : ℕ} (h : j < D.a (σ b) + D.c (σ b)) :
    F.cut (σ b) j b < bandHi D b ∨ (D.HiClosed (σ b) ∧ F.cut (σ b) j b = bandHi D b) := by
  have hle := D.le (σ b)
  rcases (cut_le_bandHi D h).lt_or_eq with h' | h'
  · exact .inl h'
  · have he : D.a (σ b) + D.c (σ b) = F.ncut (σ b) := by
      by_contra he
      unfold bandHi at h'
      simp only [he, ↓reduceIte] at h'
      exact (F.cut_lt b h (by omega)).ne h'
    refine .inr ⟨⟨?_, he⟩, h'⟩
    unfold bandHi at h'
    simp only [he, ↓reduceIte] at h'
    exact hiClosed_of_cut_eq (by omega) h'

lemma bandLo_le_bandHi (b : B) : bandLo D b ≤ bandHi D b := by
  have hle := D.le (σ b)
  rcases Nat.eq_zero_or_pos (D.c (σ b)) with hc | hc
  · unfold bandLo bandHi
    split_ifs with h₁ h₂ h₂
    · exact F.lo_le_hi b
    · exact lo_le_cut (F := F) b (by omega)
    · exact cut_le_hi (F := F) b (by omega)
    · exact F.cut_le (by omega) (by omega)
  · exact (bandLo_le_cut D le_rfl (by omega)).trans (cut_le_bandHi D (by omega))

/-- **A band with equal bounds is closed at both ends.** -/
lemma closed_of_eq_band (hD : D.Proper) (b : B) (h : bandLo D b = bandHi D b) :
    D.LoClosed (σ b) ∧ D.HiClosed (σ b) := by
  have hle := D.le (σ b)
  rcases Nat.eq_zero_or_pos (D.c (σ b)) with hc | hc
  · exfalso
    have hlo : ¬ D.LoClosed (σ b) := fun h' => by have := (hD _).1 h'; omega
    have hhi : ¬ D.HiClosed (σ b) := fun h' => by have := (hD _).2 h'; omega
    unfold bandLo bandHi at h
    split_ifs at h with h₁ h₂ h₂
    · exact hlo ⟨(F.closed_of_eq b h).1, h₁⟩
    · exact hlo ⟨loClosed_of_cut_eq (by omega) h.symm, h₁⟩
    · exact hhi ⟨hiClosed_of_cut_eq (by omega) h, h₂⟩
    · exact (F.cut_lt b (by omega) (by omega)).ne h
  · have e₁ : bandLo D b ≤ F.cut (σ b) (D.a (σ b)) b := bandLo_le_cut D le_rfl (by omega)
    have e₂ : F.cut (σ b) (D.a (σ b)) b ≤ F.cut (σ b) (D.a (σ b) + D.c (σ b) - 1) b :=
      F.cut_le (by omega) (by omega)
    have e₃ := cut_le_bandHi D (b := b) (j := D.a (σ b) + D.c (σ b) - 1) (by omega)
    refine ⟨?_, ?_⟩
    · rcases bandLo_cut_mem D (b := b) le_rfl (by omega) with h' | ⟨h', -⟩
      · exact absurd (h ▸ e₂.trans e₃) (not_le.2 h')
      · exact h'
    · rcases cut_bandHi_mem D (b := b) (j := D.a (σ b) + D.c (σ b) - 1) (by omega) with h' | ⟨h', -⟩
      · exact absurd (h ▸ e₁.trans e₂) (not_le.2 h')
      · exact h'

/-! ### The band -/

variable (hD : D.Proper)

/-- **The band of a 1-mesh family of any endpoint type**: over the stratum `s`, the interval
between the cuts `a s - 1` and `a s + c s` (or the old bounds), with the cuts
`a s, …, a s + c s - 1`, closed at an end where it reaches a closed end of the family. -/
def mband : MeshFamily σ where
  lo := bandLo D
  hi := bandHi D
  loClosed := D.LoClosed
  hiClosed := D.HiClosed
  ncut := D.c
  cut s i b := F.cut s (D.a s + i) b
  lo_le_hi := bandLo_le_bandHi D
  closed_of_eq := closed_of_eq_band D hD
  cut_lt b i j hij hj := F.cut_lt b (by omega) (by have := D.le (σ b); omega)
  cut_mem b i hi :=
    ⟨bandLo_cut_mem D (by omega) (by have := D.le (σ b); omega), cut_bandHi_mem D (by omega)⟩
  lo_cut b h := by
    refine ⟨(hD _).1 h, ?_⟩
    have ha := h.2
    simp only [bandLo, ha, Nat.add_zero, ↓reduceIte]
    exact (F.lo_cut b h.1).2
  hi_cut b h := by
    have hc := (hD _).2 h
    refine ⟨hc, ?_⟩
    have he := h.2
    unfold bandHi
    rw [show D.a (σ b) + (D.c (σ b) - 1) = F.ncut (σ b) - 1 by omega]
    simp only [he, ↓reduceIte]
    exact (F.hi_cut b h.1).2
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

/-- **The band lies in the family.** -/
lemma mband_supp_subset (b : B) : (mband D hD).supp b ⊆ F.supp b := fun y hy => by
  obtain ⟨h₁, h₂⟩ := hy
  refine ⟨?_, ?_⟩
  · rcases h₁ with h | ⟨⟨hc, ha⟩, h⟩
    · exact .inl ((lo_le_bandLo' D b).trans_lt h)
    · refine .inr ⟨hc, h.trans ?_⟩
      change bandLo D b = F.lo b
      simp [bandLo, ha]
  · rcases h₂ with h | ⟨⟨hc, he⟩, h⟩
    · exact .inl (h.trans_le (bandHi_le_hi' D b))
    · refine .inr ⟨hc, h.trans ?_⟩
      change bandHi D b = F.hi b
      simp [bandHi, he]

/-- **For open families the band is the band of `MeshFamily.band`**: the same supports. -/
lemma mband_supp_eq_band (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (b : B) :
    (mband D (D.proper_of_open hF)).supp b = (band D hF).supp b := by
  ext y
  simp [supp, mband, band, BandData.LoClosed, BandData.HiClosed, (hF b).1, (hF b).2]

/-- **Heights in the band are heights in the family shifted by `2 a`.** -/
theorem height_mband {b : B} {y : ℝ} (hy : y ∈ (mband D hD).supp b) :
    F.height b y = (mband D hD).height b y + 2 * D.a (σ b) := by
  obtain ⟨hy₁, hy₂⟩ := hy
  have hle := D.le (σ b)
  have hlo : ∀ j < D.a (σ b), F.cut (σ b) j b < y := by
    intro j hj
    have ha : D.a (σ b) ≠ 0 := by omega
    rcases hy₁ with h | ⟨⟨-, h0⟩, -⟩
    · refine lt_of_le_of_lt ?_ h
      change F.cut (σ b) j b ≤ bandLo D b
      unfold bandLo
      simp only [ha, ↓reduceIte]
      exact F.cut_le (by omega) (by omega)
    · exact absurd h0 ha
  have hhi : ∀ j < F.ncut (σ b), D.a (σ b) + D.c (σ b) ≤ j → y < F.cut (σ b) j b := by
    intro j hj hj'
    have he : D.a (σ b) + D.c (σ b) ≠ F.ncut (σ b) := by omega
    rcases hy₂ with h | ⟨⟨-, h0⟩, -⟩
    · refine lt_of_lt_of_le h ?_
      change bandHi D b ≤ F.cut (σ b) j b
      unfold bandHi
      simp only [he, ↓reduceIte]
      exact F.cut_le hj' hj
    · exact absurd h0 he
  set G := mband D hD
  set k := G.height b y + 2 * D.a (σ b)
  have hG : G.height b y ≤ 2 * D.c (σ b) := height_le_two_ncut (F := G) b y
  have hcmp : ∀ j < F.ncut (σ b), (F.cut (σ b) j b ≤ y ↔ 2 * j + 1 ≤ k) ∧
      (y ≤ F.cut (σ b) j b ↔ k ≤ 2 * j + 1) := by
    intro j hj
    rcases Nat.lt_or_ge j (D.a (σ b)) with hja | hja
    · have hlt := hlo j hja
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
    · have hlt := hhi j hj hjc
      exact ⟨⟨fun h => absurd h (not_le.2 hlt), fun h => by omega⟩, ⟨fun _ => by omega,
        fun _ => hlt.le⟩⟩
  refine F.height_eq_of_cuts (by omega) (fun j hj h => (hcmp j hj).1.2 h)
    (fun j hj h => lt_of_not_ge fun h' => by have := (hcmp j hj).2.1 h'; omega)
    (fun j hj h => (hcmp j hj).2.2 h)
    (fun j hj h => lt_of_not_ge fun h' => by have := (hcmp j hj).1.1 h'; omega)

end MeshFamily

end FCT.Mesh
