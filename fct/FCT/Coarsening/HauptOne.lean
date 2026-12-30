module

public import FCT.Coarsening.ClassifyPL

/-!
# The flat framed Hauptvermutung in dimension one

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Cor 5.6 (flat framed
Hauptvermutung), in dimension `n = 1` and without the homotopy; `docs/ReferenceResults.md` row
DD22.

In dimension one a framed homeomorphism is an increasing homeomorphism `E : Z ≃ₜ W` of subsets of
the line.  If `Z` carries a piecewise linear stratification `f` with complex `K`, let `P` be the
(finite) set of vertices of `K`.  Every point of `Z` is a vertex or lies in an open interval
between consecutive vertices (a *gap*) that is contained in `Z` and in one stratum.  The piecewise
linear replacement `E'` agrees with `E` at the vertices in `Z` and maps each gap in `Z` affinely
onto its image under `E` (an open interval, by connectedness and monotonicity).  Monotone
continuity of `E` and of `E⁻¹` at the ends of a gap makes `E'` and its inverse agree with these
affine maps on the closed gaps, so both are piecewise affine (Tau Ceti `IsPiecewiseAffineOn`), hence
continuous.  Since `E'` moves points only inside gaps, it preserves the strata.

* **`FCT.Mesh.PLLine.exists_pl`**: the construction on the line, for an arbitrary finite set `P`.
* **`FCT.Mesh.NMesh.FramedHomeo.exists_isPL_one`**: every framed homeomorphism between piecewise
  linear stratifications of subsets of `ℝ` is replaced by a piecewise linear framed homeomorphism
  that preserves the strata (no meshes are needed).
* **`FCT.Mesh.NMesh.flatFramedHauptvermutung_one`**: `FlatFramedHauptvermutung 1`.
-/

@[expose] public section

noncomputable section

open Set Topology Function Filter

namespace FCT.Mesh

namespace PLLine

/-! ### Gaps of a finite subset of the line -/

variable (P : Finset ℝ)

/-- `a < b` are consecutive points of `P`. -/
def IsGap (a b : ℝ) : Prop := a ∈ P ∧ b ∈ P ∧ a < b ∧ ∀ p ∈ P, p ∉ Ioo a b

/-- `x` is not in `P` but lies strictly between two points of `P`. -/
def Inner (x : ℝ) : Prop := x ∉ P ∧ (∃ p ∈ P, p < x) ∧ ∃ p ∈ P, x < p

open Classical in
/-- The largest point of `P` below `x` (junk value `x`). -/
def lo (x : ℝ) : ℝ := if h : (P.filter (· < x)).Nonempty then (P.filter (· < x)).max' h else x

open Classical in
/-- The smallest point of `P` above `x` (junk value `x`). -/
def hi (x : ℝ) : ℝ := if h : (P.filter (x < ·)).Nonempty then (P.filter (x < ·)).min' h else x

variable {P}

lemma lo_spec {x : ℝ} (hx : ∃ p ∈ P, p < x) :
    lo P x ∈ P ∧ lo P x < x ∧ ∀ p ∈ P, p < x → p ≤ lo P x := by
  classical
  have hne : (P.filter (· < x)).Nonempty := by
    obtain ⟨p, hp, hpx⟩ := hx
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpx⟩⟩
  have hlo : lo P x = (P.filter (· < x)).max' hne := by
    simp only [lo, hne, dite_true]
  have hm := Finset.mem_filter.1 ((P.filter (· < x)).max'_mem hne)
  refine ⟨hlo ▸ hm.1, hlo ▸ hm.2, fun p hp hpx ↦ hlo ▸ ?_⟩
  exact (P.filter (· < x)).le_max' p (Finset.mem_filter.2 ⟨hp, hpx⟩)

lemma hi_spec {x : ℝ} (hx : ∃ p ∈ P, x < p) :
    hi P x ∈ P ∧ x < hi P x ∧ ∀ p ∈ P, x < p → hi P x ≤ p := by
  classical
  have hne : (P.filter (x < ·)).Nonempty := by
    obtain ⟨p, hp, hpx⟩ := hx
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpx⟩⟩
  have hhi : hi P x = (P.filter (x < ·)).min' hne := by
    simp only [hi, hne, dite_true]
  have hm := Finset.mem_filter.1 ((P.filter (x < ·)).min'_mem hne)
  refine ⟨hhi ▸ hm.1, hhi ▸ hm.2, fun p hp hpx ↦ hhi ▸ ?_⟩
  exact (P.filter (x < ·)).min'_le p (Finset.mem_filter.2 ⟨hp, hpx⟩)

/-- An inner point lies in the gap between `lo` and `hi`. -/
lemma isGap_lo_hi {x : ℝ} (hx : Inner P x) :
    IsGap P (lo P x) (hi P x) ∧ x ∈ Ioo (lo P x) (hi P x) := by
  obtain ⟨hl, hlx, hl'⟩ := lo_spec hx.2.1
  obtain ⟨hh, hxh, hh'⟩ := hi_spec hx.2.2
  refine ⟨⟨hl, hh, hlx.trans hxh, fun p hp hpI ↦ ?_⟩, hlx, hxh⟩
  rcases lt_trichotomy p x with h | h | h
  · exact absurd (hl' p hp h) (not_le.2 hpI.1)
  · exact hx.1 (h ▸ hp)
  · exact absurd (hh' p hp h) (not_le.2 hpI.2)

/-- The gap containing a point is determined by the point. -/
lemma lo_hi_eq {a b x : ℝ} (hab : IsGap P a b) (hx : x ∈ Ioo a b) :
    Inner P x ∧ lo P x = a ∧ hi P x = b := by
  obtain ⟨ha, hb, -, hP⟩ := hab
  have hin : Inner P x := ⟨fun h ↦ hP x h hx, ⟨a, ha, hx.1⟩, b, hb, hx.2⟩
  obtain ⟨hl, hlx, hl'⟩ := lo_spec hin.2.1
  obtain ⟨hh, hxh, hh'⟩ := hi_spec hin.2.2
  refine ⟨hin, le_antisymm ?_ (hl' a ha hx.1), le_antisymm (hh' b hb hx.2) ?_⟩
  · by_contra h
    exact hP _ hl ⟨not_le.1 h, hlx.trans hx.2⟩
  · by_contra h
    exact hP _ hh ⟨hx.1.trans hxh, not_le.1 h⟩

/-- A set all of whose points are in `P` or inner is bounded. -/
lemma bdd_of_cover {X : Set ℝ} (hX : ∀ x ∈ X, x ∈ P ∨ Inner P x) :
    BddBelow X ∧ BddAbove X := by
  obtain ⟨m, hm⟩ := P.bddBelow
  obtain ⟨M, hM⟩ := P.bddAbove
  refine ⟨⟨m, fun x hx ↦ ?_⟩, ⟨M, fun x hx ↦ ?_⟩⟩
  · rcases hX x hx with h | ⟨-, ⟨p, hp, hpx⟩, -⟩
    · exact hm h
    · exact (hm hp).trans hpx.le
  · rcases hX x hx with h | ⟨-, -, ⟨p, hp, hpx⟩⟩
    · exact hM h
    · exact hpx.le.trans (hM hp)

/-! ### Strictly monotone continuous maps on open intervals -/

section Mono

variable {S : Set ℝ} {φ : ℝ → ℝ} {a b : ℝ}

lemma image_Ioo_eq (hφ : StrictMonoOn φ S) (hc : ContinuousOn φ S) (hab : a < b)
    (hS : Ioo a b ⊆ S) (hb₁ : BddBelow (φ '' Ioo a b)) (hb₂ : BddAbove (φ '' Ioo a b)) :
    φ '' Ioo a b = Ioo (sInf (φ '' Ioo a b)) (sSup (φ '' Ioo a b)) := by
  refine Subset.antisymm ?_ ((isConnected_Ioo hab).image φ (hc.mono hS)
    |>.Ioo_csInf_csSup_subset hb₁ hb₂)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x₁, hx₁, hx₁'⟩ := exists_between hx.1
  obtain ⟨x₂, hx₂, hx₂'⟩ := exists_between hx.2
  refine ⟨(csInf_le hb₁ ⟨x₁, ⟨hx₁, hx₁'.trans hx.2⟩, rfl⟩).trans_lt
    (hφ (hS ⟨hx₁, hx₁'.trans hx.2⟩) (hS hx) hx₁'), ?_⟩
  exact (hφ (hS hx) (hS ⟨hx.1.trans hx₂, hx₂'⟩) hx₂).trans_le
    (le_csSup hb₂ ⟨x₂, ⟨hx.1.trans hx₂, hx₂'⟩, rfl⟩)

lemma sInf_lt_sSup_image_Ioo (hφ : StrictMonoOn φ S) (hc : ContinuousOn φ S) (hab : a < b)
    (hS : Ioo a b ⊆ S) (hb₁ : BddBelow (φ '' Ioo a b)) (hb₂ : BddAbove (φ '' Ioo a b)) :
    sInf (φ '' Ioo a b) < sSup (φ '' Ioo a b) := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  have := image_Ioo_eq hφ hc hab hS hb₁ hb₂ ▸ mem_image_of_mem φ hx
  exact this.1.trans this.2

/-- At a left end in the domain, a strictly monotone continuous map takes the infimum of its
values on the open interval. -/
lemma eq_sInf_image_Ioo (hφ : StrictMonoOn φ S) (hc : ContinuousOn φ S) (hab : a < b)
    (hS : Ioo a b ⊆ S) (ha : a ∈ S) : φ a = sInf (φ '' Ioo a b) := by
  have hb₁ : BddBelow (φ '' Ioo a b) := ⟨φ a, by
    rintro _ ⟨x, hx, rfl⟩; exact (hφ ha (hS hx) hx.1).le⟩
  refine le_antisymm (le_csInf ((nonempty_Ioo.2 hab).image φ) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact (hφ ha (hS hx) hx.1).le
  · have ht : Tendsto φ (𝓝[Ioo a b] a) (𝓝 (φ a)) := ((hc a ha).mono hS).tendsto
    have he : ∀ᶠ x in 𝓝[Ioo a b] a, sInf (φ '' Ioo a b) ≤ φ x :=
      eventually_nhdsWithin_of_forall fun x hx ↦ csInf_le hb₁ ⟨x, hx, rfl⟩
    rw [nhdsWithin_Ioo_eq_nhdsGT hab] at ht he
    exact ge_of_tendsto ht he

/-- At a right end in the domain, a strictly monotone continuous map takes the supremum of its
values on the open interval. -/
lemma eq_sSup_image_Ioo (hφ : StrictMonoOn φ S) (hc : ContinuousOn φ S) (hab : a < b)
    (hS : Ioo a b ⊆ S) (hb : b ∈ S) : φ b = sSup (φ '' Ioo a b) := by
  have hb₂ : BddAbove (φ '' Ioo a b) := ⟨φ b, by
    rintro _ ⟨x, hx, rfl⟩; exact (hφ (hS hx) hb hx.2).le⟩
  refine le_antisymm ?_ (csSup_le ((nonempty_Ioo.2 hab).image φ) ?_)
  · have ht : Tendsto φ (𝓝[Ioo a b] b) (𝓝 (φ b)) := ((hc b hb).mono hS).tendsto
    have he : ∀ᶠ x in 𝓝[Ioo a b] b, φ x ≤ sSup (φ '' Ioo a b) :=
      eventually_nhdsWithin_of_forall fun x hx ↦ le_csSup hb₂ ⟨x, hx, rfl⟩
    rw [nhdsWithin_Ioo_eq_nhdsLT hab] at ht he
    exact le_of_tendsto ht he
  · rintro _ ⟨x, hx, rfl⟩; exact (hφ (hS hx) hb hx.2).le

end Mono

/-! ### The construction -/

/-- The data of the construction: an increasing homeomorphism `h : X → Y` with inverse `k` (as maps
of `ℝ` that are only relevant on `X` resp. `Y`), a bounded target, and a finite set `P` such that
every point of `X` is in `P` or inner, and every gap meeting `X` lies in `X`. -/
structure Setting (P : Finset ℝ) (X Y : Set ℝ) (h k : ℝ → ℝ) : Prop where
  mapsTo : MapsTo h X Y
  mapsTo' : MapsTo k Y X
  left : LeftInvOn k h X
  right : RightInvOn k h Y
  mono : StrictMonoOn h X
  cont : ContinuousOn h X
  cont' : ContinuousOn k Y
  bddBelow : BddBelow Y
  bddAbove : BddAbove Y
  cover : ∀ x ∈ X, x ∈ P ∨ Inner P x
  gap : ∀ a b, IsGap P a b → ∀ x ∈ X, x ∈ Ioo a b → Ioo a b ⊆ X

variable {X Y : Set ℝ} {h k : ℝ → ℝ}

/-- The left end of the image of a gap. -/
def cL (h : ℝ → ℝ) (a b : ℝ) : ℝ := sInf (h '' Ioo a b)

/-- The right end of the image of a gap. -/
def cR (h : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (h '' Ioo a b)

/-- The affine map from a gap onto its image. -/
def aff (h : ℝ → ℝ) (a b x : ℝ) : ℝ := cL h a b + (x - a) * ((cR h a b - cL h a b) / (b - a))

/-- The inverse affine map. -/
def affInv (h : ℝ → ℝ) (a b y : ℝ) : ℝ := a + (y - cL h a b) * ((b - a) / (cR h a b - cL h a b))

/-- A gap contained in `X`. -/
def GG (P : Finset ℝ) (X : Set ℝ) (a b : ℝ) : Prop := IsGap P a b ∧ Ioo a b ⊆ X

lemma aff_mem {a b x c d : ℝ} (hab : a < b) (hcd : c < d) (hx : x ∈ Ioo a b) :
    c + (x - a) * ((d - c) / (b - a)) ∈ Ioo c d := by
  have h1 : 0 < x - a := sub_pos.2 hx.1
  have h2 : 0 < b - a := sub_pos.2 hab
  have h3 : 0 < d - c := sub_pos.2 hcd
  have h4 : (x - a) * ((d - c) / (b - a)) = (x - a) / (b - a) * (d - c) := by ring
  have h5 : (x - a) / (b - a) < 1 := (div_lt_one h2).2 (by linarith [hx.2])
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
  rw [h4]
  have := mul_lt_of_lt_one_left h3 h5
  linarith

lemma aff_strictMono {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    StrictMono fun x ↦ c + (x - a) * ((d - c) / (b - a)) := by
  intro x y hxy
  have : 0 < (d - c) / (b - a) := div_pos (sub_pos.2 hcd) (sub_pos.2 hab)
  simp only
  nlinarith

lemma aff_inv {a b c d x : ℝ} (hab : a < b) (hcd : c < d) :
    a + (c + (x - a) * ((d - c) / (b - a)) - c) * ((b - a) / (d - c)) = x := by
  have h2 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h3 : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  field_simp
  ring

namespace Setting

variable {P : Finset ℝ} (S : Setting P X Y h k)
include S

lemma mono' : StrictMonoOn k Y := by
  intro y hy y' hy' hyy'
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with hc | hc
  · have := S.mono (S.mapsTo' hy') (S.mapsTo' hy) hc
    rw [S.right hy, S.right hy'] at this
    exact absurd hyy' (not_lt.2 this.le)
  · have := congrArg h hc
    rw [S.right hy, S.right hy'] at this
    exact hyy'.ne this.symm

lemma bdd_image {a b : ℝ} (hg : GG P X a b) :
    BddBelow (h '' Ioo a b) ∧ BddAbove (h '' Ioo a b) :=
  ⟨S.bddBelow.mono ((image_mono hg.2).trans (mapsTo_iff_image_subset.1 S.mapsTo)),
    S.bddAbove.mono ((image_mono hg.2).trans (mapsTo_iff_image_subset.1 S.mapsTo))⟩

lemma image_gap {a b : ℝ} (hg : GG P X a b) : h '' Ioo a b = Ioo (cL h a b) (cR h a b) :=
  image_Ioo_eq S.mono S.cont hg.1.2.2.1 hg.2 (S.bdd_image hg).1 (S.bdd_image hg).2

lemma cL_lt_cR {a b : ℝ} (hg : GG P X a b) : cL h a b < cR h a b :=
  sInf_lt_sSup_image_Ioo S.mono S.cont hg.1.2.2.1 hg.2 (S.bdd_image hg).1 (S.bdd_image hg).2

lemma image_gap' {a b : ℝ} (hg : GG P X a b) : k '' Ioo (cL h a b) (cR h a b) = Ioo a b := by
  rw [← S.image_gap hg, image_image]
  exact (image_congr fun x hx ↦ S.left (hg.2 hx)).trans (image_id _)

lemma gap_subset {a b : ℝ} (hg : GG P X a b) : Ioo (cL h a b) (cR h a b) ⊆ Y := by
  rw [← S.image_gap hg]
  exact (image_mono hg.2).trans (mapsTo_iff_image_subset.1 S.mapsTo)

lemma left_end {a b : ℝ} (hg : GG P X a b) (ha : a ∈ X) : h a = cL h a b :=
  eq_sInf_image_Ioo S.mono S.cont hg.1.2.2.1 hg.2 ha

lemma right_end {a b : ℝ} (hg : GG P X a b) (hb : b ∈ X) : h b = cR h a b :=
  eq_sSup_image_Ioo S.mono S.cont hg.1.2.2.1 hg.2 hb

lemma left_end' {a b : ℝ} (hg : GG P X a b) (ha : cL h a b ∈ Y) : k (cL h a b) = a := by
  rw [eq_sInf_image_Ioo S.mono' S.cont' (S.cL_lt_cR hg) (S.gap_subset hg) ha, S.image_gap' hg,
    csInf_Ioo hg.1.2.2.1]

lemma right_end' {a b : ℝ} (hg : GG P X a b) (hb : cR h a b ∈ Y) : k (cR h a b) = b := by
  rw [eq_sSup_image_Ioo S.mono' S.cont' (S.cL_lt_cR hg) (S.gap_subset hg) hb, S.image_gap' hg,
    csSup_Ioo hg.1.2.2.1]

open Classical in
/-- **The piecewise linear replacement**: `h` at the points that are not inner, affine on each
gap. -/
def Fm (P : Finset ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if Inner P x then aff h (lo P x) (hi P x) x else h x

open Classical in
/-- The inverse of `Fm`. -/
def Gm (P : Finset ℝ) (h k : ℝ → ℝ) (y : ℝ) : ℝ :=
  if Inner P (k y) then affInv h (lo P (k y)) (hi P (k y)) y else k y

lemma gg_lo_hi {x : ℝ} (hx : x ∈ X) (hi' : Inner P x) :
    GG P X (lo P x) (hi P x) ∧ x ∈ Ioo (lo P x) (hi P x) :=
  ⟨⟨(isGap_lo_hi hi').1, S.gap _ _ (isGap_lo_hi hi').1 x hx (isGap_lo_hi hi').2⟩,
    (isGap_lo_hi hi').2⟩

omit S in
lemma Fm_of_not {x : ℝ} (hx : ¬ Inner P x) : Fm P h x = h x := by
  simp only [Fm, hx, ite_false]

omit S in
lemma Fm_of_mem {p : ℝ} (hp : p ∈ P) : Fm P h p = h p := Fm_of_not fun h ↦ h.1 hp

omit S in
lemma Fm_of_gap {a b x : ℝ} (hab : IsGap P a b) (hx : x ∈ Ioo a b) : Fm P h x = aff h a b x := by
  obtain ⟨hin, hl, hh⟩ := lo_hi_eq hab hx
  simp only [Fm, hin, ite_true, hl, hh]

lemma Fm_mem_gap {a b x : ℝ} (hg : GG P X a b) (hx : x ∈ Ioo a b) :
    Fm P h x ∈ Ioo (cL h a b) (cR h a b) := by
  rw [Fm_of_gap hg.1 hx]
  exact aff_mem hg.1.2.2.1 (S.cL_lt_cR hg) hx

lemma Fm_spec {x : ℝ} (hx : x ∈ X) :
    ∃ u ∈ X, Fm P h x = h u ∧ (u = x ∨ ∃ a b, IsGap P a b ∧ x ∈ Ioo a b ∧ u ∈ Ioo a b) := by
  by_cases hin : Inner P x
  · obtain ⟨hg, hxI⟩ := S.gg_lo_hi hx hin
    have := S.image_gap hg ▸ S.Fm_mem_gap hg hxI
    obtain ⟨u, hu, hue⟩ := this
    exact ⟨u, hg.2 hu, hue.symm, Or.inr ⟨_, _, hg.1, hxI, hu⟩⟩
  · exact ⟨x, hx, Fm_of_not hin, Or.inl rfl⟩

lemma mapsTo_Fm : MapsTo (Fm P h) X Y := fun x hx ↦ by
  obtain ⟨u, hu, he, -⟩ := S.Fm_spec hx
  exact he ▸ S.mapsTo hu

lemma Gm_Fm {x : ℝ} (hx : x ∈ X) : Gm P h k (Fm P h x) = x := by
  by_cases hin : Inner P x
  · obtain ⟨hg, hxI⟩ := S.gg_lo_hi hx hin
    have hy := S.Fm_mem_gap hg hxI
    have hky : k (Fm P h x) ∈ Ioo (lo P x) (hi P x) := S.image_gap' hg ▸ mem_image_of_mem k hy
    obtain ⟨hin', hl, hh⟩ := lo_hi_eq hg.1 hky
    simp only [Gm, hin', ite_true, hl, hh]
    rw [Fm_of_gap hg.1 hxI]
    exact aff_inv hg.1.2.2.1 (S.cL_lt_cR hg)
  · have hk := S.left hx
    rw [Fm_of_not hin]
    simp only [Gm, hk, hin, ite_false]

lemma Gm_spec {y : ℝ} (hy : y ∈ Y) : Gm P h k y ∈ X ∧ Fm P h (Gm P h k y) = y := by
  have hx : k y ∈ X := S.mapsTo' hy
  by_cases hin : Inner P (k y)
  · obtain ⟨hg, hxI⟩ := S.gg_lo_hi hx hin
    have hyI : y ∈ Ioo (cL h (lo P (k y)) (hi P (k y))) (cR h (lo P (k y)) (hi P (k y))) := by
      rw [← S.image_gap hg]
      exact ⟨k y, hxI, S.right hy⟩
    have hG : Gm P h k y = affInv h (lo P (k y)) (hi P (k y)) y := by
      simp only [Gm, hin, ite_true]
    have hmem := aff_mem (S.cL_lt_cR hg) hg.1.2.2.1 hyI
    rw [hG]
    simp only [affInv]
    refine ⟨hg.2 hmem, ?_⟩
    rw [Fm_of_gap hg.1 hmem]
    exact aff_inv (S.cL_lt_cR hg) hg.1.2.2.1
  · have hG : Gm P h k y = k y := by simp only [Gm, hin, ite_false]
    rw [hG, Fm_of_not hin, S.right hy]
    exact ⟨hx, rfl⟩

lemma Fm_lt_of_mem {x p : ℝ} (hx : x ∈ X) (hp : p ∈ P) (hpX : p ∈ X) (hxp : x < p) :
    Fm P h x < h p := by
  obtain ⟨u, hu, he, hu'⟩ := S.Fm_spec hx
  rw [he]
  refine S.mono hu hpX ?_
  rcases hu' with rfl | ⟨a, b, hab, hxI, huI⟩
  · exact hxp
  · exact huI.2.trans_le (not_lt.1 fun hpb ↦ hab.2.2.2 p hp ⟨hxI.1.trans hxp, hpb⟩)

lemma lt_Fm_of_mem {x p : ℝ} (hx : x ∈ X) (hp : p ∈ P) (hpX : p ∈ X) (hxp : p < x) :
    h p < Fm P h x := by
  obtain ⟨u, hu, he, hu'⟩ := S.Fm_spec hx
  rw [he]
  refine S.mono hpX hu ?_
  rcases hu' with rfl | ⟨a, b, hab, hxI, huI⟩
  · exact hxp
  · exact (not_lt.1 fun hpb ↦ hab.2.2.2 p hp ⟨hpb, hxp.trans hxI.2⟩).trans_lt huI.1

lemma strictMonoOn_Fm : StrictMonoOn (Fm P h) X := by
  intro x hx x' hx' hxx'
  by_cases hp' : x' ∈ P
  · rw [Fm_of_mem hp']; exact S.Fm_lt_of_mem hx hp' hx' hxx'
  by_cases hp : x ∈ P
  · rw [Fm_of_mem hp]; exact S.lt_Fm_of_mem hx' hp hx hxx'
  have hin := (S.cover x hx).resolve_left hp
  have hin' := (S.cover x' hx').resolve_left hp'
  obtain ⟨hg, hxI⟩ := S.gg_lo_hi hx hin
  by_cases hlt : x' < hi P x
  · have hx'I : x' ∈ Ioo (lo P x) (hi P x) := ⟨hxI.1.trans hxx', hlt⟩
    rw [Fm_of_gap hg.1 hxI, Fm_of_gap hg.1 hx'I]
    exact aff_strictMono hg.1.2.2.1 (S.cL_lt_cR hg) hxx'
  · obtain ⟨hg', hx'I⟩ := S.gg_lo_hi hx' hin'
    obtain ⟨u, hu, hue⟩ := S.image_gap hg ▸ S.Fm_mem_gap hg hxI
    obtain ⟨u', hu', hue'⟩ := S.image_gap hg' ▸ S.Fm_mem_gap hg' hx'I
    rw [← hue, ← hue']
    have hb : hi P x < x' := (not_lt.1 hlt).lt_of_ne fun h ↦ hp' (h ▸ hg.1.2.1)
    have hb' : hi P x ≤ lo P x' := (lo_spec hin'.2.1).2.2 _ hg.1.2.1 hb
    exact S.mono (hg.2 hu) (hg'.2 hu') (hu.2.trans_le (hb'.trans hu'.1.le))

end Setting

/-! ### Piecewise linearity -/

/-- The affine map `x ↦ α x + β` of the line. -/
def lin (α β : ℝ) : ℝ →ᴬ[ℝ] ℝ := α • ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ β

lemma lin_apply (α β x : ℝ) : lin α β x = α * x + β := by
  simp [lin, smul_eq_mul]

lemma isConvexPolyhedron_Icc (a b : ℝ) : TauCeti.IsConvexPolyhedron (Icc a b) := by
  have : Icc a b = {x | (lin (-1) a) x ≤ 0} ∩ {x | (lin 1 (-b)) x ≤ 0} := by
    ext x
    simp only [mem_Icc, mem_inter_iff, mem_ofPred_eq, lin_apply]
    constructor
    · rintro ⟨h₁, h₂⟩; constructor <;> linarith
    · rintro ⟨h₁, h₂⟩; constructor <;> linarith
  rw [this]
  exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)

namespace Setting

variable {P : Finset ℝ} (S : Setting P X Y h k)
include S

lemma isPLOn_Fm : TauCeti.IsPLOn (Fm P h) X := by
  classical
  let ι := (↥P) ⊕ {q : ↥P × ↥P // GG P X q.1.1 q.2.1}
  let slope : {q : ↥P × ↥P // GG P X q.1.1 q.2.1} → ℝ := fun q ↦
    (cR h q.1.1.1 q.1.2.1 - cL h q.1.1.1 q.1.2.1) / (q.1.2.1 - q.1.1.1)
  let C : ι → Set ℝ := Sum.elim (fun p ↦ Icc p.1 p.1) (fun q ↦ Icc q.1.1.1 q.1.2.1)
  let A : ι → (ℝ →ᴬ[ℝ] ℝ) := Sum.elim (fun p ↦ ContinuousAffineMap.const ℝ ℝ (h p.1))
    (fun q ↦ lin (slope q) (cL h q.1.1.1 q.1.2.1 - q.1.1.1 * slope q))
  refine (TauCeti.isPiecewiseAffineOn_of_finite (ι := ι) (C := C) (A := A) ?_ ?_ ?_).isPLOn
  · rintro (p | q)
    · exact isConvexPolyhedron_Icc _ _
    · exact isConvexPolyhedron_Icc _ _
  · intro x hx
    rcases S.cover x hx with hp | hin
    · exact mem_iUnion.2 ⟨Sum.inl ⟨x, hp⟩, left_mem_Icc.2 le_rfl⟩
    · obtain ⟨hg, hxI⟩ := S.gg_lo_hi hx hin
      exact mem_iUnion.2 ⟨Sum.inr ⟨(⟨_, hg.1.1⟩, ⟨_, hg.1.2.1⟩), hg⟩, Ioo_subset_Icc_self hxI⟩
  · rintro (p | ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hg⟩) x ⟨hx, hxC⟩
    · have : x = p.1 := le_antisymm hxC.2 hxC.1
      subst this
      simp only [A, Sum.elim_inl, ContinuousAffineMap.coe_const, Function.const_apply]
      exact Fm_of_mem p.2
    · simp only [C, Sum.elim_inr] at hxC
      simp only [A, Sum.elim_inr, lin_apply, slope]
      have hab : a < b := hg.1.2.2.1
      have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
      rcases hxC.1.eq_or_lt with rfl | h₁
      · rw [Fm_of_mem ha, S.left_end hg hx]
        ring
      rcases hxC.2.eq_or_lt with rfl | h₂
      · rw [Fm_of_mem hb, S.right_end hg hx]
        field_simp
        ring
      · rw [Fm_of_gap hg.1 ⟨h₁, h₂⟩, aff]
        ring

lemma isPLOn_Gm : TauCeti.IsPLOn (Gm P h k) Y := by
  classical
  let ι := {p : ↥P // p.1 ∈ X} ⊕ {q : ↥P × ↥P // GG P X q.1.1 q.2.1}
  let slope : {q : ↥P × ↥P // GG P X q.1.1 q.2.1} → ℝ := fun q ↦
    (q.1.2.1 - q.1.1.1) / (cR h q.1.1.1 q.1.2.1 - cL h q.1.1.1 q.1.2.1)
  let C : ι → Set ℝ := Sum.elim (fun p ↦ Icc (h p.1.1) (h p.1.1))
    (fun q ↦ Icc (cL h q.1.1.1 q.1.2.1) (cR h q.1.1.1 q.1.2.1))
  let A : ι → (ℝ →ᴬ[ℝ] ℝ) := Sum.elim (fun p ↦ ContinuousAffineMap.const ℝ ℝ p.1.1)
    (fun q ↦ lin (slope q) (q.1.1.1 - cL h q.1.1.1 q.1.2.1 * slope q))
  refine (TauCeti.isPiecewiseAffineOn_of_finite (ι := ι) (C := C) (A := A) ?_ ?_ ?_).isPLOn
  · rintro (p | q)
    · exact isConvexPolyhedron_Icc _ _
    · exact isConvexPolyhedron_Icc _ _
  · intro y hy
    have hx : k y ∈ X := S.mapsTo' hy
    rcases S.cover _ hx with hp | hin
    · refine mem_iUnion.2 ⟨Sum.inl ⟨⟨k y, hp⟩, hx⟩, ?_⟩
      simp only [C, Sum.elim_inl, S.right hy]
      exact left_mem_Icc.2 le_rfl
    · obtain ⟨hg, hxI⟩ := S.gg_lo_hi hx hin
      refine mem_iUnion.2 ⟨Sum.inr ⟨(⟨_, hg.1.1⟩, ⟨_, hg.1.2.1⟩), hg⟩, ?_⟩
      simp only [C, Sum.elim_inr]
      refine Ioo_subset_Icc_self ?_
      rw [← S.image_gap hg]
      exact ⟨k y, hxI, S.right hy⟩
  · rintro (p | ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hg⟩) y ⟨hy, hyC⟩
    · have : y = h p.1.1 := le_antisymm hyC.2 hyC.1
      subst this
      simp only [A, Sum.elim_inl, ContinuousAffineMap.coe_const, Function.const_apply]
      have hk : k (h p.1.1) = p.1.1 := S.left p.2
      have hn : ¬ Inner P p.1.1 := fun h ↦ h.1 p.1.2
      simp only [Gm, hk, hn, ite_false]
    · simp only [C, Sum.elim_inr] at hyC
      simp only [A, Sum.elim_inr, lin_apply, slope]
      have hab : a < b := hg.1.2.2.1
      have hcd := S.cL_lt_cR hg
      have hdc : cR h a b - cL h a b ≠ 0 := (sub_pos.2 hcd).ne'
      rcases hyC.1.eq_or_lt with rfl | h₁
      · have hk := S.left_end' hg hy
        have hn : ¬ Inner P a := fun h ↦ h.1 ha
        simp only [Gm, hk, hn, ite_false]
        ring
      rcases hyC.2.eq_or_lt with rfl | h₂
      · have hk := S.right_end' hg hy
        have hn : ¬ Inner P b := fun h ↦ h.1 hb
        simp only [Gm, hk, hn, ite_false]
        field_simp
        ring
      · have hky : k y ∈ Ioo a b := S.image_gap' hg ▸ mem_image_of_mem k ⟨h₁, h₂⟩
        obtain ⟨hin, hl, hh⟩ := lo_hi_eq hg.1 hky
        simp only [Gm, hin, ite_true, hl, hh, affInv]
        ring

/-- **The piecewise linear replacement on the line.** -/
theorem exists_pl : ∃ F G : ℝ → ℝ, MapsTo F X Y ∧ MapsTo G Y X ∧ LeftInvOn G F X ∧
    RightInvOn G F Y ∧ StrictMonoOn F X ∧ TauCeti.IsPLOn F X ∧ TauCeti.IsPLOn G Y ∧
    ∀ x ∈ X, ∃ u ∈ X, F x = h u ∧ (u = x ∨ ∃ a b, IsGap P a b ∧ x ∈ Ioo a b ∧ u ∈ Ioo a b) :=
  ⟨Fm P h, Gm P h k, S.mapsTo_Fm, fun _ hy ↦ (S.Gm_spec hy).1, fun _ hx ↦ S.Gm_Fm hx,
    fun _ hy ↦ (S.Gm_spec hy).2, S.strictMonoOn_Fm, S.isPLOn_Fm, S.isPLOn_Gm,
    fun _ hx ↦ S.Fm_spec hx⟩

end Setting

/-! ### Piecewise linear stratifications of subsets of the line -/

/-- The coordinate of `Fin 1 → ℝ`. -/
abbrev τ : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

lemma convexHull_eq_Icc (t : Finset ℝ) (ht : t.Nonempty) :
    convexHull ℝ (t : Set ℝ) = Icc (t.min' ht) (t.max' ht) := by
  refine Subset.antisymm (convexHull_min (fun x hx ↦ ⟨t.min'_le x hx, t.le_max' x hx⟩)
    (convex_Icc _ _)) ?_
  rw [← segment_eq_Icc (t.min'_le _ (t.max'_mem ht))]
  exact segment_subset_convexHull (t.min'_mem ht) (t.max'_mem ht)

/-- **The vertices of a triangulation of a subset of the line**: every point is a vertex or lies in
a gap between consecutive vertices, and a gap meeting the set lies in the set and in one
stratum. -/
theorem exists_finset_of_isPLStrat {Z : Set (Fin 1 → ℝ)} {I : Type*} {f : Z → I}
    (hf : IsPLStrat f) :
    ∃ P : Finset ℝ, (∀ z ∈ Z, τ z ∈ P ∨ Inner P (τ z)) ∧
      ∀ a b, IsGap P a b → ∀ z : Z, τ z.1 ∈ Ioo a b → ∀ y ∈ Ioo a b,
        ∃ hy : τ.symm y ∈ Z, f ⟨_, hy⟩ = f z := by
  classical
  obtain ⟨K, hK, hf⟩ := hf
  let P : Finset ℝ := hK.toFinset.biUnion fun s ↦ s.image τ
  have hsP : ∀ s ∈ K.faces, ∀ v ∈ s, τ v ∈ P := fun s hs v hv ↦
    Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, Finset.mem_image_of_mem _ hv⟩
  have key : ∀ s ∈ K.faces, ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 1 → ℝ))),
      τ x ∈ P ∨ ∃ m ∈ P, ∃ M ∈ P, τ x ∈ Ioo m M ∧
        ∀ y ∈ Ioo m M, τ.symm y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 1 → ℝ))) := by
    intro s hs x hx
    have hne : (s.image τ).Nonempty := (K.nonempty_of_mem_faces hs).image _
    have h1 : τ '' convexHull ℝ (s : Set (Fin 1 → ℝ)) = convexHull ℝ (τ '' (s : Set _)) :=
      (τ.toLinearEquiv.toLinearMap).image_convexHull _
    have h2 : τ '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 1 → ℝ))) =
        intrinsicInterior ℝ (Icc ((s.image τ).min' hne) ((s.image τ).max' hne)) := by
      rw [← convexHull_eq_Icc, Finset.coe_image, ← h1]
      exact (τ.toContinuousAffineEquiv.intrinsicInterior_image _).symm
    have hmP : (s.image τ).min' hne ∈ P := by
      obtain ⟨v, hv, he⟩ := Finset.mem_image.1 ((s.image τ).min'_mem hne)
      exact he ▸ hsP s hs v hv
    have hMP : (s.image τ).max' hne ∈ P := by
      obtain ⟨v, hv, he⟩ := Finset.mem_image.1 ((s.image τ).max'_mem hne)
      exact he ▸ hsP s hs v hv
    have hx' : τ x ∈ intrinsicInterior ℝ (Icc ((s.image τ).min' hne) ((s.image τ).max' hne)) :=
      h2 ▸ mem_image_of_mem τ hx
    rcases ((s.image τ).min'_le _ ((s.image τ).max'_mem hne)).eq_or_lt with heq | hlt
    · rw [heq, Icc_self, intrinsicInterior_singleton] at hx'
      left
      rw [mem_singleton_iff.1 hx']
      exact hMP
    · rw [TauCeti.intrinsicInterior_Icc hlt] at hx' h2
      refine Or.inr ⟨_, hmP, _, hMP, hx', fun y hy ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := h2 ▸ hy
      rwa [τ.symm_apply_apply]
  refine ⟨P, fun z hz ↦ ?_, fun a b hab z hzI y hy ↦ ?_⟩
  · obtain ⟨s, hs, hzs, -⟩ := hf ⟨z, hz⟩
    rcases key s hs z hzs with h | ⟨m, hm, M, hM, hI, -⟩
    · exact Or.inl h
    · by_cases h : τ z ∈ P
      · exact Or.inl h
      · exact Or.inr ⟨h, ⟨m, hm, hI.1⟩, M, hM, hI.2⟩
  · obtain ⟨s, hs, hzs, hv⟩ := hf z
    rcases key s hs z hzs with h | ⟨m, hm, M, hM, hI, hsub⟩
    · exact absurd hzI (hab.2.2.2 _ h)
    · have hma : m ≤ a := not_lt.1 fun h ↦ hab.2.2.2 m hm ⟨h, hI.1.trans hzI.2⟩
      have hbM : b ≤ M := not_lt.1 fun h ↦ hab.2.2.2 M hM ⟨hzI.1.trans hI.2, h⟩
      exact hv _ (hsub y ⟨hma.trans_lt hy.1, hy.2.trans_le hbM⟩)

end PLLine

namespace NMesh

open PLLine

/-- **The flat framed Hauptvermutung in dimension one** (DD arXiv:2112.14700, Cor 5.6 for
`n = 1`, without the homotopy): a framed homeomorphism between piecewise linear stratifications of
subsets of the line can be replaced by a piecewise linear framed homeomorphism with the same
effect on strata.  No meshes are needed.  The new homeomorphism agrees with the old one at the
vertices of the triangulation of the source and is affine on each open edge. -/
theorem FramedHomeo.exists_isPL_one {Z W : ∀ k : Fin 2, Set (Fin k → ℝ)} {I : Type*}
    {f : Z (Fin.last 1) → I} {g : W (Fin.last 1) → I} (hf : IsPLStrat f) (hg : IsPLStrat g)
    (E : FramedHomeo (n := 1) Z W) (hE : ∀ z, g (E.e _ z) = f z) :
    ∃ E' : FramedHomeo (n := 1) Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z := by
  classical
  obtain ⟨P, hPc, hPg⟩ := exists_finset_of_isPLStrat hf
  obtain ⟨Q, hQc, -⟩ := exists_finset_of_isPLStrat hg
  set e := E.e (Fin.last 1) with he_def
  let X : Set ℝ := τ.symm ⁻¹' Z (Fin.last 1)
  let Y : Set ℝ := τ.symm ⁻¹' W (Fin.last 1)
  let h : ℝ → ℝ := fun x ↦ if hx : τ.symm x ∈ Z (Fin.last 1) then τ (e ⟨_, hx⟩).1 else 0
  let k : ℝ → ℝ := fun y ↦ if hy : τ.symm y ∈ W (Fin.last 1) then τ (e.symm ⟨_, hy⟩).1 else 0
  have hkey : ∀ (x : ℝ) (hx : τ.symm x ∈ Z (Fin.last 1)), h x = τ (e ⟨_, hx⟩).1 :=
    fun x hx ↦ dite_eq_left_of_eq_true (eq_true hx)
  have hkey' : ∀ (y : ℝ) (hy : τ.symm y ∈ W (Fin.last 1)), k y = τ (e.symm ⟨_, hy⟩).1 :=
    fun y hy ↦ dite_eq_left_of_eq_true (eq_true hy)
  have memX : ∀ z : Z (Fin.last 1), τ z.1 ∈ X := fun z ↦ by
    show τ.symm (τ z.1) ∈ Z (Fin.last 1)
    rw [τ.symm_apply_apply]; exact z.2
  have memY : ∀ w : W (Fin.last 1), τ w.1 ∈ Y := fun w ↦ by
    show τ.symm (τ w.1) ∈ W (Fin.last 1)
    rw [τ.symm_apply_apply]; exact w.2
  have hh : ∀ z : Z (Fin.last 1), h (τ z.1) = τ (e z).1 := fun z ↦ by
    rw [hkey _ (memX z)]
    exact congrArg (fun z ↦ τ (e z).1) (Subtype.ext (τ.symm_apply_apply z.1))
  have hk : ∀ w : W (Fin.last 1), k (τ w.1) = τ (e.symm w).1 := fun w ↦ by
    rw [hkey' _ (memY w)]
    exact congrArg (fun w ↦ τ (e.symm w).1) (Subtype.ext (τ.symm_apply_apply w.1))
  have hXZ : ∀ x (hx : x ∈ X), τ (⟨τ.symm x, hx⟩ : Z (Fin.last 1)).1 = x :=
    fun x _ ↦ τ.apply_symm_apply x
  have S : Setting P X Y h k := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_, ?_, ?_, ?_, ?_, ?_,
      fun x hx ↦ ?_, fun a b hab x hx hxI y hy ↦ ?_⟩
    · rw [hkey x hx]; exact memY _
    · rw [hkey' y hy]; exact memX _
    · rw [hkey x hx, hk, Homeomorph.symm_apply_apply]; exact hXZ x hx
    · rw [hkey' y hy, hh, Homeomorph.apply_symm_apply]; exact τ.apply_symm_apply y
    · intro x hx x' hx' hxx'
      rw [hkey x hx, hkey x' hx']
      exact E.mono 0 (by omega) ⟨_, hx⟩ ⟨_, hx'⟩ (Subsingleton.elim _ _) hxx'
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : X.domRestrict h = fun x : X ↦ τ (e ⟨τ.symm x.1, x.2⟩).1 :=
        funext fun x ↦ hkey x.1 x.2
      rw [this]
      exact τ.continuous.comp (continuous_subtypeVal.comp (e.continuous.comp
        ((τ.symm.continuous.comp continuous_subtypeVal).subtype_mk _)))
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : Y.domRestrict k = fun y : Y ↦ τ (e.symm ⟨τ.symm y.1, y.2⟩).1 :=
        funext fun y ↦ hkey' y.1 y.2
      rw [this]
      exact τ.continuous.comp (continuous_subtypeVal.comp (e.symm.continuous.comp
        ((τ.symm.continuous.comp continuous_subtypeVal).subtype_mk _)))
    · refine (bdd_of_cover (P := Q) fun y hy ↦ ?_).1
      have := hQc _ hy
      rwa [τ.apply_symm_apply] at this
    · refine (bdd_of_cover (P := Q) fun y hy ↦ ?_).2
      have := hQc _ hy
      rwa [τ.apply_symm_apply] at this
    · have := hPc _ hx
      rwa [τ.apply_symm_apply] at this
    · obtain ⟨hy', -⟩ := hPg a b hab ⟨_, hx⟩ (by rwa [hXZ x hx]) y hy
      exact hy'
  obtain ⟨F, G, hFm, hGm, hGF, hFG, hFmono, hFPL, hGPL, hFspec⟩ := S.exists_pl
  let e1 : Z (Fin.last 1) ≃ₜ W (Fin.last 1) :=
    { toFun := fun z ↦ ⟨τ.symm (F (τ z.1)), hFm (memX z)⟩
      invFun := fun w ↦ ⟨τ.symm (G (τ w.1)), hGm (memY w)⟩
      left_inv := fun z ↦ Subtype.ext (by
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        rw [hGF (memX z), τ.symm_apply_apply])
      right_inv := fun w ↦ Subtype.ext (by
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        rw [hFG (memY w), τ.symm_apply_apply])
      continuous_toFun := ((τ.symm.continuous.comp (hFPL.continuousOn.comp_continuous
        (τ.continuous.comp continuous_subtypeVal) memX))).subtype_mk _
      continuous_invFun := ((τ.symm.continuous.comp (hGPL.continuousOn.comp_continuous
        (τ.continuous.comp continuous_subtypeVal) memY))).subtype_mk _ }
  let E' : FramedHomeo (n := 1) Z W :=
    { e := fun j ↦ match j with
        | ⟨0, _⟩ => E.e ⟨0, by omega⟩
        | ⟨1, _⟩ => e1
        | ⟨_ + 2, hj⟩ => absurd hj (by omega)
      framed := fun j hj _ _ ↦ by
        obtain rfl : j = 0 := by omega
        exact Subsingleton.elim _ _
      mono := fun j hj z z' _ hlt ↦ by
        obtain rfl : j = 0 := by omega
        exact hFmono (memX z) (memX z') hlt }
  refine ⟨E', fun j ↦ ?_, fun z ↦ ?_⟩
  · match j with
    | ⟨0, _⟩ => exact ⟨id, TauCeti.isPLOn_id _, fun _ ↦ Subsingleton.elim _ _⟩
    | ⟨1, _⟩ =>
      refine ⟨fun v ↦ τ.symm (F (τ v)), ?_, fun _ ↦ rfl⟩
      have h1 : TauCeti.IsPLOn (fun v : Fin 1 → ℝ ↦ τ v) (Z (Fin.last 1)) :=
        (TauCeti.isPLOn_continuousAffineMap
          (τ : (Fin 1 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap _).congr fun _ _ ↦ rfl
      have h2 : TauCeti.IsPLOn (fun y : ℝ ↦ τ.symm y) univ :=
        (TauCeti.isPLOn_continuousAffineMap
          (τ.symm : ℝ →L[ℝ] (Fin 1 → ℝ)).toContinuousAffineMap _).congr fun _ _ ↦ rfl
      exact h2.comp (hFPL.comp h1 fun z hz ↦ memX ⟨z, hz⟩) fun _ _ ↦ mem_univ _
    | ⟨_ + 2, hj⟩ => exact absurd hj (by omega)
  · obtain ⟨u, hu, hFu, hu'⟩ := hFspec _ (memX z)
    have hez : E'.e (Fin.last 1) z = e ⟨_, hu⟩ := by
      refine Subtype.ext ?_
      show τ.symm (F (τ z.1)) = _
      rw [hFu, hkey u hu, τ.symm_apply_apply]
    rw [hez, hE]
    rcases hu' with rfl | ⟨a, b, hab, hzI, huI⟩
    · exact congrArg f (Subtype.ext (τ.symm_apply_apply z.1))
    · obtain ⟨_, hfe⟩ := hPg a b hab z hzI u huI
      exact hfe

/-- **The flat framed Hauptvermutung holds in dimension one** (DD arXiv:2112.14700, Cor 5.6 for
`n = 1`, without the homotopy). -/
theorem flatFramedHauptvermutung_one : FlatFramedHauptvermutung 1 :=
  fun _ _ _ _ _ hf hg _ _ E hE ↦ FramedHomeo.exists_isPL_one hf hg E hE

end NMesh

end FCT.Mesh
