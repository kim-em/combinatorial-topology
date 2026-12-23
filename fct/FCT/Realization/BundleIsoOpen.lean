module

public import FCT.Realization.EquivalenceOpen

/-!
# The bundle isomorphism of conservativity, open case, one stage

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Prop 4.86 (isomorphisms
between constructible 1-mesh bundles) for open 1-mesh bundles with singular limits over a base with
a cellular model, by the reduction to closed bundles through fibrewise compactification (Constr
4.36, as DD indicates after Prop 4.86), and the case `n = 1` of conservativity of `ETrs` on open
meshes.

* **`FCT.Mesh.MeshFamily.IsoOver.ht_eq_gen`**: isomorphisms of entrance path 1-truss bundles keep
  heights, for any families whose fibre minima agree; for open bundles they send the sheet `(s, k)`
  to `(lab s, k)` and keep numbers of cuts (`isoOver_val_open`, `ncut_eq_of_isoOver_open`), so
  they give landing data (`LandData.of_isoOver_open`).
* **`MeshFamily.LandData.compact`**: landing data pass to the fibrewise compactifications; the new
  bounds land on the new bounds.
* `MeshFamily.kappaOpenStrat`: the bundle isomorphism of the compactifications restricts to the
  open total spaces, since it keeps heights. `kappaOpenHom`, `kappaOpenInvHom`, and
* **`MeshFamily.exists_hom_of_isoOver_open`**: open 1-mesh bundles with singular limits whose
  entrance path 1-truss bundles are isomorphic over a stratified homeomorphism of bases, the target
  base having a cellular model, are isomorphic over it.
* **`FCT.Mesh.etrsConservOpen_one`**: `ETrsConservOpen 1`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

universe u v w

/-- A strictly monotone map of `[a, b]` onto `[a, b']` is the identity. -/
lemma eq_self_of_strictMonoOn_Icc {ψ : ℕ → ℕ} {a b b' : ℕ} (hmono : StrictMonoOn ψ (Icc a b))
    (hmaps : MapsTo ψ (Icc a b) (Icc a b')) (hsurj : SurjOn ψ (Icc a b) (Icc a b')) :
    ∀ m ∈ Icc a b, ψ m = m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨hm₁, hm₂⟩ := hm
    have hge : m ≤ ψ m := by
      rcases Nat.lt_or_ge a m with h1 | h1
      · have hm1 : m - 1 ∈ Icc a b := ⟨by omega, by omega⟩
        have e := ih (m - 1) (by omega) hm1
        have := hmono hm1 ⟨hm₁, hm₂⟩ (by omega)
        omega
      · obtain rfl : m = a := by omega
        exact (hmaps ⟨hm₁, hm₂⟩).1
    have hmb' : m ∈ Icc a b' := ⟨hm₁, hge.trans (hmaps ⟨hm₁, hm₂⟩).2⟩
    obtain ⟨m', hm', he⟩ := hsurj hmb'
    rcases lt_trichotomy m' m with hlt | rfl | hlt
    · have := ih m' hlt hm'; omega
    · exact he
    · have := hmono ⟨hm₁, hm₂⟩ hm' hlt; omega

namespace MeshFamily

/-! ### Isomorphisms of general entrance path 1-truss bundles keep heights -/

section HtEqGen

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle)
  {α : FPos τ ≃o FPos τ'}

/-- The image of a sheet over `x` lies over `α x`. -/
def isoFibGen (c : (F.entrBundleGen hF).IsoOver (F'.entrBundleGen hF') α) {x : FPos τ}
    (e : F.Fib x) : F'.Fib (α x) :=
  ⟨c.toOrderIso e.1, by
    have := c.proj_apply e.1
    change F'.fproj _ = _ at this
    rw [this]; exact congrArg α e.2⟩

/-- **Isomorphisms of entrance path 1-truss bundles keep heights**, for families whose lowest
heights agree over corresponding strata; then the highest heights agree too. -/
theorem IsoOver.ht_eq_gen (c : (F.entrBundleGen hF).IsoOver (F'.entrBundleGen hF') α)
    {x : FPos τ} (hmin : F'.minH (α x).1 = F.minH x.1) (e : F.Fib x) :
    ht (isoFibGen hF hF' c e) = ht e ∧ F'.maxH (α x).1 = F.maxH x.1 := by
  classical
  let ψ : ℕ → ℕ := fun m ↦ if h : F.minH x.1 ≤ m ∧ m ≤ F.maxH x.1 then
    ht (isoFibGen hF hF' c (Fib.mk x h.1 h.2)) else 0
  have hψ : ∀ e : F.Fib x, ψ (ht e) = ht (isoFibGen hF hF' c e) := fun e ↦ by
    have h := ht_mem e
    simp only [ψ, h, and_self, dite_true]
    congr 2
    exact ht_injective (by simp)
  have hmem : ∀ m ∈ Icc (F.minH x.1) (F.maxH x.1), ∃ e : F.Fib x, ht e = m := fun m hm ↦
    exists_ht_iff.2 hm
  have hframe : ∀ a b : F.Fib x,
      ht (isoFibGen hF hF' c a) ≤ ht (isoFibGen hF hF' c b) ↔ ht a ≤ ht b :=
    fun a b ↦ c.frame_iff (b := x) a b
  have hmono : StrictMonoOn ψ (Icc (F.minH x.1) (F.maxH x.1)) := by
    intro m hm m' hm' hlt
    obtain ⟨a, rfl⟩ := hmem m hm
    obtain ⟨b, rfl⟩ := hmem m' hm'
    rw [hψ, hψ]
    refine lt_of_le_of_ne ((hframe a b).2 hlt.le) fun he ↦ hlt.ne ?_
    have h1 : (isoFibGen hF hF' c a).1 = (isoFibGen hF hF' c b).1 :=
      congrArg Subtype.val (ht_injective he)
    rw [show a = b from Subtype.ext (c.toOrderIso.injective h1)]
  have hmaps : MapsTo ψ (Icc (F.minH x.1) (F.maxH x.1)) (Icc (F.minH x.1) (F'.maxH (α x).1)) := by
    intro m hm
    obtain ⟨a, rfl⟩ := hmem m hm
    rw [hψ]
    have := ht_mem (isoFibGen hF hF' c a)
    rw [hmin] at this
    exact this
  have hsurj : SurjOn ψ (Icc (F.minH x.1) (F.maxH x.1)) (Icc (F.minH x.1) (F'.maxH (α x).1)) := by
    intro m hm
    obtain ⟨b, rfl⟩ := exists_ht_iff.2 ⟨hmin ▸ hm.1, hm.2⟩
    set a := c.toOrderIso.symm b.1
    have ha : F.fproj a = x := by
      have h1 := c.proj_apply a
      rw [show c.toOrderIso a = b.1 from c.toOrderIso.apply_symm_apply _] at h1
      change F'.fproj b.1 = _ at h1
      exact α.injective (h1.symm.trans b.2)
    refine ⟨ht (⟨a, ha⟩ : F.Fib x), ht_mem _, ?_⟩
    rw [hψ]
    exact congrArg ht (Subtype.ext (c.toOrderIso.apply_symm_apply b.1))
  have hid := eq_self_of_strictMonoOn_Icc hmono hmaps hsurj
  refine ⟨(hψ e).symm.trans (hid _ (ht_mem e)), ?_⟩
  have hle' : F.minH x.1 ≤ F'.maxH (α x).1 := hmin ▸ minH_le_maxH (α x)
  obtain ⟨m', hm', he⟩ := hsurj (show F'.maxH (α x).1 ∈ Icc (F.minH x.1) (F'.maxH (α x).1) from
    ⟨hle', le_rfl⟩)
  have h1 := hid m' hm'
  have h2 := (hmaps (show F.maxH x.1 ∈ Icc (F.minH x.1) (F.maxH x.1) from
    ⟨minH_le_maxH x, le_rfl⟩)).2
  rw [hid _ ⟨minH_le_maxH x, le_rfl⟩] at h2
  have := hm'.2
  omega

end HtEqGen

/-! ### Open bundles -/

section Open

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {F : MeshFamily τ}

lemma minH_maxH_of_open (hO : ∀ b, ¬ F.loClosed (τ b) ∧ ¬ F.hiClosed (τ b)) (x : FPos τ) :
    F.minH x.1 = 0 ∧ F.maxH x.1 = 2 * F.ncut x.1 := by
  obtain ⟨b, hb⟩ := x.2
  have hb : τ b = x.1 := hb
  obtain ⟨h₁, h₂⟩ := hO b
  rw [hb] at h₁ h₂
  simp [minH, maxH, h₁, h₂]

lemma loNew_of_open (hO : F.IsOpenBundle) (x : X) : F.loNew (τ x) = 1 := by
  simp [loNew, (hO.2 x).1]

lemma hiNew_of_open (hO : F.IsOpenBundle) (x : X) : F.hiNew (τ x) = 1 := by
  simp [hiNew, (hO.2 x).2]

lemma compact_cut_zero_of_open (hO : F.IsOpenBundle) (x : X) : F.compact.cut (τ x) 0 = F.lo := by
  funext b
  simp [compact_cut_apply, loNew_of_open hO x]

lemma compact_cut_succ_of_open (hO : F.IsOpenBundle) (x : X) {j : ℕ} (hj : j < F.ncut (τ x)) :
    F.compact.cut (τ x) (j + 1) = F.cut (τ x) j := by
  have := F.compact_cut_old hj
  rwa [loNew_of_open hO x, add_comm] at this

lemma compact_cut_last_of_open (hO : F.IsOpenBundle) (x : X) :
    F.compact.cut (τ x) (F.ncut (τ x) + 1) = F.hi := by
  funext b
  rw [compact_cut_apply, loNew_of_open hO x]
  split_ifs with h₁ h₂
  · exact absurd h₁ (by omega)
  · exact absurd h₂ (by omega)
  · rfl

lemma compact_ncut_of_open (hO : F.IsOpenBundle) (x : X) :
    F.compact.ncut (τ x) = F.ncut (τ x) + 2 := by
  rw [compact_ncut, loNew_of_open hO, hiNew_of_open hO]; ring

/-- The extension of a cut agreeing with a continuous function is that function. -/
lemma extendCut_eq_of_continuous {r : I} {i : ℕ} {f : X → ℝ} (hf : Continuous f)
    (hcut : F.cut r i = f) {x : X} (hx : x ∈ closure (τ ⁻¹' {r})) : F.extendCut r i x = f x := by
  unfold extendCut extendFrom
  rw [hcut]
  have : NeBot (𝓝[τ ⁻¹' {r}] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

lemma compact_extendCut_succ (hO : F.IsOpenBundle) {r : I} (hr : (τ ⁻¹' {r}).Nonempty) {j : ℕ}
    (hj : j < F.ncut r) : F.compact.extendCut r (j + 1) = F.extendCut r j := by
  obtain ⟨b, hb⟩ := hr
  have hb : τ b = r := hb
  subst hb
  unfold extendCut
  rw [compact_cut_succ_of_open hO b hj]

/-- Heights in the compactification. -/
lemma compact_height {b : X} {y : ℝ} (hy : y ∈ F.supp b) :
    F.compact.height b y = F.height b y + 2 * F.loNew (τ b) := by
  have := congrArg Prod.snd (F.compact_tot ⟨(b, y), hy⟩)
  simpa [tot, shift] using this

lemma compact_height_of_open (hO : F.IsOpenBundle) (q : F.total) :
    F.compact.height q.1.1 q.1.2 = F.height q.1.1 q.1.2 + 2 := by
  rw [compact_height q.2, loNew_of_open hO]

/-- A point of the compactification of an open bundle off the new bounds, detected by its
height, is a point of the bundle. -/
lemma mem_total_of_compact_height (hO : F.IsOpenBundle) {q : X × ℝ} (hq : q ∈ F.compact.total)
    (h₁ : 2 ≤ F.compact.height q.1 q.2) (h₂ : F.compact.height q.1 q.2 ≤ 2 * F.ncut (τ q.1) + 2) :
    q ∈ F.total := by
  rw [mem_total_compact] at hq
  have hlo : q.2 ≠ F.lo q.1 := by
    intro he
    have : F.compact.height q.1 q.2 = 2 * 0 + 1 := F.compact.height_eq_odd_iff.2
      ⟨by rw [compact_ncut_of_open hO]; omega, by rw [he, compact_cut_zero_of_open hO q.1]⟩
    omega
  have hhi : q.2 ≠ F.hi q.1 := by
    intro he
    have : F.compact.height q.1 q.2 = 2 * (F.ncut (τ q.1) + 1) + 1 :=
      F.compact.height_eq_odd_iff.2 ⟨by rw [compact_ncut_of_open hO]; omega,
        by rw [he, compact_cut_last_of_open hO q.1]⟩
    omega
  exact ⟨Or.inl (lt_of_le_of_ne hq.1 (Ne.symm hlo)), Or.inl (lt_of_le_of_ne hq.2 hhi)⟩

end Open

/-! ### Landing data of open bundles and of their compactifications -/

section OpenLand

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} {h : StratHomeo τ τ'}

/-- **Landing data pass to the compactifications** of open 1-mesh bundles: the new lower and upper
bounds land on the new bounds, and old cuts land as before, shifted by one. -/
theorem LandData.compact (hO : F.IsOpenBundle) (hO' : F'.IsOpenBundle) (L : LandData F F' h) :
    LandData F.compact F'.compact h where
  ncut x := by rw [compact_ncut_of_open hO, compact_ncut_of_open hO', L.ncut]
  land := by
    intro r j hj x hx hx' hr
    obtain ⟨b₀, hb₀⟩ := hr
    have hb₀ : τ b₀ = r := hb₀
    subst hb₀
    rw [compact_ncut_of_open hO] at hj
    have hn₀ := L.ncut b₀
    have hlab : h.lab (τ b₀) = τ' (h.toHomeomorph b₀) := (h.comm b₀).symm
    have hr' : (τ' ⁻¹' {h.lab (τ b₀)}).Nonempty := ⟨h.toHomeomorph b₀, h.comm b₀⟩
    have hnx := L.ncut x
    rcases j with _ | j
    · refine ⟨0, by rw [compact_ncut_of_open hO]; omega, ?_, ?_⟩
      · rw [extendCut_eq_of_continuous hO.1.continuous_lo (compact_cut_zero_of_open hO b₀) hx,
          compact_cut_zero_of_open hO x]
      · rw [extendCut_eq_of_continuous hO'.1.continuous_lo
          (by rw [hlab]; exact compact_cut_zero_of_open hO' _) hx',
          compact_cut_zero_of_open hO' _]
    by_cases hjn : j < F.ncut (τ b₀)
    · obtain ⟨m, hm, e₁, e₂⟩ := L.land hjn hx hx' ⟨b₀, rfl⟩
      have hjn' : j < F'.ncut (h.lab (τ b₀)) := by rw [hlab, hn₀]; exact hjn
      refine ⟨m + 1, by rw [compact_ncut_of_open hO]; omega, ?_, ?_⟩
      · rw [compact_extendCut_succ hO ⟨b₀, rfl⟩ hjn, e₁, compact_cut_succ_of_open hO x hm]
      · rw [compact_extendCut_succ hO' hr' hjn', e₂,
          compact_cut_succ_of_open hO' _ (by rw [hnx]; exact hm)]
    · obtain rfl : j = F.ncut (τ b₀) := by omega
      refine ⟨F.ncut (τ x) + 1, by rw [compact_ncut_of_open hO]; omega, ?_, ?_⟩
      · rw [extendCut_eq_of_continuous hO.1.continuous_hi (compact_cut_last_of_open hO b₀) hx,
          compact_cut_last_of_open hO x]
      · rw [extendCut_eq_of_continuous hO'.1.continuous_hi
          (by rw [hlab, ← hn₀]; exact compact_cut_last_of_open hO' _) hx', ← hnx,
          compact_cut_last_of_open hO' _]

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] (hO : F.IsOpenBundle)
  (hO' : F'.IsOpenBundle) (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle) (h : StratHomeo τ τ')
  (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') h.fposIso)

include hO hO' in
/-- **The sheets correspond**, open case. -/
lemma isoOver_val_open (a : FPos F.tot) : (c.toOrderIso a).1 = (h.lab a.1.1, a.1.2) := by
  have hmin : F'.minH (h.fposIso (F.fproj a)).1 = F.minH (F.fproj a).1 := by
    rw [(minH_maxH_of_open hO.2 _).1, (minH_maxH_of_open hO'.2 _).1]
  have h1 := (IsoOver.ht_eq_gen hΦ hΦ' c hmin ⟨a, rfl⟩).1
  have h2 := c.proj_apply a
  change F'.fproj (c.toOrderIso a) = h.fposIso (F.fproj a) at h2
  refine Prod.ext ?_ h1
  have := congrArg Subtype.val h2
  simpa using this

include hO hO' hΦ hΦ' c in
lemma ncut_eq_of_isoOver_open (x : X) : F'.ncut (τ' (h.toHomeomorph x)) = F.ncut (τ x) := by
  set y : FPos τ := ⟨τ x, ⟨x, rfl⟩⟩
  have hmin : F'.minH (h.fposIso y).1 = F.minH y.1 := by
    rw [(minH_maxH_of_open hO.2 _).1, (minH_maxH_of_open hO'.2 _).1]
  have e := (IsoOver.ht_eq_gen hΦ hΦ' c hmin (Fib.mk y le_rfl (minH_le_maxH _))).2
  rw [(minH_maxH_of_open hO.2 _).2, (minH_maxH_of_open hO'.2 _).2] at e
  change 2 * F'.ncut (h.lab (τ x)) = 2 * F.ncut (τ x) at e
  rw [h.comm]
  omega

include hO hO' hΦ hΦ' c in
/-- The landing data of an isomorphism of entrance path 1-truss bundles of open bundles with
singular limits. -/
lemma LandData.of_isoOver_open (hL : F.HasSingularLimits) (hL' : F'.HasSingularLimits) :
    LandData F F' h :=
  LandData.of_val hL hL' hO'.1 h c.toOrderIso (isoOver_val_open hO hO' hΦ hΦ' h c)
    (ncut_eq_of_isoOver_open hO hO' hΦ hΦ' h c)

end OpenLand

/-! ### Restricting a homeomorphism -/

/-- A homeomorphism of subspaces restricts to smaller subspaces mapped to each other. -/
def homeoRestrict {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {A A₀ : Set Z}
    {B B₀ : Set W} (hA : A₀ ⊆ A) (hB : B₀ ⊆ B) (e : A ≃ₜ B)
    (h₁ : ∀ z (hz : z ∈ A₀), (e ⟨z, hA hz⟩).1 ∈ B₀)
    (h₂ : ∀ w (hw : w ∈ B₀), (e.symm ⟨w, hB hw⟩).1 ∈ A₀) : A₀ ≃ₜ B₀ where
  toFun z := ⟨(e ⟨z.1, hA z.2⟩).1, h₁ z.1 z.2⟩
  invFun w := ⟨(e.symm ⟨w.1, hB w.2⟩).1, h₂ w.1 w.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)
  continuous_toFun := (continuous_subtypeVal.comp (e.continuous.comp
    (continuous_subtypeVal.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp (e.symm.continuous.comp
    (continuous_subtypeVal.subtype_mk _))).subtype_mk _

/-! ### The bundle isomorphism, open case -/

section KappaOpen

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hO : F.IsOpenBundle) (hO' : F'.IsOpenBundle)
  (hL : F.HasSingularLimits) (hL' : F'.HasSingularLimits) (h : StratHomeo τ τ')
  (L : LandData F F' h) {P : Type w} [PartialOrder P] [Fintype P] [DecidableEq P]
  (M : CellModel τ' P)

/-- The bundle isomorphism of the compactifications. -/
abbrev kappaCpt : StratHomeo F.compact.tot F'.compact.tot :=
  kappaStrat (hO.1.compact hL).1 (hO'.1.compact hL').1 h (L.compact hO hO') M

lemma height_kappaCpt (q : F.compact.total) :
    F'.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph q).1.1
      ((kappaCpt hO hO' hL hL' h L M).toHomeomorph q).1.2 = F.compact.height q.1.1 q.1.2 :=
  height_kappa _ _ _ _ _ q

lemma height_kappaCpt_symm (q : F'.compact.total) :
    F.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm q).1.1
      ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm q).1.2 = F'.compact.height q.1.1 q.1.2 :=
  congrArg Prod.snd ((kappaCpt hO hO' hL hL' h L M).comm_symm q)

/-- **The bundle isomorphism of open bundles**, the restriction of that of the compactifications,
as a homeomorphism of total spaces. -/
def kappaOpenHomeo : F.total ≃ₜ F'.total :=
  homeoRestrict F.total_subset_compact F'.total_subset_compact
    (kappaCpt hO hO' hL hL' h L M).toHomeomorph
    (fun z hz ↦ by
      have hb : ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
          ⟨z, F.total_subset_compact hz⟩).1.1 = h.toHomeomorph z.1 := rfl
      have he : F'.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
          ⟨z, F.total_subset_compact hz⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
          ⟨z, F.total_subset_compact hz⟩).1.2 = F.compact.height z.1 z.2 :=
        height_kappaCpt hO hO' hL hL' h L M ⟨z, F.total_subset_compact hz⟩
      have hc : F.compact.height z.1 z.2 = F.height z.1 z.2 + 2 :=
        compact_height_of_open hO ⟨z, hz⟩
      have hle : F.height z.1 z.2 ≤ 2 * F.ncut (τ z.1) := F.height_le ⟨z, hz⟩
      have hn := L.ncut z.1
      refine mem_total_of_compact_height hO' ((kappaCpt hO hO' hL hL' h L M).toHomeomorph _).2
        ?_ ?_
      · rw [he]; omega
      · rw [he, hb, hn]; omega)
    (fun w hw ↦ by
      have hb : ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨w, F'.total_subset_compact hw⟩).1.1 = h.toHomeomorph.symm w.1 :=
        kappaStrat_symm_fst _ _ _ _ _ _
      have he : F.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨w, F'.total_subset_compact hw⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨w, F'.total_subset_compact hw⟩).1.2 = F'.compact.height w.1 w.2 :=
        height_kappaCpt_symm hO hO' hL hL' h L M ⟨w, F'.total_subset_compact hw⟩
      have hc : F'.compact.height w.1 w.2 = F'.height w.1 w.2 + 2 :=
        compact_height_of_open hO' ⟨w, hw⟩
      have hle : F'.height w.1 w.2 ≤ 2 * F'.ncut (τ' w.1) := F'.height_le ⟨w, hw⟩
      have hn := L.ncut (h.toHomeomorph.symm w.1)
      rw [Homeomorph.apply_symm_apply] at hn
      refine mem_total_of_compact_height hO
        ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm _).2 ?_ ?_
      · rw [he]; omega
      · rw [he, hb, ← hn]; omega)

lemma kappaOpenHomeo_apply (q : F.total) : (kappaOpenHomeo hO hO' hL hL' h L M q).1 =
    ((kappaCpt hO hO' hL hL' h L M).toHomeomorph ⟨q.1, F.total_subset_compact q.2⟩).1 := rfl

lemma kappaOpenHomeo_symm_apply (q : F'.total) : ((kappaOpenHomeo hO hO' hL hL' h L M).symm q).1 =
    ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm ⟨q.1, F'.total_subset_compact q.2⟩).1 :=
  rfl

/-- **The bundle isomorphism of open bundles as a stratified homeomorphism**: the sheet `(s, k)`
goes to `(lab s, k)`. -/
def kappaOpenStrat : StratHomeo F.tot F'.tot where
  toHomeomorph := kappaOpenHomeo hO hO' hL hL' h L M
  lab t := (h.lab t.1, t.2)
  labInv t := (h.labInv t.1, t.2)
  comm q := by
    have he : F'.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
        ⟨q.1, F.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
        ⟨q.1, F.total_subset_compact q.2⟩).1.2 = F.compact.height q.1.1 q.1.2 :=
      height_kappaCpt hO hO' hL hL' h L M ⟨q.1, F.total_subset_compact q.2⟩
    have hc := compact_height_of_open hO q
    have hc' : F'.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
        ⟨q.1, F.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
        ⟨q.1, F.total_subset_compact q.2⟩).1.2 =
        F'.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
          ⟨q.1, F.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
          ⟨q.1, F.total_subset_compact q.2⟩).1.2 + 2 :=
      compact_height_of_open hO' (kappaOpenHomeo hO hO' hL hL' h L M q)
    refine Prod.ext (h.comm q.1.1) ?_
    change F'.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
        ⟨q.1, F.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph
        ⟨q.1, F.total_subset_compact q.2⟩).1.2 = F.height q.1.1 q.1.2
    omega
  comm_symm q := by
    have hc := compact_height_of_open hO' q
    refine Prod.ext ?_ ?_
    · change τ ((kappaOpenHomeo hO hO' hL hL' h L M).symm q).1.1 = h.labInv (τ' q.1.1)
      rw [kappaOpenHomeo_symm_apply, kappaStrat_symm_fst, h.comm_symm]
    · have he : F.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.2 = F'.compact.height q.1.1 q.1.2 :=
        height_kappaCpt_symm hO hO' hL hL' h L M ⟨q.1, F'.total_subset_compact q.2⟩
      have hc' : F.compact.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.2 =
          F.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.2 + 2 :=
        compact_height_of_open hO ((kappaOpenHomeo hO hO' hL hL' h L M).symm q)
      change F.height ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.1 ((kappaCpt hO hO' hL hL' h L M).toHomeomorph.symm
          ⟨q.1, F'.total_subset_compact q.2⟩).1.2 = F'.height q.1.1 q.1.2
      omega

lemma kappaOpen_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    ((kappaOpenStrat hO hO' hL hL' h L M).toHomeomorph q).1.2 <
      ((kappaOpenStrat hO hO' hL hL' h L M).toHomeomorph q').1.2 :=
  kappa_strictMono (hO.1.compact hL).1 (hO'.1.compact hL').1 h (L.compact hO hO') M
    (q := ⟨q.1, F.total_subset_compact q.2⟩) (q' := ⟨q'.1, F.total_subset_compact q'.2⟩) hb hlt

lemma kappaOpenStrat_symm_fst (q' : F'.total) :
    ((kappaOpenStrat hO hO' hL hL' h L M).toHomeomorph.symm q').1.1 = h.toHomeomorph.symm q'.1.1 :=
  kappaStrat_symm_fst _ _ _ _ _ _

/-- **The bundle isomorphism of open bundles** (DD Constr 4.92 through fibrewise compactification,
over a cellular base) as a map of 1-mesh bundles. -/
def kappaOpenHom : Hom F F' h.toStratMap where
  toStratMap := (kappaOpenStrat hO hO' hL hL' h L M).toStratMap
  fst _ := rfl
  mono q q' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (kappaOpen_strictMono hO hO' hL hL' h L M hb hlt).le
    · have : q = q' := Subtype.ext (Prod.ext hb heq)
      rw [this]

/-- **The inverse bundle isomorphism of open bundles.** -/
def kappaOpenInvHom : Hom F' F h.symm.toStratMap where
  toStratMap := (kappaOpenStrat hO hO' hL hL' h L M).symm.toStratMap
  fst q' := kappaOpenStrat_symm_fst hO hO' hL hL' h L M q'
  mono q₁ q₂ hb hle := by
    set k := kappaOpenStrat hO hO' hL hL' h L M
    by_contra hlt
    push Not at hlt
    have hb' : (k.toHomeomorph.symm q₂).1.1 = (k.toHomeomorph.symm q₁).1.1 := by
      rw [kappaOpenStrat_symm_fst, kappaOpenStrat_symm_fst, hb]
    have := kappaOpen_strictMono hO hO' hL hL' h L M hb' hlt
    change (k.toHomeomorph (k.toHomeomorph.symm q₂)).1.2 <
      (k.toHomeomorph (k.toHomeomorph.symm q₁)).1.2 at this
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    exact absurd hle (not_le.2 this)

lemma kappaOpenInvHom_kappaOpenHom (q : F.total) :
    (kappaOpenInvHom hO hO' hL hL' h L M).toFun ((kappaOpenHom hO hO' hL hL' h L M).toFun q) = q :=
  (kappaOpenStrat hO hO' hL hL' h L M).toHomeomorph.symm_apply_apply q

lemma kappaOpenHom_kappaOpenInvHom (q' : F'.total) :
    (kappaOpenHom hO hO' hL hL' h L M).toFun ((kappaOpenInvHom hO hO' hL hL' h L M).toFun q') =
      q' :=
  (kappaOpenStrat hO hO' hL hL' h L M).toHomeomorph.apply_symm_apply q'

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] in
include hO hO' hL hL' M in
/-- **Conservativity for open 1-mesh bundles over a cellular base** (DD Prop 4.86, through
fibrewise compactification): open 1-mesh bundles with singular limits over stratified homeomorphic bases, the
second with a cellular model, whose entrance path 1-truss bundles are isomorphic over the
homeomorphism, are isomorphic over it, by mutually inverse maps of 1-mesh bundles. -/
theorem exists_hom_of_isoOver_open (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle)
    (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') h.fposIso) :
    ∃ (k : Hom F F' h.toStratMap) (k' : Hom F' F h.symm.toStratMap),
      (∀ q, k'.toFun (k.toFun q) = q) ∧ ∀ q', k.toFun (k'.toFun q') = q' :=
  have L := LandData.of_isoOver_open hO hO' hΦ hΦ' h c hL hL'
  ⟨kappaOpenHom hO hO' hL hL' h L M, kappaOpenInvHom hO hO' hL hL' h L M,
    kappaOpenInvHom_kappaOpenHom hO hO' hL hL' h L M,
    kappaOpenHom_kappaOpenInvHom hO hO' hL hL' h L M⟩

end KappaOpen

end MeshFamily

/-! ### Conservativity for open 1-meshes -/

/-- **Conservativity of `ETrs` for open 1-meshes** (DD Prop 4.83, open case, `n = 1`):
open 1-meshes with singular limits and isomorphic entrance path trusses are isomorphic. -/
theorem etrsConservOpen_one : ETrsConservOpen 1 := by
  rintro ⟨F, T⟩ ⟨F', T'⟩ ⟨hF, _⟩ ⟨hF', _⟩ ⟨hL, _⟩ ⟨hL', _⟩ hI
  have hΦ := MeshFamily.isEntrBundle_of_isOpenBundle hF hL
  have hΦ' := MeshFamily.isEntrBundle_of_isOpenBundle hF' hL'
  obtain ⟨⟨c, -⟩⟩ : Nonempty (Tower.Iso (ETrsGen (n := 1) (σ := pointStrat) ⟨F, T⟩ ⟨hΦ, trivial⟩)
    (ETrsGen (n := 1) (σ := pointStrat) ⟨F', T'⟩ ⟨hΦ', trivial⟩) (OrderIso.refl _)) := hI
  obtain ⟨k, k', hk, hk'⟩ := MeshFamily.exists_hom_of_isoOver_open hF hF' hL hL'
    (StratHomeo.refl pointStrat) fposPointModel hΦ hΦ' (Bundle.IsoOver.cast c fposIso_point_eq)
  exact ⟨⟨k, PUnit.unit⟩, ⟨k', PUnit.unit⟩, ⟨hk, trivial⟩, ⟨hk', trivial⟩⟩

end FCT.Mesh
