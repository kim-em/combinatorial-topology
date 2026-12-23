module

public import FCT.Realization.BundleIsoOpen

/-!
# The bundle isomorphism of conservativity, mixed ends, one stage

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Prop 4.86 (isomorphisms
between constructible 1-mesh bundles), which treats closed and open bundles, extended here to
1-mesh bundles with singular limits and arbitrary end types over a base with a cellular model, by
reduction to closed bundles through fibrewise compactification (Constr 4.36, as DD does for open
bundles after Prop 4.86); and the case `n = 1` of conservativity of `ETrs` on general (mixed)
1-meshes.

* **`FCT.Mesh.MeshFamily.IsoOver.minH_eq`**, **`IsoOver.endMatch`**: isomorphisms of entrance path
  1-truss bundles match the end types of corresponding fibres (the lowest and highest sheets
  correspond and keep their dimension), and numbers of cuts; so they give landing data
  (`LandData.of_isoOver_gen`).
* **`MeshFamily.LandData.compactMixed`**: landing data of families with matching end types pass to
  the fibrewise compactifications.
* `MeshFamily.kappaMixedStrat`: the bundle isomorphism of the compactifications restricts to the
  total spaces, since it keeps heights. `kappaMixedHom`, `kappaMixedInvHom`, and
* **`MeshFamily.exists_hom_of_isoOver_mixed`**: 1-mesh bundles with singular limits whose
  entrance path 1-truss bundles are isomorphic over a stratified homeomorphism of bases, the target
  base having a cellular model, are isomorphic over it.
* **`FCT.Mesh.etrsConserv_one`**: 1-meshes (bundle towers over the point, any end types) with
  isomorphic entrance path trusses are isomorphic. Singular limits are automatic over the point
  (`MeshFamily.hasSingularLimits_point`).
* **`FCT.Mesh.exists_isomorphic_CMshGen_one`**: every 1-mesh is isomorphic to the classifying mesh
  of a general 1-truss, its entrance path truss.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

/-! ### Rebasing towers along isomorphisms of bases; inverse and composite isomorphisms -/

namespace FCT.Truss

universe u u' u''

namespace Bundle

variable {B B' E : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E]

/-- The fibres of a rebased bundle. -/
def reBaseFibreIso (p : Bundle B E) (α : B' ≃o B) (x' : B') :
    {e : E // α.symm (p.proj e) = x'} ≃o {e : E // p.proj e = α x'} where
  toFun e := ⟨e.1, α.symm_apply_eq.1 e.2⟩
  invFun e := ⟨e.1, α.symm_apply_eq.2 e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; exact Iff.rfl

/-- **A bundle rebased along an isomorphism of bases**: the same total poset, projected through
the inverse. -/
def reBase (p : Bundle B E) (α : B' ≃o B) : Bundle B' E where
  proj := ⟨fun e ↦ α.symm (p.proj e), fun _ _ h ↦ α.symm.monotone (p.proj.monotone h)⟩
  fibre x' := (p.fibre (α x')).ofOrderIso (p.reBaseFibreIso α x')
  arrow {_ _} h := ((p.arrow (α.monotone h)).comap _ _).congr fun _ _ ↦ Iff.rfl

/-- The rebased bundle is isomorphic to the original one over the isomorphism of bases. -/
def reBaseIsoOver (p : Bundle B E) (α : B' ≃o B) : (p.reBase α).IsoOver p α where
  toOrderIso := OrderIso.refl E
  proj_apply e := (α.apply_symm_apply _).symm
  frame_iff _ _ := by exact Iff.rfl
  dim_eq e := p.fibre_dim_congr (α.apply_symm_apply _).symm rfl

end Bundle

/-- **A tower rebased along an isomorphism of bases**: only the bottom bundle changes. -/
def Tower.reBase : {n : ℕ} → {B B' : PartOrd.{u}} → Tower n B → (B' ≃o B) → Tower n B'
  | 0, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨E, p, t⟩, α => ⟨E, p.reBase α, t⟩

/-- The rebased tower is isomorphic to the original one. -/
def Tower.reBaseIso : {n : ℕ} → {B B' : PartOrd.{u}} → (t : Tower n B) → (α : B' ≃o B) →
    Tower.Iso (t.reBase α) t α
  | 0, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, p, t⟩, α => ⟨p.reBaseIsoOver α, Tower.Iso.refl t⟩

/-- The inverse isomorphism of towers. -/
def Tower.Iso.symm : {n : ℕ} → {B : PartOrd.{u}} → {B' : PartOrd.{u'}} → {t : Tower n B} →
    {t' : Tower n B'} → {α : B ≃o B'} → Tower.Iso t t' α → Tower.Iso t' t α.symm
  | 0, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, I⟩ => ⟨c.symm, I.symm⟩

/-- The composite isomorphism of towers. -/
def Tower.Iso.trans : {n : ℕ} → {B : PartOrd.{u}} → {B' : PartOrd.{u'}} → {B'' : PartOrd.{u''}} →
    {t : Tower n B} → {t' : Tower n B'} → {t'' : Tower n B''} → {α : B ≃o B'} → {β : B' ≃o B''} →
    Tower.Iso t t' α → Tower.Iso t' t'' β → Tower.Iso t t'' (α.trans β)
  | 0, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨c, I⟩, ⟨d, J⟩ =>
    ⟨c.trans d, I.trans J⟩

end FCT.Truss

namespace FCT.Mesh

universe u v w

namespace MeshFamily

/-! ### Compactifications with mixed ends -/

section Mixed

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {F : MeshFamily τ}

/-- The lowest cut of the compactification is the lower bound, over its stratum. -/
lemma compact_cut_zero_apply (x : X) : F.compact.cut (τ x) 0 x = F.lo x := by
  rw [compact_cut_apply]
  split_ifs with h₁ h₂
  · rfl
  · have h0 : F.loNew (τ x) = 0 := by omega
    simpa using (F.lo_cut x (F.loNew_eq_zero h0)).2
  · have h0 : F.loNew (τ x) = 0 := by omega
    have := (F.lo_cut x (F.loNew_eq_zero h0)).1
    omega

/-- The highest cut of the compactification is the upper bound, over its stratum. -/
lemma compact_cut_last_apply (x : X) :
    F.compact.cut (τ x) (F.compact.ncut (τ x) - 1) x = F.hi x := by
  rw [compact_cut_apply, compact_ncut]
  have hl := F.loNew_le (τ x)
  have hh := F.hiNew_le (τ x)
  rcases Nat.lt_or_ge (F.hiNew (τ x)) 1 with h0 | h1
  · have h0 : F.hiNew (τ x) = 0 := by omega
    have hc := F.hi_cut x (F.hiNew_eq_zero h0)
    rw [h0, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show F.loNew (τ x) + F.ncut (τ x) + 0 - 1 - F.loNew (τ x) = F.ncut (τ x) - 1 by omega]
    exact hc.2
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The extension of a cut agreeing over its stratum with a continuous function is that
function. -/
lemma extendCut_eq_of_eqOn {r : I} {i : ℕ} {f : X → ℝ} (hf : Continuous f)
    (hcut : EqOn (F.cut r i) f (τ ⁻¹' {r})) {x : X} (hx : x ∈ closure (τ ⁻¹' {r})) :
    F.extendCut r i x = f x := by
  unfold extendCut extendFrom
  have : NeBot (𝓝[τ ⁻¹' {r}] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventuallyEq_nhdsWithin_of_eqOn hcut).symm).limUnder_eq

lemma compact_extendCut_old {r : I} {j : ℕ} (hj : j < F.ncut r) :
    F.compact.extendCut r (F.loNew r + j) = F.extendCut r j := by
  unfold extendCut
  rw [F.compact_cut_old hj]

/-- A point of the compactification off the new bounds, detected by its height, is a point of the
family. -/
lemma mem_total_of_compact_height_mixed {q : X × ℝ} (hq : q ∈ F.compact.total)
    (h₁ : 2 * F.loNew (τ q.1) ≤ F.compact.height q.1 q.2)
    (h₂ : F.compact.height q.1 q.2 + 2 * F.hiNew (τ q.1) ≤ 2 * F.compact.ncut (τ q.1)) :
    q ∈ F.total := by
  rw [mem_total_compact] at hq
  have hn := compact_ncut (F := F) (τ q.1)
  refine ⟨?_, ?_⟩
  · by_cases hl : F.loClosed (τ q.1)
    · exact (lt_or_eq_of_le hq.1).imp id fun he ↦ ⟨hl, he.symm⟩
    · left
      refine lt_of_le_of_ne hq.1 fun he ↦ ?_
      have h1 : F.loNew (τ q.1) = 1 := by simp [loNew, hl]
      have : F.compact.height q.1 q.2 = 2 * 0 + 1 := F.compact.height_eq_odd_iff.2
        ⟨by omega, by rw [compact_cut_zero_apply]; exact he.symm⟩
      omega
  · by_cases hl : F.hiClosed (τ q.1)
    · exact (lt_or_eq_of_le hq.2).imp id fun he ↦ ⟨hl, he⟩
    · left
      refine lt_of_le_of_ne hq.2 fun he ↦ ?_
      have h1 : F.hiNew (τ q.1) = 1 := by simp [hiNew, hl]
      have : F.compact.height q.1 q.2 = 2 * (F.compact.ncut (τ q.1) - 1) + 1 :=
        F.compact.height_eq_odd_iff.2 ⟨by omega, by rw [compact_cut_last_apply]; exact he⟩
      omega

end Mixed

/-! ### Landing data of families with matching end types, and of their compactifications -/

section MixedLand

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} {h : StratHomeo τ τ'}

variable (F F' h) in
/-- Corresponding fibres have the same end types. -/
def EndMatch : Prop :=
  ∀ x, F'.loNew (τ' (h.toHomeomorph x)) = F.loNew (τ x) ∧
    F'.hiNew (τ' (h.toHomeomorph x)) = F.hiNew (τ x)

/-- **Landing data pass to the compactifications** of 1-mesh bundles with matching end types: the
new lower and upper bounds land on the lowest and highest cuts, and old cuts land as before,
shifted by the number of new lower cuts. -/
theorem LandData.compactMixed (hB : F.IsBundle) (hB' : F'.IsBundle) (hE : EndMatch F F' h)
    (L : LandData F F' h) : LandData F.compact F'.compact h where
  ncut x := by
    rw [compact_ncut, compact_ncut, L.ncut, (hE x).1, (hE x).2]
  land := by
    intro r j hj x hx hx' hr
    obtain ⟨b₀, hb₀⟩ := hr
    have hb₀ : τ b₀ = r := hb₀
    subst hb₀
    rw [compact_ncut] at hj
    have hn₀ := L.ncut b₀
    have hlab : h.lab (τ b₀) = τ' (h.toHomeomorph b₀) := (h.comm b₀).symm
    have hnx := L.ncut x
    obtain ⟨hl₀, hh₀⟩ := hE b₀
    obtain ⟨hlx, hhx⟩ := hE x
    have hcx : F.compact.ncut (τ x) = F.loNew (τ x) + F.ncut (τ x) + F.hiNew (τ x) :=
      F.compact_ncut _
    have hcx' : F'.compact.ncut (τ' (h.toHomeomorph x)) =
        F.loNew (τ x) + F.ncut (τ x) + F.hiNew (τ x) := by
      rw [compact_ncut, hlx, hhx, hnx]
    have hpx := F.ncut (τ x)
    by_cases hjl : j < F.loNew (τ b₀)
    · -- the new lower bound
      refine ⟨0, ?_, ?_, ?_⟩
      · have := F.loNew_le (τ x)
        rcases Nat.eq_zero_or_pos (F.loNew (τ x)) with h0 | h0
        · have := (F.lo_cut x (F.loNew_eq_zero h0)).1; omega
        · omega
      · rw [extendCut_eq_of_eqOn hB.continuous_lo (fun b _ ↦ by
          rw [compact_cut_apply, ite_eq_left hjl]) hx, compact_cut_zero_apply]
      · rw [extendCut_eq_of_eqOn hB'.continuous_lo (fun b _ ↦ by
          rw [compact_cut_apply, ite_eq_left (by rw [hlab, hl₀]; exact hjl)]) hx',
          compact_cut_zero_apply]
    by_cases hjn : j < F.loNew (τ b₀) + F.ncut (τ b₀)
    · -- an old cut
      obtain ⟨k, rfl⟩ : ∃ k, j = F.loNew (τ b₀) + k := ⟨j - F.loNew (τ b₀), by omega⟩
      have hk : k < F.ncut (τ b₀) := by omega
      obtain ⟨m, hm, e₁, e₂⟩ := L.land hk hx hx' ⟨b₀, rfl⟩
      have hk' : k < F'.ncut (h.lab (τ b₀)) := by rw [hlab, hn₀]; exact hk
      have hm' : m < F'.ncut (τ' (h.toHomeomorph x)) := by rw [hnx]; exact hm
      refine ⟨F.loNew (τ x) + m, by omega, ?_, ?_⟩
      · rw [compact_extendCut_old hk, e₁, F.compact_cut_old hm]
      · have e₃ : F'.loNew (h.lab (τ b₀)) = F.loNew (τ b₀) := by rw [hlab, hl₀]
        rw [← e₃, compact_extendCut_old hk', e₂, ← hlx, F'.compact_cut_old hm']
    · -- the new upper bound
      have hj' : j ≥ F.loNew (τ b₀) + F.ncut (τ b₀) := by omega
      refine ⟨F.compact.ncut (τ x) - 1, ?_, ?_, ?_⟩
      · rw [hcx]
        have := F.hiNew_le (τ x)
        rcases Nat.eq_zero_or_pos (F.hiNew (τ x)) with h0 | h0
        · have := (F.hi_cut x (F.hiNew_eq_zero h0)).1; omega
        · omega
      · rw [extendCut_eq_of_eqOn hB.continuous_hi (fun b _ ↦ by
          rw [compact_cut_apply, ite_eq_right hjl, ite_eq_right hjn]) hx, compact_cut_last_apply]
      · rw [extendCut_eq_of_eqOn hB'.continuous_hi (fun b _ ↦ by
          rw [compact_cut_apply, ite_eq_right (by rw [hlab, hl₀]; exact hjl),
            ite_eq_right (by rw [hlab, hl₀, hn₀]; exact hjn)]) hx',
          show F.compact.ncut (τ x) - 1 = F'.compact.ncut (τ' (h.toHomeomorph x)) - 1 by
            rw [hcx, hcx'], compact_cut_last_apply]

end MixedLand

/-! ### Isomorphisms of entrance path 1-truss bundles match end types -/

section EndMatchIso

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle)
  {α : FPos τ ≃o FPos τ'} (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') α)

lemma exists_isoFibGen_eq {x : FPos τ} (b : F'.Fib (α x)) :
    ∃ a : F.Fib x, isoFibGen hΦ hΦ' c a = b := by
  set a := c.toOrderIso.symm b.1
  have ha : F.fproj a = x := by
    have h1 := c.proj_apply a
    rw [show c.toOrderIso a = b.1 from c.toOrderIso.apply_symm_apply _] at h1
    change F'.fproj b.1 = _ at h1
    exact α.injective (h1.symm.trans b.2)
  exact ⟨⟨a, ha⟩, Subtype.ext (c.toOrderIso.apply_symm_apply b.1)⟩

include hΦ hΦ' c in
/-- **Isomorphisms of entrance path 1-truss bundles keep the lowest heights**: the lowest sheets
correspond, and keep their dimension. -/
theorem IsoOver.minH_eq (x : FPos τ) : F'.minH (α x).1 = F.minH x.1 := by
  set e₀ := Fib.mk (F := F) x le_rfl (minH_le_maxH x)
  have hframe : ∀ a b : F.Fib x,
      ht (isoFibGen hΦ hΦ' c a) ≤ ht (isoFibGen hΦ hΦ' c b) ↔ ht a ≤ ht b :=
    fun a b ↦ c.frame_iff (b := x) a b
  have hlow : ht (isoFibGen hΦ hΦ' c e₀) = F'.minH (α x).1 := by
    refine le_antisymm ?_ (ht_mem _).1
    obtain ⟨a, ha⟩ := exists_isoFibGen_eq hΦ hΦ' c
      (Fib.mk (F := F') (α x) le_rfl (minH_le_maxH (α x)))
    have h1 := (hframe e₀ a).2 (ht_mem a).1
    rw [ha] at h1
    exact h1
  have hd := c.dim_eq e₀.1
  change (if (c.toOrderIso e₀.1).1.2 % 2 = 0 then (1 : Fin 2) else 0) =
    if F.minH x.1 % 2 = 0 then 1 else 0 at hd
  change ht (isoFibGen hΦ hΦ' c e₀) = _ at hlow
  have hl : (c.toOrderIso e₀.1).1.2 = F'.minH (α x).1 := hlow
  rw [hl] at hd
  have h₁ : F.minH x.1 ≤ 1 := by unfold minH; split_ifs <;> omega
  have h₂ : F'.minH (α x).1 ≤ 1 := by unfold minH; split_ifs <;> omega
  split_ifs at hd <;> omega

include hΦ hΦ' c in
/-- The highest heights correspond too. -/
theorem IsoOver.maxH_eq (x : FPos τ) : F'.maxH (α x).1 = F.maxH x.1 :=
  (IsoOver.ht_eq_gen hΦ hΦ' c (IsoOver.minH_eq hΦ hΦ' c x)
    (Fib.mk x le_rfl (minH_le_maxH x))).2

include hΦ hΦ' c in
/-- The sheets correspond. -/
lemma isoOver_val_gen (a : FPos F.tot) : (c.toOrderIso a).1 = ((α (F.fproj a)).1, a.1.2) := by
  have h1 := (IsoOver.ht_eq_gen hΦ hΦ' c (IsoOver.minH_eq hΦ hΦ' c _) ⟨a, rfl⟩).1
  have h2 := c.proj_apply a
  change F'.fproj (c.toOrderIso a) = α (F.fproj a) at h2
  refine Prod.ext ?_ h1
  have := congrArg Subtype.val h2
  simpa using this

end EndMatchIso

section EndMatchIso'

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle)
  (h : StratHomeo τ τ') (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') h.fposIso)

lemma fposIso_mk (x : X) : (h.fposIso ⟨τ x, ⟨x, rfl⟩⟩).1 = τ' (h.toHomeomorph x) := by
  change h.lab (τ x) = _
  exact (h.comm x).symm

include hΦ hΦ' c in
/-- **Isomorphisms of entrance path 1-truss bundles match end types.** -/
theorem IsoOver.endMatch : EndMatch F F' h := by
  intro x
  set y : FPos τ := ⟨τ x, ⟨x, rfl⟩⟩
  have hmin := IsoOver.minH_eq hΦ hΦ' c y
  have hmax := IsoOver.maxH_eq hΦ hΦ' c y
  rw [fposIso_mk] at hmin hmax
  change F'.minH (τ' (h.toHomeomorph x)) = F.minH (τ x) at hmin
  change F'.maxH (τ' (h.toHomeomorph x)) = F.maxH (τ x) at hmax
  have hc := fun (hc : F.hiClosed (τ x)) ↦ (F.hi_cut x hc).1
  have hc' := fun (hc : F'.hiClosed (τ' (h.toHomeomorph x))) ↦
    (F'.hi_cut (h.toHomeomorph x) hc).1
  unfold minH at hmin
  unfold maxH at hmax
  unfold loNew hiNew
  constructor
  · split_ifs at hmin ⊢ <;> omega
  · split_ifs at hmax ⊢ <;> first | rfl | (have := hc ‹_›; omega) | (have := hc' ‹_›; omega)

include hΦ hΦ' c in
/-- **Isomorphisms of entrance path 1-truss bundles keep numbers of cuts.** -/
theorem ncut_eq_of_isoOver_gen (x : X) : F'.ncut (τ' (h.toHomeomorph x)) = F.ncut (τ x) := by
  set y : FPos τ := ⟨τ x, ⟨x, rfl⟩⟩
  have hmax := IsoOver.maxH_eq hΦ hΦ' c y
  rw [fposIso_mk] at hmax
  change F'.maxH (τ' (h.toHomeomorph x)) = F.maxH (τ x) at hmax
  have he := (IsoOver.endMatch hΦ hΦ' h c x).2
  unfold maxH at hmax
  unfold hiNew at he
  split_ifs at hmax he <;> omega

include hΦ hΦ' c in
/-- The landing data of an isomorphism of entrance path 1-truss bundles of families with singular
limits, any end types. -/
lemma LandData.of_isoOver_gen (hL : F.HasSingularLimits) (hL' : F'.HasSingularLimits)
    (hB' : F'.IsBundle) : LandData F F' h :=
  LandData.of_val hL hL' hB' h c.toOrderIso
    (fun a ↦ by rw [isoOver_val_gen hΦ hΦ' c a]; rfl)
    (ncut_eq_of_isoOver_gen hΦ hΦ' h c)

end EndMatchIso'

/-! ### The bundle isomorphism, mixed ends -/

section KappaMixed

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hB : F.IsBundle) (hB' : F'.IsBundle)
  (hL : F.HasSingularLimits) (hL' : F'.HasSingularLimits) (h : StratHomeo τ τ')
  (L : LandData F F' h) (hE : EndMatch F F' h) {P : Type w} [PartialOrder P] [Fintype P]
  [DecidableEq P] (M : CellModel τ' P)

/-- The bundle isomorphism of the compactifications. -/
abbrev kappaCptMixed : StratHomeo F.compact.tot F'.compact.tot :=
  kappaStrat (hB.compact hL).1 (hB'.compact hL').1 h (L.compactMixed hB hB' hE) M

lemma height_kappaCptMixed (q : F.compact.total) :
    F'.compact.height ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph q).1.1
      ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph q).1.2 = F.compact.height q.1.1 q.1.2 :=
  height_kappa _ _ _ _ _ q

lemma height_kappaCptMixed_symm (q : F'.compact.total) :
    F.compact.height ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph.symm q).1.1
      ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph.symm q).1.2 =
      F'.compact.height q.1.1 q.1.2 :=
  congrArg Prod.snd ((kappaCptMixed hB hB' hL hL' h L hE M).comm_symm q)

/-- **The bundle isomorphism, mixed ends**, the restriction of that of the compactifications, as a
homeomorphism of total spaces. -/
def kappaMixedHomeo : F.total ≃ₜ F'.total :=
  homeoRestrict F.total_subset_compact F'.total_subset_compact
    (kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph
    (fun z hz ↦ by
      have hb : ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph
          ⟨z, F.total_subset_compact hz⟩).1.1 = h.toHomeomorph z.1 := rfl
      have he := height_kappaCptMixed hB hB' hL hL' h L hE M ⟨z, F.total_subset_compact hz⟩
      have hc : F.compact.height z.1 z.2 = F.height z.1 z.2 + 2 * F.loNew (τ z.1) :=
        compact_height hz
      have hle : F.height z.1 z.2 ≤ 2 * F.ncut (τ z.1) := F.height_le ⟨z, hz⟩
      have hn := L.ncut z.1
      obtain ⟨hl, hh⟩ := hE z.1
      have hnc := compact_ncut (F := F') (τ' (h.toHomeomorph z.1))
      refine mem_total_of_compact_height_mixed
        ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph _).2 ?_ ?_
      · rw [he, hb, hl, hc]; omega
      · rw [he, hb, hh, hnc, hn, hl, hh, hc]; omega)
    (fun w hw ↦ by
      have hb : ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph.symm
          ⟨w, F'.total_subset_compact hw⟩).1.1 = h.toHomeomorph.symm w.1 :=
        kappaStrat_symm_fst _ _ _ _ _ _
      have he := height_kappaCptMixed_symm hB hB' hL hL' h L hE M ⟨w, F'.total_subset_compact hw⟩
      have hc : F'.compact.height w.1 w.2 = F'.height w.1 w.2 + 2 * F'.loNew (τ' w.1) :=
        compact_height hw
      have hle : F'.height w.1 w.2 ≤ 2 * F'.ncut (τ' w.1) := F'.height_le ⟨w, hw⟩
      have hn := L.ncut (h.toHomeomorph.symm w.1)
      obtain ⟨hl, hh⟩ := hE (h.toHomeomorph.symm w.1)
      rw [Homeomorph.apply_symm_apply] at hn hl hh
      have hnc := compact_ncut (F := F) (τ (h.toHomeomorph.symm w.1))
      refine mem_total_of_compact_height_mixed
        ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph.symm _).2 ?_ ?_
      · rw [he, hb, ← hl, hc]; omega
      · rw [he, hb, hnc, ← hn, ← hl, ← hh, hc]; omega)

lemma kappaMixedHomeo_apply (q : F.total) : (kappaMixedHomeo hB hB' hL hL' h L hE M q).1 =
    ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph ⟨q.1, F.total_subset_compact q.2⟩).1 :=
  rfl

lemma kappaMixedHomeo_symm_apply (q : F'.total) :
    ((kappaMixedHomeo hB hB' hL hL' h L hE M).symm q).1 =
    ((kappaCptMixed hB hB' hL hL' h L hE M).toHomeomorph.symm
      ⟨q.1, F'.total_subset_compact q.2⟩).1 :=
  rfl

/-- **The bundle isomorphism, mixed ends, as a stratified homeomorphism**: the sheet `(s, k)`
goes to `(lab s, k)`. -/
def kappaMixedStrat : StratHomeo F.tot F'.tot where
  toHomeomorph := kappaMixedHomeo hB hB' hL hL' h L hE M
  lab t := (h.lab t.1, t.2)
  labInv t := (h.labInv t.1, t.2)
  comm q := by
    set k := kappaCptMixed hB hB' hL hL' h L hE M
    set y := (k.toHomeomorph ⟨q.1, F.total_subset_compact q.2⟩).1.2
    have he : F'.compact.height (h.toHomeomorph q.1.1) y = F.compact.height q.1.1 q.1.2 :=
      height_kappaCptMixed hB hB' hL hL' h L hE M ⟨q.1, F.total_subset_compact q.2⟩
    have hc : F.compact.height q.1.1 q.1.2 = F.height q.1.1 q.1.2 + 2 * F.loNew (τ q.1.1) :=
      compact_height q.2
    have hc' : F'.compact.height (h.toHomeomorph q.1.1) y =
        F'.height (h.toHomeomorph q.1.1) y + 2 * F'.loNew (τ' (h.toHomeomorph q.1.1)) :=
      compact_height (kappaMixedHomeo hB hB' hL hL' h L hE M q).2
    have hl := (hE q.1.1).1
    refine Prod.ext (h.comm q.1.1) ?_
    change F'.height (h.toHomeomorph q.1.1) y = F.height q.1.1 q.1.2
    omega
  comm_symm q := by
    refine Prod.ext ?_ ?_
    · change τ ((kappaMixedHomeo hB hB' hL hL' h L hE M).symm q).1.1 = h.labInv (τ' q.1.1)
      rw [kappaMixedHomeo_symm_apply, kappaStrat_symm_fst, h.comm_symm]
    · set k := kappaCptMixed hB hB' hL hL' h L hE M
      set y := (k.toHomeomorph.symm ⟨q.1, F'.total_subset_compact q.2⟩).1.2
      set b := (k.toHomeomorph.symm ⟨q.1, F'.total_subset_compact q.2⟩).1.1
      have hb : b = h.toHomeomorph.symm q.1.1 := kappaStrat_symm_fst _ _ _ _ _ _
      have he : F.compact.height b y = F'.compact.height q.1.1 q.1.2 :=
        height_kappaCptMixed_symm hB hB' hL hL' h L hE M ⟨q.1, F'.total_subset_compact q.2⟩
      have hc : F'.compact.height q.1.1 q.1.2 =
          F'.height q.1.1 q.1.2 + 2 * F'.loNew (τ' q.1.1) := compact_height q.2
      have hc' : F.compact.height b y = F.height b y + 2 * F.loNew (τ b) :=
        compact_height ((kappaMixedHomeo hB hB' hL hL' h L hE M).symm q).2
      have hl := (hE b).1
      rw [hb, Homeomorph.apply_symm_apply] at hl
      rw [← hb] at hl
      change F.height b y = F'.height q.1.1 q.1.2
      omega

lemma kappaMixed_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    ((kappaMixedStrat hB hB' hL hL' h L hE M).toHomeomorph q).1.2 <
      ((kappaMixedStrat hB hB' hL hL' h L hE M).toHomeomorph q').1.2 :=
  kappa_strictMono (hB.compact hL).1 (hB'.compact hL').1 h (L.compactMixed hB hB' hE) M
    (q := ⟨q.1, F.total_subset_compact q.2⟩) (q' := ⟨q'.1, F.total_subset_compact q'.2⟩) hb hlt

lemma kappaMixedStrat_symm_fst (q' : F'.total) :
    ((kappaMixedStrat hB hB' hL hL' h L hE M).toHomeomorph.symm q').1.1 =
      h.toHomeomorph.symm q'.1.1 :=
  kappaStrat_symm_fst _ _ _ _ _ _

/-- **The bundle isomorphism, mixed ends** (DD Constr 4.92 through fibrewise compactification,
over a cellular base) as a map of 1-mesh bundles. -/
def kappaMixedHom : Hom F F' h.toStratMap where
  toStratMap := (kappaMixedStrat hB hB' hL hL' h L hE M).toStratMap
  fst _ := rfl
  mono q q' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (kappaMixed_strictMono hB hB' hL hL' h L hE M hb hlt).le
    · have : q = q' := Subtype.ext (Prod.ext hb heq)
      rw [this]

/-- **The inverse bundle isomorphism, mixed ends.** -/
def kappaMixedInvHom : Hom F' F h.symm.toStratMap where
  toStratMap := (kappaMixedStrat hB hB' hL hL' h L hE M).symm.toStratMap
  fst q' := kappaMixedStrat_symm_fst hB hB' hL hL' h L hE M q'
  mono q₁ q₂ hb hle := by
    set k := kappaMixedStrat hB hB' hL hL' h L hE M
    by_contra hlt
    push Not at hlt
    have hb' : (k.toHomeomorph.symm q₂).1.1 = (k.toHomeomorph.symm q₁).1.1 := by
      rw [kappaMixedStrat_symm_fst, kappaMixedStrat_symm_fst, hb]
    have := kappaMixed_strictMono hB hB' hL hL' h L hE M hb' hlt
    change (k.toHomeomorph (k.toHomeomorph.symm q₂)).1.2 <
      (k.toHomeomorph (k.toHomeomorph.symm q₁)).1.2 at this
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    exact absurd hle (not_le.2 this)

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] in
include hB hB' hL hL' M in
/-- **Conservativity for 1-mesh bundles with singular limits over a cellular base, any end
types** (DD Prop 4.86, extended through fibrewise compactification): 1-mesh bundles with singular limits over stratified
homeomorphic bases, the second with a cellular model, whose entrance path 1-truss bundles are
isomorphic over the homeomorphism, are isomorphic over it, by mutually inverse maps of 1-mesh
bundles. -/
theorem exists_hom_of_isoOver_mixed (hΦ : F.IsEntrBundle) (hΦ' : F'.IsEntrBundle)
    (c : (F.entrBundleGen hΦ).IsoOver (F'.entrBundleGen hΦ') h.fposIso) :
    ∃ (k : Hom F F' h.toStratMap) (k' : Hom F' F h.symm.toStratMap),
      (∀ q, k'.toFun (k.toFun q) = q) ∧ ∀ q', k.toFun (k'.toFun q') = q' :=
  have L := LandData.of_isoOver_gen hΦ hΦ' h c hL hL' hB'
  have hE := IsoOver.endMatch hΦ hΦ' h c
  ⟨kappaMixedHom hB hB' hL hL' h L hE M, kappaMixedInvHom hB hB' hL hL' h L hE M,
    (kappaMixedStrat hB hB' hL hL' h L hE M).toHomeomorph.symm_apply_apply,
    (kappaMixedStrat hB hB' hL hL' h L hE M).toHomeomorph.apply_symm_apply⟩

end KappaMixed

/-- **Families over the point have singular limits.** -/
theorem hasSingularLimits_point (F : MeshFamily pointStrat.{u, v}) : F.HasSingularLimits := by
  intro r i hi b _
  have e : pointStrat b = r := Subsingleton.elim _ _
  refine ⟨i, e ▸ hi, ?_⟩
  rw [e]
  exact (continuous_of_discreteTopology (f := F.cut r i)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

end MeshFamily

/-! ### Conservativity for 1-meshes -/

/-- **Conservativity of `ETrs` for 1-meshes, any end types** (DD Prop 4.83 over the
point, `n = 1`): 1-meshes with isomorphic entrance path trusses are isomorphic. -/
theorem etrsConserv_one {M M' : NMesh 1} (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
    (hΦ : M.HasEntrBundles) (hΦ' : M'.HasEntrBundles)
    (hI : Nonempty (Tower.Iso (ETrsGen M hΦ) (ETrsGen M' hΦ') (OrderIso.refl _))) :
    M.Isomorphic M' := by
  obtain ⟨F, T⟩ := M
  obtain ⟨F', T'⟩ := M'
  obtain ⟨hF, _⟩ := hM
  obtain ⟨hF', _⟩ := hM'
  obtain ⟨⟨c, _⟩⟩ : Nonempty (Tower.Iso (ETrsGen (n := 1) (σ := pointStrat) ⟨F, T⟩ ⟨hΦ.1, trivial⟩)
    (ETrsGen (n := 1) (σ := pointStrat) ⟨F', T'⟩ ⟨hΦ'.1, trivial⟩) (OrderIso.refl _)) := hI
  obtain ⟨k, k', hk, hk'⟩ := MeshFamily.exists_hom_of_isoOver_mixed hF hF'
    (MeshFamily.hasSingularLimits_point F) (MeshFamily.hasSingularLimits_point F')
    (StratHomeo.refl pointStrat) fposPointModel hΦ.1 hΦ'.1
    (Bundle.IsoOver.cast c fposIso_point_eq)
  exact ⟨⟨k, PUnit.unit⟩, ⟨k', PUnit.unit⟩, ⟨hk, trivial⟩, ⟨hk', trivial⟩⟩

/-- 1-mesh bundle towers over the point have singular limits. -/
theorem MeshTower.hasSingularLimits_one (M : NMesh 1) : M.HasSingularLimits :=
  ⟨MeshFamily.hasSingularLimits_point _, trivial⟩

/-- **Every 1-mesh is isomorphic to the classifying mesh of a general 1-truss**, namely of its
entrance path truss (DD Prop 4.83 with Obs 4.121, `n = 1`, any end types). -/
theorem exists_isomorphic_CMshGen_one (M : NMesh 1) (hM : M.IsBundleTower) :
    ∃ T, M.Isomorphic (CMshGen T) := by
  have hΦ : M.HasEntrBundles :=
    MeshTower.hasEntrBundles_of_isBundleTower M hM (MeshTower.hasSingularLimits_one M)
  set T := (ETrsGen M hΦ).reBase (B' := PartOrd.of PUnit.{1}) pointModel.{0, 0, 0}.fposIso.symm
  refine ⟨T, ?_⟩
  obtain ⟨h, k, hhk, hkh⟩ := etrsConserv_one (isBundleTower_CMshGen _) hM (hasEntrBundles_CMshGen _) hΦ
    ⟨((etrsCMshGenIso T).trans (Tower.reBaseIso _ _)).cast fposIso_point_eq⟩
  exact ⟨k, h, hkh, hhk⟩

end FCT.Mesh
