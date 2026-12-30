module

public import FCT.Realization.DegMshGen

/-!
# Locally compact stage totals of meshes with monotone open ends

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Prop 4.99, Prop 4.102 and
Rmk 4.101 for mixed meshes. The lift method for the weak faithfulness of `ETrs` on mixed meshes
needs the stage totals of the source to be locally compact (`MeshTower.HasLCTotals`). A mixed
2-mesh can fail this (FCT/Realization/NotLocallyCompact.lean): there, the lower end of the top
stage is open over a stratum and closed over a stratum in its closure. This file shows that this is
the only obstruction.

* `MeshFamily.eventually_loClosed`, `MeshFamily.eventually_hiClosed`: over a base with finitely
  many strata, if open ends stay open along entrance paths (`MeshFamily.RegEndsMono`), a closed end
  stays closed nearby.
* **`MeshFamily.isLocallyClosed_total`**, **`MeshFamily.locallyCompactSpace_total`**: the total
  space of a 1-mesh bundle with monotone open ends is locally closed in `B × ℝ`, hence locally
  compact over a locally compact base.
* `MeshTower.AllRegEndsMono` (every stage, the top included, has monotone open ends),
  `MeshTower.AllRegEndsMono.regEndsMono`, `MeshTower.allRegEndsMono_of_isOpenTower`,
  `MeshTower.allRegEndsMono_of_isClosedTower`, **`MeshTower.hasLCTotals_of_allRegEndsMono`**.
* **`NMesh.allRegEndsMono_one`**, **`NMesh.hasLCTotals_one`**: every 1-mesh qualifies.
* Mixed `n`-meshes without the hypothesis `HasLCTotals`, when the source has monotone open ends at
  every stage, and for all 1-meshes:
  * `NMesh.contractibleSpace_homFib_of_allRegEndsMono`, `NMesh.contractibleSpace_regFib_of_allRegEndsMono`,
    `NMesh.contractibleSpace_degMshFib_full_of_allRegEndsMono`;
  * `NMesh.contractibleSpace_homFib_one`, `NMesh.contractibleSpace_regFib_one`,
    `NMesh.contractibleSpace_degMshFib_full_one`;
  * the weak equivalence on mesh degeneracies, `NMesh.DegWeakEquivMixed`,
    `NMesh.degWeakEquivMixed`, **`NMesh.degWeakEquivMixed_of_allRegEndsMono`**,
    **`NMesh.degWeakEquivMixed_one`**, bundled as `MeshDegWeakEquivMixedMono` /
    **`meshDegWeakEquivMixedMono`** and `MeshDegWeakEquivOne` / **`meshDegWeakEquivOne`**.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

universe u v w

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  [Finite (FPos σ)] (F : MeshFamily σ)

omit [Finite (FPos σ)] in
/-- A point lying in the closure of a stratum is reached from it by an entrance path. -/
lemma fpos_le_of_mem_closure {b₀ : B} (s : FPos σ) (hb : b₀ ∈ closure (σ ⁻¹' {s.1})) :
    s ≤ (⟨σ b₀, b₀, rfl⟩ : FPos σ) :=
  Relation.ReflTransGen.single ⟨b₀, hb, rfl⟩

/-- Over a base with finitely many strata, a property of strata that passes from a stratum to
every stratum reached from it by an entrance path holds near every point where it holds. -/
lemma eventually_of_le_imp {P : S → Prop}
    (hP : ∀ ⦃x y : FPos σ⦄, x ≤ y → ¬ P x.1 → ¬ P y.1) {b₀ : B} (h : P (σ b₀)) :
    ∀ᶠ b in 𝓝 b₀, P (σ b) := by
  have key : ∀ s : FPos σ, ∀ᶠ b in 𝓝 b₀, ¬ P s.1 → b ∉ σ ⁻¹' {s.1} := by
    intro s
    by_cases hs : P s.1
    · exact Eventually.of_forall fun _ h' ↦ (h' hs).elim
    · have hn : b₀ ∉ closure (σ ⁻¹' {s.1}) := fun hb ↦ hP (fpos_le_of_mem_closure s hb) hs h
      rw [mem_closure_iff_frequently, not_frequently] at hn
      exact hn.mono fun _ hb _ ↦ hb
  filter_upwards [(eventually_all (ι := FPos σ)).2 key] with b hb
  by_contra hn
  exact hb ⟨σ b, b, rfl⟩ hn rfl

variable {F}

/-- Over a base with finitely many strata, when open lower ends stay open along entrance paths, a
closed lower end stays closed nearby. -/
lemma eventually_loClosed (hM : F.RegEndsMono) {b₀ : B} (h : F.loClosed (σ b₀)) :
    ∀ᶠ b in 𝓝 b₀, F.loClosed (σ b) :=
  eventually_of_le_imp (P := F.loClosed) (fun _ _ hxy ↦ (hM hxy).1) h

/-- Over a base with finitely many strata, when open upper ends stay open along entrance paths, a
closed upper end stays closed nearby. -/
lemma eventually_hiClosed (hM : F.RegEndsMono) {b₀ : B} (h : F.hiClosed (σ b₀)) :
    ∀ᶠ b in 𝓝 b₀, F.hiClosed (σ b) :=
  eventually_of_le_imp (P := F.hiClosed) (fun _ _ hxy ↦ (hM hxy).2) h

/-- **The total space of a 1-mesh bundle with monotone open ends is locally closed**, over a base
with finitely many strata: near each of its points it agrees with the closed region between the
framing bounds. -/
theorem isLocallyClosed_total (hF : F.IsBundle) (hM : F.RegEndsMono) :
    IsLocallyClosed F.total := by
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  rintro p₀ hp₀
  rw [isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet]
  refine ⟨{p : B × ℝ | F.lo p.1 ≤ p.2 ∧ p.2 ≤ F.hi p.1},
    (isClosed_le (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hF.continuous_hi.comp continuous_fst)), ?_⟩
  have hlo : ∀ᶠ p : B × ℝ in 𝓝 p₀, p.2 = F.lo p.1 → F.loClosed (σ p.1) := by
    by_cases hc : F.loClosed (σ p₀.1)
    · exact (continuous_fst.continuousAt.eventually (eventually_loClosed hM hc)).mono
        fun _ h _ ↦ h
    · have hlt : F.lo p₀.1 < p₀.2 := hp₀.1.resolve_right fun h ↦ hc h.1
      have := (continuous_snd.sub (hF.continuous_lo.comp continuous_fst)).continuousAt
        (x := p₀) |>.eventually_ne (sub_ne_zero.2 hlt.ne')
      exact this.mono fun _ h he ↦ (h (sub_eq_zero.2 he)).elim
  have hhi : ∀ᶠ p : B × ℝ in 𝓝 p₀, p.2 = F.hi p.1 → F.hiClosed (σ p.1) := by
    by_cases hc : F.hiClosed (σ p₀.1)
    · exact (continuous_fst.continuousAt.eventually (eventually_hiClosed hM hc)).mono
        fun _ h _ ↦ h
    · have hlt : p₀.2 < F.hi p₀.1 := hp₀.2.resolve_right fun h ↦ hc h.1
      have := ((hF.continuous_hi.comp continuous_fst).sub continuous_snd).continuousAt
        (x := p₀) |>.eventually_ne (sub_ne_zero.2 hlt.ne')
      exact this.mono fun _ h he ↦ (h (sub_eq_zero.2 he.symm)).elim
  filter_upwards [hlo, hhi] with p h₁ h₂
  refine ⟨fun hp ↦ ⟨F.lo_le_of_mem hp, F.le_hi_of_mem hp⟩, fun ⟨hl, hh⟩ ↦ ⟨?_, ?_⟩⟩
  · exact hl.lt_or_eq.imp_right fun h ↦ ⟨h₁ h.symm, h.symm⟩
  · exact hh.lt_or_eq.imp_right fun h ↦ ⟨h₂ h, h⟩

/-- **The total space of a 1-mesh bundle with monotone open ends over a locally compact base with
finitely many strata is locally compact.** -/
theorem locallyCompactSpace_total [LocallyCompactSpace B] (hF : F.IsBundle)
    (hM : F.RegEndsMono) : LocallyCompactSpace F.total :=
  (isLocallyClosed_total hF hM).locallyCompactSpace

end MeshFamily

namespace MeshTower

/-- A mesh tower has **monotone open ends at every stage**, the top included: along every arrow of
the entrance path poset of the base of a stage, an open lower (upper) end of its fibres stays
open (`MeshFamily.RegEndsMono`). Open and closed towers have this property, and so does every
tower of height one over the point. -/
def AllRegEndsMono : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → MeshTower n σ → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, ⟨F, T⟩ => F.RegEndsMono ∧ AllRegEndsMono T

/-- Monotone open ends at every stage give monotone open ends below the top. -/
theorem AllRegEndsMono.regEndsMono : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {T : MeshTower n σ} →
    T.AllRegEndsMono → T.RegEndsMono
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, _⟩, ⟨hF, hT⟩ => ⟨fun _ ↦ hF, AllRegEndsMono.regEndsMono hT⟩

/-- **Open towers have monotone open ends at every stage.** -/
theorem allRegEndsMono_of_isOpenTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {T : MeshTower n σ} →
    T.IsOpenTower → T.AllRegEndsMono
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, σ, _, ⟨_, _⟩, ⟨hF, hT⟩ =>
    ⟨fun _ y _ ↦ by
      obtain ⟨b, hb⟩ := y.2
      have hb : σ b = y.1 := hb
      exact ⟨fun _ ↦ hb ▸ (hF.2 b).1, fun _ ↦ hb ▸ (hF.2 b).2⟩,
      allRegEndsMono_of_isOpenTower hT⟩

/-- **Closed towers have monotone open ends at every stage**, vacuously. -/
theorem allRegEndsMono_of_isClosedTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {T : MeshTower n σ} →
    T.IsClosedTower → T.AllRegEndsMono
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, σ, _, ⟨_, _⟩, ⟨hF, hT⟩ =>
    ⟨fun x _ _ ↦ by
      obtain ⟨b, hb⟩ := x.2
      have hb : σ b = x.1 := hb
      exact ⟨fun h ↦ (h (hb ▸ (hF.2 b).1)).elim, fun h ↦ (h (hb ▸ (hF.2 b).2)).elim⟩,
      allRegEndsMono_of_isClosedTower hT⟩

/-- **A mesh bundle tower with monotone open ends at every stage, over a locally compact base with
finitely many strata, has locally compact stage totals.** -/
theorem hasLCTotals_of_allRegEndsMono : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [LocallyCompactSpace B] → {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] →
    [Finite (FPos σ)] → {T : MeshTower n σ} → T.IsBundleTower → T.AllRegEndsMono →
    T.HasLCTotals
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, ⟨F, _⟩, ⟨hF, hT⟩, ⟨hM, hMT⟩ =>
    have : LocallyCompactSpace F.total := MeshFamily.locallyCompactSpace_total hF hM
    ⟨this, hasLCTotals_of_allRegEndsMono hT hMT⟩

end MeshTower

namespace NMesh

/-- **Every 1-mesh has monotone open ends at every stage**: its only stage lies over the point. -/
theorem allRegEndsMono_one (M : NMesh 1) : M.AllRegEndsMono :=
  match M with
  | ⟨_, _⟩ => ⟨fun x y _ ↦ by
      obtain rfl := Subsingleton.elim x y
      exact ⟨id, id⟩, trivial⟩

/-- **Every 1-mesh has a locally compact total space.** -/
theorem hasLCTotals_one (M : NMesh 1) (hM : M.IsBundleTower) : M.HasLCTotals :=
  MeshTower.hasLCTotals_of_allRegEndsMono hM M.allRegEndsMono_one

/-- An `n`-mesh with monotone open ends at every stage has locally compact stage totals. -/
theorem hasLCTotals_of_allRegEndsMono {n : ℕ} (M : NMesh n) (hM : M.IsBundleTower)
    (hR : M.AllRegEndsMono) : M.HasLCTotals :=
  MeshTower.hasLCTotals_of_allRegEndsMono hM hR

/-! ### Mixed meshes with monotone open ends -/

section Mixed

variable {n : ℕ} (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
  (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)

/-- The entrance path truss of an `n`-mesh with monotone open ends below the top has monotone
regular ends below the top. -/
theorem regEndsMono_etrs_of_allRegEndsMono (hR : M.AllRegEndsMono) :
    (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono :=
  regEndsMono_ETrsGen M hR.regEndsMono _

include hU' in
/-- **Weak faithfulness and fullness of `ETrs` for mixed `n`-meshes whose source has monotone open
ends at every stage** (DD Prop 4.99 via Prop 4.102): for `n`-meshes with singular limits, when the
source has monotone open ends at every stage and the entrance path truss of the target has
monotone regular ends below the top, the fibre of `ETrs` on all maps over every map of entrance
path trusses is nonempty and contractible. -/
theorem contractibleSpace_homFib_of_allRegEndsMono (hR : M.AllRegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_homFib_mixed M M' hM hM' hL hL' (regEndsMono_etrs_of_allRegEndsMono M hM hL hR)
    hU' (M.hasLCTotals_of_allRegEndsMono hM hR) c

include hU' in
/-- **Weak faithfulness and fullness of `ETrs` on regular maps of mixed `n`-meshes whose source has
monotone open ends at every stage**: under the hypotheses of
`contractibleSpace_homFib_of_allRegEndsMono`, the fibre of `ETrs` on regular maps over every
regular map of entrance path trusses is nonempty and contractible. -/
theorem contractibleSpace_regFib_of_allRegEndsMono (hR : M.AllRegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsRegular) :
    (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_regFib_mixed M M' hM hM' hL hL' (regEndsMono_etrs_of_allRegEndsMono M hM hL hR)
    hU' (M.hasLCTotals_of_allRegEndsMono hM hR) c hc

include hU' in
/-- **Weak faithfulness and fullness on mesh degeneracies of mixed `n`-meshes whose source has
monotone open ends at every stage** (DD Rmk 4.101 for degeneracies): under the hypotheses of
`contractibleSpace_homFib_of_allRegEndsMono`, over every degeneracy of entrance path trusses the
fibre of `ETrs` on mesh degeneracies is nonempty and contractible. -/
theorem contractibleSpace_degMshFib_full_of_allRegEndsMono (hR : M.AllRegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_degMshFib_mixed_full M M' hM hM' hL hL'
    (regEndsMono_etrs_of_allRegEndsMono M hM hL hR) hU' (M.hasLCTotals_of_allRegEndsMono hM hR) c
    hc

/-- **`ETrs` on mesh degeneracies `M → M'` is a weak equivalence onto truss degeneracies**: the map
`ETrs` from the space of mesh degeneracies to the discrete set of degeneracies of entrance path
trusses is a homotopy equivalence and a bijection on path components, and all homotopy groups of
positive dimension of the space of mesh degeneracies vanish. -/
def DegWeakEquivMixed : Prop :=
  (∃ g : C(NMesh.DegTrussHomMixed M M' hM hM' hL hL',
      MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (NMesh.etrsDegMshMapMixed M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((NMesh.etrsDegMshMapMixed M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _)) ∧
  (∃ E : ZerothHomotopy (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) ≃
      NMesh.DegTrussHomMixed M M' hM hM' hL hL',
    ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsDegMshMapMixed M M' hM hM' hL hL' e) ∧
  ∀ (N : Type) [Nonempty N] (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
    Subsingleton (HomotopyGroup N (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) e)

include hU' in
/-- `ETrs` on mesh degeneracies of mixed `n`-meshes is a weak equivalence onto truss
degeneracies when the entrance path trusses have monotone regular ends below the top and the
source has locally compact stage totals (`meshDegWeakEquivMixed`). -/
theorem degWeakEquivMixed
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hLC : M.HasLCTotals) : DegWeakEquivMixed M M' hM hM' hL hL' :=
  meshDegWeakEquivMixed n M M' hM hM' hL hL' hU hU' hLC

include hU' in
/-- **`ETrs` on mesh degeneracies of mixed `n`-meshes is a weak equivalence onto truss
degeneracies when the source has monotone open ends at every stage** and the entrance path truss
of the target has monotone regular ends below the top: no local compactness hypothesis. -/
theorem degWeakEquivMixed_of_allRegEndsMono (hR : M.AllRegEndsMono) :
    DegWeakEquivMixed M M' hM hM' hL hL' :=
  degWeakEquivMixed M M' hM hM' hL hL' hU' (regEndsMono_etrs_of_allRegEndsMono M hM hL hR)
    (M.hasLCTotals_of_allRegEndsMono hM hR)

end Mixed

/-! ### All 1-meshes -/

section One

variable (M M' : NMesh 1) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)

/-- **Weak faithfulness and fullness of `ETrs` for 1-meshes** of any end types (DD Prop 4.99 via
Prop 4.102): the fibre of `ETrs` on all maps over every map of entrance path trusses is nonempty
and contractible. -/
theorem contractibleSpace_homFib_one
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_homFib_of_allRegEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_one _)
    M.allRegEndsMono_one c

/-- **Weak faithfulness and fullness of `ETrs` on regular maps of 1-meshes** of any end types: the
fibre of `ETrs` on regular maps over every regular map of entrance path trusses is nonempty and
contractible. -/
theorem contractibleSpace_regFib_one
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsRegular) :
    (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_regFib_of_allRegEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_one _)
    M.allRegEndsMono_one c hc

/-- **Weak faithfulness and fullness on mesh degeneracies of 1-meshes** of any end types (DD
Rmk 4.101 for degeneracies): over every degeneracy of entrance path trusses the fibre of `ETrs` on
mesh degeneracies is nonempty and contractible. -/
theorem contractibleSpace_degMshFib_full_one
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsDegeneracy) :
    (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_degMshFib_full_of_allRegEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_one _)
    M.allRegEndsMono_one c hc

/-- **`ETrs` on mesh degeneracies of 1-meshes of any end types is a weak equivalence onto truss
degeneracies.** -/
theorem degWeakEquivMixed_one : DegWeakEquivMixed M M' hM hM' hL hL' :=
  degWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_one _)
    M.allRegEndsMono_one

end One

end NMesh

/-- **`ETrs` on mesh degeneracies is a weak equivalence onto truss degeneracies for `n`-meshes
whose source has monotone open ends at every stage**: for `n`-meshes `M`, `M'` with singular
limits, when `M` has monotone open ends at every stage and the entrance path truss of `M'` has
monotone regular ends below the top, the map `ETrs` from the space of mesh degeneracies `M → M'`
to the discrete set of truss degeneracies is a homotopy equivalence and a bijection on path
components, and all homotopy groups of positive dimension vanish. -/
def MeshDegWeakEquivMixedMono (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits), M.AllRegEndsMono →
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono →
    NMesh.DegWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh degeneracies is a weak equivalence onto truss degeneracies for `n`-meshes whose
source has monotone open ends at every stage. -/
theorem meshDegWeakEquivMixedMono (n : ℕ) : MeshDegWeakEquivMixedMono n :=
  fun M M' hM hM' hL hL' hR hU' ↦
    NMesh.degWeakEquivMixed_of_allRegEndsMono M M' hM hM' hL hL' hU' hR

/-- **`ETrs` on mesh degeneracies of 1-meshes is a weak equivalence onto truss degeneracies**, for
1-meshes with singular limits of any end types. -/
def MeshDegWeakEquivOne : Prop :=
  ∀ (M M' : NMesh 1) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits), NMesh.DegWeakEquivMixed M M' hM hM' hL hL'

/-- `ETrs` on mesh degeneracies of 1-meshes is a weak equivalence onto truss degeneracies. -/
theorem meshDegWeakEquivOne : MeshDegWeakEquivOne :=
  fun M M' hM hM' hL hL' ↦ NMesh.degWeakEquivMixed_one M M' hM hM' hL hL'

end FCT.Mesh
