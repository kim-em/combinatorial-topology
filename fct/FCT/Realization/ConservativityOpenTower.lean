module

public import FCT.Realization.BundleIsoPart
public import FCT.Realization.ConservativityTower
public import FCT.Realization.EquivalenceOpen

/-!
# Conservativity of `ETrs` for open `n`-meshes

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Prop 4.83 (conservativity
of the entrance path truss functor), open case, by induction on the dimension from the one-stage
bundle isomorphism over partial regular cell bases (Prop 4.86, Constr 4.92, with our reduction to
closed bundles; FCT/Realization/BundleIsoPart.lean).

* `MeshFamily.isOpen_fibStr`, **`FCT.Mesh.isOpen_ETrsGen`**: the entrance path truss of an open
  tower is open; `Tower.isOpen_reBase`.
* **`FCT.Mesh.exists_iso_CMshGenAux`**: a mesh bundle tower with singular limits whose entrance path
  truss is isomorphic to an open truss tower `U`, over a stratified homeomorphism of bases followed
  by a partial cellular model by a lower set, is isomorphic over that homeomorphism to the
  classifying mesh `CMshGenAux` of `U`.  At each stage the entrance path 1-truss bundle isomorphism,
  composed with the inverse of `entrIso_stageMesh`, gives the bundle isomorphism
  `MeshFamily.kappaPartStrat`; on entrance path posets it is the given isomorphism, so the induction
  continues over it, with the partial cellular model `stageModel` of the realized stage, whose
  cells form a lower set since the fibres are open (`isLowerSet_range_stageIncl`).
* **`FCT.Mesh.etrsConservOpen`**: `ETrsConservOpen n` for all `n`.  Both meshes are compared with
  the classifying mesh of the entrance path truss of the second.

**Beyond open targets.**  The induction only needs the old cells of each completed stage below the
top to form a lower set, so that the next realized base is open in its cellular model.  That holds
whenever every bundle below the top has *monotone regular ends* (`Bundle.RegEndsMono`: along an
arrow `x ≤ y` of the base a regular frame end over `x` stays regular over `y`;
`isLowerSet_range_stageIncl_of_regEndsMono`), recorded for towers as `Tower.RegEndsMono`.  Open
towers have it, and so does every tower of height at most two over the point.  On meshes it is
`MeshTower.RegEndsMono` (open ends stay open along entrance arrows of the base,
`MeshFamily.lOpen_fibStr`, `rOpen_fibStr`, `regEndsMono_ETrsGen`).  This extends conservativity
(DD arXiv:2112.14700, Prop 4.83) beyond closed and open meshes:

* **`FCT.Mesh.exists_iso_CMshGen_of_regEndsMono`**, **`isomorphic_CMshGen_etrsPoint`**;
* **`FCT.Mesh.etrsConserv_of_regEndsMono`**, `etrsConserv_of_meshRegEndsMono`;
* **`FCT.Mesh.etrsConserv_of_le_two`**: `n`-meshes with singular limits, `n ≤ 2`, of any end types.
* Over a base with a cellular model (bundle form): **`FCT.Mesh.etrsConservOver_of_regEndsMono`**,
  `etrsConservOver_of_meshRegEndsMono`, and **`etrsConservOver_one`** for 1-mesh bundles of any end
  types.

Without monotone regular ends the old cells need not form a lower set, and the realized stage need
not be locally compact: a closed lower end over a point stratum of the base may be the limit of an
interior cut over an adjacent stratum over which the lower end is open.  The partial-base
interpolation, whose inverse is continuous by local compactness, does not apply there.
-/

@[expose] public section

noncomputable section

open Set FCT.Truss FCT.Truss.Bundle

namespace FCT.Mesh

universe u v

/-! ### Entrance path trusses of open towers are open -/

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {F : MeshFamily τ}

/-- **The fibres of the entrance path 1-truss bundle of an open bundle are open.** -/
lemma isOpen_fibStr (hO : ∀ b, ¬ F.loClosed (τ b) ∧ ¬ F.hiClosed (τ b)) (x : FPos τ) :
    (F.fibStr x).IsOpen := by
  obtain ⟨hmin, hmax⟩ := minH_maxH_of_open hO x
  intro a ha
  rw [fibStr_dim] at ha
  have hodd : ht a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (ht a) with e | e
    · simp [e] at ha
    · exact e
  have hm := ht_mem a
  obtain ⟨b, hb⟩ := exists_ht_iff.2 (show F.minH x.1 ≤ ht a - 1 ∧ ht a - 1 ≤ F.maxH x.1 by omega)
  obtain ⟨c, hc⟩ := exists_ht_iff.2 (show F.minH x.1 ≤ ht a + 1 ∧ ht a + 1 ≤ F.maxH x.1 by omega)
  refine ⟨⟨b, ?_⟩, ⟨c, ?_⟩⟩
  · change ht b < ht a; omega
  · change ht a < ht c; omega

/-- **The left end of a fibre of the entrance path 1-truss bundle is regular iff the lower ends
of the mesh fibres are open.** -/
lemma lOpen_fibStr (x : FPos τ) : (F.fibStr x).LOpen ↔ ¬ F.loClosed x.1 := by
  have hle := minH_le_maxH (F := F) x
  constructor
  · intro h hc
    have hm : F.minH x.1 = 1 := by simp [minH, hc]
    obtain ⟨b, hb⟩ := h (Fib.mk x (k := 1) hm.le (hm ▸ hle)) (by simp [fibStr_dim])
    have := (ht_mem b).1
    rw [fibStr_fLT, ht_mk] at hb
    omega
  · intro hc a ha
    have hm : F.minH x.1 = 0 := by simp [minH, hc]
    rw [fibStr_dim] at ha
    have hodd : ht a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (ht a) with e | e
      · simp [e] at ha
      · exact e
    have := (ht_mem a).2
    exact ⟨Fib.mk x (k := ht a - 1) (by omega) (by omega), by rw [fibStr_fLT, ht_mk]; omega⟩

/-- **The right end of a fibre of the entrance path 1-truss bundle is regular iff the upper ends
of the mesh fibres are open.** -/
lemma rOpen_fibStr (x : FPos τ) : (F.fibStr x).ROpen ↔ ¬ F.hiClosed x.1 := by
  have hle := minH_le_maxH (F := F) x
  obtain ⟨b, hb⟩ := x.2
  have hb : τ b = x.1 := hb
  constructor
  · intro h hc
    have hn := (F.hi_cut b (hb ▸ hc)).1
    rw [hb] at hn
    have hM : F.maxH x.1 = 2 * F.ncut x.1 - 1 := by simp [maxH, hc]
    obtain ⟨c, hc'⟩ := h (Fib.mk x (k := F.maxH x.1) hle le_rfl)
      (by
        have h2 : (2 * F.ncut x.1 - 1) % 2 = 1 := by omega
        simp only [fibStr_dim, ht_mk, hM, h2]; rfl)
    have := (ht_mem c).2
    rw [fibStr_fLT, ht_mk] at hc'
    omega
  · intro hc a ha
    have hM : F.maxH x.1 = 2 * F.ncut x.1 := by simp [maxH, hc]
    rw [fibStr_dim] at ha
    have hodd : ht a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (ht a) with e | e
      · simp [e] at ha
      · exact e
    have := ht_mem a
    exact ⟨Fib.mk x (k := ht a + 1) (by omega) (by omega), by rw [fibStr_fLT, ht_mk]; omega⟩

variable (F) in
/-- A 1-mesh family has **monotone open ends** if along every arrow `x ≤ y` of the entrance path
poset of the base, an open lower (upper) end over `x` stays open over `y`. -/
def RegEndsMono : Prop :=
  ∀ ⦃x y : FPos τ⦄, x ≤ y → (¬ F.loClosed x.1 → ¬ F.loClosed y.1) ∧
    (¬ F.hiClosed x.1 → ¬ F.hiClosed y.1)

lemma regEndsMono_entrBundleGen (hF : F.IsEntrBundle) (hM : F.RegEndsMono) :
    (F.entrBundleGen hF).RegEndsMono := fun x y hxy ↦
  ⟨fun h ↦ (lOpen_fibStr y).2 ((hM hxy).1 ((lOpen_fibStr x).1 h)),
    fun h ↦ (rOpen_fibStr y).2 ((hM hxy).2 ((rOpen_fibStr x).1 h))⟩

end MeshFamily

/-- **The entrance path truss of an open tower is open.** -/
theorem isOpen_ETrsGen : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.IsOpenTower →
    (hΦ : T.HasEntrBundles) → (ETrsGen T hΦ).IsOpen
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩, ⟨_, hΦT⟩ =>
    ⟨fun x ↦ MeshFamily.isOpen_fibStr hF.2 x, isOpen_ETrsGen T hT hΦT⟩

/-- Rebasing keeps openness. -/
theorem Tower.isOpen_reBase : {n : ℕ} → {B B' : PartOrd.{0}} → (t : Truss.Tower n B) →
    (α : B' ≃o B) → t.IsOpen → (t.reBase α).IsOpen
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, _, ⟨hp, ht⟩ => ⟨fun _ ↦ (OneTrussStr.isOpen_ofOrderIso _).2 (hp _), ht⟩

/-! ### Towers with monotone regular ends -/

/-- A truss tower has **monotone regular ends** below the top if every bundle except the topmost
has monotone regular ends (`Bundle.RegEndsMono`). This is what keeps the old cells of each
completed stage downward closed, so that the realized stages below the top are open in their
cellular models. Open towers have it, and so does every tower of height at most two over the
point (`Tower.regEndsMono_of_isOpen`, `Tower.regEndsMono_of_le_two`). -/
def _root_.FCT.Truss.Tower.RegEndsMono : {n : ℕ} → {B : PartOrd.{u}} → Truss.Tower n B → Prop
  | 0, _, _ => True
  | n + 1, _, ⟨_, p, t⟩ => (n ≠ 0 → p.RegEndsMono) ∧ t.RegEndsMono

/-- Open towers have monotone regular ends. -/
theorem Tower.regEndsMono_of_isOpen : {n : ℕ} → {B : PartOrd.{0}} → (t : Truss.Tower n B) →
    t.IsOpen → t.RegEndsMono
  | 0, _, _, _ => trivial
  | _ + 1, _, ⟨_, _, t⟩, ⟨hp, ht⟩ =>
    ⟨fun _ ↦ Bundle.regEndsMono_of_isOpen hp, Tower.regEndsMono_of_isOpen t ht⟩

/-- A bundle over a subsingleton base has monotone regular ends. -/
lemma _root_.FCT.Truss.Bundle.regEndsMono_of_subsingleton {B E : PartOrd.{u}} [Subsingleton B] (p : Bundle B E) :
    p.RegEndsMono := by
  intro x y _
  obtain rfl := Subsingleton.elim x y
  exact ⟨id, id⟩

/-- **Towers of height at most two over a subsingleton base have monotone regular ends.** -/
theorem Tower.regEndsMono_of_le_two {n : ℕ} {B : PartOrd.{u}} [Subsingleton B]
    (t : Truss.Tower n B) (hn : n ≤ 2) : t.RegEndsMono := by
  match n, t, hn with
  | 0, _, _ => trivial
  | 1, ⟨_, _, _⟩, _ => exact ⟨fun h ↦ absurd rfl h, trivial⟩
  | 2, ⟨_, p, ⟨_, _, _⟩⟩, _ => exact ⟨fun _ ↦ p.regEndsMono_of_subsingleton, fun h ↦ absurd rfl h, trivial⟩

/-- **Towers of height one have monotone regular ends below the top**, over any base. -/
theorem Tower.regEndsMono_one {B : PartOrd.{u}} (t : Truss.Tower 1 B) : t.RegEndsMono :=
  match t with
  | ⟨_, _, _⟩ => ⟨fun h ↦ absurd rfl h, trivial⟩

/-- Rebasing keeps monotone regular ends. -/
theorem Tower.regEndsMono_reBase : {n : ℕ} → {B B' : PartOrd.{u}} → (t : Truss.Tower n B) →
    (α : B' ≃o B) → t.RegEndsMono → (t.reBase α).RegEndsMono
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, α, ⟨hp, ht⟩ => ⟨fun hn _ _ hxy ↦
      ⟨fun h ↦ (OneTrussStr.lOpen_ofOrderIso _).2 ((hp hn (α.monotone hxy)).1
        ((OneTrussStr.lOpen_ofOrderIso _).1 h)),
       fun h ↦ (OneTrussStr.rOpen_ofOrderIso _).2 ((hp hn (α.monotone hxy)).2
        ((OneTrussStr.rOpen_ofOrderIso _).1 h))⟩, ht⟩

/-- A mesh tower has **monotone open ends below the top** if every stage except the topmost has
monotone open ends (`MeshFamily.RegEndsMono`). Open towers, and all towers of height at most two
over the point, have this property. -/
def MeshTower.RegEndsMono : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → MeshTower n σ → Prop
  | 0, _, _, _, _, _, _ => True
  | n + 1, _, _, _, _, _, ⟨F, T⟩ => (n ≠ 0 → F.RegEndsMono) ∧ RegEndsMono T

/-- **The entrance path truss of a tower with monotone open ends has monotone regular ends.** -/
theorem regEndsMono_ETrsGen : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.RegEndsMono →
    (hΦ : T.HasEntrBundles) → (ETrsGen T hΦ).RegEndsMono
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩, ⟨hΦ, hΦT⟩ =>
    ⟨fun hn ↦ MeshFamily.regEndsMono_entrBundleGen hΦ (hF hn), regEndsMono_ETrsGen T hT hΦT⟩

/-! ### The induction -/

/-- **Conservativity onto classifying meshes of open trusses** (DD Prop 4.83, open case,
by induction from DD Prop 4.86): a mesh bundle tower with singular limits whose entrance path
truss is isomorphic to an open truss tower `U`, over a stratified homeomorphism `h` of bases
followed by a partial cellular model of the second base by a lower set, is isomorphic over `h` to
the classifying mesh of `U`, by maps of mesh towers inverse to each other on total spaces. -/
theorem exists_iso_CMshGenAux : {n : ℕ} → {X : Type u} → [TopologicalSpace X] → {I : Type v} →
    {τ : X → I} → [Fact (IsEntrAntisymm τ)] → (T : MeshTower n τ) → T.IsBundleTower →
    T.HasSingularLimits → (hΦ : T.HasEntrBundles) →
    {X' : Type u} → [TopologicalSpace X'] → {I' : Type v} → {τ' : X' → I'} →
    [Fact (IsEntrAntisymm τ')] → {B : PartOrd.{0}} → (U : Truss.Tower n B) → U.RegEndsMono →
    {C : Type} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → (0 < n → IsLowerSet (range i)) →
    (N : PCellModel τ' C (range i)) → (h : StratHomeo τ τ') →
    (J : Tower.Iso (ETrsGen T hΦ) U (h.fposIso.trans (baseIso hri N))) →
    (hΦ' : (CMshGenAux U i r hri N).HasEntrBundles) →
    ∃ (k : T.Hom (CMshGenAux U i r hri N) h.toStratMap)
      (k' : (CMshGenAux U i r hri N).Hom T h.symm.toStratMap),
      (k.comp k').Eqv (MeshTower.Hom.id T) ∧ (k'.comp k).Eqv (MeshTower.Hom.id _) ∧
      Tower.Hom.IsNatSq (ETrsGen.map hΦ hΦ' k) J (etrsCMshGenAuxIso U i r hri N)
        (Tower.Hom.id U) ∧
      Tower.Hom.IsNatSq (ETrsGen.map hΦ' hΦ k') (etrsCMshGenAuxIso U i r hri N) J
        (Tower.Hom.id U)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨PUnit.unit, PUnit.unit, trivial, trivial, trivial, trivial⟩
  | m + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hB, hT⟩, ⟨hL, hLT⟩, ⟨hΦ, hΦT⟩, _, _, _, _, _, _, ⟨E, p, t⟩,
    ⟨hp, ht⟩, _, _, _, _, i, r, hri, hi₀, N, h, ⟨c, J⟩, ⟨_, hΦT'⟩ => by
    have hi := hi₀ m.succ_pos
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    have hB' := isBundle_stageMesh p hri N
    have hL' := hasSingularLimits_stageMesh p hri N
    have hΦ' := (entrIso_stageMesh p hri N).isEntrBundle
    let r' := (entrIso_stageMesh p hri N).isoOver
    have hα : (h.fposIso.trans (baseIso hri N)).trans (baseIso hri N).symm = h.fposIso := by
      ext a; simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
    set c' := (c.trans r'.symm).cast hα
    have L := MeshFamily.LandData.of_isoOver_gen hΦ hΦ' h c' hL hL' hB'
    have hE := MeshFamily.IsoOver.endMatch hΦ hΦ' h c'
    let gc := MeshFamily.globalCuts_genStage (p.stage r) N (range (p.stageIncl r i hri))
      (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri)
    set κ := MeshFamily.kappaPartStrat hB hB' hL hL' h L hE hi N gc
    have hβ : c.toOrderIso =
        κ.fposIso.trans (baseIso (stageRetr_stageIncl p hri) (stageModel p r hri N)) := by
      rw [MeshFamily.kappaPartStrat_fposIso hB hB' hL hL' h L hE hi N gc hΦ hΦ' c']
      refine DFunLike.ext _ _ fun a ↦ ?_
      change c.toOrderIso a = r'.toOrderIso (((c.trans r'.symm).cast hα).toOrderIso a)
      rw [IsoOver.cast_toOrderIso]
      exact (r'.toOrderIso.apply_symm_apply _).symm
    obtain ⟨k, k', hk, hk', nk, nk'⟩ := exists_iso_CMshGenAux T hT hLT hΦT t ht
      (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)
      (fun hm ↦ isLowerSet_range_stageIncl_of_regEndsMono p hri hi (hp (Nat.pos_iff_ne_zero.1 hm)))
      (stageModel p r hri N) κ (J.cast hβ) hΦT'
    refine ⟨⟨MeshFamily.kappaPartHom hB hB' hL hL' h L hE hi N gc, k⟩,
      ⟨MeshFamily.kappaPartInvHom hB hB' hL hL' h L hE hi N gc, k'⟩,
      ⟨κ.toHomeomorph.symm_apply_apply, hk⟩, ⟨κ.toHomeomorph.apply_symm_apply, hk'⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_left hβ nk⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_right hβ nk'⟩⟩
    · change totIso p r hri N (κ.fposIso e) = c.toOrderIso e
      rw [hβ]; rfl
    · change c.toOrderIso (κ.fposIso.symm e) = totIso p r hri N e
      rw [hβ, OrderIso.trans_apply, OrderIso.apply_symm_apply]
      rfl

/-! ### Over a regular cell base -/

lemma isLowerSet_range_id {P : Type*} [PartialOrder P] :
    IsLowerSet (range (OrderHom.id : P →o P)) := fun _ b _ _ ↦ ⟨b, rfl⟩

/-- **Conservativity of `ETrs` for mesh bundles over a regular cell base**: mesh bundle towers
with singular limits over a base with a cellular model (a partial cellular model by all cells), with
isomorphic entrance path trusses over the identity, are isomorphic over the identity of the base,
provided the second has monotone regular ends below the top. Both are compared with the classifying
mesh of the entrance path truss of the second, rebased to the cells. -/
theorem etrsConservOver_of_regEndsMono {n : ℕ} {X : Type u} [TopologicalSpace X] {I : Type}
    {τ : X → I} [Fact (IsEntrAntisymm τ)] {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (N : PCellModel τ P (range (OrderHom.id : P →o P))) (T T' : MeshTower n τ)
    (hT : T.IsBundleTower) (hT' : T'.IsBundleTower) (hL : T.HasSingularLimits)
    (hL' : T'.HasSingularLimits)
    (hE' : (ETrsGen T' (MeshTower.hasEntrBundles_of_isBundleTower T' hT' hL')).RegEndsMono)
    (J : Tower.Iso (ETrsGen T (MeshTower.hasEntrBundles_of_isBundleTower T hT hL))
      (ETrsGen T' (MeshTower.hasEntrBundles_of_isBundleTower T' hT' hL')) (OrderIso.refl _)) :
    T.Isomorphic T' := by
  let β := baseIso (B := PartOrd.of P) (i := OrderHom.id) (r := OrderHom.id) (fun _ ↦ rfl) N
  let U := (ETrsGen T' (MeshTower.hasEntrBundles_of_isBundleTower T' hT' hL')).reBase
    (B' := PartOrd.of P) β.symm
  have hU : U.RegEndsMono := Tower.regEndsMono_reBase _ _ hE'
  have e : ((OrderIso.refl _).trans β.symm.symm) = (StratHomeo.refl τ).fposIso.trans β :=
    DFunLike.ext _ _ fun _ ↦ rfl
  have e' : β.symm.symm = (StratHomeo.refl τ).fposIso.trans β := DFunLike.ext _ _ fun _ ↦ rfl
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshGenAux T hT hL _ U hU OrderHom.id OrderHom.id
    (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl τ)
    ((J.trans (Tower.reBaseIso _ _).symm).cast e) (hasEntrBundles_CMshGenAux U _ _ _ N)
  obtain ⟨b, b', hb, hb', -⟩ := exists_iso_CMshGenAux T' hT' hL' _ U hU OrderHom.id OrderHom.id
    (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl τ)
    ((Tower.reBaseIso _ _).symm.cast e') (hasEntrBundles_CMshGenAux U _ _ _ N)
  exact ⟨a.comp b', b.comp a', MeshTower.Hom.Eqv.cancel a a' b b' ha hb',
    MeshTower.Hom.Eqv.cancel b b' a a' hb ha'⟩

/-- **Conservativity of `ETrs` for 1-mesh bundles over a regular cell base**, of any end
types, with singular limits. -/
theorem etrsConservOver_one {X : Type u} [TopologicalSpace X] {I : Type}
    {τ : X → I} [Fact (IsEntrAntisymm τ)] {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (N : PCellModel τ P (range (OrderHom.id : P →o P))) (T T' : MeshTower 1 τ)
    (hT : T.IsBundleTower) (hT' : T'.IsBundleTower) (hL : T.HasSingularLimits)
    (hL' : T'.HasSingularLimits)
    (J : Tower.Iso (ETrsGen T (MeshTower.hasEntrBundles_of_isBundleTower T hT hL))
      (ETrsGen T' (MeshTower.hasEntrBundles_of_isBundleTower T' hT' hL')) (OrderIso.refl _)) :
    T.Isomorphic T' :=
  etrsConservOver_of_regEndsMono N T T' hT hT' hL hL' (Tower.regEndsMono_one _) J

/-- **Conservativity of `ETrs` for mesh bundles over a regular cell base**, with the condition
stated on the mesh bundle (`MeshTower.RegEndsMono`). -/
theorem etrsConservOver_of_meshRegEndsMono {n : ℕ} {X : Type u} [TopologicalSpace X] {I : Type}
    {τ : X → I} [Fact (IsEntrAntisymm τ)] {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (N : PCellModel τ P (range (OrderHom.id : P →o P))) (T T' : MeshTower n τ)
    (hT : T.IsBundleTower) (hT' : T'.IsBundleTower) (hL : T.HasSingularLimits)
    (hL' : T'.HasSingularLimits) (hE' : T'.RegEndsMono)
    (J : Tower.Iso (ETrsGen T (MeshTower.hasEntrBundles_of_isBundleTower T hT hL))
      (ETrsGen T' (MeshTower.hasEntrBundles_of_isBundleTower T' hT' hL')) (OrderIso.refl _)) :
    T.Isomorphic T' :=
  etrsConservOver_of_regEndsMono N T T' hT hT' hL hL' (regEndsMono_ETrsGen T' hE' _) J

/-! ### Over the point -/

/-- **Every `n`-mesh with singular limits is isomorphic to the classifying mesh of a truss with
monotone regular ends below the top** to which its entrance path truss is isomorphic, compatibly
with the entrance path truss isomorphisms. -/
theorem exists_iso_CMshGen_of_regEndsMono {n : ℕ} (M : NMesh n) (hM : M.IsBundleTower)
    (hL : M.HasSingularLimits) (U : Truss.Tower n (PartOrd.of PUnit.{1})) (hU : U.RegEndsMono)
    (J : Tower.Iso (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)) U
      ((StratHomeo.refl pointStrat).fposIso.trans (baseIso (B := PartOrd.of PUnit.{1})
        (r := OrderHom.id) (fun _ ↦ rfl) pointModel.{0, 0, 0}.toPCell))) :
    ∃ (k : M.Hom (CMshGen U) (StratHomeo.refl pointStrat).toStratMap)
      (k' : (CMshGen U).Hom M (StratHomeo.refl pointStrat).symm.toStratMap),
      (k.comp k').Eqv (MeshTower.Hom.id M) ∧ (k'.comp k).Eqv (MeshTower.Hom.id _) ∧
      Tower.Hom.IsNatSq (ETrsGen.map _ (hasEntrBundles_CMshGen U) k) J (etrsCMshGenIso U)
        (Tower.Hom.id U) ∧
      Tower.Hom.IsNatSq (ETrsGen.map (hasEntrBundles_CMshGen U) _ k') (etrsCMshGenIso U) J
        (Tower.Hom.id U) :=
  exists_iso_CMshGenAux M hM hL _ U hU OrderHom.id OrderHom.id
    (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) pointModel.{0, 0, 0}.toPCell
    (StratHomeo.refl pointStrat) J _

/-- **Every open `n`-mesh with singular limits is isomorphic to the classifying mesh of an open
`n`-truss**, namely of its entrance path truss (DD Prop 4.83 with Obs 4.121, open case). -/
theorem exists_iso_CMshGen_open {n : ℕ} (M : NMesh n) (hM : M.IsBundleTower)
    (hL : M.HasSingularLimits) (U : Truss.Tower n (PartOrd.of PUnit.{1})) (hU : U.IsOpen)
    (J : Tower.Iso (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)) U
      ((StratHomeo.refl pointStrat).fposIso.trans (baseIso (B := PartOrd.of PUnit.{1})
        (r := OrderHom.id) (fun _ ↦ rfl) pointModel.{0, 0, 0}.toPCell))) :
    ∃ (k : M.Hom (CMshGen U) (StratHomeo.refl pointStrat).toStratMap)
      (k' : (CMshGen U).Hom M (StratHomeo.refl pointStrat).symm.toStratMap),
      (k.comp k').Eqv (MeshTower.Hom.id M) ∧ (k'.comp k).Eqv (MeshTower.Hom.id _) ∧
      Tower.Hom.IsNatSq (ETrsGen.map _ (hasEntrBundles_CMshGen U) k) J (etrsCMshGenIso U)
        (Tower.Hom.id U) ∧
      Tower.Hom.IsNatSq (ETrsGen.map (hasEntrBundles_CMshGen U) _ k') (etrsCMshGenIso U) J
        (Tower.Hom.id U) :=
  exists_iso_CMshGen_of_regEndsMono M hM hL U (Tower.regEndsMono_of_isOpen U hU) J

/-- The entrance path truss of an `n`-mesh, rebased to the point. -/
abbrev etrsPoint {n : ℕ} (M : NMesh n) (hΦ : M.HasEntrBundles) : Truss.Tower n (PartOrd.of PUnit.{1}) :=
  (ETrsGen M hΦ).reBase (B' := PartOrd.of PUnit.{1}) pointModel.{0, 0, 0}.fposIso.symm

/-- **Every `n`-mesh with singular limits whose entrance path truss has monotone regular ends below
the top is isomorphic to a classifying mesh**, namely of its entrance path truss rebased to the
point. -/
theorem isomorphic_CMshGen_etrsPoint {n : ℕ} (M : NMesh n) (hM : M.IsBundleTower)
    (hL : M.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono) :
    M.Isomorphic (CMshGen (etrsPoint M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL))) := by
  have e : ∀ {α β : FPos pointStrat.{0, 0} ≃o PUnit.{1}}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshGen_of_regEndsMono M hM hL _
    (Tower.regEndsMono_reBase _ _ hU) ((Tower.reBaseIso _ _).symm.cast e)
  exact ⟨a, a', ha, ha'⟩

/-- **Conservativity of `ETrs` for `n`-meshes with monotone open ends**: `n`-meshes with
singular limits and isomorphic entrance path trusses are isomorphic, provided the second has
monotone open ends below the top (`MeshTower.RegEndsMono`; open meshes have them). Both are
compared with the classifying mesh of the entrance path truss of the second. -/
theorem etrsConserv_of_regEndsMono {n : ℕ} (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hE' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (I : Tower.Iso (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL))
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) (OrderIso.refl _)) :
    M.Isomorphic M' := by
  set U := etrsPoint M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')
  have hU : U.RegEndsMono := Tower.regEndsMono_reBase _ _ hE'
  have e : ∀ {α β : FPos pointStrat.{0, 0} ≃o PUnit.{1}}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshGen_of_regEndsMono M hM hL U hU
    ((I.trans (Tower.reBaseIso _ _).symm).cast e)
  obtain ⟨b, b', hb, hb', -⟩ := exists_iso_CMshGen_of_regEndsMono M' hM' hL' U hU
    ((Tower.reBaseIso _ _).symm.cast e)
  exact ⟨a.comp b', b.comp a', MeshTower.Hom.Eqv.cancel a a' b b' ha hb',
    MeshTower.Hom.Eqv.cancel b b' a a' hb ha'⟩

/-- **Conservativity of `ETrs` for mesh towers with monotone open ends**, stated on the
meshes. -/
theorem etrsConserv_of_meshRegEndsMono {n : ℕ} (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hE' : M'.RegEndsMono)
    (I : Tower.Iso (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL))
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) (OrderIso.refl _)) :
    M.Isomorphic M' :=
  etrsConserv_of_regEndsMono M M' hM hM' hL hL' (regEndsMono_ETrsGen M' hE' _) I

/-- **Conservativity of `ETrs` for `n`-meshes, `n ≤ 2`**, of any end types: `n`-meshes
with singular limits and isomorphic entrance path trusses are isomorphic. -/
theorem etrsConserv_of_le_two {n : ℕ} (hn : n ≤ 2) (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (I : Tower.Iso (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL))
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) (OrderIso.refl _)) :
    M.Isomorphic M' :=
  etrsConserv_of_regEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_of_le_two _ hn) I

/-- **Conservativity of `ETrs` for open `n`-meshes** (DD Prop 4.83 over the point, open
case): open `n`-meshes with singular limits and isomorphic entrance path trusses are isomorphic.
Both are isomorphic to the classifying mesh of the entrance path truss of the second. -/
theorem etrsConservOpen (n : ℕ) : ETrsConservOpen n := by
  intro M M' hM hM' hL hL' ⟨I⟩
  have hB := MeshTower.isBundleTower_of_isOpenTower hM
  have hB' := MeshTower.isBundleTower_of_isOpenTower hM'
  set U := (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')).reBase
    (B' := PartOrd.of PUnit.{1}) pointModel.{0, 0, 0}.fposIso.symm
  have hU : U.IsOpen := Tower.isOpen_reBase _ _ (isOpen_ETrsGen M' hM' _)
  have e : ∀ {α β : FPos pointStrat.{0, 0} ≃o PUnit.{1}}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshGen_open M hB hL U hU
    ((I.trans (Tower.reBaseIso _ _).symm).cast e)
  obtain ⟨b, b', hb, hb', -⟩ := exists_iso_CMshGen_open M' hB' hL' U hU
    ((Tower.reBaseIso _ _).symm.cast e)
  exact ⟨a.comp b', b.comp a', MeshTower.Hom.Eqv.cancel a a' b b' ha hb',
    MeshTower.Hom.Eqv.cancel b b' a a' hb ha'⟩

end FCT.Mesh
