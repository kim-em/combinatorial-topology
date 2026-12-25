module

public import FCT.Coarsening.ClassifyConverse

/-!
# Every normalized stratified truss is the normalized truss of a stratification

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Thm 5.4, surjectivity: a
DD-normalized stratified `n`-truss `N` labelled in a poset `P` is, after relabelling, the
normalized stratified truss of a flat framed stratification.  The stratification is the
classifying mesh of `N` (DD arXiv Def 4.115, `CMshGenAux`), coarsened along the labels: its strata
are the unions of the cells with a common label.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

/-! ### Isomorphisms of truss towers as coarsenings -/

namespace FCT.Truss

universe u

/-- An order isomorphism as an order map. -/
def _root_.OrderIso.toHom' {B B' : Type*} [Preorder B] [Preorder B'] (α : B ≃o B') : B →o B' :=
  ⟨α, α.monotone⟩

namespace Bundle.IsoOver

variable {B B' E E' : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E] [PartialOrder E']
  {p : Bundle B E} {p' : Bundle B' E'} {α : B ≃o B'}

/-- An isomorphism of bundles over `α` as a map of bundles. -/
def toHomOver (c : p.IsoOver p' α) : p.HomOver p' α.toHom' where
  toFun := c.toOrderIso.toHom'
  proj_toFun := c.proj_apply
  frame_mono _ s t h := (c.frame_iff s t).2 h

lemma isCoarsening_toHomOver (c : p.IsoOver p' α) : c.toHomOver.IsCoarsening := by
  refine (HomOver.isCoarsening_iff' _).2 ⟨fun e he ↦ (c.dim_eq e).trans he, fun x y hy ↦ ?_⟩
  refine ⟨c.toOrderIso.symm y, α.injective ?_, c.toOrderIso.apply_symm_apply y⟩
  rw [← c.proj_apply, OrderIso.apply_symm_apply, hy]
  rfl

lemma isEndPres_toHomOver (c : p.IsoOver p' α) : c.toHomOver.IsEndPres :=
  (HomOver.isEndPres_iff _).2 fun e he ↦ (c.dim_eq e).trans he.dim_eq_zero

end Bundle.IsoOver

namespace Tower

/-- An isomorphism of truss towers as a map of truss towers. -/
def Iso.toHom : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B ≃o B'} → Tower.Iso T T' α → T.Hom T' α.toHom'
  | 0, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, J⟩ => ⟨c.toHomOver, Iso.toHom J⟩

lemma Iso.isCoarsening_toHom : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B ≃o B'} → (J : Tower.Iso T T' α) → J.toHom.IsCoarsening
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, J⟩ =>
    ⟨c.isCoarsening_toHomOver, Iso.isCoarsening_toHom J⟩

lemma Iso.isEndPres_toHom : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B ≃o B'} → (J : Tower.Iso T T' α) → J.toHom.IsEndPres
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, J⟩ =>
    ⟨c.isEndPres_toHomOver, Iso.isEndPres_toHom J⟩

lemma Iso.top_toHom : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B ≃o B'} → (J : Tower.Iso T T' α) → ∀ e, J.toHom.top e = J.topIso e
  | 0, _, _, _, _, _, _ => fun _ ↦ rfl
  | _ + 1, _, _, ⟨_, _, t⟩, ⟨_, _, t'⟩, _, ⟨_, J⟩ => fun e ↦ Iso.top_toHom (T := t) (T' := t') J e

end Tower

namespace STower

variable {B : PartOrd.{u}} {n : ℕ}

/-- The isomorphism of top total posets along an equality of snoc towers. -/
def sigmaTopIso {X Y : Σ F : PartOrd.{u}, STower B n F} (h : X = Y) : X.1 ≃o Y.1 :=
  h ▸ OrderIso.refl _

/-- Endpoint-preserving coarsenings transport along equalities of targets. -/
lemma IsEPCoarsening.of_sigma_eq {F₀ : PartOrd.{u}} {T₀ : STower B n F₀}
    {X Y : Σ F : PartOrd.{u}, STower B n F} (h : X = Y) {f : F₀ →o X.1}
    (hf : T₀.IsEPCoarsening X.2 f) : T₀.IsEPCoarsening Y.2 ((sigmaTopIso h).toHom'.comp f) := by
  subst h
  exact hf

end STower

end FCT.Truss

/-! ### The stratification of the classifying mesh by the labels -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ} {P : Type*} [PartialOrder P]
  (N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P)

/-- The cells of the classifying mesh are the elements of `N`. -/
def realTopIso : (ETrsGen (realMsh N) (hasEntrBundles_realMsh N)).top ≃o N.top :=
  (etrsCMshGenAuxIso N.tower.toTower ptI ptR ptR_ptI ptPCell).topIso.trans
    (STower.sigmaTopIso (Tower.toTower_toSnoc N.tower))

/-- The label of a stratum of the classifying mesh. -/
def realCellLab : FPos (realMsh N).topStrat →o P where
  toFun t := N.label.obj (realTopIso N ((topIso _ (hasEntrBundles_realMsh N)).symm t))
  monotone' _ _ h := (N.label.map (homOfLE ((realTopIso N).monotone
    ((topIso _ (hasEntrBundles_realMsh N)).symm.monotone h)))).le

lemma realCellLab_apply (t : FPos (realMsh N).topStrat) :
    realCellLab N t =
      N.label.obj (realTopIso N ((topIso _ (hasEntrBundles_realMsh N)).symm t)) := rfl

/-- **The stratification of the support of the classifying mesh by the labels.** -/
def realStrat (z : realSupp N (Fin.last n)) : P :=
  realCellLab N (FPos.of _ ((zHomeo _ (realSupp_iff N)).symm z))

lemma realStrat_zHomeo (q : (realMsh N).TopSp) :
    realStrat N (zHomeo _ (realSupp_iff N) q) = realCellLab N (FPos.of _ q) := by
  simp only [realStrat, Homeomorph.symm_apply_apply]

lemma realStrat_eq_of_strat {q q' : (realMsh N).TopSp}
    (h : (realMsh N).topStrat q = (realMsh N).topStrat q') :
    realStrat N (zHomeo _ (realSupp_iff N) q) = realStrat N (zHomeo _ (realSupp_iff N) q') := by
  rw [realStrat_zHomeo, realStrat_zHomeo, show FPos.of _ q = FPos.of _ q' from Subtype.ext h]

lemma realMsh_refines : (realMsh N).Refines (realSupp N) (realStrat N) := by
  refine ⟨realSupp_iff N, fun x y h ↦ ?_⟩
  rcases h with rfl | h
  · rfl
  · show realStrat N x = realStrat N y
    rw [← (zHomeo _ (realSupp_iff N)).apply_symm_apply x,
      ← (zHomeo _ (realSupp_iff N)).apply_symm_apply y]
    refine realStrat_eq_of_strat N ((rel_topFlat _ _ _).1 ?_)
    simp only [zHomeo, Homeomorph.symm_trans_apply, Homeomorph.apply_symm_apply]
    exact h

variable {N}

lemma surjective_realStrat (hS : N.IsStrat) : Function.Surjective (realStrat N) := by
  intro i
  obtain ⟨a, rfl⟩ := hS.surjective i
  set t := topIso _ (hasEntrBundles_realMsh N) ((realTopIso N).symm a)
  refine ⟨zHomeo _ (realSupp_iff N) t.rep, ?_⟩
  rw [realStrat_zHomeo, FPos.of_rep, realCellLab_apply, OrderIso.symm_apply_apply,
    OrderIso.apply_symm_apply]

/-- Formal entrance paths of the label stratification go up in `P`. -/
lemma le_of_entr {i j : P} (h : Entr (realStrat N) i j) : i ≤ j := by
  have hfin : (range (realMsh N).topStrat).Finite :=
    finite_range_topStrat (realMsh N) ((Set.finite_singleton PUnit.unit).subset (by
      rintro _ ⟨b, rfl⟩; rfl))
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    obtain ⟨x, hx, hxc⟩ := hbc
    set Φ := zHomeo _ (realSupp_iff N)
    have hpre : Φ ⁻¹' (realStrat N ⁻¹' {b}) = FPos.pts (realCellLab N ⁻¹' {b}) := by
      ext q
      show realStrat N (Φ q) = b ↔ realCellLab N (FPos.of _ q) = b
      rw [realStrat_zHomeo]
    have hq : Φ.symm x ∈ closure (FPos.pts (realCellLab N ⁻¹' {b})) := by
      rw [← hpre, ← Φ.preimage_closure, mem_preimage, Φ.apply_symm_apply]
      exact hx
    obtain ⟨t, ht, hle⟩ := FPos.exists_le_of_mem_closure hfin _ hq
    have hc : realStrat N x = c := hxc
    rw [← (show realCellLab N t = b from ht), ← hc, ← Φ.apply_symm_apply x, realStrat_zHomeo]
    exact (realCellLab N).monotone hle

lemma isEntrAntisymm_realStrat : IsEntrAntisymm (realStrat N) := fun _ _ h h' ↦
  le_antisymm (le_of_entr h) (le_of_entr h')

instance : Fact (IsEntrAntisymm (realStrat N)) := ⟨isEntrAntisymm_realStrat⟩

/-- **The order of `P` is the entrance path order of the label stratification.** -/
lemma entr_of_le (hS : N.IsStrat) {i j : P} (h : i ≤ j) : Entr (realStrat N) i j := by
  set Φ := zHomeo _ (realSupp_iff N)
  have hr : ∀ q q', (realMsh N).topStrat q = (realMsh N).topStrat q' →
      realStrat N (Φ q) = realStrat N (Φ q') := fun _ _ h ↦ realStrat_eq_of_strat N h
  have hval : ∀ t, realStrat N (Φ t.rep) = realCellLab N t := fun t ↦ by
    rw [realStrat_zHomeo, FPos.of_rep]
  have key : ∀ a b : N.top, a ≤ b → Entr (realStrat N) (N.label.obj a) (N.label.obj b) := by
    intro a b hab
    set ta := topIso _ (hasEntrBundles_realMsh N) ((realTopIso N).symm a)
    set tb := topIso _ (hasEntrBundles_realMsh N) ((realTopIso N).symm b)
    have hla : realCellLab N ta = N.label.obj a := by
      rw [realCellLab_apply, OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]
    have hlb : realCellLab N tb = N.label.obj b := by
      rw [realCellLab_apply, OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]
    have hab' : ta ≤ tb := (topIso _ _).monotone ((realTopIso N).symm.monotone hab)
    have := (refineMap (f := realStrat N) Φ Φ.continuous hr).monotone hab'
    change Entr (realStrat N) (realStrat N (Φ ta.rep)) (realStrat N (Φ tb.rep)) at this
    rwa [hval, hval, hla, hlb] at this
  have hlow := hS.isLowerSet_of_preimage {k | Entr (realStrat N) k j} fun a b hba hb ↦
    (key b a hba).trans hb
  exact hlow h .refl

/-- **The entrance path poset of the label stratification is `P`.** -/
def realFPosIso (hS : N.IsStrat) : FPos (realStrat N) ≃o P :=
  { toFun := fun t ↦ t.1
    invFun := fun i ↦ ⟨i, (surjective_realStrat hS i).imp fun _ h ↦ h⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := ⟨fun h ↦ entr_of_le hS h, fun h ↦ le_of_entr h⟩ }

/-- **A normalized stratified truss is the normalized stratified truss of its realization**
(DD arXiv:2112.14700, Thm 5.4, surjectivity, with the stratification named): a DD-normalized
stratified truss `N` labelled in `P` is, after relabelling along `realFPosIso hS : FPos f ≃o P`,
a normalized stratified truss of the stratification `f = realStrat N` of the support `realSupp N`
of its classifying mesh by the labels of the cells.  If `N` is open, the refining mesh is open. -/
theorem isNormalizedOf_realStrat (o : Prop) (hS : N.IsStrat) (hN : N.IsEPNormal)
    (ho : o → N.tower.toTower.IsOpen) :
    IsNormalizedOf o (realSupp N) (realStrat N)
      (N.mapLabel (realFPosIso hS).symm.monotone.functor) := by
  set θ := realFPosIso hS
  have e₀ : ∀ {α β : FPos pointStrat.{0, 0} ≃o PartOrd.of (FPos pointStrat.{0, 0})}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  set G := etrsCMshGenAuxIso N.tower.toTower ptI ptR ptR_ptI ptPCell
  set J := G.cast (α' := OrderIso.refl _) e₀
  have hEP := Tower.Hom.isEPCoarsening_toSnoc J.toHom J.isCoarsening_toHom J.isEndPres_toHom
  have hEP' := STower.IsEPCoarsening.of_sigma_eq (Tower.toTower_toSnoc N.tower) hEP
  have htop : ∀ e, ((STower.sigmaTopIso (Tower.toTower_toSnoc N.tower)).toHom'.comp
      J.toHom.top) e = realTopIso N e := fun e ↦ by
    change STower.sigmaTopIso (Tower.toTower_toSnoc N.tower) (J.toHom.top e) =
      STower.sigmaTopIso (Tower.toTower_toSnoc N.tower) (G.topIso e)
    rw [Tower.Iso.top_toHom, Tower.Iso.topIso_cast]
  have hR := realMsh_refines N
  let c : LSTower.Coarsening ((realMsh N).strTruss (hasEntrBundles_realMsh N) hR)
      (N.mapLabel θ.symm.monotone.functor) :=
    ⟨(STower.sigmaTopIso (Tower.toTower_toSnoc N.tower)).toHom'.comp J.toHom.top,
      hEP'.isCoarsening, CategoryTheory.Functor.ext (fun e ↦ by
        change θ.symm (N.label.obj (((STower.sigmaTopIso (Tower.toTower_toSnoc N.tower)).toHom'.comp
          J.toHom.top) e)) = (realMsh N).strLabel _ hR e
        refine (congrArg (fun a ↦ θ.symm (N.label.obj a)) (htop e)).trans (Subtype.ext ?_)
        change N.label.obj (realTopIso N e) =
          realStrat N (zHomeo _ (realSupp_iff N) (topIso _ (hasEntrBundles_realMsh N) e).rep)
        rw [realStrat_zHomeo, FPos.of_rep, realCellLab_apply]
        exact congrArg (fun a ↦ N.label.obj (realTopIso N a))
          ((topIso _ (hasEntrBundles_realMsh N)).symm_apply_apply e).symm)
        fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨LSTower.isStrat_mapLabel θ.symm hS,
    LSTower.isEPNormal_mapLabel θ.symm hN, realMsh N, hasEntrBundles_realMsh N, hR,
    isBundleTower_CMshGenAux _ _ _ _ _,
    fun h ↦ isOpenTower_CMshGenAux _ (ho h) _ _ _ _, c, hEP'⟩

/-- **Every normalized stratified truss is a normalized stratified truss of a flat framed
stratification** (DD arXiv:2112.14700, Thm 5.4, surjectivity): a DD-normalized stratified truss
`N` labelled in `P` is, after relabelling along an isomorphism `FPos f ≃o P`, a normalized
stratified truss of the stratification `f` of the support of its classifying mesh by the labels of
the cells.  If `N` is open, the refining mesh is open. -/
theorem exists_isNormalizedOf_of_isEPNormal (o : Prop) (hS : N.IsStrat) (hN : N.IsEPNormal)
    (ho : o → N.tower.toTower.IsOpen) :
    ∃ (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (f : Z (Fin.last n) → P)
      (_ : Fact (IsEntrAntisymm f)) (θ : FPos f ≃o P),
      IsNormalizedOf o Z f (N.mapLabel θ.symm.monotone.functor) :=
  ⟨realSupp N, realStrat N, inferInstance, realFPosIso hS, isNormalizedOf_realStrat o hS hN ho⟩

end NMesh

end FCT.Mesh
