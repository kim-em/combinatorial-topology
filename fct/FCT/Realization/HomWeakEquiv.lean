module

public import FCT.Realization.HomContractOpen
public import FCT.Realization.MapGen
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The weak equivalence of meshes and trusses on hom spaces

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Thm 4.69, assembled from
Prop 4.81 (continuity into the discrete truss maps), Prop 4.99 with Rmk 4.100 (contractible
nonempty fibres), Prop 4.102 (lifting), Prop 4.83 (conservativity) and the classifying meshes
(essential surjectivity), separately for closed meshes with singular maps and for open meshes
with regular maps.

* **`subsingleton_homotopyGroup_of_homotopyRel`**: a contraction fixing the base point kills all
  homotopy groups at that point. **`subsingleton_homotopyGroup_of_subset`**: for `N` nonempty, the
  `N`-th homotopy groups of a space only see the fibre of a continuous map into a discrete space
  through the base point. **`zerothHomotopyEquivOfFibres`**: a continuous surjection into a
  discrete space whose fibres are path connected identifies the path components with the target.
* **`MeshTower.nonempty_homotopyRel_singFib`**, **`MeshTower.nonempty_homotopyRel_regFib`**: the
  nonempty fibres of the entrance path truss functor on singular maps of closed mesh towers, and on
  regular maps out of open mesh towers, contract onto each of their points by a contraction fixing
  that point (the based form of the lifting, `MeshTower.exists_lift_rel`,
  `MeshTower.exists_liftP_rel`).
* For closed `n`-meshes: **`NMesh.subsingleton_homotopyGroup_sing`** (all homotopy groups of the
  space of singular maps are trivial, at every base point, in every positive dimension) and
  **`NMesh.zerothHomotopySingEquiv`** (its path components are the singular maps of entrance path
  trusses). For open `n`-meshes with singular limits and regular maps:
  `NMesh.subsingleton_homotopyGroup_reg`, `NMesh.zerothHomotopyRegEquiv`.
* **`MeshTrussWeakEquivClosed`**, **`meshTrussWeakEquivClosed`**, **`MeshTrussWeakEquivOpen`**,
  **`meshTrussWeakEquivOpen`**: DD Thm 4.69 in the two cases. The entrance path truss functor is
  essentially surjective and conservative, and on every hom space it is a homotopy equivalence
  onto the discrete set of singular (resp. regular) truss maps, a bijection on path components,
  and all higher homotopy groups of the hom space vanish; that is, it is a weak equivalence of
  topological categories onto the discrete category of trusses.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Homotopy groups and path components from fibres -/

section General

/-- **A contraction fixing the base point kills every homotopy group at that point.** -/
theorem subsingleton_homotopyGroup_of_homotopyRel {Y : Type u} [TopologicalSpace Y] {y : Y}
    (K : (ContinuousMap.id Y).HomotopyRel (ContinuousMap.const Y y) {y}) (N : Type v) :
    Subsingleton (HomotopyGroup N Y y) := by
  have key : ∀ γ : GenLoop N Y y, GenLoop.Homotopic γ GenLoop.const := by
    intro γ
    refine ⟨⟨(K.toHomotopy.compContinuousMap γ.val).cast (ContinuousMap.id_comp _)
      (ContinuousMap.const_comp _ _), fun t z hz ↦ ?_⟩⟩
    change K (t, γ.val z) = γ.val z
    have hz' : γ.val z = y := γ.2 z hz
    rw [hz']
    exact K.eq_fst t rfl
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦
    Quotient.sound ((key p).trans (key q).symm)⟩

/-- **In positive dimensions, homotopy groups only see the fibre through the base point** of a
continuous map into a discrete space: if a set `s` contains that fibre and its `N`-th homotopy
group at the base point is trivial, so is that of the whole space. -/
theorem subsingleton_homotopyGroup_of_subset {X : Type u} [TopologicalSpace X] {D : Type v}
    [TopologicalSpace D] [DiscreteTopology D] {φ : X → D} (hφ : Continuous φ) {x : X}
    {s : Set X} (hx : x ∈ s) (hs : ∀ y, φ y = φ x → y ∈ s) (N : Type w) [Nonempty N]
    [Subsingleton (HomotopyGroup N s ⟨x, hx⟩)] : Subsingleton (HomotopyGroup N X x) := by
  have hb : (fun _ ↦ 0 : N → unitInterval) ∈ Cube.boundary N :=
    ⟨Classical.arbitrary N, Or.inl rfl⟩
  have hmem : ∀ (γ : GenLoop N X x) z, γ.val z ∈ s := fun γ z ↦ hs _
    (((hφ.comp γ.val.continuous).isConst_of_preconnectedSpace z (fun _ ↦ 0)).trans
      (congrArg φ (γ.2 _ hb)))
  let lift : GenLoop N X x → GenLoop N s ⟨x, hx⟩ := fun γ ↦
    ⟨⟨fun z ↦ ⟨γ.val z, hmem γ z⟩, γ.val.continuous.subtype_mk _⟩,
      fun z hz ↦ Subtype.ext (γ.2 z hz)⟩
  have key : ∀ γ δ : GenLoop N X x, GenLoop.Homotopic γ δ := by
    intro γ δ
    obtain ⟨H⟩ : GenLoop.Homotopic (lift γ) (lift δ) :=
      Quotient.exact (@Subsingleton.elim (HomotopyGroup N s ⟨x, hx⟩) _ ⟦lift γ⟧ ⟦lift δ⟧)
    exact ⟨(H.compContinuousMap ⟨Subtype.val, continuous_subtypeVal⟩).cast
      (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)⟩
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦ Quotient.sound (key p q)⟩

/-- A continuous map into a discrete space is constant on path components. -/
lemma eq_of_joined {X : Type u} [TopologicalSpace X] {D : Type v} [TopologicalSpace D]
    [DiscreteTopology D] {φ : X → D} (hφ : Continuous φ) {a b : X} (h : Joined a b) :
    φ a = φ b := by
  have := (hφ.comp h.somePath.continuous).isConst_of_preconnectedSpace 0 1
  simpa using this

/-- **The path components of a space are the points of a discrete space** onto which it maps
continuously with path connected fibres. -/
def zerothHomotopyEquivOfFibres {X : Type u} [TopologicalSpace X] {D : Type v}
    [TopologicalSpace D] [DiscreteTopology D] (φ : C(X, D)) (hsurj : Function.Surjective φ)
    (hj : ∀ a b, φ a = φ b → Joined a b) : ZerothHomotopy X ≃ D :=
  Equiv.ofBijective (Quotient.lift φ fun _ _ h ↦ eq_of_joined φ.continuous h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound (hj _ _ h),
      fun d ↦ let ⟨x, hx⟩ := hsurj d; ⟨ZerothHomotopy.mk x, hx⟩⟩

@[simp] lemma zerothHomotopyEquivOfFibres_mk {X : Type u} [TopologicalSpace X] {D : Type v}
    [TopologicalSpace D] [DiscreteTopology D] (φ : C(X, D)) (hsurj : Function.Surjective φ)
    (hj : ∀ a b, φ a = φ b → Joined a b) (x : X) :
    zerothHomotopyEquivOfFibres φ hsurj hj (ZerothHomotopy.mk x) = φ x := rfl

end General

/-! ### Based contractions of the fibres -/

namespace MeshTower

section Based

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **The fibres of the entrance path truss functor on singular maps of closed mesh towers
contract onto each of their points, fixing that point** (DD Prop 4.99 via the based form of
Prop 4.102), over a locally compact base, when the source has cellular models of its bases. -/
theorem nonempty_homotopyRel_singFib [LocallyCompactSpace B] (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos) :
    ∀ x₀ : SingFib (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := SingFib (T.hasEntrBundles_of_isClosedTower hT) (T'.hasEntrBundles_of_isClosedTower hT') c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsSing_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous hT wit hcont
  have hf : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hf' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, -⟩ := exists_lift_rel hC hT' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hf (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hf' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hs : ∀ p, (H p).IsSingular := fun p ↦ Hom.isSingular_of_sameLab (hHl p) (hwit x₀).1
  have hmem : ∀ p, (H p).data ∈ SingHomSp T T' f := fun p ↦ ⟨H p, hs p, rfl⟩
  have hfib : ∀ p, (⟨_, hmem p⟩ : SingHomSp T T' f) ∈ X := fun p ↦
    (etrsSing_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  let G : X × unitInterval → X := fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  have hG : Continuous G :=
    ((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x).2))
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀).2))
  · have hx : x = x₀ := hx
    change G (x, t) = x
    exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hHQ x hx t)).trans
      ((hwit x₀).2.trans (congrArg (fun y : X ↦ y.1.1) hx.symm))))

/-- **The fibres of the entrance path truss functor on regular maps out of open mesh towers
contract onto each of their points, fixing that point** (DD Prop 4.99 via the based form of
Prop 4.102, open case), over a locally compact base, when the source has partial cellular models
of its bases by lower sets and the target is a mesh bundle tower with singular limits. -/
theorem nonempty_homotopyRel_regFib [LocallyCompactSpace B] (hT : T.IsOpenTower)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) :
    ∀ x₀ : RegFib hTf hT'f c,
    Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ x₀) {x₀}) := by
  set X := RegFib hTf hT'f c
  intro x₀
  choose wit hwit using fun x : X ↦ x.1.2
  have hmap : ∀ x : X, ETrsGen.map _ _ (wit x) = c := fun x ↦
    (etrsReg_eq _ _ x.1 (wit x) (hwit x).2).symm.trans x.2
  have hl : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦
    Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv _ _ (by
      rw [hmap, hmap]; exact Tower.Hom.eqv_refl _))
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1.1 := funext fun x ↦ (hwit x).2
    rw [this]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous_open hT wit hcont
  have hf : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hf' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1, hHQ, -⟩ := exists_liftP_rel hC hB' hL' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hf (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hf' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x ↦ x = x₀)
    (fun x hx ↦ hx ▸ Hom.agree_refl _) (fun _ _ _ _ ↦ rfl)
  have hs : ∀ p, (H p).IsRegular := fun p ↦ Hom.isRegular_of_sameLab (hHl p) (hwit x₀).1
  have hmem : ∀ p, (H p).data ∈ RegHomSp T T' f := fun p ↦ ⟨H p, hs p, rfl⟩
  have hfib : ∀ p, (⟨_, hmem p⟩ : RegHomSp T T' f) ∈ X := fun p ↦
    (etrsReg_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  let G : X × unitInterval → X := fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  have hG : Continuous G :=
    ((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x).2))
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀).2))
  · have hx : x = x₀ := hx
    change G (x, t) = x
    exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hHQ x hx t)).trans
      ((hwit x₀).2.trans (congrArg (fun y : X ↦ y.1.1) hx.symm))))

end Based

end MeshTower

/-! ### Closed `n`-meshes and singular maps -/

namespace NMesh

section Closed

variable {n : ℕ} (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)

include hM hM' in
/-- **All homotopy groups of the space of singular maps of closed `n`-meshes vanish**, at every
base point and in every positive dimension (DD Prop 4.99 with Rmk 4.100 and Prop 4.81): loops stay
in one fibre of `etrsSing`, which contracts onto the base point fixing it. -/
theorem subsingleton_homotopyGroup_sing (N : Type w) [Nonempty N]
    (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.SingHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.SingFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsSing (M.hasEntrBundles_of_isClosedTower hM)
        (M'.hasEntrBundles_of_isClosedTower hM') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_singFib hM hM' (M.hasCells hM) _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsSingMap M M' hM hM').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

/-- **The path components of the space of singular maps of closed `n`-meshes are the singular maps
of their entrance path trusses** (DD Prop 4.99, Rmk 4.100, Prop 4.81): `etrsSing` induces a
bijection on path components. -/
def zerothHomotopySingEquiv :
    ZerothHomotopy (MeshTower.SingHomSp M M' (StratMap.id pointStrat)) ≃
      SingTrussHom M M' hM hM' :=
  zerothHomotopyEquivOfFibres (etrsSingMap M M' hM hM')
    (fun c ↦ (exists_etrsSing_eq M M' hM hM' c.1 c.2).imp fun _ he ↦ Subtype.ext he)
    (fun a b hab ↦ by
      have hfib := contractibleSpace_singFib_nmesh M M' hM hM' _
        (isSingular_etrsSingPt M M' hM hM' b)
      have ha : a ∈ MeshTower.SingFib (f := StratMap.id pointStrat) _ _
          (etrsSingPt M M' hM hM' b) := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.SingFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopySingEquiv_mk (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopySingEquiv M M' hM hM' (ZerothHomotopy.mk e) = etrsSingMap M M' hM hM' e := rfl

end Closed

/-! ### Open `n`-meshes and regular maps -/

section Open

variable {n : ℕ} (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)

include hM hM' hL hL' in
/-- **All homotopy groups of the space of regular maps of open `n`-meshes with singular limits
vanish**, at every base point and in every positive dimension (DD Prop 4.99 with Rmk 4.100 and
Prop 4.81, open case). -/
theorem subsingleton_homotopyGroup_reg (N : Type w) [Nonempty N]
    (e : MeshTower.RegHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.RegHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.RegFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsReg (MeshTower.hasEntrBundles_of_isOpenTower hM hL)
        (MeshTower.hasEntrBundles_of_isOpenTower hM' hL') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_regFib hM (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsRegMap M M' hM hM' hL hL').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

/-- **The path components of the space of regular maps of open `n`-meshes with singular limits
are the regular maps of their entrance path trusses** (DD Prop 4.99, Rmk 4.100, Prop 4.81, open
case). -/
def zerothHomotopyRegEquiv :
    ZerothHomotopy (MeshTower.RegHomSp M M' (StratMap.id pointStrat)) ≃
      RegTrussHom M M' hM hM' hL hL' :=
  zerothHomotopyEquivOfFibres (etrsRegMap M M' hM hM' hL hL')
    (fun c ↦ (exists_etrsReg_eq M M' hM hM' hL hL' c.1 c.2).imp fun _ he ↦ Subtype.ext he)
    (fun a b hab ↦ by
      have hfib := contractibleSpace_regFib_nmesh M M' hM hM' hL hL' _
        (isRegular_etrsRegPt M M' hM hM' hL hL' b)
      have ha : a ∈ MeshTower.RegFib (f := StratMap.id pointStrat) _ _
          (etrsRegPt M M' hM hM' hL hL' b) := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.RegFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyRegEquiv_mk (e : MeshTower.RegHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyRegEquiv M M' hM hM' hL hL' (ZerothHomotopy.mk e) =
      etrsRegMap M M' hM hM' hL hL' e := rfl

end Open

end NMesh

/-! ### The statements -/

/-- **`ETrs` is a weak equivalence on the hom spaces of closed `n`-meshes with singular maps**: for
all closed `n`-meshes `M`, `M'`, the map `etrsSing` from the space of singular maps to the discrete
set of singular maps of entrance path trusses is a homotopy equivalence, a bijection on path
components, and every homotopy group of positive dimension of the space of singular maps vanishes
at every base point. -/
def ETrsWeakEquivHomClosed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower),
    (∃ g : C(NMesh.SingTrussHom M M' hM hM', MeshTower.SingHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsSingMap M M' hM hM')).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsSingMap M M' hM hM').comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.SingHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.SingTrussHom M M' hM hM',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsSingMap M M' hM hM' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)),
      Subsingleton (HomotopyGroup N (MeshTower.SingHomSp M M' (StratMap.id pointStrat)) e)

/-- **The weak equivalence of meshes and trusses, closed case** (DD Thm 4.69): the entrance path
truss functor from closed `n`-meshes with singular maps to closed `n`-trusses with singular maps is
essentially surjective (`ETrsEssSurjClosed`), conservative (`ETrsConservClosed`, Prop 4.83), and
a weak equivalence on hom spaces onto the discrete sets of singular truss maps
(`ETrsWeakEquivHomClosed`). -/
def MeshTrussWeakEquivClosed (n : ℕ) : Prop :=
  ETrsEssSurjClosed n ∧ ETrsConservClosed n ∧ ETrsWeakEquivHomClosed n

theorem etrsWeakEquivHomClosed (n : ℕ) : ETrsWeakEquivHomClosed n := fun M M' hM hM' ↦
  ⟨NMesh.etrsSingMap_homotopyEquiv M M' hM hM',
    ⟨NMesh.zerothHomotopySingEquiv M M' hM hM', fun _ ↦ rfl⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_sing M M' hM hM' N e⟩

/-- **DD Thm 4.69, closed case.** -/
theorem meshTrussWeakEquivClosed (n : ℕ) : MeshTrussWeakEquivClosed n :=
  ⟨etrsEssSurjClosed n, etrsConservClosed n, etrsWeakEquivHomClosed n⟩

/-- **`ETrs` is a weak equivalence on the hom spaces of open `n`-meshes with regular maps**: for all
open `n`-meshes `M`, `M'` with singular limits, the map `etrsReg` from the space of regular maps to
the discrete set of regular maps of entrance path trusses is a homotopy equivalence, a bijection on
path components, and every homotopy group of positive dimension of the space of regular maps
vanishes at every base point. -/
def ETrsWeakEquivHomOpen (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (∃ g : C(NMesh.RegTrussHom M M' hM hM' hL hL',
        MeshTower.RegHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsRegMap M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsRegMap M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.RegHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.RegTrussHom M M' hM hM' hL hL',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsRegMap M M' hM hM' hL hL' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.RegHomSp M M' (StratMap.id pointStrat)),
      Subsingleton (HomotopyGroup N (MeshTower.RegHomSp M M' (StratMap.id pointStrat)) e)

/-- **The weak equivalence of meshes and trusses, open case** (DD Thm 4.69): the entrance path truss
functor from open `n`-meshes with singular limits and regular maps to open `n`-trusses with regular
maps is essentially surjective (`ETrsEssSurjOpen`), conservative (`ETrsConservOpen`), and a weak
equivalence on hom spaces onto the discrete sets of regular truss maps (`ETrsWeakEquivHomOpen`). -/
def MeshTrussWeakEquivOpen (n : ℕ) : Prop :=
  ETrsEssSurjOpen n ∧ ETrsConservOpen n ∧ ETrsWeakEquivHomOpen n

theorem etrsWeakEquivHomOpen (n : ℕ) : ETrsWeakEquivHomOpen n := fun M M' hM hM' hL hL' ↦
  ⟨NMesh.etrsRegMap_homotopyEquiv M M' hM hM' hL hL',
    ⟨NMesh.zerothHomotopyRegEquiv M M' hM hM' hL hL', fun _ ↦ rfl⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_reg M M' hM hM' hL hL' N e⟩

/-- **DD Thm 4.69, open case.** -/
theorem meshTrussWeakEquivOpen (n : ℕ) : MeshTrussWeakEquivOpen n :=
  ⟨etrsEssSurjOpen n, etrsConservOpen n, etrsWeakEquivHomOpen n⟩

end FCT.Mesh
