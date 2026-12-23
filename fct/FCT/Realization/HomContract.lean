module

public import FCT.Realization.HomLift
public import FCT.Realization.ConservativityTower
public import FCT.Realization.Equivalence

/-!
# Contractibility of the fibres of the entrance path truss functor on singular maps

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Prop 4.99 and Prop 4.102.

* **`MeshTower.contractibleSpace_singFib`**: over a locally compact base with cellular models of
  the bases of the source tower (`MeshTower.HasCells`), the nonempty fibres of `etrsSing` on
  singular maps of closed mesh towers are contractible. Any two points of the fibre send every
  point to the same stratum, so the lifting of homotopies of base maps (`MeshTower.exists_lift`),
  applied to the constant homotopy of the base map, contracts the fibre onto any of its points.
* **`MeshTower.hasCells_CMshAux`**, **`MeshTower.hasCells_of_iso`**: mesh realizations have
  cellular models of their bases, and these transport along isomorphisms of mesh towers; so every
  closed `n`-mesh has them (`NMesh.hasCells`).
* **`contractibleSpace_singFib_nmesh`**: for closed `n`-meshes, over every singular map of
  entrance path trusses the fibre of `etrsSing` is nonempty and contractible.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Truss

universe u

/-- Every map of truss towers agrees with itself. -/
theorem Tower.Hom.eqv_refl : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (h : T.Hom T' α) → h.Eqv h
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨_, h⟩ => ⟨fun _ ↦ rfl, Tower.Hom.eqv_refl h⟩

end FCT.Truss

namespace FCT.Mesh

universe u v w

/-- The stratified homeomorphism of two mutually inverse stratified maps. -/
def StratHomeo.ofInv {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
    {Y : Type u} [TopologicalSpace Y] {J : Type v} {τ' : Y → J} (f : StratMap τ τ')
    (f' : StratMap τ' τ) (h₁ : ∀ x, f'.toFun (f.toFun x) = x) (h₂ : ∀ y, f.toFun (f'.toFun y) = y) :
    StratHomeo τ τ' where
  toHomeomorph :=
    { toFun := f.toFun
      invFun := f'.toFun
      left_inv := h₁
      right_inv := h₂
      continuous_toFun := f.continuous
      continuous_invFun := f'.continuous }
  lab := f.lab
  labInv := f'.lab
  comm := f.comm
  comm_symm := f'.comm

namespace MeshTower

/-! ### Conversions -/

section Conversions

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- Agreeing maps of mesh towers have the same maps of total spaces. -/
theorem Hom.data_eq_of_agree : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → (h : T.Hom T' f) →
    (k : T.Hom T' g) → h.Agree k → h.data = k.data
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩, ⟨e, a⟩ =>
    Prod.ext (ContinuousMap.ext e) (Hom.data_eq_of_agree h k a)

/-- `Hom.SameLab` is `Hom.LabEq`. -/
theorem Hom.labEq_of_sameLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → {h : T.Hom T' f} →
    {k : T.Hom T' g} → h.SameLab k → h.LabEq k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨e, a⟩ =>
    ⟨e, Hom.labEq_of_sameLab a⟩

/-- `Hom.LabEq` is `Hom.SameLab`. -/
theorem Hom.sameLab_of_labEq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → {h : T.Hom T' f} →
    {k : T.Hom T' g} → h.LabEq k → h.SameLab k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨e, a⟩ =>
    ⟨e, Hom.sameLab_of_labEq a⟩

/-- A map sending every point to the same stratum as a singular map is singular. -/
theorem Hom.isSingular_of_sameLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} →
    {h : T.Hom T' f} → {k : T.Hom T' g} → h.SameLab k → k.IsSingular → h.IsSingular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨e, a⟩, ⟨hd, hk⟩ =>
    ⟨fun z hz ↦ by rw [e z]; exact hd z hz, Hom.isSingular_of_sameLab a hk⟩

/-- Maps of mesh towers with agreeing entrance path truss maps send every point to the same
stratum. -/
theorem Hom.labEq_of_map_eqv : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) → {f g : StratMap σ σ'} →
    {h : T.Hom T' f} → {k : T.Hom T' g} → (ETrsGen.map hT hT' h).Eqv (ETrsGen.map hT hT' k) →
    h.LabEq k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨F, _⟩, ⟨_, _⟩, ⟨_, hT⟩, ⟨_, hT'⟩, _, _, ⟨c, _⟩,
    ⟨d, _⟩, ⟨e, a⟩ =>
    ⟨fun z ↦ by
      have := congrArg Subtype.val (e ⟨F.tot z, z, rfl⟩)
      change c.lab (F.tot z) = d.lab (F.tot z) at this
      rw [← c.comm, ← d.comm] at this
      exact this, Hom.labEq_of_map_eqv hT hT' a⟩

/-- A family of maps of mesh towers whose maps of total spaces are continuous in the parameter is
continuous. -/
theorem Hom.continuous_data_of_isContFam : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {X : Type w} →
    [TopologicalSpace X] → {f : X → StratMap σ σ'} → (h : ∀ x, T.Hom T' (f x)) →
    Hom.IsContFam h → Continuous fun x ↦ (h x).data
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => continuous_const
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, _, _, _, h, ⟨hc, hk⟩ => by
    have e : (fun x ↦ (h x).data) = fun x ↦ ((Sigma.fst (h x)).cmap, (Sigma.snd (h x)).data) :=
      rfl
    rw [e]
    exact Continuous.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry (fun x ↦ (Sigma.fst (h x)).cmap) hc)
      (Hom.continuous_data_of_isContFam _ hk)

/-- **A continuous family of maps of closed mesh towers over a locally compact base is a
continuous family** in the sense of `Hom.IsContFam`: the stage totals are locally compact, so
evaluation is continuous. -/
theorem Hom.isContFam_of_continuous : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [LocallyCompactSpace B] → {S : Type v} → {σ : B → S} → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → T.IsClosedTower → {X : Type w} → [TopologicalSpace X] →
    {f : X → StratMap σ σ'} → (h : ∀ x, T.Hom T' (f x)) → (Continuous fun x ↦ (h x).data) →
    Hom.IsContFam h
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, ⟨hF, hT⟩, _, _, _, h, hd => by
    have : LocallyCompactSpace F.total :=
      (MeshFamily.isClosed_total_of_closed hF.1 hF.2).locallyCompactSpace
    have e : (fun x ↦ (h x).data) = fun x ↦ ((Sigma.fst (h x)).cmap, (Sigma.snd (h x)).data) :=
      rfl
    rw [e] at hd
    have h₁ : Continuous fun x ↦ (Sigma.fst (h x)).cmap :=
      (@continuous_fst _ _ _ (MapData.topology T T')).comp hd
    have h₂ : Continuous fun x ↦ (Sigma.snd (h x)).data :=
      (@continuous_snd _ _ _ (MapData.topology T T')).comp hd
    exact ⟨continuous_eval.comp ((h₁.comp continuous_fst).prodMk continuous_snd),
      Hom.isContFam_of_continuous hT _ h₂⟩

end Conversions

/-! ### Contractibility -/

section Contract

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **Nonempty fibres of the entrance path truss functor on singular maps of closed mesh towers are
contractible** (DD Prop 4.99, via Prop 4.102), over a locally compact base, when the source tower
has cellular models of its bases. Any two points of the fibre send every point to the same
stratum; lifting the constant homotopy of the base map (`exists_lift`) contracts the fibre onto
any of its points within the fibre. -/
theorem contractibleSpace_singFib [LocallyCompactSpace B] (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (c : (ETrsGen T (T.hasEntrBundles_of_isClosedTower hT)).Hom
      (ETrsGen T' (T'.hasEntrBundles_of_isClosedTower hT')) f.fpos)
    (hne : (SingFib _ _ c).Nonempty) : ContractibleSpace (SingFib _ _ c) := by
  set X := SingFib (T.hasEntrBundles_of_isClosedTower hT) (T'.hasEntrBundles_of_isClosedTower hT') c
  obtain ⟨e₀, he₀⟩ := hne
  let x₀ : X := ⟨e₀, he₀⟩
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
  obtain ⟨H, hH, hHl, hH0, hH1⟩ := exists_lift hC hT' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hf (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hf' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hs : ∀ p, (H p).IsSingular := fun p ↦ Hom.isSingular_of_sameLab (hHl p) (hwit x₀).1
  have hmem : ∀ p, (H p).data ∈ SingHomSp T T' f := fun p ↦ ⟨H p, hs p, rfl⟩
  have hfib : ∀ p, (⟨_, hmem p⟩ : SingHomSp T T' f) ∈ X := fun p ↦
    (etrsSing_eq _ _ _ (H p) rfl).trans ((Tower.Hom.eq_of_eqv _ _
      (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab (hHl p)))).trans (hmap x₀))
  let G : X × unitInterval → X := fun p ↦ ⟨⟨_, hmem p⟩, hfib p⟩
  have hG : Continuous G :=
    ((Hom.continuous_data_of_isContFam H hH).subtype_mk _).subtype_mk _
  have : Nonempty X := ⟨x₀⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x₀, ⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x).2))
  · exact Subtype.ext (Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀).2))

end Contract

/-! ### Cellular models of the bases of closed meshes -/

/-- **Mesh realizations have cellular models of their bases**: the given model of the base, and
the cellular models of the realized stages (`MeshFamily.realCellModel`). -/
theorem hasCells_CMshAux : {n : ℕ} → {P : PartOrd.{w}} → [Fintype P] → [DecidableEq P] →
    (U : Truss.Tower n P) → (hU : U.IsClosed) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (N : CellModel τ P) → (CMshAux U hU N).HasCells.{u, v, w}
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, P, _, _, ⟨E, p, t⟩, ⟨hc, ht⟩, _, _, _, _, N => by
    let _ := p.fintypeTotal
    let _ : DecidableEq E := Classical.decEq _
    exact ⟨⟨P, inferInstance, inferInstance, inferInstance, ⟨N⟩⟩,
      hasCells_CMshAux t ht (MeshFamily.realCellModel p hc N)⟩

/-- **Cellular models of bases transport along isomorphisms of mesh towers.** -/
theorem hasCells_of_iso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B₁ : Type u} → [TopologicalSpace B₁] → {S₁ : Type v} → {σ₁ : B₁ → S₁} →
    {T : MeshTower n σ} → {R : MeshTower n σ₁} → (f : StratMap σ σ₁) → (f' : StratMap σ₁ σ) →
    (∀ x, f'.toFun (f.toFun x) = x) → (∀ y, f.toFun (f'.toFun y) = y) → (k : T.Hom R f) →
    (k' : R.Hom T f') → (k.comp k').Eqv (Hom.id T) → (k'.comp k).Eqv (Hom.id R) →
    R.HasCells.{u, v, w} → T.HasCells.{u, v, w}
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, f, f', h₁, h₂, ⟨c, k⟩, ⟨c', k'⟩, ⟨e₁, a₁⟩,
    ⟨e₂, a₂⟩, ⟨⟨P, _, _, _, ⟨N⟩⟩, hR⟩ =>
    ⟨⟨P, inferInstance, inferInstance, inferInstance, ⟨N.comap (StratHomeo.ofInv f f' h₁ h₂)⟩⟩,
      hasCells_of_iso c.toStratMap c'.toStratMap e₁ e₂ k k' a₁ a₂ hR⟩

end MeshTower

/-- **Closed `n`-meshes have cellular models of their bases**: they are isomorphic to the mesh
realizations of their entrance path trusses (`exists_iso_CMshAux`). -/
theorem NMesh.hasCells {n : ℕ} (M : NMesh n) (hM : M.IsClosedTower) :
    M.HasCells.{0, 0, 0} := by
  obtain ⟨k, k', hk, hk', -⟩ := exists_iso_CMshAux M hM (ETrs M hM) (isClosed_ETrs M hM)
    fposPointModel (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl (ETrs M hM)).cast fposIso_point_eq)
  exact MeshTower.hasCells_of_iso _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) k k' hk hk'
    (MeshTower.hasCells_CMshAux _ _ _)

/-- **The fibres of the entrance path truss functor on singular maps of closed `n`-meshes are
contractible** (DD Prop 4.99 and Rmk 4.100): over every singular map of entrance path trusses the
fibre is nonempty (`exists_etrsSing_eq`) and contractible, so weakly contractible. -/
theorem contractibleSpace_singFib_nmesh {n : ℕ} (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsSingular) :
    ContractibleSpace (MeshTower.SingFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨e, he⟩ := exists_etrsSing_eq M M' hM hM' c hc
  exact MeshTower.contractibleSpace_singFib hM hM' (M.hasCells hM) c ⟨e, he⟩

/-! ### The hom spaces of closed `n`-meshes are homotopy equivalent to discrete sets -/

namespace NMesh

variable {n : ℕ} (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)

/-- The singular maps of the entrance path trusses of two closed `n`-meshes, as a discrete space.
-/
def SingTrussHom : Type :=
  {c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
    (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id // c.IsSingular}

instance : TopologicalSpace (SingTrussHom M M' hM hM') := ⊥

instance : DiscreteTopology (SingTrussHom M M' hM hM') := ⟨rfl⟩

/-- The entrance path truss functor on singular maps of closed `n`-meshes, as truss maps over the
identity. -/
def etrsSingPt (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)) :
    (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id :=
  MeshTower.etrsSing _ _ e

lemma isSingular_etrsSingPt (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)) :
    (etrsSingPt M M' hM hM' e).IsSingular :=
  MeshTower.isSingular_etrsSing _ _ e

/-- The entrance path truss functor on singular maps of closed `n`-meshes, into the discrete space
of singular truss maps; continuous by DD Prop 4.81 (`isLocallyConstant_etrsSing`). -/
def etrsSingMap :
    C(MeshTower.SingHomSp M M' (StratMap.id pointStrat), SingTrussHom M M' hM hM') where
  toFun e := (⟨etrsSingPt M M' hM hM' e, isSingular_etrsSingPt M M' hM hM' e⟩ :
    SingTrussHom M M' hM hM')
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsSing hM hM'
      (f := StratMap.id pointStrat)).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma etrsSingMap_apply (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)) :
    (etrsSingMap M M' hM hM' e).1 = MeshTower.etrsSing _ _ e := rfl

/-- **The entrance path truss functor is a homotopy equivalence on singular maps of closed
`n`-meshes** (DD Prop 4.99 with Rmk 4.100 and Prop 4.81): the space of singular maps is homotopy
equivalent, through `etrsSing`, to the discrete set of singular maps of entrance path trusses. In
particular `etrsSing` is a weak equivalence onto it. -/
theorem etrsSingMap_homotopyEquiv : ∃ g : C(SingTrussHom M M' hM hM',
      MeshTower.SingHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsSingMap M M' hM hM')).Homotopic (ContinuousMap.id _) ∧
      ((etrsSingMap M M' hM hM').comp g).Homotopic (ContinuousMap.id _) := by
  set φ := etrsSingMap M M' hM hM'
  have hfib : ∀ c : SingTrussHom M M' hM hM',
      ContractibleSpace (MeshTower.SingFib (f := StratMap.id pointStrat) _ _ c.1) :=
    fun c ↦ contractibleSpace_singFib_nmesh M M' hM hM' c.1 c.2
  choose y hy using fun c ↦ (contractible_iff_id_nullhomotopic _).1 (hfib c)
  let K := fun c ↦ (hy c).some
  let g : C(SingTrussHom M M' hM hM', MeshTower.SingHomSp M M' (StratMap.id pointStrat)) :=
    ⟨fun c ↦ (y c).1, continuous_of_discreteTopology⟩
  refine ⟨g, ?_, ?_⟩
  · let H : unitInterval × MeshTower.SingHomSp M M' (StratMap.id pointStrat) →
        MeshTower.SingHomSp M M' (StratMap.id pointStrat) := fun p ↦
      (K (φ p.2) (p.1, ⟨p.2, rfl⟩)).1
    have key : ∀ (c : SingTrussHom M M' hM hM') (t : unitInterval)
        (x : MeshTower.SingHomSp M M' (StratMap.id pointStrat))
        (h : MeshTower.etrsSing _ _ x = c.1), H (t, x) = (K c (t, ⟨x, h⟩)).1 := by
      intro c t x h
      have : φ x = c := Subtype.ext h
      subst this
      rfl
    have hH : Continuous H := by
      refine continuous_iff_continuousAt.2 fun p ↦ ?_
      set c := φ p.2
      set U := (univ : Set unitInterval) ×ˢ (MeshTower.etrsSing
        (M.hasEntrBundles_of_isClosedTower hM) (M'.hasEntrBundles_of_isClosedTower hM')
        (f := StratMap.id pointStrat) ⁻¹' {c.1})
      have hU : IsOpen U :=
        isOpen_univ.prod ((MeshTower.isLocallyConstant_etrsSing hM hM').isOpen_fiber _)
      have hp : p ∈ U := ⟨trivial, rfl⟩
      refine (ContinuousOn.continuousAt ?_ (hU.mem_nhds hp))
      rw [continuousOn_iff_continuous_domRestrict]
      have e : U.domRestrict H = fun v ↦ (K c (v.1.1, ⟨v.1.2, v.2.2⟩)).1 :=
        funext fun v ↦ key c v.1.1 v.1.2 v.2.2
      rw [e]
      refine continuous_subtypeVal.comp ((K c).continuous.comp ?_)
      exact (continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
    refine ⟨(ContinuousMap.Homotopy.mk ⟨H, hH⟩ (fun x ↦ ?_) (fun x ↦ ?_)).symm⟩
    · change (K (φ x) (0, ⟨x, rfl⟩)).1 = x
      rw [ContinuousMap.Homotopy.apply_zero]
      rfl
    · change (K (φ x) (1, ⟨x, rfl⟩)).1 = (y (φ x)).1
      rw [ContinuousMap.Homotopy.apply_one]
      rfl
  · have : φ.comp g = ContinuousMap.id _ := ContinuousMap.ext fun c ↦ Subtype.ext (y c).2
    rw [this]

end NMesh

end FCT.Mesh
