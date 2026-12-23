module

public import FCT.Realization.TowerDuality
public import FCT.Realization.HomWeakEquiv
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Duality of meshes

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Cor 4.72: dualisation of trusses
(Obs 2.209, Rmk 2.210; FCT/Realization/TowerDuality.lean)
induces, through the weak equivalence of meshes and
trusses (Thm 4.69, FCT/Realization/HomWeakEquiv.lean), a weak equivalence between closed
`n`-meshes with singular maps and open `n`-meshes with regular maps.

* `fposPointDual`: the entrance path poset of the point is its own dual.
* **`NMesh.IsOpenDual M hM N hN hL`**: the entrance path truss of the open `n`-mesh `N` is the dual
  of that of the closed `n`-mesh `M`; **`NMesh.IsClosedDual`** likewise from open to closed.
* **`NMesh.exists_isOpenDual`**, **`NMesh.exists_isClosedDual`**: every closed `n`-mesh has an
  open dual and every open `n`-mesh with singular limits a closed dual (by essential surjectivity
  of `ETrs`, applied to the dual truss);
  **`NMesh.isOpenDual_iff_isClosedDual`**: the relation is symmetric (dualising twice is the
  identity on trusses); **`NMesh.IsOpenDual.isomorphic`**, **`NMesh.IsClosedDual.isomorphic`**:
  duals are unique up to isomorphism (conservativity, Prop 4.83); in particular **dualising twice
  gives back the mesh up to isomorphism** (`NMesh.IsOpenDual.isomorphic_of_isClosedDual`).
* **`NMesh.dualTrussHomEquiv`**: for open duals `N`, `N'` of `M`, `M'`, truss dualisation followed
  by transport along the isomorphisms of entrance path trusses is a bijection from the singular
  truss maps `ETrs M → ETrs M'` onto the regular truss maps `ETrs N → ETrs N'`
  (`NMesh.isNatSq_dualTrussHomEquiv`), compatibly with composition (`NMesh.dualTrussHomEquiv_comp`).
* **`NMesh.exists_homotopyEquiv_dual`**: the space of singular maps `M → M'` is homotopy equivalent
  to the space of regular maps `N → N'`, compatibly with `ETrs` and `dualTrussHomEquiv`.
* **`MeshDuality n`**, **`meshDuality`**: the statement of Cor 4.72 assembled from these.

The duality is stated through the classifying property of the dual (its entrance path truss),
rather than as a strict functor `CMsh ∘ † ∘ ETrs`: classifying meshes of maps are chosen only up to
homotopy, so the functor is a functor up to homotopy, and these are the facts that make it a weak
equivalence of topological categories.
-/

@[expose] public section

noncomputable section

open FCT.Truss OrderDual

namespace FCT.Mesh

/-- The entrance path poset of the point, as the base of the entrance path truss of an `n`-mesh, is
isomorphic to its order dual. -/
def fposPointDual : PartOrd.of (FPos pointStrat.{0, 0}) ≃o
    PartOrd.of (PartOrd.of (FPos pointStrat.{0, 0}))ᵒᵈ where
  toFun x := toDual x
  invFun x := ofDual x
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    obtain rfl : a = b := Subsingleton.elim a b
    exact Iff.rfl

lemma ext_fposPoint {α β : PartOrd.of (FPos pointStrat.{0, 0}) ≃o
    PartOrd.of (PartOrd.of (FPos pointStrat.{0, 0}))ᵒᵈ} : α = β :=
  DFunLike.ext _ _ fun _ ↦ ofDual.injective (Subsingleton.elim _ _)

lemma ext_fposPoint_refl {α : PartOrd.of (FPos pointStrat.{0, 0}) ≃o
    PartOrd.of (FPos pointStrat.{0, 0})} : α = OrderIso.refl _ :=
  DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _

namespace NMesh

variable {n : ℕ}

/-- The entrance path truss of a closed `n`-mesh is closed, as `ETrsGen`. -/
lemma isClosed_ETrsGen (M : NMesh n) (hM : M.IsClosedTower) :
    (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).IsClosed := by
  rw [eTrsGen_eq_eTrs M hM]
  exact isClosed_ETrs M hM

/-- **`N` is an open dual of `M`**: the entrance path truss of the open `n`-mesh `N` is isomorphic
to the dual of the entrance path truss of the closed `n`-mesh `M`. -/
def IsOpenDual (M : NMesh n) (hM : M.IsClosedTower) (N : NMesh n) (hN : N.IsOpenTower)
    (hL : N.HasSingularLimits) : Prop :=
  Nonempty (Tower.Iso (ETrsGen N (MeshTower.hasEntrBundles_of_isOpenTower hN hL))
    (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).dual fposPointDual)

/-- **`M` is a closed dual of `N`**: the entrance path truss of the closed `n`-mesh `M` is
isomorphic to the dual of the entrance path truss of the open `n`-mesh `N`. -/
def IsClosedDual (N : NMesh n) (hN : N.IsOpenTower) (hL : N.HasSingularLimits) (M : NMesh n)
    (hM : M.IsClosedTower) : Prop :=
  Nonempty (Tower.Iso (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM))
    (ETrsGen N (MeshTower.hasEntrBundles_of_isOpenTower hN hL)).dual fposPointDual)

/-- **Every closed `n`-mesh has an open dual** (DD Cor 4.72, on objects). -/
theorem exists_isOpenDual (M : NMesh n) (hM : M.IsClosedTower) :
    ∃ (N : NMesh n) (hN : N.IsOpenTower) (hL : N.HasSingularLimits), IsOpenDual M hM N hN hL := by
  set D := (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).dual
  set β := pointModel.{0, 0, 0}.fposIso.symm.trans fposPointDual
  have hU : (D.reBase (B' := PartOrd.of PUnit.{1}) β).IsOpen :=
    Tower.isOpen_reBase _ _ (Tower.IsClosed.dual (isClosed_ETrsGen M hM))
  obtain ⟨N, hN, hL, ⟨I⟩⟩ := etrsEssSurjOpen n _ hU
  exact ⟨N, hN, hL, ⟨(I.trans (Tower.reBaseIso (B' := PartOrd.of PUnit.{1}) _ β)).cast
    ext_fposPoint⟩⟩

/-- **Every open `n`-mesh with singular limits has a closed dual** (DD Cor 4.72, on objects). -/
theorem exists_isClosedDual (N : NMesh n) (hN : N.IsOpenTower) (hL : N.HasSingularLimits) :
    ∃ (M : NMesh n) (hM : M.IsClosedTower), IsClosedDual N hN hL M hM := by
  set D := (ETrsGen N (MeshTower.hasEntrBundles_of_isOpenTower hN hL)).dual
  set β := pointModel.{0, 0, 0}.fposIso.symm.trans fposPointDual
  have hU : (D.reBase (B' := PartOrd.of PUnit.{1}) β).IsClosed :=
    Tower.isClosed_reBase _ _ (Tower.IsOpen.dual (isOpen_ETrsGen N hN _))
  obtain ⟨M, hM, ⟨I⟩⟩ := etrsEssSurjClosed n _ hU
  refine ⟨M, hM, ?_⟩
  unfold IsClosedDual
  rw [eTrsGen_eq_eTrs M hM]
  exact ⟨(I.trans (Tower.reBaseIso (B' := PartOrd.of PUnit.{1}) _ β)).cast ext_fposPoint⟩

/-- **Duality is symmetric**: `N` is an open dual of `M` exactly when `M` is a closed dual of `N`,
since dualising a truss twice gives it back. -/
theorem isOpenDual_iff_isClosedDual (M : NMesh n) (hM : M.IsClosedTower) (N : NMesh n)
    (hN : N.IsOpenTower) (hL : N.HasSingularLimits) :
    IsOpenDual M hM N hN hL ↔ IsClosedDual N hN hL M hM := by
  constructor
  · rintro ⟨I⟩
    exact ⟨(((Tower.dualDualIso _).symm.trans I.dual.symm)).cast ext_fposPoint⟩
  · rintro ⟨I⟩
    exact ⟨(((Tower.dualDualIso _).symm.trans I.dual.symm)).cast ext_fposPoint⟩

/-- **Open duals are unique up to isomorphism** (by conservativity, DD Prop 4.83). -/
theorem IsOpenDual.isomorphic {M : NMesh n} {hM : M.IsClosedTower} {N₁ N₂ : NMesh n}
    {hN₁ : N₁.IsOpenTower} {hN₂ : N₂.IsOpenTower} {hL₁ : N₁.HasSingularLimits}
    {hL₂ : N₂.HasSingularLimits} (h₁ : IsOpenDual M hM N₁ hN₁ hL₁)
    (h₂ : IsOpenDual M hM N₂ hN₂ hL₂) : N₁.Isomorphic N₂ := by
  obtain ⟨I₁⟩ := h₁
  obtain ⟨I₂⟩ := h₂
  exact etrsConservOpen n N₁ N₂ hN₁ hN₂ hL₁ hL₂ ⟨(I₁.trans I₂.symm).cast ext_fposPoint_refl⟩

/-- **Closed duals are unique up to isomorphism** (by conservativity, DD Prop 4.83). -/
theorem IsClosedDual.isomorphic {N : NMesh n} {hN : N.IsOpenTower} {hL : N.HasSingularLimits}
    {M₁ M₂ : NMesh n} {hM₁ : M₁.IsClosedTower} {hM₂ : M₂.IsClosedTower}
    (h₁ : IsClosedDual N hN hL M₁ hM₁) (h₂ : IsClosedDual N hN hL M₂ hM₂) : M₁.Isomorphic M₂ := by
  obtain ⟨I₁⟩ := h₁
  obtain ⟨I₂⟩ := h₂
  have I := (I₁.trans I₂.symm).cast ext_fposPoint_refl
  rw [eTrsGen_eq_eTrs M₁ hM₁, eTrsGen_eq_eTrs M₂ hM₂] at I
  exact etrsConservClosed n M₁ M₂ hM₁ hM₂ ⟨I⟩

/-- **Dualising twice gives back the mesh**: a closed dual of an open dual of `M` is isomorphic
to `M`. -/
theorem IsOpenDual.isomorphic_of_isClosedDual {M : NMesh n} {hM : M.IsClosedTower} {N : NMesh n}
    {hN : N.IsOpenTower} {hL : N.HasSingularLimits} {M₂ : NMesh n} {hM₂ : M₂.IsClosedTower}
    (h : IsOpenDual M hM N hN hL) (h₂ : IsClosedDual N hN hL M₂ hM₂) : M₂.Isomorphic M :=
  h₂.isomorphic ((isOpenDual_iff_isClosedDual M hM N hN hL).1 h)

/-- **Dualising twice gives back the mesh**, open case: an open dual of a closed dual of `N` is
isomorphic to `N`. -/
theorem IsClosedDual.isomorphic_of_isOpenDual {N : NMesh n} {hN : N.IsOpenTower}
    {hL : N.HasSingularLimits} {M : NMesh n} {hM : M.IsClosedTower} {N₂ : NMesh n}
    {hN₂ : N₂.IsOpenTower} {hL₂ : N₂.HasSingularLimits} (h : IsClosedDual N hN hL M hM)
    (h₂ : IsOpenDual M hM N₂ hN₂ hL₂) : N₂.Isomorphic N :=
  h₂.isomorphic ((isOpenDual_iff_isClosedDual M hM N hN hL).2 h)

/-! ### Hom spaces -/

section Hom

variable {M M' N N' : NMesh n} (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)
  (hN : N.IsOpenTower) (hN' : N'.IsOpenTower) (hL : N.HasSingularLimits)
  (hL' : N'.HasSingularLimits)

variable (I : Tower.Iso (ETrsGen N (MeshTower.hasEntrBundles_of_isOpenTower hN hL))
    (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).dual fposPointDual)
  (I' : Tower.Iso (ETrsGen N' (MeshTower.hasEntrBundles_of_isOpenTower hN' hL'))
    (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')).dual fposPointDual)

include hM hM' hN hN' hL hL' I I' in
/-- **Duality on truss maps**: for open duals `N`, `N'` of `M`, `M'` (through `I`, `I'`), truss
dualisation followed by transport along `I`, `I'` is a bijection from the singular maps of
entrance path trusses `ETrs M → ETrs M'` onto the regular maps `ETrs N → ETrs N'`. -/
def dualTrussHomEquiv : SingTrussHom M M' hM hM' ≃ RegTrussHom N N' hN hN' hL hL' where
  toFun c := ⟨c.1.dual.conj I.symm I'.symm OrderHom.id fun _ ↦ Subsingleton.elim _ _,
    (Tower.Hom.isRegular_conj_iff _ _ _ _ _).2 ((Tower.Hom.isRegular_dual_iff _).2 c.2)⟩
  invFun d := ⟨Tower.Hom.undual (d.1.conj I I' (Tower.dualMap OrderHom.id)
      fun _ ↦ ofDual.injective (Subsingleton.elim _ _)), by
    rw [← Tower.Hom.isRegular_dual_iff, Tower.Hom.dual_undual]
    exact (Tower.Hom.isRegular_conj_iff _ _ _ _ _).2 d.2⟩
  left_inv c := Subtype.ext ((congrArg Tower.Hom.undual (Tower.Hom.eq_of_eqv _ _
    (Tower.Hom.conj_conj_symm_eqv c.1.dual I I' _ _ _ _))).trans (Tower.Hom.undual_dual c.1))
  right_inv d := Subtype.ext ((congrArg (fun h ↦ Tower.Hom.conj h I.symm I'.symm OrderHom.id
    fun _ ↦ Subsingleton.elim _ _) (Tower.Hom.dual_undual _)).trans
    (Tower.Hom.eq_of_eqv _ _ (Tower.Hom.conj_symm_conj_eqv d.1 I I' _ _ _ _)))

/-- `dualTrussHomEquiv` is truss dualisation read through `I` and `I'`. -/
theorem isNatSq_dualTrussHomEquiv (c : SingTrussHom M M' hM hM') :
    Tower.Hom.IsNatSq c.1.dual I.symm I'.symm (dualTrussHomEquiv hM hM' hN hN' hL hL' I I' c).1 :=
  Tower.Hom.isNatSq_conj _ _ _ _ _

/-- **Duality on truss maps is functorial**: the dual of a composite is the composite of the duals.
-/
theorem dualTrussHomEquiv_comp {M'' N'' : NMesh n} (hM'' : M''.IsClosedTower)
    (hN'' : N''.IsOpenTower) (hL'' : N''.HasSingularLimits)
    (I'' : Tower.Iso (ETrsGen N'' (MeshTower.hasEntrBundles_of_isOpenTower hN'' hL''))
      (ETrsGen M'' (M''.hasEntrBundles_of_isClosedTower hM'')).dual fposPointDual)
    (c : SingTrussHom M M' hM hM') (c' : SingTrussHom M' M'' hM' hM'')
    (hcc : (c.1.comp c'.1 : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M'' (M''.hasEntrBundles_of_isClosedTower hM'')) OrderHom.id).IsSingular) :
    (dualTrussHomEquiv hM hM'' hN hN'' hL hL'' I I'' ⟨c.1.comp c'.1, hcc⟩).1 =
      (dualTrussHomEquiv hM hM' hN hN' hL hL' I I' c).1.comp
        (dualTrussHomEquiv hM' hM'' hN' hN'' hL' hL'' I' I'' c').1 := by
  change Tower.Hom.conj (c.1.comp c'.1).dual I.symm I''.symm OrderHom.id _ = _
  rw [Tower.Hom.dual_comp]
  exact Tower.Hom.eq_of_eqv _ _ (Tower.Hom.conj_comp_eqv _ _ _ _ _ _ _ _ _ _ _)

/-- Homotopic maps into a discrete space are equal. -/
lemma eq_of_homotopic_discrete {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) : f₀ = f₁ := by
  obtain ⟨F⟩ := h
  ext x
  have hc : Continuous fun t : unitInterval ↦ F (t, x) :=
    F.continuous.comp (continuous_id.prodMk continuous_const)
  have := hc.isConst_of_preconnectedSpace 0 1
  simpa using this

/-- **Duality on hom spaces** (DD Cor 4.72): for open duals `N`, `N'` of closed `n`-meshes `M`,
`M'`, the space of singular maps `M → M'` is homotopy equivalent to the space of regular maps
`N → N'`, by a homotopy equivalence which on entrance path trusses is `dualTrussHomEquiv`. -/
theorem exists_homotopyEquiv_dual :
    ∃ H : ContinuousMap.HomotopyEquiv (MeshTower.SingHomSp M M' (StratMap.id pointStrat))
        (MeshTower.RegHomSp N N' (StratMap.id pointStrat)),
      (∀ e, etrsRegMap N N' hN hN' hL hL' (H.toFun e) =
        dualTrussHomEquiv hM hM' hN hN' hL hL' I I' (etrsSingMap M M' hM hM' e)) ∧
      ∀ e, etrsSingMap M M' hM hM' (H.invFun e) =
        (dualTrussHomEquiv hM hM' hN hN' hL hL' I I').symm (etrsRegMap N N' hN hN' hL hL' e) := by
  obtain ⟨g, hg₁, hg₂⟩ := etrsSingMap_homotopyEquiv M M' hM hM'
  obtain ⟨k, hk₁, hk₂⟩ := etrsRegMap_homotopyEquiv N N' hN hN' hL hL'
  set φ := etrsSingMap M M' hM hM'
  set ψ := etrsRegMap N N' hN hN' hL hL'
  set E := dualTrussHomEquiv hM hM' hN hN' hL hL' I I'
  have hg := eq_of_homotopic_discrete hg₂
  have hk := eq_of_homotopic_discrete hk₂
  have hφg : ∀ c, φ (g c) = c := fun c ↦ congrArg (fun f : C(_, _) ↦ f c) hg
  have hψk : ∀ d, ψ (k d) = d := fun d ↦ congrArg (fun f : C(_, _) ↦ f d) hk
  let e₁ : C(SingTrussHom M M' hM hM', RegTrussHom N N' hN hN' hL hL') :=
    ⟨E, continuous_of_discreteTopology⟩
  let e₂ : C(RegTrussHom N N' hN hN' hL hL', SingTrussHom M M' hM hM') :=
    ⟨E.symm, continuous_of_discreteTopology⟩
  have h₁ : ((g.comp e₂).comp ψ).comp ((k.comp e₁).comp φ) = g.comp φ := by
    refine ContinuousMap.ext fun e ↦ ?_
    change g (E.symm (ψ (k (E (φ e))))) = g (φ e)
    rw [hψk, Equiv.symm_apply_apply]
  have h₂ : ((k.comp e₁).comp φ).comp ((g.comp e₂).comp ψ) = k.comp ψ := by
    refine ContinuousMap.ext fun e ↦ ?_
    change k (E (φ (g (E.symm (ψ e))))) = k (ψ e)
    rw [hφg, Equiv.apply_symm_apply]
  refine ⟨⟨(k.comp e₁).comp φ, (g.comp e₂).comp ψ, h₁ ▸ hg₁, h₂ ▸ hk₁⟩, fun e ↦ ?_, fun e ↦ ?_⟩
  · exact hψk _
  · exact hφg _

end Hom

end NMesh

/-! ### The statement -/

/-- **The duality of meshes** (DD Cor 4.72): every closed `n`-mesh has an open dual (an open
`n`-mesh with singular limits whose entrance path truss is the dual truss) and every open `n`-mesh
with singular limits a closed dual; the two relations agree, duals are unique up to isomorphism, and
on hom spaces the space of singular maps of closed meshes is homotopy equivalent to the space of
regular maps of their duals, compatibly with `ETrs` and truss dualisation. -/
def MeshDuality (n : ℕ) : Prop :=
  (∀ (M : NMesh n) (hM : M.IsClosedTower), ∃ (N : NMesh n) (hN : N.IsOpenTower)
    (hL : N.HasSingularLimits), NMesh.IsOpenDual M hM N hN hL) ∧
  (∀ (N : NMesh n) (hN : N.IsOpenTower) (hL : N.HasSingularLimits),
    ∃ (M : NMesh n) (hM : M.IsClosedTower), NMesh.IsClosedDual N hN hL M hM) ∧
  (∀ (M : NMesh n) (hM : M.IsClosedTower) (N : NMesh n) (hN : N.IsOpenTower)
    (hL : N.HasSingularLimits), NMesh.IsOpenDual M hM N hN hL ↔ NMesh.IsClosedDual N hN hL M hM) ∧
  (∀ (M : NMesh n) (hM : M.IsClosedTower) (N₁ N₂ : NMesh n) (hN₁ : N₁.IsOpenTower)
    (hN₂ : N₂.IsOpenTower) (hL₁ : N₁.HasSingularLimits) (hL₂ : N₂.HasSingularLimits),
    NMesh.IsOpenDual M hM N₁ hN₁ hL₁ → NMesh.IsOpenDual M hM N₂ hN₂ hL₂ → N₁.Isomorphic N₂) ∧
  (∀ (N : NMesh n) (hN : N.IsOpenTower) (hL : N.HasSingularLimits) (M₁ M₂ : NMesh n)
    (hM₁ : M₁.IsClosedTower) (hM₂ : M₂.IsClosedTower),
    NMesh.IsClosedDual N hN hL M₁ hM₁ → NMesh.IsClosedDual N hN hL M₂ hM₂ → M₁.Isomorphic M₂) ∧
  ∀ (M M' N N' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower) (hN : N.IsOpenTower)
    (hN' : N'.IsOpenTower) (hL : N.HasSingularLimits) (hL' : N'.HasSingularLimits),
    NMesh.IsOpenDual M hM N hN hL → NMesh.IsOpenDual M' hM' N' hN' hL' →
    ∃ (E : NMesh.SingTrussHom M M' hM hM' ≃ NMesh.RegTrussHom N N' hN hN' hL hL')
      (H : ContinuousMap.HomotopyEquiv (MeshTower.SingHomSp M M' (StratMap.id pointStrat))
        (MeshTower.RegHomSp N N' (StratMap.id pointStrat))),
      ∀ e, NMesh.etrsRegMap N N' hN hN' hL hL' (H.toFun e) =
        E (NMesh.etrsSingMap M M' hM hM' e)

/-- **DD Cor 4.72.** -/
theorem meshDuality (n : ℕ) : MeshDuality n :=
  ⟨NMesh.exists_isOpenDual, NMesh.exists_isClosedDual, NMesh.isOpenDual_iff_isClosedDual,
    fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ h₁.isomorphic h₂, fun _ _ _ _ _ _ _ h₁ h₂ ↦ h₁.isomorphic h₂,
    fun _ _ _ _ _ _ _ _ _ _ ⟨I⟩ ⟨I'⟩ ↦
      let ⟨H, hH, _⟩ := NMesh.exists_homotopyEquiv_dual _ _ _ _ _ _ I I'
      ⟨_, H, hH⟩⟩

end FCT.Mesh
