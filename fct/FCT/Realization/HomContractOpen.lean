module

public import FCT.Realization.HomLiftOpen
public import FCT.Realization.HomContract
public import FCT.Realization.HomSpaceOpen
public import FCT.Realization.ConservativityOpenTower

/-!
# Contractibility of the fibres of the entrance path truss functor on regular maps of open meshes

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Prop 4.99 and Prop 4.102, open
case.

* **`MeshTower.contractibleSpace_homFib`**: out of an open mesh tower over a locally compact base
  with partial cellular models of its bases by lower sets (`MeshTower.HasPCells`), into any mesh
  bundle tower with singular limits, every nonempty fibre of the entrance path truss functor on the
  space of all maps is contractible. Any two points of the fibre send every point to the same
  stratum, and the lifting of homotopies (`MeshTower.exists_liftP`) applied to the constant
  homotopy of the base map contracts the fibre onto any of its points.
* **`MeshTower.contractibleSpace_regFib`**: the same for the fibres on regular maps.
* `MeshTower.HasLCTotals`, **`MeshTower.Hom.isContFam_of_continuous_lc`**,
  **`MeshTower.contractibleSpace_homFib_lc`**, **`MeshTower.contractibleSpace_regFib_lc`**: the
  same out of any mesh tower, possibly mixed, whose stage totals are locally compact (open towers
  over locally compact bases have them, `hasLCTotals_of_isOpenTower`). With
  `NMesh.hasPCells_of_regEndsMono` this gives the mixed case of the fibre statements
  (FCT/Realization/HomCrsDegFull.lean).
* **`MeshTower.hasPCells_CMshGenAux`**, **`MeshTower.hasPCells_of_iso`**: mesh realizations of
  truss towers with monotone regular ends have partial cellular models of their bases by lower
  sets, and these transport along isomorphisms; so every open `n`-mesh with singular limits has
  them (`NMesh.hasPCells`).
* **`contractibleSpace_regFib_nmesh`**: for open `n`-meshes with singular limits, over every
  regular map of entrance path trusses the fibre of `etrsReg` is nonempty and contractible.
* **`NMesh.etrsRegMap_homotopyEquiv`**: the space of regular maps of two open `n`-meshes with
  singular limits is homotopy equivalent, through `etrsReg`, to the discrete set of regular maps of
  their entrance path trusses.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss FCT.Truss.Bundle

namespace FCT.Mesh

universe u v w

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}

/-- The total space of an open 1-mesh bundle is open. -/
lemma isOpen_total_of_open (hF : F.IsOpenBundle) : IsOpen F.total := by
  have he : F.total = {p : B × ℝ | F.lo p.1 < p.2 ∧ p.2 < F.hi p.1} := by
    ext p
    change (F.lo p.1 < p.2 ∨ (F.loClosed (σ p.1) ∧ p.2 = F.lo p.1)) ∧
      (p.2 < F.hi p.1 ∨ (F.hiClosed (σ p.1) ∧ p.2 = F.hi p.1)) ↔ _
    have h₁ := (hF.2 p.1).1
    have h₂ := (hF.2 p.1).2
    simp only [h₁, h₂, false_and, or_false, mem_ofPred_eq]
  rw [he]
  exact (isOpen_lt (hF.1.continuous_lo.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (hF.1.continuous_hi.comp continuous_fst))

end MeshFamily

namespace MeshTower

/-! ### Conversions -/

/-- A mesh tower has **locally compact stage totals**: the total space of every stage is locally
compact. Open towers over locally compact bases have them (`hasLCTotals_of_isOpenTower`); mixed
towers need not (FCT/Realization/NotLocallyCompact.lean). -/
def HasLCTotals : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩ => LocallyCompactSpace F.total ∧ HasLCTotals T

/-- **Open mesh towers over a locally compact base have locally compact stage totals**: the stage
totals are open. -/
theorem hasLCTotals_of_isOpenTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [LocallyCompactSpace B] → {S : Type v} → {σ : B → S} → {T : MeshTower n σ} →
    T.IsOpenTower → T.HasLCTotals
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨F, _⟩, ⟨hF, hT⟩ =>
    have : LocallyCompactSpace F.total :=
      (MeshFamily.isOpen_total_of_open hF).locallyCompactSpace
    ⟨this, hasLCTotals_of_isOpenTower hT⟩

/-- **A continuous family of maps out of a mesh tower with locally compact stage totals is a
continuous family** in the sense of `Hom.IsContFam`: evaluation is continuous. -/
theorem Hom.isContFam_of_continuous_lc : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.HasLCTotals →
    {X : Type w} → [TopologicalSpace X] → {f : X → StratMap σ σ'} → (h : ∀ x, T.Hom T' (f x)) →
    (Continuous fun x ↦ (h x).data) → Hom.IsContFam h
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, ⟨hF, hT⟩, _, _, _, h, hd => by
    have : LocallyCompactSpace F.total := hF
    have e : (fun x ↦ (h x).data) = fun x ↦ ((Sigma.fst (h x)).cmap, (Sigma.snd (h x)).data) :=
      rfl
    rw [e] at hd
    have h₁ : Continuous fun x ↦ (Sigma.fst (h x)).cmap :=
      (@continuous_fst _ _ _ (MapData.topology T T')).comp hd
    have h₂ : Continuous fun x ↦ (Sigma.snd (h x)).data :=
      (@continuous_snd _ _ _ (MapData.topology T T')).comp hd
    exact ⟨continuous_eval.comp ((h₁.comp continuous_fst).prodMk continuous_snd),
      Hom.isContFam_of_continuous_lc hT _ h₂⟩

/-- **A continuous family of maps out of an open mesh tower over a locally compact base is a
continuous family** in the sense of `Hom.IsContFam`: the stage totals are open, so locally
compact, and evaluation is continuous. -/
theorem Hom.isContFam_of_continuous_open {n : ℕ} {B : Type u} [TopologicalSpace B]
    [LocallyCompactSpace B] {S : Type v} {σ : B → S} {B' : Type u} [TopologicalSpace B']
    {S' : Type v} {σ' : B' → S'} {T : MeshTower n σ} {T' : MeshTower n σ'} (hT : T.IsOpenTower)
    {X : Type w} [TopologicalSpace X] {f : X → StratMap σ σ'} (h : ∀ x, T.Hom T' (f x))
    (hd : Continuous fun x ↦ (h x).data) : Hom.IsContFam h :=
  Hom.isContFam_of_continuous_lc (hasLCTotals_of_isOpenTower hT) h hd

/-- A map sending every point to the same stratum as a regular map is regular. -/
theorem Hom.isRegular_of_sameLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} →
    {h : T.Hom T' f} → {k : T.Hom T' g} → h.SameLab k → k.IsRegular → h.IsRegular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨e, a⟩, ⟨hd, hk⟩ =>
    ⟨fun z hz ↦ by rw [e z]; exact hd z hz, Hom.isRegular_of_sameLab a hk⟩

/-! ### Contractibility -/

section Contract

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- The **fibre** of the entrance path truss functor on the space of all maps over a truss map. -/
def HomFib (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (c : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos) :
    Set (HomSp T T' f) :=
  etrsSp hT hT' ⁻¹' {c}

/-- Any two maps in a fibre of the entrance path truss functor, given as points of the hom space,
are carried by maps of mesh towers sending every point to the same stratum. -/
lemma sameLab_of_etrsSp_eq (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) {e e' : HomSp T T' f}
    {h h' : T.Hom T' f} (he : h.data = e.1) (he' : h'.data = e'.1)
    (hee : etrsSp hT hT' e = etrsSp hT hT' e') : h.SameLab h' :=
  Hom.sameLab_of_labEq (Hom.labEq_of_map_eqv hT hT' (by
    rw [← etrsSp_eq hT hT' e h he, ← etrsSp_eq hT hT' e' h' he', hee]
    exact Tower.Hom.eqv_refl _))

omit [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] in
/-- The contraction of a set of maps of mesh towers onto one of them, by lifting the constant
homotopy of the base map, for sets of maps all sending every point to the same stratum and closed
under that relation. -/
theorem contractibleSpace_of_sameLab (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (X : Set (MapData T T')) (hX : ∀ e ∈ X, ∃ h : T.Hom T' f, h.data = e)
    (h₀ : T.Hom T' f) (he₀ : h₀.data ∈ X)
    (hl : ∀ e ∈ X, ∀ h : T.Hom T' f, h.data = e → h.SameLab h₀)
    (hmem : ∀ h : T.Hom T' f, h.SameLab h₀ → h.data ∈ X) :
    ContractibleSpace X := by
  classical
  let x₀ : X := ⟨h₀.data, he₀⟩
  choose wit' hwit' using fun x : X ↦ hX x.1 x.2
  let wit : X → T.Hom T' f := fun x ↦ if x = x₀ then h₀ else wit' x
  have hwit : ∀ x, (wit x).data = x.1 := fun x ↦ by
    by_cases hx : x = x₀
    · simp only [wit, hx, ite_true]; rfl
    · simp only [wit, hx, ite_false]; exact hwit' x
  have hw₀ : wit x₀ = h₀ := by simp only [wit, ite_true]
  have hl' : ∀ x, (wit x).SameLab (wit x₀) := fun x ↦ hw₀ ▸ hl x.1 x.2 _ (hwit x)
  have hcont : Continuous fun x : X ↦ (wit x).data := by
    have : (fun x : X ↦ (wit x).data) = fun x ↦ x.1 := funext fun x ↦ hwit x
    rw [this]
    exact continuous_subtypeVal
  have hk := Hom.isContFam_of_continuous_lc hT wit hcont
  have hf : Continuous fun p : X × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
  have hf' : Continuous fun p : (X × unitInterval) × B ↦ f.toFun p.2 :=
    f.continuous.comp continuous_snd
  obtain ⟨H, hH, hHl, hH0, hH1⟩ := exists_liftP hC hB' hL' x₀ (f := fun _ ↦ f)
    (fun p ↦ f.toFun p.2) hf (fun _ _ ↦ rfl) (g := f.lab) (fun p ↦ f.comm p.2) wit hk hl'
    (f' := fun _ ↦ f) (fun p ↦ f.toFun p.2) hf' (fun _ _ ↦ rfl) (fun p ↦ f.comm p.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hfib : ∀ p, (H p).data ∈ X := fun p ↦ hmem (H p) (hw₀ ▸ hHl p)
  let G : X × unitInterval → X := fun p ↦ ⟨_, hfib p⟩
  have hG : Continuous G := (Hom.continuous_data_of_isContFam H hH).subtype_mk _
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x₀, ⟨⟨⟨fun p ↦ G (p.2, p.1), hG.comp continuous_swap⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · exact Subtype.ext ((Hom.data_eq_of_agree _ _ (hH0 x)).trans (hwit x))
  · exact Subtype.ext ((Hom.data_eq_of_agree _ _ (hH1 x)).trans (hwit x₀))

/-- **Nonempty fibres of the entrance path truss functor on maps out of mesh towers with locally
compact stage totals are contractible** (DD Prop 4.99 via Prop 4.102), when the source has partial
cellular models of its bases by lower sets and the target is a mesh bundle tower with singular
limits. The source may be mixed. -/
theorem contractibleSpace_homFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) (hne : (HomFib hTf hT'f c).Nonempty) :
    ContractibleSpace (HomFib hTf hT'f c) := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨h₀, hh₀⟩ := e₀.2
  set X : Set (MapData T T') := Subtype.val '' HomFib hTf hT'f c
  have hX : ContractibleSpace X := by
    refine contractibleSpace_of_sameLab (f := f) hT hC hB' hL' X ?_ h₀ ⟨e₀, he₀, hh₀.symm⟩ ?_ ?_
    · rintro _ ⟨e, -, rfl⟩
      exact e.2
    · rintro _ ⟨e, he, rfl⟩ h hh
      exact sameLab_of_etrsSp_eq hTf hT'f hh hh₀ (he.trans he₀.symm)
    · intro h hl
      refine ⟨⟨h.data, h, rfl⟩, ?_, rfl⟩
      change etrsSp hTf hT'f _ = c
      rw [etrsSp_eq hTf hT'f _ h rfl, ← he₀, etrsSp_eq hTf hT'f e₀ h₀ hh₀]
      exact Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab hl))
  have hemb : IsEmbedding fun x : HomFib hTf hT'f c ↦ x.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : range (fun x : HomFib hTf hT'f c ↦ x.1.1) = X := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  exact (hemb.toHomeomorph.trans (Homeomorph.setCongr hr)).contractibleSpace

/-- **Nonempty fibres of the entrance path truss functor on maps out of open mesh towers are
contractible** (DD Prop 4.99 via Prop 4.102, open source), over a locally compact base, when the
source has partial cellular models of its bases by lower sets and the target is a mesh bundle
tower with singular limits. -/
theorem contractibleSpace_homFib [LocallyCompactSpace B] (hT : T.IsOpenTower)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) (hne : (HomFib hTf hT'f c).Nonempty) :
    ContractibleSpace (HomFib hTf hT'f c) :=
  contractibleSpace_homFib_lc (hasLCTotals_of_isOpenTower hT) hC hB' hL' hTf hT'f c hne

/-- **Nonempty fibres of the entrance path truss functor on regular maps out of mesh towers with
locally compact stage totals are contractible** (DD Prop 4.99 via Prop 4.102), when the source has
partial cellular models of its bases by lower sets and the target is a mesh bundle tower with
singular limits. The source may be mixed. -/
theorem contractibleSpace_regFib_lc (hT : T.HasLCTotals)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) (hne : (RegFib hTf hT'f c).Nonempty) :
    ContractibleSpace (RegFib hTf hT'f c) := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨h₀, hr₀, hh₀⟩ := e₀.2
  set X : Set (MapData T T') := Subtype.val '' RegFib hTf hT'f c
  have hsp : ∀ e : RegHomSp T T' f, etrsReg hTf hT'f e =
      etrsSp hTf hT'f ⟨e.1, regHomSp_subset T T' f e.2⟩ := fun _ ↦ rfl
  have hX : ContractibleSpace X := by
    refine contractibleSpace_of_sameLab (f := f) hT hC hB' hL' X ?_ h₀ ⟨e₀, he₀, hh₀.symm⟩ ?_ ?_
    · rintro _ ⟨e, -, rfl⟩
      exact regHomSp_subset T T' f e.2
    · rintro _ ⟨e, he, rfl⟩ h hh
      refine sameLab_of_etrsSp_eq hTf hT'f (e := ⟨e.1, regHomSp_subset T T' f e.2⟩)
        (e' := ⟨e₀.1, regHomSp_subset T T' f e₀.2⟩) hh hh₀ ?_
      rw [← hsp, ← hsp]
      exact he.trans he₀.symm
    · intro h hl
      refine ⟨⟨h.data, h, Hom.isRegular_of_sameLab hl hr₀, rfl⟩, ?_, rfl⟩
      change etrsReg hTf hT'f _ = c
      rw [etrsReg_eq hTf hT'f _ h rfl, ← he₀, etrsReg_eq hTf hT'f e₀ h₀ hh₀]
      exact Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab hl))
  have hemb : IsEmbedding fun x : RegFib hTf hT'f c ↦ x.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : range (fun x : RegFib hTf hT'f c ↦ x.1.1) = X := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  exact (hemb.toHomeomorph.trans (Homeomorph.setCongr hr)).contractibleSpace

/-- **Nonempty fibres of the entrance path truss functor on regular maps out of open mesh towers
are contractible** (DD Prop 4.99 via Prop 4.102, open case), over a locally compact base, when the
source has partial cellular models of its bases by lower sets and the target is a mesh bundle
tower with singular limits. -/
theorem contractibleSpace_regFib [LocallyCompactSpace B] (hT : T.IsOpenTower)
    (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower) (hL' : T'.HasSingularLimits)
    (hTf : T.HasEntrBundles) (hT'f : T'.HasEntrBundles)
    (c : (ETrsGen T hTf).Hom (ETrsGen T' hT'f) f.fpos) (hne : (RegFib hTf hT'f c).Nonempty) :
    ContractibleSpace (RegFib hTf hT'f c) :=
  contractibleSpace_regFib_lc (hasLCTotals_of_isOpenTower hT) hC hB' hL' hTf hT'f c hne

end Contract

/-! ### Partial cellular models of the bases of open meshes -/

/-- **Mesh realizations of truss towers with monotone regular ends have partial cellular models of
their bases by lower sets**: the given model of the base, and the partial cellular models of the
realized stages (`stageModel`), whose cells form lower sets below the top. -/
theorem hasPCells_CMshGenAux : {n : ℕ} → {B : PartOrd.{0}} → (U : Truss.Tower n B) →
    U.RegEndsMono → {C : Type} → [PartialOrder C] → [Fintype C] → [DecidableEq C] →
    (i : B →o C) → (r : C →o B) → (hri : ∀ x, r (i x) = x) → (0 < n → IsLowerSet (range i)) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    (N : PCellModel τ C (range i)) → (CMshGenAux U i r hri N).HasPCells.{u, v, 0}
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | m + 1, _, ⟨_, p, t⟩, ⟨hp, ht⟩, C, _, _, _, i, r, hri, hi₀, _, _, _, _, N => by
    let _ := (p.stage r).fintypeTotal
    let _ : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    exact ⟨⟨C, inferInstance, inferInstance, inferInstance, range i, hi₀ m.succ_pos, ⟨N⟩⟩,
      hasPCells_CMshGenAux t ht (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)
        (fun hm ↦ isLowerSet_range_stageIncl_of_regEndsMono p hri (hi₀ m.succ_pos)
          (hp (Nat.pos_iff_ne_zero.1 hm))) (stageModel p r hri N)⟩

/-- **Partial cellular models of bases transport along isomorphisms of mesh towers.** -/
theorem hasPCells_of_iso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B₁ : Type u} → [TopologicalSpace B₁] → {S₁ : Type v} → {σ₁ : B₁ → S₁} →
    {T : MeshTower n σ} → {R : MeshTower n σ₁} → (f : StratMap σ σ₁) → (f' : StratMap σ₁ σ) →
    (∀ x, f'.toFun (f.toFun x) = x) → (∀ y, f.toFun (f'.toFun y) = y) → (k : T.Hom R f) →
    (k' : R.Hom T f') → (k.comp k').Eqv (Hom.id T) → (k'.comp k).Eqv (Hom.id R) →
    R.HasPCells.{u, v, w} → T.HasPCells.{u, v, w}
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, f, f', h₁, h₂, ⟨c, k⟩, ⟨c', k'⟩, ⟨e₁, a₁⟩,
    ⟨e₂, a₂⟩, ⟨⟨P, _, _, _, A, hA, ⟨N⟩⟩, hR⟩ =>
    ⟨⟨P, inferInstance, inferInstance, inferInstance, A, hA,
      ⟨N.comap (StratHomeo.ofInv f f' h₁ h₂)⟩⟩,
      hasPCells_of_iso c.toStratMap c'.toStratMap e₁ e₂ k k' a₁ a₂ hR⟩

end MeshTower

/-- **`n`-meshes with singular limits whose entrance path trusses have monotone regular ends below
the top have partial cellular models of their bases by lower sets**: they are isomorphic to the mesh
realizations of their entrance path trusses (`isomorphic_CMshGen_etrsPoint`). -/
theorem NMesh.hasPCells_of_regEndsMono {n : ℕ} (M : NMesh n) (hB : M.IsBundleTower)
    (hL : M.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hB hL)).RegEndsMono) :
    M.HasPCells.{0, 0, 0} := by
  obtain ⟨k, k', hk, hk'⟩ := isomorphic_CMshGen_etrsPoint M hB hL hU
  exact MeshTower.hasPCells_of_iso _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) k k' hk hk'
    (MeshTower.hasPCells_CMshGenAux _ (Tower.regEndsMono_reBase _ _ hU) _ _ _
      (fun _ ↦ isLowerSet_range_id) _)

/-- **Open `n`-meshes with singular limits have partial cellular models of their bases by lower
sets**: they are isomorphic to the mesh realizations of their entrance path trusses
(`isomorphic_CMshGen_etrsPoint`). -/
theorem NMesh.hasPCells {n : ℕ} (M : NMesh n) (hM : M.IsOpenTower) (hL : M.HasSingularLimits) :
    M.HasPCells.{0, 0, 0} :=
  have hB := MeshTower.isBundleTower_of_isOpenTower hM
  M.hasPCells_of_regEndsMono hB hL (Tower.regEndsMono_of_isOpen _
    (isOpen_ETrsGen M hM (MeshTower.hasEntrBundles_of_isBundleTower M hB hL)))

/-- **The fibres of the entrance path truss functor on regular maps of open `n`-meshes with
singular limits are contractible** (DD Prop 4.99 and Rmk 4.100, open case): over every regular map
of entrance path trusses the fibre is nonempty (`exists_etrsReg_eq`) and contractible, so weakly
contractible. -/
theorem contractibleSpace_regFib_nmesh {n : ℕ} (M M' : NMesh n) (hM : M.IsOpenTower)
    (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id) (hc : c.IsRegular) :
    ContractibleSpace (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨e, he⟩ := exists_etrsReg_eq M M' hM hM' hL hL' c hc
  exact MeshTower.contractibleSpace_regFib hM (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ c ⟨e, he⟩

/-! ### Hom spaces of open `n`-meshes, up to homotopy -/

namespace NMesh

variable {n : ℕ} (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)

/-- The regular maps of the entrance path trusses of two open `n`-meshes with singular limits, as
a discrete space. -/
def RegTrussHom : Type :=
  {c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id // c.IsRegular}

instance : TopologicalSpace (RegTrussHom M M' hM hM' hL hL') := ⊥

instance : DiscreteTopology (RegTrussHom M M' hM hM' hL hL') := ⟨rfl⟩

/-- The entrance path truss functor on regular maps of open `n`-meshes with singular limits, as
truss maps over the identity. -/
def etrsRegPt (e : MeshTower.RegHomSp M M' (StratMap.id pointStrat)) :
    (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id :=
  MeshTower.etrsReg _ _ e

lemma isRegular_etrsRegPt (e : MeshTower.RegHomSp M M' (StratMap.id pointStrat)) :
    (etrsRegPt M M' hM hM' hL hL' e).IsRegular :=
  MeshTower.isRegular_etrsReg _ _ e

/-- The entrance path truss functor on regular maps of open `n`-meshes with singular limits, into
the discrete space of regular truss maps; continuous by DD Prop 4.81, open case
(`isLocallyConstant_etrsReg`). -/
def etrsRegMap :
    C(MeshTower.RegHomSp M M' (StratMap.id pointStrat), RegTrussHom M M' hM hM' hL hL') where
  toFun e := (⟨etrsRegPt M M' hM hM' hL hL' e, isRegular_etrsRegPt M M' hM hM' hL hL' e⟩ :
    RegTrussHom M M' hM hM' hL hL')
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsReg hM _ _
      (f := StratMap.id pointStrat)).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma etrsRegMap_apply (e : MeshTower.RegHomSp M M' (StratMap.id pointStrat)) :
    (etrsRegMap M M' hM hM' hL hL' e).1 = MeshTower.etrsReg _ _ e := rfl

/-- **The entrance path truss functor is a homotopy equivalence on regular maps of open `n`-meshes
with singular limits** (DD Prop 4.99 with Rmk 4.100 and Prop 4.81, open case): the space of regular
maps is homotopy equivalent, through `etrsReg`, to the discrete set of regular maps of entrance
path trusses. In particular `etrsReg` is a weak equivalence onto it. -/
theorem etrsRegMap_homotopyEquiv : ∃ g : C(RegTrussHom M M' hM hM' hL hL',
      MeshTower.RegHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsRegMap M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsRegMap M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _) := by
  set φ := etrsRegMap M M' hM hM' hL hL'
  have hfib : ∀ c : RegTrussHom M M' hM hM' hL hL',
      ContractibleSpace (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c.1) :=
    fun c ↦ contractibleSpace_regFib_nmesh M M' hM hM' hL hL' c.1 c.2
  choose y hy using fun c ↦ (contractible_iff_id_nullhomotopic _).1 (hfib c)
  let K := fun c ↦ (hy c).some
  let g : C(RegTrussHom M M' hM hM' hL hL', MeshTower.RegHomSp M M' (StratMap.id pointStrat)) :=
    ⟨fun c ↦ (y c).1, continuous_of_discreteTopology⟩
  refine ⟨g, ?_, ?_⟩
  · let H : unitInterval × MeshTower.RegHomSp M M' (StratMap.id pointStrat) →
        MeshTower.RegHomSp M M' (StratMap.id pointStrat) := fun p ↦
      (K (φ p.2) (p.1, ⟨p.2, rfl⟩)).1
    have key : ∀ (c : RegTrussHom M M' hM hM' hL hL') (t : unitInterval)
        (x : MeshTower.RegHomSp M M' (StratMap.id pointStrat))
        (h : MeshTower.etrsReg _ _ x = c.1), H (t, x) = (K c (t, ⟨x, h⟩)).1 := by
      intro c t x h
      have : φ x = c := Subtype.ext h
      subst this
      rfl
    have hH : Continuous H := by
      refine continuous_iff_continuousAt.2 fun p ↦ ?_
      set c := φ p.2
      set U := (univ : Set unitInterval) ×ˢ (MeshTower.etrsReg
        (MeshTower.hasEntrBundles_of_isOpenTower hM hL) (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')
        (f := StratMap.id pointStrat) ⁻¹' {c.1})
      have hU : IsOpen U :=
        isOpen_univ.prod ((MeshTower.isLocallyConstant_etrsReg hM _ _).isOpen_fiber _)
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
