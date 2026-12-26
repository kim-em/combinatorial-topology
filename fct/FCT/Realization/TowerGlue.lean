module

public import FCT.Realization.TowerProj

/-!
# Gluing mesh coarsenings from pieces, and the converse of DD Cor 4.134

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Defn 4.131 (framed
subdivisions) and Cor 4.134 (framed subdivisions are mesh coarsenings).

**The gluing theorem.** Let `T`, `T'` be closed mesh towers over compact Hausdorff bases, `f` a
stratified map of the bases and `Φ` a homeomorphism of top total spaces over `f` carrying strata
into strata. Suppose the top of `T` is covered by finitely many closed pieces, each the top image
of a levelwise injective map of towers `a : T₀ → T` (over an injective base map) such that
`Φ ∘ top(a) = top(b)` for a levelwise injective map `b : T₀ → T'`. Then `Φ` is the top component
of a mesh coarsening `T → T'` over `f` (**`MeshTower.exists_hom_of_glue`**).

The first level map `g` is defined by `g ∘ π = π' ∘ Φ`, with `π`, `π'` the projections of the top
total spaces to the first level. It is well defined because the fibres of `π` are preconnected and
`π' ∘ Φ` is constant along `π` on each piece (the first level map of `a` is injective). It is a
homeomorphism by `exists_homeomorph_of_isPreconnected_fibre` (on the first level image of a piece
it is `b₁ ∘ a₁⁻¹`, injective). It is monotone on fibres: on each closed interval fibre it is
continuous and injective, hence strictly monotone or strictly antitone, and some piece meets the
fibre in two points, where it is monotone. It carries strata into strata because two points of a
stratum have lifts in one top stratum (`MeshTower.exists_lift_topStrat`). The rest of the tower
is glued over `g` by recursion, with the same pieces one level up (`GluePiece.down`).

* `MeshTower.GluePiece`, `GluePiece.IsGood`, `GluePiece.down`, `GluePiece.IsGood.down`.
* `MeshFamily.mono_of_cover`: a continuous injective map of closed 1-mesh families over a
  fibrewise map of bases, monotone on pairs of points in a common piece of a finite cover, is
  monotone on fibres.
* `MeshTower.exists_familyHom_of_glue` (one level) and **`MeshTower.exists_hom_of_glue`**.

**The converse of DD Cor 4.134.** `OrdReal.exists_cellIncl_eq`: each point of `|Δ P|` lies in the
closed cell of its least vertex. **`framedSubdivInjCoarsening`**: every framed subdivision
`CStr Y → CStr X` whose cellwise maps of meshes are levelwise injective is, on the cellular
models, the top component of a mesh coarsening `cellMsh Y → cellMsh X`. The pieces are the
realized cell inclusions `cellMsh (Y^{≥ y}) → cellMsh Y` (levelwise injective,
`cellInclLevelInj`) with the given cellwise maps.

Together with the "if" direction this is **`isFramedSubdivInj_iff`**, DD Cor 4.134 for
`IsFramedSubdivInj`.
The literal statement with `IsFramedSubdiv` is false (`FramedSubdivCoarsening`,
`Tests.SubdivCex.not_framedSubdivCoarsening_cex`).
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Geometry

namespace FCT.Mesh

universe u v w

/-! ### Monotonicity on fibres from a finite cover -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- **Monotone on fibres from a finite cover.** A continuous injective map of total spaces of
closed 1-mesh families, preserving fibres, is monotone on fibres if it is monotone on pairs of
points of one fibre lying in a common piece of a finite cover. On a fibre it is continuous and
injective, hence strictly monotone or strictly antitone; a fibre with two points meets some piece
in two points, which excludes the antitone case. -/
theorem mono_of_cover [T1Space B] {F : MeshFamily σ} (hF : F.IsClosedBundle) {F' : MeshFamily σ'}
    (g : F.total → F'.total) (hgc : Continuous g) (hgi : Function.Injective g)
    (hfst : ∀ z w : F.total, z.1.1 = w.1.1 → (g z).1.1 = (g w).1.1) {ι : Type*} [Finite ι]
    (A : ι → Set F.total) (hcov : ∀ z, ∃ i, z ∈ A i)
    (hA : ∀ i, ∀ z ∈ A i, ∀ w ∈ A i, z.1.1 = w.1.1 → z.1.2 < w.1.2 → (g z).1.2 ≤ (g w).1.2) :
    ∀ z w : F.total, z.1.1 = w.1.1 → z.1.2 ≤ w.1.2 → (g z).1.2 ≤ (g w).1.2 := by
  intro z w hzw hle
  rcases hle.eq_or_lt with h | h
  · rw [show z = w from Subtype.ext (Prod.ext hzw h)]
  set b := z.1.1 with hb
  have hlohi : F.lo b ≤ F.hi b := F.lo_le_hi b
  have hmem : ∀ u : F.total, u.1.1 = b → u.1.2 ∈ Icc (F.lo b) (F.hi b) := fun u hu => by
    have := u.2
    change u.1.2 ∈ F.supp u.1.1 at this
    rwa [closedSupp hF, hu] at this
  let pt : Icc (F.lo b) (F.hi b) → F.total := fun y => ⟨(b, y.1), by
    change y.1 ∈ F.supp b
    rw [closedSupp hF]
    exact y.2⟩
  have hpt : Continuous pt := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  let ψ : ℝ → ℝ := fun y => (g (pt (projIcc (F.lo b) (F.hi b) hlohi y))).1.2
  have hψc : Continuous ψ :=
    continuous_snd.comp (continuous_subtypeVal.comp (hgc.comp (hpt.comp continuous_projIcc)))
  have hψ : ∀ u : F.total, u.1.1 = b → ψ u.1.2 = (g u).1.2 := fun u hu => by
    have : pt (projIcc _ _ hlohi u.1.2) = u := Subtype.ext (Prod.ext hu.symm (by
      change (projIcc _ _ hlohi u.1.2).1 = u.1.2
      rw [projIcc_of_mem hlohi (hmem u hu)]))
    change (g (pt (projIcc _ _ hlohi u.1.2))).1.2 = _
    rw [this]
  have hinj : InjOn ψ (Icc (F.lo b) (F.hi b)) := by
    intro y hy y' hy' hyy
    change (g (pt (projIcc _ _ hlohi y))).1.2 = (g (pt (projIcc _ _ hlohi y'))).1.2 at hyy
    rw [projIcc_of_mem hlohi hy, projIcc_of_mem hlohi hy'] at hyy
    have := hgi (Subtype.ext (Prod.ext (hfst (pt ⟨y, hy⟩) (pt ⟨y', hy'⟩) rfl) hyy))
    exact congrArg (fun u : F.total => u.1.2) this
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hlohi hψc.continuousOn hinj with hm | hanti
  · rw [← hψ z rfl, ← hψ w hzw.symm]
    exact hm.monotoneOn (hmem z rfl) (hmem w hzw.symm) hle
  exfalso
  obtain ⟨i, a, ⟨haA, ha⟩, a', ⟨haA', ha'⟩, hne⟩ :=
    exists_ne_mem_of_isPreconnected (F.isPreconnected_proj_fibre hF b) (z := z) (z' := w) rfl
      hzw.symm (fun e => h.ne (congrArg (fun u : F.total => u.1.2) e)) A (fun u _ => hcov u)
  have ha : a.1.1 = b := ha
  have ha' : a'.1.1 = b := ha'
  have hab : a.1.1 = a'.1.1 := ha.trans ha'.symm
  have hne2 : a.1.2 ≠ a'.1.2 := fun e => hne (Subtype.ext (Prod.ext hab e))
  rcases hne2.lt_or_gt with hlt | hlt
  · have hga := hA i a haA a' haA' hab hlt
    rw [← hψ a ha, ← hψ a' ha'] at hga
    exact (hanti (hmem a ha) (hmem a' ha') hlt).not_ge hga
  · have hga := hA i a' haA' a haA hab.symm hlt
    rw [← hψ a ha, ← hψ a' ha'] at hga
    exact (hanti (hmem a' ha') (hmem a ha) hlt).not_ge hga

end MeshFamily

/-! ### Pieces -/

namespace MeshTower

/-- **A piece for gluing** maps of towers `T → T'`: a tower `T₀` with maps to both. -/
structure GluePiece {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    (T : MeshTower n σ) (T' : MeshTower n σ') where
  /-- The base of the piece. -/
  {B₀ : Type u}
  [top₀ : TopologicalSpace B₀]
  /-- The labels of the base of the piece. -/
  {S₀ : Type v}
  /-- The stratification of the base of the piece. -/
  {σ₀ : B₀ → S₀}
  /-- The tower of the piece. -/
  T₀ : MeshTower n σ₀
  /-- The base map into the source. -/
  α : StratMap σ₀ σ
  /-- The base map into the target. -/
  β : StratMap σ₀ σ'
  /-- The map into the source. -/
  a : T₀.Hom T α
  /-- The map into the target. -/
  b : T₀.Hom T' β

attribute [instance] GluePiece.top₀

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- **A piece is good** for `Φ` if both its maps are levelwise injective, its base map into the
source is injective, its projections are surjective, its top image in the source is closed, and
`Φ` carries its top map into the source to its top map into the target. -/
structure GluePiece.IsGood {T : MeshTower n σ} {T' : MeshTower n σ'} (Φ : T.TopSp → T'.TopSp)
    (P : GluePiece T T') : Prop where
  injA : P.a.IsLevelInj
  injB : P.b.IsLevelInj
  injα : Function.Injective P.α.toFun
  projSurj : P.T₀.ProjSurj
  isClosed : IsClosed (range P.a.topMap.toFun)
  comm : ∀ q, Φ (P.a.topMap.toFun q) = P.b.topMap.toFun q

/-- **The piece one level up**: the upper parts of the towers and maps. -/
def GluePiece.down {T : MeshTower (n + 1) σ} {T' : MeshTower (n + 1) σ'} (P : GluePiece T T') :
    GluePiece T.2 T'.2 :=
  ⟨P.T₀.2, P.a.1.toStratMap, P.b.1.toStratMap, P.a.2, P.b.2⟩

theorem GluePiece.IsGood.down {T : MeshTower (n + 1) σ} {T' : MeshTower (n + 1) σ'}
    {Φ : T.TopSp → T'.TopSp} {P : GluePiece T T'} (h : P.IsGood Φ) :
    GluePiece.IsGood (T := T.2) (T' := T'.2) Φ P.down where
  injA := h.injA.2
  injB := h.injB.2
  injα := h.injA.1
  projSurj := h.projSurj.2
  isClosed := h.isClosed
  comm := h.comm

/-! ### Gluing one level -/

/-- **The first level of the glued map.** Under the hypotheses of `exists_hom_of_glue`, there is a
map of the first families over `f`, a homeomorphism of total spaces, commuting with `Φ` through the
projections. -/
theorem exists_familyHom_of_glue [CompactSpace B] [T2Space B] [CompactSpace B'] [T2Space B']
    {T : MeshTower (n + 1) σ} {T' : MeshTower (n + 1) σ'} (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) (f : StratMap σ σ') (Φ : T.TopSp ≃ₜ T'.TopSp)
    (hstr : ∀ p q, T.topStrat p = T.topStrat q → T'.topStrat (Φ p) = T'.topStrat (Φ q))
    (hproj : ∀ p, T'.proj (Φ p) = f.toFun (T.proj p)) {ι : Type w} [Finite ι]
    (P : ι → GluePiece T T') (hP : ∀ i, (P i).IsGood Φ)
    (hcov : ∀ p, ∃ i q, (P i).a.topMap.toFun q = p) :
    ∃ c : MeshFamily.Hom T.1 T'.1 f, (∃ e : T.1.total ≃ₜ T'.1.total, ∀ z, e z = c.toFun z) ∧
      ∀ p, T'.2.proj (Φ p) = c.toFun (T.2.proj p) := by
  have := compactSpace_topSp T hT
  obtain ⟨hF, hT₁⟩ := hT
  obtain ⟨hF', hT₁'⟩ := hT'
  have := MeshFamily.compactSpace_total hF.2 hF.1
  have := MeshFamily.compactSpace_total hF'.2 hF'.1
  have hπs := surjective_proj T.2 (projSurj_of_isClosedTower _ hT₁)
  have hπs' := surjective_proj T'.2 (projSurj_of_isClosedTower _ hT₁')
  have hK₁ : ∀ i q, T.2.proj ((P i).a.topMap.toFun q) = (P i).a.1.toFun ((P i).T₀.2.proj q) :=
    fun i q => Hom.proj_topMap (P i).down.a q
  have hK₂ : ∀ i q, T'.2.proj ((P i).b.topMap.toFun q) = (P i).b.1.toFun ((P i).T₀.2.proj q) :=
    fun i q => Hom.proj_topMap (P i).down.b q
  have hconst : ∀ i, ∀ p ∈ range (P i).a.topMap.toFun, ∀ p' ∈ range (P i).a.topMap.toFun,
      T.2.proj p = T.2.proj p' → T'.2.proj (Φ p) = T'.2.proj (Φ p') := by
    rintro i _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
    rw [hK₁, hK₁] at h
    rw [(hP i).comm, (hP i).comm, hK₂, hK₂, (hP i).injA.1 h]
  let g : T.1.total → T'.1.total := fun z => T'.2.proj (Φ (Function.surjInv hπs z))
  have hg : ∀ p, g (T.2.proj p) = T'.2.proj (Φ p) := fun p =>
    eq_of_isPreconnected_fibre (f := fun p => T'.2.proj (Φ p))
      (isPreconnected_proj_fibre T.2 hT₁) _ (fun i => (hP i).isClosed)
      (fun p => (hcov p).imp fun _ h => h) hconst (Function.surjInv_eq hπs _)
  have hgi : ∀ i u, g ((P i).a.1.toFun u) = (P i).b.1.toFun u := by
    intro i u
    obtain ⟨q, rfl⟩ := surjective_proj _ (hP i).projSurj.2 u
    exact (congrArg g (hK₁ i q).symm).trans
      ((hg _).trans ((congrArg _ ((hP i).comm q)).trans (hK₂ i q)))
  have hAcov : ∀ z, ∃ i, z ∈ range (P i).a.1.toFun := by
    intro z
    obtain ⟨p, rfl⟩ := hπs z
    obtain ⟨i, q, rfl⟩ := hcov p
    exact ⟨i, _, (hK₁ i q).symm⟩
  have hAinj : ∀ i, InjOn g (range (P i).a.1.toFun) := by
    rintro i _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ h
    rw [hgi, hgi] at h
    rw [(hP i).injB.1 h]
  obtain ⟨e, he⟩ := exists_homeomorph_of_isPreconnected_fibre Φ hg (continuous_proj T.2)
    (continuous_proj T'.2) hπs hπs' (isPreconnected_proj_fibre T'.2 hT₁') _ hAcov hAinj
  have hgc : Continuous g := by
    have : g = e := funext fun z => (he z).symm
    rw [this]
    exact e.continuous
  have hginj : Function.Injective g := fun z z' h => e.injective (by rw [he, he, h])
  have hfst : ∀ z, (g z).1.1 = f.toFun z.1.1 := by
    intro z
    obtain ⟨p, rfl⟩ := hπs z
    rw [hg]
    exact hproj p
  have hstrat : ∀ z w, T.1.tot z = T.1.tot w → T'.1.tot (g z) = T'.1.tot (g w) := by
    intro z w hzw
    obtain ⟨p, rfl⟩ := hπs z
    obtain ⟨q, rfl, hqt⟩ := exists_lift_topStrat T.2 p w hzw.symm
    rw [hg, hg]
    exact (strat_proj T'.2 (Φ p)).trans ((congrArg _ (hstr p q hqt.symm)).trans
      (strat_proj T'.2 (Φ q)).symm)
  classical
  let labF : S × ℕ → S' × ℕ := fun t =>
    if h : ∃ z, T.1.tot z = t then T'.1.tot (g h.choose) else (f.lab t.1, t.2)
  have hcomm : ∀ z, T'.1.tot (g z) = labF (T.1.tot z) := by
    intro z
    change _ = dite _ _ _
    split_ifs with h
    · exact hstrat _ _ h.choose_spec.symm
    · exact absurd ⟨z, rfl⟩ h
  have hmono := MeshFamily.mono_of_cover hF g hgc hginj
    (fun z w h => by rw [hfst, hfst, h]) _ hAcov (by
      rintro i _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ hb hlt
      rw [(P i).a.1.fst, (P i).a.1.fst] at hb
      have hu : u.1.1 = u'.1.1 := (hP i).injα hb
      rw [hgi, hgi]
      refine (P i).b.1.mono _ _ hu ?_
      by_contra hle
      exact hlt.not_ge ((P i).a.1.mono _ _ hu.symm (le_of_not_ge hle)))
  exact ⟨⟨⟨g, hgc, labF, hcomm⟩, hfst, hmono⟩, ⟨e, he⟩, fun p => (hg p).symm⟩

/-! ### Gluing towers -/

/-- **Gluing a mesh coarsening from pieces.** Let `T`, `T'` be closed towers over compact
Hausdorff bases, `f` a stratified map of bases and `Φ` a homeomorphism of top total spaces over
`f` carrying strata into strata. If finitely many good pieces cover the top of `T`, then `Φ` is
the top component of a mesh coarsening `T → T'` over `f`. -/
theorem exists_hom_of_glue : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [CompactSpace B] →
    [T2Space B] → {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] →
    [CompactSpace B'] → [T2Space B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.IsClosedTower → T'.IsClosedTower →
    (f : StratMap σ σ') → (Φ : T.TopSp ≃ₜ T'.TopSp) →
    (∀ p q, T.topStrat p = T.topStrat q → T'.topStrat (Φ p) = T'.topStrat (Φ q)) →
    (∀ p, T'.proj (Φ p) = f.toFun (T.proj p)) → {ι : Type w} → [Finite ι] →
    (P : ι → GluePiece T T') → (∀ i, (P i).IsGood Φ) →
    (∀ p, ∃ i q, (P i).a.topMap.toFun q = p) →
    ∃ h : T.Hom T' f, h.IsCoarsening ∧ ∀ p, h.topMap.toFun p = Φ p
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hproj, _, _, _, _, _ =>
    ⟨PUnit.unit, trivial, fun p => (hproj p).symm⟩
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, T, T', hT, hT', f, Φ, hstr, hproj, _, _, P, hP,
    hcov => by
    obtain ⟨c, ⟨e, he⟩, hc⟩ := exists_familyHom_of_glue hT hT' f Φ hstr hproj P hP hcov
    have := MeshFamily.compactSpace_total hT.1.2 hT.1.1
    have := MeshFamily.compactSpace_total hT'.1.2 hT'.1.1
    obtain ⟨h, hh, htop⟩ := exists_hom_of_glue (T := T.2) (T' := T'.2) hT.2 hT'.2 c.toStratMap
      Φ hstr hc (fun i => (P i).down) (fun i => (hP i).down) hcov
    exact ⟨⟨c, h⟩, ⟨⟨e, he⟩, hh⟩, htop⟩

end MeshTower

/-! ### Points in closed cells -/

namespace OrdReal

variable {P : Type w} [PartialOrder P] [DecidableEq P]

/-- **Every point of `|Δ P|` lies in the closed cell of its least vertex**: it is the image of a
point of `|Δ (P^{≥ y})|` under the cell inclusion, `y` its least vertex. -/
theorem exists_cellIncl_eq (x : OrdReal P) :
    ∃ x' : OrdReal (Ici (OrdReal.leastVertex x)),
      (OrdReal.cellIncl (OrdReal.leastVertex x)).toFun x' = x := by
  set y := OrdReal.leastVertex x
  have hsupp : ∀ q ∈ x.val.support, q ∈ Ici y := fun q hq => OrdReal.leastVertex_le x hq
  let w : Ici y →₀ ℝ := x.val.comapDomain Subtype.val Subtype.val_injective.injOn
  have hw : Finsupp.mapDomain Subtype.val w = x.val :=
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun q hq => ⟨⟨q, hsupp q hq⟩, rfl⟩
  have h0 : ∀ v, 0 ≤ w v := fun v => AbstractSimplicialComplex.Realization.nonneg _ x v.1
  have h1 : w.sum (fun _ r => r) = 1 := by
    rw [← Finsupp.sum_mapDomain_index (h := fun _ r => r) (fun _ => rfl) (fun _ _ _ => rfl), hw]
    exact AbstractSimplicialComplex.Realization.sum_eq_one _ x
  have hne : w.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
    rw [hne] at h1
    simp at h1
  have hch : IsChain (· ≤ ·) (w.support : Set (Ici y)) := by
    intro a ha b hb hab
    have ha' := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 ha)
    have hb' := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hb)
    rw [Finsupp.comapDomain_apply] at ha' hb'
    replace ha' := Finsupp.mem_support_iff.2 ha'
    replace hb' := Finsupp.mem_support_iff.2 hb'
    exact OrdReal.support_isChain x (by exact_mod_cast ha') (by exact_mod_cast hb')
      fun e => hab (Subtype.ext e)
  refine ⟨⟨w, AbstractSimplicialComplex.mem_realization_iff.2 ⟨w.support,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.2 ⟨hne, hch⟩, ?_⟩⟩, ?_⟩
  · rw [@Finset.coe_image _ _ (_)]
    exact AbstractSimplicialComplex.mem_standardSimplex_iff.2 ⟨h0, h1, subset_rfl⟩
  · exact Subtype.ext (by rw [OrdReal.cellIncl, FCT.Geometry.OrdReal.map_val]; exact hw)

end OrdReal

/-! ### The converse of DD Cor 4.134 -/

variable {n : ℕ}

open Classical in
/-- **Framed subdivisions with levelwise injective cellwise maps are mesh coarsenings** (the "only
if" direction of DD Cor 4.134, for `IsFramedSubdivInj`): if `F : CStr Y → CStr X` is a framed
subdivision whose cellwise maps of meshes are levelwise injective, then `F` is, on the cellular
models, the top component of a mesh coarsening `cellMsh Y → cellMsh X`. -/
theorem framedSubdivInjCoarsening (Y X : FlFrCellComplex.{0} n) : FramedSubdivInjCoarsening Y X := by
  intro F hF
  choose h hinj htop using hF
  let Φ : (cellMsh Y).TopSp ≃ₜ (cellMsh X).TopSp :=
    ((cellModel Y).φ.trans F.toHomeomorph).trans (cellModel X).φ.symm
  have hΦ : ∀ p, (cellModel X).φ (Φ p) = F.toHomeomorph ((cellModel Y).φ p) := fun p => by
    simp [Φ]
  let P : Y.obj.X → MeshTower.GluePiece (cellMsh Y) (cellMsh X) := fun y =>
    ⟨cellMsh (Y.subcell y), StratMap.id pointStrat, StratMap.id pointStrat,
      cellMshMap (Y.subcellIncl y), h y⟩
  have hP : ∀ y, (P y).IsGood Φ := fun y => by
    have := MeshTower.compactSpace_topSp _ (isClosedTower_cellMsh (Y.subcell y))
    refine ⟨cellInclLevelInj Y y, hinj y, fun _ _ _ => Subsingleton.elim _ _,
      MeshTower.projSurj_of_isClosedTower _ (isClosedTower_cellMsh _),
      (isCompact_range (cellMshMap (Y.subcellIncl y)).topMap.continuous).isClosed, fun q => ?_⟩
    apply (cellModel X).φ.injective
    rw [hΦ, htop y q]
    change F.toHomeomorph ((cellModel Y).φ ((cellMshMap (Y.subcellIncl y)).topMap.toFun q)) = _
    rw [cellModel_topMap]
    rfl
  have hcov : ∀ p, ∃ y q, (P y).a.topMap.toFun q = p := by
    intro p
    obtain ⟨x', hx'⟩ := OrdReal.exists_cellIncl_eq ((cellModel Y).φ p)
    refine ⟨_, (cellModel (Y.subcell _)).φ.symm x', (cellModel Y).φ.injective ?_⟩
    change (cellModel Y).φ ((cellMshMap (Y.subcellIncl _)).topMap.toFun _) = _
    rw [cellModel_topMap]
    refine Eq.trans ?_ hx'
    exact congrArg (OrdReal.map _) ((cellModel (Y.subcell _)).φ.apply_symm_apply x')
  have hstr : ∀ p q, (cellMsh Y).topStrat p = (cellMsh Y).topStrat q →
      (cellMsh X).topStrat (Φ p) = (cellMsh X).topStrat (Φ q) := fun p q hpq => by
    rw [(cellModel Y).label, (cellModel Y).label] at hpq
    rw [(cellModel X).label, (cellModel X).label, hΦ, hΦ, F.comm, F.comm,
      (cellModel Y).injective hpq]
  obtain ⟨k, hk, hkt⟩ := MeshTower.exists_hom_of_glue (isClosedTower_cellMsh Y)
    (isClosedTower_cellMsh X) (StratMap.id pointStrat) Φ hstr (fun _ => rfl) P hP hcov
  exact ⟨k, hk, fun p => by rw [hkt, hΦ]⟩

open Classical in
/-- **DD Cor 4.134, corrected**: a subdivision `F : CStr Y → CStr X` is a framed subdivision with
levelwise injective cellwise maps of meshes if and only if it is, on the cellular models, the top
component of a mesh coarsening `cellMsh Y → cellMsh X`. -/
theorem isFramedSubdivInj_iff (Y X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.obj.X → Y.obj.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) :
    IsFramedSubdivInj Y X F ↔
      ∃ h : (cellMsh Y).Hom (cellMsh X) (StratMap.id pointStrat), h.IsCoarsening ∧
        ∀ p, (cellModel X).φ (h.topMap.toFun p) = F.toHomeomorph ((cellModel Y).φ p) :=
  ⟨framedSubdivInjCoarsening Y X F, fun ⟨h, hc, hF⟩ y =>
    ⟨h.restrCell y, (cellInclLevelInj Y y).comp hc.isLevelInj, fun p => by
      rw [cellModel_restrCell, hF, Homeomorph.apply_symm_apply]
      rfl⟩⟩

end FCT.Mesh
