module

public import FCT.Coarsening.StratTruss

/-!
# Normalized stratified trusses classify flat framed stratifications

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Def 5.1 (flat framed
stratifications), Def 5.2 (stratified trusses), Def 5.3 (normalized stratified trusses) and
Thm 5.4, at the level of objects and isomorphisms, in the direction from stratifications to
trusses.

A **normalized stratified truss** of a stratification `f` of `Z ⊆ ℝⁿ` is a stratified truss that
is DD-normalized (`LSTower.IsEPNormal`: every endpoint-preserving coarsening out of it is an
isomorphism) and receives an endpoint-preserving label-preserving coarsening from the
stratified entrance path truss `ETrs (M, f)` of some refining mesh `M` (`IsNormalizedOf`).

* **Existence** (`exists_isNormalizedOf`): a flat framed stratification with preconnected strata
  has a normalized stratified truss: the endpoint-preserving normal form of `ETrs (M, f)`
  (`LSTower.strat_confluence_ep`).
* **Uniqueness up to unique isomorphism** (`IsNormalizedOf.unique`): if the refining meshes of
  the class considered are join stable (so that `f` has a coarsest refining mesh `C`,
  DD arXiv Thm 5.27) and have singular limits, then any two normalized stratified trusses of `f`
  are related by exactly one coarsening, and it is an isomorphism.  The proof coarsens both
  refining meshes to `C` (`NMesh.strCoarsening`, `StageMap.ofLE`), and compares normal forms.
* **Invariance under framed stratified homeomorphisms** (`IsNormalizedOf.transport`): a framed
  homeomorphism `E : Z ≅ W` carrying the strata of `f` to those of `g` carries normalized
  stratified trusses of `f`, relabelled along the induced isomorphism of entrance path posets
  (`FramedHomeo.fposIso`), to normalized stratified trusses of `g`.  With uniqueness this gives
  **`classify_iso`**: normalized stratified trusses of framed stratified homeomorphic flat framed
  stratifications are isomorphic by a unique isomorphism.

Instances: open meshes in every dimension (`classify_iso_open`), and meshes with monotone open
ends below the top in every dimension (`classify_iso_of_regEndsMono`).

## Truss-side lemmas

* `STower.isEPCoarsening_of_leftInverse`, **`LSTower.Coarsening.IsIso.isEP`**: isomorphisms of
  labelled towers are endpoint-preserving.
* `LSTower.Coarsening.eq_of_coarsening`: there is at most one coarsening between towers related
  by a coarsening in the other direction.
* `LSTower.exists_isIso_of_isEPNormal`: two DD-normalized endpoint-preserving coarsenings of the
  same tower have isomorphic targets.
* `LSTower.isStrat_mapLabel`, `LSTower.isEPNormal_mapLabel`: relabelling along an isomorphism of
  label posets preserves stratified and normalized trusses.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

/-! ### Isomorphisms are endpoint-preserving -/

namespace FCT.Truss

universe u u₁ v₁

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'} {b : E' →o E}

/-- A map of bundles with a left inverse coarsening is endpoint-preserving. -/
lemma isEndPres_of_leftInverse (c : HomOver p p' a) {d : HomOver p' p b} (hd : d.IsCoarsening)
    (h : ∀ e, d.toFun (c.toFun e) = e) : c.IsEndPres := by
  refine (isEndPres_iff c).2 fun e he ↦ ?_
  by_contra h1
  have h1' : p'.dim (c.toFun e) = 1 := by
    have := (p'.dim (c.toFun e)).isLt
    ext; simp only [Fin.val_one]; omega
  have := dim_map_eq_one hd h1'
  rw [h, he.dim_eq_zero] at this
  exact absurd this (by decide)

end Bundle.HomOver

namespace STower

variable {B : PartOrd.{u}}

/-- **A coarsening of towers with a left inverse coarsening is endpoint-preserving.** -/
theorem isEPCoarsening_of_leftInverse {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} {g : F' →o F} (hf : T.IsCoarsening T' f)
    (hg : T'.IsCoarsening T g) (h : ∀ e, g (f e) = e) : T.IsEPCoarsening T' f := by
  induction T generalizing F' with
  | base => cases T'; exact hf
  | @snoc n E F T p ih =>
    cases T' with | @snoc _ E' F' T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    obtain ⟨b, hb, d, rfl, hd⟩ := hg
    have hab : ∀ x, b (a x) = x := by
      intro x
      obtain ⟨e, rfl⟩ := p.proj_surjective x
      rw [← c.proj_toFun, ← d.proj_toFun, h]
    exact ⟨a, ih ha hb hab, c, rfl, hc, c.isEndPres_of_leftInverse hd h⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C] {A D W : LSTower B n C}

/-- A coarsening with a left inverse coarsening is endpoint-preserving. -/
theorem Coarsening.isEP_of_leftInverse (c : Coarsening A D) (d : Coarsening D A)
    (h : ∀ e, d.toFun (c.toFun e) = e) : c.IsEP :=
  STower.isEPCoarsening_of_leftInverse c.isCoarsening d.isCoarsening h

/-- **Isomorphisms of labelled towers are endpoint-preserving.** -/
theorem Coarsening.IsIso.isEP {c : Coarsening A D} (hc : c.IsIso) : c.IsEP := by
  obtain ⟨d, hcd, -⟩ := hc
  exact c.isEP_of_leftInverse d fun e ↦ congrArg (fun k : Coarsening A A ↦ k.toFun e) hcd

/-- **At most one coarsening**: if `D` coarsens to `A`, any two coarsenings `A → D` agree. -/
theorem Coarsening.eq_of_coarsening (d : Coarsening D A) (h₁ h₂ : Coarsening A D) : h₁ = h₂ := by
  have e₁ := Coarsening.eq_id (h₁.comp d)
  have e₂ := Coarsening.eq_id (d.comp h₂)
  refine Coarsening.ext fun e ↦ ?_
  have a₁ := congrArg (fun k : Coarsening A A ↦ k.toFun e) e₁
  have a₂ := congrArg (fun k : Coarsening D D ↦ k.toFun (h₁.toFun e)) e₂
  simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at a₁ a₂
  rw [a₁] at a₂
  exact a₂.symm

/-- **Two DD-normalized endpoint-preserving coarsenings of the same tower have isomorphic
targets**, by an isomorphism compatible with the coarsenings. -/
theorem exists_isIso_of_isEPNormal {D₁ D₂ : LSTower B n C} (c₁ : Coarsening A D₁)
    (c₂ : Coarsening A D₂) (h₁ : c₁.IsEP) (h₂ : c₂.IsEP) (hN₁ : D₁.IsEPNormal)
    (hN₂ : D₂.IsEPNormal) : ∃ h : Coarsening D₁ D₂, c₁.comp h = c₂ ∧ h.IsIso := by
  have hT : IsEPTop (⟨D₁, c₁⟩ : Out A) := (isEPTop_iff_isEPNormal_tgt _ h₁).2 hN₁
  obtain ⟨k, hk⟩ := hT.2 ⟨D₂, c₂⟩ h₂
  obtain ⟨d, hkd, hdk⟩ := hN₂ ⟨D₁, k⟩ (hT.factor_isEP h₂ hk)
  refine ⟨d, ?_, Coarsening.isIso_of_comp_eq_id (d := k) (Coarsening.eq_id _)⟩
  refine Coarsening.ext fun e ↦ ?_
  have a₁ := congrArg (fun m : Coarsening A D₁ ↦ m.toFun e) hk
  have a₂ := congrArg (fun m : Coarsening D₂ D₂ ↦ m.toFun (c₂.toFun e)) hkd
  simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at a₁ a₂ ⊢
  rw [← a₁, a₂]

end LSTower

/-! ### Relabelling along isomorphisms of label posets -/

namespace LSTower

universe u₂ v₂

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
  [Category.{v₂} C']

/-- A coarsening out of a relabelled tower, relabelled back. -/
def Coarsening.ofMapLabelInv (G : C ⥤ C') (H : C' ⥤ C) (hGH : G ⋙ H = 𝟭 C)
    {A : LSTower B n C} {D : LSTower B n C'} (c : Coarsening (A.mapLabel G) D) :
    Coarsening A (D.mapLabel H) :=
  ⟨c.toFun, c.isCoarsening, by
    change c.toFun.monotone.functor ⋙ (D.label ⋙ H) = A.label
    rw [← Functor.assoc, c.label]
    change (A.label ⋙ G) ⋙ H = _
    rw [Functor.assoc, hGH, Functor.comp_id]⟩

@[simp] lemma Coarsening.ofMapLabelInv_toFun (G : C ⥤ C') (H : C' ⥤ C) (hGH : G ⋙ H = 𝟭 C)
    {A : LSTower B n C} {D : LSTower B n C'} (c : Coarsening (A.mapLabel G) D) (e : A.top) :
    (c.ofMapLabelInv G H hGH).toFun e = c.toFun e := rfl

variable {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

lemma _root_.OrderIso.functor_comp_symm (ψ : P ≃o Q) :
    ψ.monotone.functor ⋙ ψ.symm.monotone.functor = 𝟭 P :=
  CategoryTheory.Functor.ext (fun x ↦ ψ.symm_apply_apply x) fun _ _ _ ↦ Subsingleton.elim _ _

/-- Order isomorphisms are connected-quotient maps. -/
theorem _root_.FCT.Truss.isCQuot_orderIso (ψ : P ≃o Q) : IsCQuot ψ where
  monotone := ψ.monotone
  surjective := ψ.surjective
  isLowerSet_of_preimage s hs a b hba ha := by
    have : ψ.symm b ∈ ψ ⁻¹' s :=
      hs (ψ.symm.monotone hba) (show ψ (ψ.symm a) ∈ s by rwa [ψ.apply_symm_apply])
    simpa using this
  conn b := ⟨⟨ψ.symm b, by simp⟩, fun x hx y hy ↦ by
    obtain rfl : x = y := ψ.injective (hx.trans hy.symm)
    exact .refl⟩

/-- **Relabelling along an order isomorphism preserves stratified trusses.** -/
theorem isStrat_mapLabel (ψ : P ≃o Q) {A : LSTower B n P} (hA : A.IsStrat) :
    (A.mapLabel ψ.monotone.functor).IsStrat := by
  change IsCQuot (ψ ∘ A.label.obj)
  exact IsCQuot.comp hA (isCQuot_orderIso ψ)

/-- **Relabelling along an order isomorphism preserves DD-normalized trusses.** -/
theorem isEPNormal_mapLabel (ψ : P ≃o Q) {N : LSTower B n P} (hN : N.IsEPNormal) :
    (N.mapLabel ψ.monotone.functor).IsEPNormal := by
  intro R hR
  obtain ⟨d, -, -⟩ := hN ⟨R.tgt.mapLabel ψ.symm.monotone.functor,
    R.map.ofMapLabelInv ψ.monotone.functor ψ.symm.monotone.functor ψ.functor_comp_symm⟩ hR
  exact Coarsening.isIso_of_coarsening R.map
    (d.ofMapLabelInv ψ.symm.monotone.functor ψ.monotone.functor ψ.symm.functor_comp_symm)

end LSTower

end FCT.Truss

/-! ### Flat framed stratifications and their normalized stratified trusses -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- The flattened `k`-th stage of a mesh with support `Z` is `Z k`. -/
def stageHomeo (M : NMesh n) (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (k : Fin (n + 1)) : M.Stage k ≃ₜ Z k where
  toFun x := ⟨x.1.2, (hM k _).1 x.2⟩
  invFun z := ⟨((), z.1), (hM k _).2 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _

/-- **Mesh coarsenings in flattened coordinates**: a mesh with the same stages and coarser
strata receives the identity of flattened stages as a map of mesh towers. -/
def stageMapOfLE (M M' : NMesh n) (hmem : ∀ k x, M.Mem k x ↔ M'.Mem k x)
    (hrel : ∀ k x y, M.Rel k x y → M'.Rel k x y) :
    StageMap M M' (StratMap.id pointStrat.{0, 0}) where
  φ k _ := stageCongr M M' k (hmem k)
  base _ := rfl
  init _ _ _ := rfl
  mono _ _ _ _ _ h := h
  rel _ _ _ _ h := hrel _ _ _ h

/-- Stagewise coarser partitions of the supports give coarser strata. -/
lemma rel_of_forall_stageSetoid_le {M M' : NMesh n}
    (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hM' : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k ((), v) ↔ v ∈ Z k)
    (hle : ∀ k : Fin (n + 1), M.stageSetoid k (Z k) ≤ M'.stageSetoid k (Z k)) :
    ∀ k x y, M.Rel k x y → M'.Rel k x y := by
  intro k x y h
  have hk : k < n + 1 := Nat.lt_succ_of_le h.mem.1.le
  have hx : x.2 ∈ Z ⟨k, hk⟩ := (hM ⟨k, hk⟩ x.2).1 h.mem.1
  have hy : y.2 ∈ Z ⟨k, hk⟩ := (hM ⟨k, hk⟩ y.2).1 h.mem.2
  rcases hle ⟨k, hk⟩ (x := ⟨x.2, hx⟩) (y := ⟨y.2, hy⟩) (Or.inr h) with h' | h'
  · have : x = y := Prod.ext (Subsingleton.elim _ _) (congrArg Subtype.val h')
    subst this
    exact Rel.refl ((hM' ⟨k, hk⟩ x.2).2 hx)
  · exact h'

variable {I : Type*} {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)]

/-- **Normalized stratified trusses of a stratification** (DD arXiv:2112.14700, Def 5.2,
Def 5.3, and the correspondence of Thm 5.4): `N` is a stratified truss, DD-normalized (every
endpoint-preserving coarsening out of it is an isomorphism), and it receives a label-preserving
endpoint-preserving coarsening from the stratified entrance path truss `ETrs (M, f)` of a
refining `n`-mesh `M` (a bundle tower whose stages have entrance path truss bundles, open when
`o` holds). -/
def IsNormalizedOf (o : Prop) (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (f : Z (Fin.last n) → I)
    [Fact (IsEntrAntisymm f)] (N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)) :
    Prop :=
  N.IsStrat ∧ N.IsEPNormal ∧ ∃ (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f),
    M.IsBundleTower ∧ (o → M.IsOpenTower) ∧
      ∃ c : LSTower.Coarsening (M.strTruss hM hR) N, c.IsEP

/-- **Existence of normalized stratified trusses** (DD arXiv:2112.14700, Thm 5.4, existence): a
flat framed stratification, given by a refining `n`-mesh, with preconnected strata, has a
normalized stratified truss: the endpoint-preserving normal form of `ETrs (M, f)`. -/
theorem exists_isNormalizedOf (o : Prop) (hconn : ∀ i, _root_.IsPreconnected (f ⁻¹' {i}))
    {M : NMesh n} (hMB : M.IsBundleTower) (hMo : o → M.IsOpenTower) (hM : M.HasEntrBundles)
    (hR : M.Refines Z f) : ∃ N, IsNormalizedOf o Z f N := by
  obtain ⟨R, hR₁, hR₂, hR₃, -⟩ := LSTower.strat_confluence_ep _ (M.isStrat_strTruss hM hR hconn)
  exact ⟨R.tgt, hR₂, hR₃, M, hM, hR, hMB, hMo, R.map, hR₁⟩

/-- **Normalized stratified trusses are unique up to unique isomorphism** (DD arXiv:2112.14700,
Thm 5.4, uniqueness): if `f` has a coarsest refining mesh in the class considered (DD arXiv
Thm 5.27), and the meshes of the class with support `Z` have singular limits, then between any
two normalized stratified trusses of `f` there is exactly one coarsening, and it is an
isomorphism. -/
theorem IsNormalizedOf.unique {o : Prop}
    {N N' : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsNormalizedOf o Z f N) (hN' : IsNormalizedOf o Z f N')
    (hco : ∃ m, IsCoarsest (refiningMeshesIf o Z f) m)
    (hL : ∀ C : NMesh n, C.IsBundleTower → (o → C.IsOpenTower) →
      (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), C.Mem k ((), v) ↔ v ∈ Z k) → C.HasSingularLimits) :
    ∃ h : LSTower.Coarsening N N', h.IsIso ∧ ∀ h' : LSTower.Coarsening N N', h' = h := by
  obtain ⟨-, hNn, M, hM, hR, hMB, hMo, c, hc⟩ := hN
  obtain ⟨-, hNn', M', hM', hR', hMB', hMo', c', hc'⟩ := hN'
  obtain ⟨m, hm⟩ := hco
  obtain ⟨C, hCB, hCo, hCZ, hCm, hCf⟩ := hm.mem
  have hC : C.HasEntrBundles := hasEntrBundles_of_isBundleTower C hCB (hL C hCB hCo hCZ)
  have hRC : C.Refines Z f := ⟨hCZ, by rw [← hCm]; exact hCf⟩
  have hle : ∀ {M : NMesh n}, M.IsBundleTower → (o → M.IsOpenTower) → M.Refines Z f →
      ∀ k x y, M.Rel k x y → C.Rel k x y := fun {M} hMB hMo hR ↦
    rel_of_forall_stageSetoid_le hR.supp hCZ fun k ↦ by
      rw [← hCm k]
      exact hm.le _ ⟨M, hMB, hMo, hR.supp, fun _ ↦ rfl, hR.le⟩ k
  let d := strCoarsening hM hC hR hRC
    (stageMapOfLE M C (mem_iff_of_support hR.supp hCZ) (hle hMB hMo hR)) fun _ ↦ rfl
  have hd := strCoarsening_isEP hM hC hR hRC
    (stageMapOfLE M C (mem_iff_of_support hR.supp hCZ) (hle hMB hMo hR)) fun _ ↦ rfl
  let d' := strCoarsening hM' hC hR' hRC
    (stageMapOfLE M' C (mem_iff_of_support hR'.supp hCZ) (hle hMB' hMo' hR')) fun _ ↦ rfl
  have hd' := strCoarsening_isEP hM' hC hR' hRC
    (stageMapOfLE M' C (mem_iff_of_support hR'.supp hCZ) (hle hMB' hMo' hR')) fun _ ↦ rfl
  obtain ⟨Q, hQ⟩ := LSTower.exists_isEPTop (C.strTruss hC hRC)
  obtain ⟨k, -, ⟨kinv, -, -⟩⟩ := LSTower.exists_isIso_of_isEPNormal c (d.comp Q.map) hc
    (hd.comp hQ.1) hNn hQ.isEPNormal_tgt
  obtain ⟨k', -, ⟨k'inv, -, -⟩⟩ := LSTower.exists_isIso_of_isEPNormal c' (d'.comp Q.map) hc'
    (hd'.comp hQ.1) hNn' hQ.isEPNormal_tgt
  refine ⟨k.comp k'inv, LSTower.Coarsening.isIso_of_comp_eq_id (d := k'.comp kinv)
    (LSTower.Coarsening.eq_id _), fun h' ↦ ?_⟩
  exact LSTower.Coarsening.eq_of_coarsening (k'.comp kinv) _ _

/-! ### Framed stratified homeomorphisms -/

namespace FramedHomeo

variable (E : FramedHomeo Z W) {I' : Type*} {g : W (Fin.last n) → I'} [Fact (IsEntrAntisymm g)]

/-- **The isomorphism of entrance path posets** induced by a framed homeomorphism carrying the
strata of `f` to the strata of `g`. -/
def fposIso (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) : FPos f ≃o FPos g :=
  OrderIso.ofHomInv
    (refineMap (τ := f) (f := g) (E.e (Fin.last n)) (E.e _).continuous
      fun x x' h ↦ (hfg x x').1 h)
    (refineMap (τ := g) (f := f) (E.e (Fin.last n)).symm (E.e _).symm.continuous
      fun y y' h ↦ by
        rw [hfg, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]; exact h)
    (OrderHom.ext _ _ (funext fun t ↦ by
      rw [← FPos.of_rep t]
      simp only [OrderHom.comp_coe, Function.comp_apply, refineMap_of,
        Homeomorph.apply_symm_apply, OrderHom.id_coe, id_eq]))
    (OrderHom.ext _ _ (funext fun t ↦ by
      rw [← FPos.of_rep t]
      simp only [OrderHom.comp_coe, Function.comp_apply, refineMap_of,
        Homeomorph.symm_apply_apply, OrderHom.id_coe, id_eq]))

lemma fposIso_of (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) (z : Z (Fin.last n)) :
    E.fposIso hfg (FPos.of f z) = FPos.of g (E.e _ z) :=
  refineMap_of (hc := (E.e _).continuous) (hr := fun x x' h ↦ (hfg x x').1 h) z

lemma fposIso_symm_of (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z'))
    (w : W (Fin.last n)) : (E.fposIso hfg).symm (FPos.of g w) = FPos.of f ((E.e _).symm w) := by
  rw [OrderIso.symm_apply_eq, fposIso_of, Homeomorph.apply_symm_apply]

/-- **A framed homeomorphism is a map of flattened stages** between meshes on its source and
target that it carries stratum to stratum. -/
def stageMap {M N : NMesh n} (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hN : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k)
    (hrel : ∀ (k : Fin (n + 1)) (z z' : Z k), M.Rel k ((), z.1) ((), z'.1) →
      N.Rel k ((), (E.e k z).1) ((), (E.e k z').1)) :
    StageMap M N (StratMap.id pointStrat.{0, 0}) where
  φ k hk := (M.stageHomeo hM ⟨k, by omega⟩).trans
    ((E.e ⟨k, by omega⟩).trans (N.stageHomeo hN ⟨k, by omega⟩).symm)
  base _ := rfl
  init k hk x := Subtype.ext (Prod.ext rfl (E.framed k (by omega) _ _))
  mono k hk x y hxy h := by
    have hi : Fin.init x.1.2 = Fin.init y.1.2 := congrArg (fun a ↦ a.1.2) hxy
    rcases h.lt_or_eq with h | h
    · exact (E.mono k (by omega) _ _ hi h).le
    · obtain rfl : x = y := Subtype.ext (Prod.ext (Subsingleton.elim _ _) (by
        rw [← Fin.snoc_init_self x.1.2, ← Fin.snoc_init_self y.1.2, hi, h]))
      exact le_rfl
  rel k hk x y h := hrel ⟨k, by omega⟩ (M.stageHomeo hM ⟨k, by omega⟩ x)
    (M.stageHomeo hM ⟨k, by omega⟩ y) h

end FramedHomeo

variable {I' : Type*} {g : W (Fin.last n) → I'} [Fact (IsEntrAntisymm g)]

/-- Data of a mesh pushed along a framed homeomorphism: strata correspond. -/
lemma rel_of_stageSetoid_eq {M N : NMesh n} (E : FramedHomeo Z W)
    (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hN : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k)
    (hs : ∀ k : Fin (n + 1),
      N.stageSetoid k (W k) = Setoid.congrEquiv (E.e k).toEquiv (M.stageSetoid k (Z k)))
    (k : Fin (n + 1)) (w w' : W k) :
    N.Rel k ((), w.1) ((), w'.1) ↔ M.Rel k ((), ((E.e k).symm w).1) ((), ((E.e k).symm w').1) := by
  rw [← stageSetoid_iff (fun v hv ↦ (hN k v).2 hv), ← stageSetoid_iff (fun v hv ↦ (hM k v).2 hv),
    hs]
  rfl

/-- **Framed stratified homeomorphisms induce isomorphisms of stratified entrance path trusses**
(DD arXiv:2112.14700, Thm 5.4, with Term 5.28, Lemma 5.29 and Def 5.45): if `M'` is the push of
a mesh `M` refining `f` along a framed homeomorphism carrying the strata of `f` to those of `g`,
then `ETrs (M', g)` is isomorphic to `ETrs (M, f)` relabelled along the induced isomorphism of
entrance path posets, by endpoint-preserving coarsenings in both directions. -/
theorem exists_isIso_strTruss (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) {M M' : NMesh n}
    (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles) (hR : M.Refines Z f)
    (hR' : M'.Refines W g)
    (hs : ∀ k : Fin (n + 1),
      M'.stageSetoid k (W k) = Setoid.congrEquiv (E.e k).toEquiv (M.stageSetoid k (Z k))) :
    ∃ c : LSTower.Coarsening (M'.strTruss hM' hR')
      ((M.strTruss hM hR).mapLabel (E.fposIso hfg).monotone.functor),
      c.IsIso ∧ c.IsEP := by
  have hZ := projClosed_of_mem hR.supp
  have hrel := rel_of_stageSetoid_eq E hR.supp hR'.supp hs
  let Φ := E.stageMap hR.supp hR'.supp fun k z z' h ↦ by
    rw [hrel]; simpa only [Homeomorph.symm_apply_apply] using h
  let Φ' := (E.symm hZ).stageMap hR'.supp hR.supp fun k w w' h ↦ (hrel k w w').1 h
  set ψ := E.fposIso hfg
  have hΦ : ∀ x, FPos.of g (M'.supHomeo hR'.supp (Φ.φ n le_rfl x)) =
      ψ (FPos.of f (M.supHomeo hR.supp x)) := fun x ↦ (E.fposIso_of hfg _).symm
  have hΦ' : ∀ x, FPos.of f (M.supHomeo hR.supp (Φ'.φ n le_rfl x)) =
      ψ.symm (FPos.of g (M'.supHomeo hR'.supp x)) := fun x ↦ (E.fposIso_symm_of hfg _).symm
  have he₁ := NMesh.isEPC_etrsGenMap hM hM' _ (isCoarsening_homOfStage Φ)
  have he₂ := NMesh.isEPC_etrsGenMap hM' hM _ (isCoarsening_homOfStage Φ')
  let c₂ : LSTower.Coarsening (M'.strTruss hM' hR')
      ((M.strTruss hM hR).mapLabel ψ.monotone.functor) :=
    ⟨(ETrsGen.map hM' hM (homOfStage Φ')).top,
      (Tower.Hom.isEPCoarsening_toSnoc _ he₂.1 he₂.2).isCoarsening,
      CategoryTheory.Functor.ext (fun e ↦ by
        change ψ (M.strLabel hM hR ((ETrsGen.map hM' hM (homOfStage Φ')).top e)) =
          M'.strLabel hM' hR' e
        rw [strLabel_top_of hM' hM hR' hR Φ' ψ.symm.toOrderEmbedding.toOrderHom hΦ' e]
        exact ψ.apply_symm_apply _) fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let c₁ : LSTower.Coarsening ((M.strTruss hM hR).mapLabel ψ.monotone.functor)
      (M'.strTruss hM' hR') :=
    ⟨(ETrsGen.map hM hM' (homOfStage Φ)).top,
      (Tower.Hom.isEPCoarsening_toSnoc _ he₁.1 he₁.2).isCoarsening,
      CategoryTheory.Functor.ext (fun e ↦
        strLabel_top_of hM hM' hR hR' Φ ψ.toOrderEmbedding.toOrderHom hΦ e)
        fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨c₂, LSTower.Coarsening.isIso_of_comp_eq_id (d := c₁) (LSTower.Coarsening.eq_id _),
    Tower.Hom.isEPCoarsening_toSnoc _ he₂.1 he₂.2⟩

/-- **Framed stratified homeomorphisms carry normalized stratified trusses to normalized
stratified trusses** (DD arXiv:2112.14700, Thm 5.4, invariance, with Lemma 5.29): relabelled
along the induced isomorphism of entrance path posets, a normalized stratified truss of `f` is a
normalized stratified truss of `g`.  The target `W` must have fibres as for a mesh support, and
the meshes of the class with support `W` must have singular limits. -/
theorem IsNormalizedOf.transport {o : Prop}
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsNormalizedOf o Z f N)
    (E : FramedHomeo Z W) (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z'))
    (hWb : FibBdd W)
    (hL : ∀ C : NMesh n, C.IsBundleTower → (o → C.IsOpenTower) →
      (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), C.Mem k ((), v) ↔ v ∈ W k) → C.HasSingularLimits) :
    IsNormalizedOf o W g (N.mapLabel (E.fposIso hfg).monotone.functor) := by
  obtain ⟨hNs, hNn, M, hM, hR, hMB, hMo, c, hc⟩ := hN
  obtain ⟨M', hM'B, hM'o, hM'W, hs⟩ := exists_pushTower hMB hR.supp E hWb
  have hM'o' : o → M'.IsOpenTower := fun ho ↦ hM'o (hMo ho)
  have hM' : M'.HasEntrBundles := hasEntrBundles_of_isBundleTower M' hM'B (hL M' hM'B hM'o' hM'W)
  have hR' : M'.Refines W g := ⟨hM'W, fun a b h ↦ by
    have h' : M.stageSetoid (Fin.last n) (Z (Fin.last n)) ((E.e _).symm a) ((E.e _).symm b) := by
      have := h
      rw [hs] at this
      exact this
    have := (hfg _ _).1 (hR.le h')
    show g a = g b
    simpa only [Homeomorph.apply_symm_apply] using this⟩
  obtain ⟨c₂, -, hc₂⟩ := exists_isIso_strTruss E hfg hM hM' hR hR' hs
  exact ⟨LSTower.isStrat_mapLabel _ hNs, LSTower.isEPNormal_mapLabel _ hNn, M', hM', hR', hM'B,
    hM'o', c₂.comp (c.mapLabel _), hc₂.comp hc⟩

/-- **Normalized stratified trusses classify flat framed stratifications up to framed
stratified homeomorphism** (DD arXiv:2112.14700, Thm 5.4, from stratifications to trusses): if
`E : Z ≅ W` is a framed homeomorphism carrying the strata of `f` to those of `g`, then any
normalized stratified truss of `f`, relabelled along the induced isomorphism of entrance path
posets, and any normalized stratified truss of `g` are related by exactly one coarsening, and
it is an isomorphism.  Hypotheses: `g` has a coarsest refining mesh in the class (DD arXiv
Thm 5.27), and the meshes of the class with support `W` have singular limits. -/
theorem classify_iso {o : Prop} {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN : IsNormalizedOf o Z f N) (hN₂ : IsNormalizedOf o W g N₂) (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z'))
    (hco : ∃ m, IsCoarsest (refiningMeshesIf o W g) m)
    (hL : ∀ C : NMesh n, C.IsBundleTower → (o → C.IsOpenTower) →
      (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), C.Mem k ((), v) ↔ v ∈ W k) → C.HasSingularLimits) :
    ∃ h : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
      h.IsIso ∧ ∀ h' : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
        h' = h := by
  obtain ⟨-, -, M₂, -, hR₂, hM₂B, -, -⟩ := id hN₂
  exact (hN.transport E hfg (fibBdd_of_mem hM₂B hR₂.supp) hL).unique hN₂ hco hL

/-! ### Instances: open meshes, meshes with monotone open ends, low dimensions -/

section Instances

omit [Fact (IsEntrAntisymm f)] in
lemma IsNormalizedOf.mem_refining {o : Prop} {M : NMesh n} (hMB : M.IsBundleTower)
    (hMo : o → M.IsOpenTower) (hR : M.Refines Z f) :
    (fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k)) ∈ refiningMeshesIf o Z f :=
  ⟨M, hMB, hMo, hR.supp, fun _ ↦ rfl, hR.le⟩

/-- **Existence for open meshes** (DD arXiv:2112.14700, Thm 5.4, existence, open case). -/
theorem exists_isNormalizedOf_open (hconn : ∀ i, _root_.IsPreconnected (f ⁻¹' {i})) {M : NMesh n}
    (hMo : M.IsOpenTower) (hR : M.Refines Z f) : ∃ N, IsNormalizedOf True Z f N :=
  exists_isNormalizedOf True hconn hMo.isBundleTower (fun _ ↦ hMo)
    (hasEntrBundles_of_isBundleTower M hMo.isBundleTower (hasSingularLimits_of_isOpenTower M hMo))
    hR

/-- **Uniqueness for open meshes** (DD arXiv:2112.14700, Thm 5.4, uniqueness, open case, every
`n`): two normalized stratified trusses of `f` with respect to open refining meshes are related
by exactly one coarsening, and it is an isomorphism. -/
theorem IsNormalizedOf.unique_open {N N' : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsNormalizedOf True Z f N) (hN' : IsNormalizedOf True Z f N') :
    ∃ h : LSTower.Coarsening N N', h.IsIso ∧ ∀ h' : LSTower.Coarsening N N', h' = h := by
  obtain ⟨-, -, M, -, hR, hMB, hMo, -⟩ := id hN
  obtain ⟨m, hm, -⟩ := exists_coarsest_openMesh f ⟨_, IsNormalizedOf.mem_refining hMB hMo hR⟩
  exact hN.unique hN' ⟨m, hm⟩ fun C _ hO _ ↦ hasSingularLimits_of_isOpenTower C (hO trivial)

/-- **Classification for open meshes** (DD arXiv:2112.14700, Thm 5.4, open case, every `n`):
normalized stratified trusses of framed stratified homeomorphic flat framed stratifications (with
respect to open refining meshes) are isomorphic, after relabelling along the induced
isomorphism of entrance path posets, by a unique isomorphism. -/
theorem classify_iso_open {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN : IsNormalizedOf True Z f N) (hN₂ : IsNormalizedOf True W g N₂) (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) :
    ∃ h : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
      h.IsIso ∧ ∀ h' : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
        h' = h := by
  obtain ⟨-, -, M₂, -, hR₂, hM₂B, hM₂o, -⟩ := id hN₂
  obtain ⟨m, hm, -⟩ := exists_coarsest_openMesh g ⟨_, IsNormalizedOf.mem_refining hM₂B hM₂o hR₂⟩
  exact classify_iso hN hN₂ E hfg ⟨m, hm⟩ fun C _ hO _ ↦
    hasSingularLimits_of_isOpenTower C (hO trivial)

/-- Meshes on a support carrying a mesh with monotone open ends have singular limits. -/
lemma hasSingularLimits_of_support {M₀ : NMesh n} (hM₀ : M₀.RegEndsMono)
    (hM₀Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀.Mem k ((), v) ↔ v ∈ Z k) (C : NMesh n)
    (hCB : C.IsBundleTower) (hCZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), C.Mem k ((), v) ↔ v ∈ Z k) :
    C.HasSingularLimits :=
  hasSingularLimits_of_regEndsMono C hCB (regEndsMono_of_mem_iff hM₀ (mem_iff_of_support hCZ hM₀Z))

/-- **Existence for meshes with monotone open ends** (DD arXiv:2112.14700, Thm 5.4, existence,
mixed case under monotone open ends below the top, every `n`). -/
theorem exists_isNormalizedOf_of_regEndsMono (hconn : ∀ i, _root_.IsPreconnected (f ⁻¹' {i}))
    {M : NMesh n} (hMB : M.IsBundleTower) (hME : M.RegEndsMono) (hR : M.Refines Z f) :
    ∃ N, IsNormalizedOf False Z f N :=
  exists_isNormalizedOf False hconn hMB False.elim
    (hasEntrBundles_of_isBundleTower M hMB (hasSingularLimits_of_regEndsMono M hMB hME)) hR

/-- **Uniqueness for meshes with monotone open ends** (DD arXiv:2112.14700, Thm 5.4, uniqueness,
mixed case, every `n`): if the support `Z` carries an `n`-mesh with monotone open ends below the
top, two normalized stratified trusses of `f` are related by exactly one coarsening, and it is
an isomorphism. -/
theorem IsNormalizedOf.unique_of_regEndsMono {M₀ : NMesh n} (hM₀ : M₀.RegEndsMono)
    (hM₀Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀.Mem k ((), v) ↔ v ∈ Z k)
    {N N' : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsNormalizedOf False Z f N) (hN' : IsNormalizedOf False Z f N') :
    ∃ h : LSTower.Coarsening N N', h.IsIso ∧ ∀ h' : LSTower.Coarsening N N', h' = h := by
  obtain ⟨-, -, M, -, hR, hMB, hMo, -⟩ := id hN
  obtain ⟨m, hm, -⟩ := exists_coarsest_nMesh_of_regEndsMono hM₀ hM₀Z f
    ⟨_, IsNormalizedOf.mem_refining hMB hMo hR⟩
  exact hN.unique hN' ⟨m, hm⟩ fun C hCB _ hCZ ↦ hasSingularLimits_of_support hM₀ hM₀Z C hCB hCZ

/-- **Classification for meshes with monotone open ends** (DD arXiv:2112.14700, Thm 5.4, mixed
case, every `n`): if the support of `g` carries an `n`-mesh with monotone open ends below the
top, normalized stratified trusses of framed stratified homeomorphic flat framed stratifications
are isomorphic, after relabelling, by a unique isomorphism. -/
theorem classify_iso_of_regEndsMono {M₀ : NMesh n} (hM₀ : M₀.RegEndsMono)
    (hM₀W : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀.Mem k ((), v) ↔ v ∈ W k)
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN : IsNormalizedOf False Z f N) (hN₂ : IsNormalizedOf False W g N₂) (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) :
    ∃ h : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
      h.IsIso ∧ ∀ h' : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
        h' = h := by
  obtain ⟨-, -, M₂, -, hR₂, hM₂B, hM₂o, -⟩ := id hN₂
  obtain ⟨m, hm, -⟩ := exists_coarsest_nMesh_of_regEndsMono hM₀ hM₀W g
    ⟨_, IsNormalizedOf.mem_refining hM₂B hM₂o hR₂⟩
  exact classify_iso hN hN₂ E hfg ⟨m, hm⟩ fun C hCB _ hCW ↦
    hasSingularLimits_of_support hM₀ hM₀W C hCB hCW

/-- **Uniqueness in dimension at most three** (DD arXiv:2112.14700, Thm 5.4, uniqueness, any end
types, `n ≤ 3`). -/
theorem IsNormalizedOf.unique_of_le_three (hn : n ≤ 3)
    {N N' : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsNormalizedOf False Z f N) (hN' : IsNormalizedOf False Z f N') :
    ∃ h : LSTower.Coarsening N N', h.IsIso ∧ ∀ h' : LSTower.Coarsening N N', h' = h := by
  obtain ⟨-, -, M, -, hR, hMB, hMo, -⟩ := id hN
  obtain ⟨m, hm, -⟩ := exists_coarsest_nMesh_of_le_three hn f
    ⟨_, IsNormalizedOf.mem_refining hMB hMo hR⟩
  exact hN.unique hN' ⟨m, hm⟩ fun C hCB _ _ ↦ hasSingularLimits_of_le_three C hn hCB

/-- **Classification in dimension at most three** (DD arXiv:2112.14700, Thm 5.4, any end types,
`n ≤ 3`). -/
theorem classify_iso_of_le_three (hn : n ≤ 3)
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN : IsNormalizedOf False Z f N) (hN₂ : IsNormalizedOf False W g N₂) (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) :
    ∃ h : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
      h.IsIso ∧ ∀ h' : LSTower.Coarsening (N.mapLabel (E.fposIso hfg).monotone.functor) N₂,
        h' = h := by
  obtain ⟨-, -, M₂, -, hR₂, hM₂B, hM₂o, -⟩ := id hN₂
  obtain ⟨m, hm, -⟩ := exists_coarsest_nMesh_of_le_three hn g
    ⟨_, IsNormalizedOf.mem_refining hM₂B hM₂o hR₂⟩
  exact classify_iso hN hN₂ E hfg ⟨m, hm⟩ fun C hCB _ _ ↦ hasSingularLimits_of_le_three C hn hCB

end Instances

end NMesh

end FCT.Mesh

/-! ### Checks -/

namespace FCT.Mesh.NMesh.Tests

open FCT.Mesh FCT.Truss

/-- The stages of the point. -/
abbrev ptZ : ∀ k : Fin 1, Set (Fin k → ℝ) := fun _ ↦ univ

/-- The point with its single stratum. -/
abbrev ptf : ptZ (Fin.last 0) → PUnit.{1} := fun _ ↦ PUnit.unit

instance : Fact (IsEntrAntisymm ptf) := ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The point, stratified by one stratum, has a normalized stratified truss. -/
example : ∃ N, IsNormalizedOf True ptZ ptf N :=
  exists_isNormalizedOf_open
    (fun _ ↦ Set.Subsingleton.isPreconnected fun a _ b _ ↦
      Subtype.ext (funext fun i ↦ absurd i.2 (Nat.not_lt_zero _)))
    (M := (PUnit.unit : NMesh 0)) trivial
    ⟨fun k _ ↦ by
      obtain ⟨k, hk⟩ := k
      obtain rfl : k = 0 := by omega
      exact iff_of_true (MeshTower.mem_zero _ _) trivial, fun _ _ _ ↦ rfl⟩

/-- Its normalized stratified trusses are unique up to unique isomorphism. -/
example (N N' : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) 0 (FPos ptf))
    (hN : IsNormalizedOf True ptZ ptf N) (hN' : IsNormalizedOf True ptZ ptf N') :
    ∃ h : LSTower.Coarsening N N', h.IsIso ∧ ∀ h' : LSTower.Coarsening N N', h' = h :=
  hN.unique_open hN'

end FCT.Mesh.NMesh.Tests
