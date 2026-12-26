module

public import FCT.Realization.SubdivRefine

/-!
# Towards DD Lemma 4.133: the refined tower

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Lemma 4.133 (framed
subdivisions are flat), stated as `FramedSubdivFlat` in `FCT.Realization.CellSubdiv`.
`FCT.Realization.SubdivRefine` refines one stage of a closed mesh tower along finitely many
pieces. This file assembles the refined stages into a tower, from the base up.

* `MeshTower.pullback` and **`MeshTower.IsClosedTower.pullback`**: towers of families of 1-meshes
  pull back along stratified maps of bases, stage by stage (DD Constr 4.39 at every level).
* `MeshFamily.refineLab` (the refined labels, read on the total space of the unrefined stage),
  `refineLab_sat`, `refineLab_comp` and **`isPreconnected_refineLab`**: the hypotheses on the base
  stratification needed to refine the next stage.
* **`MeshTower.refineTower`** and **`MeshTower.isClosedTower_refineTower`**: for a closed tower `T'`
  over a Hausdorff base and a finite family of good pieces whose images of strata partition every
  level, the tower of refined stages over a base stratification `ρ` (subject to the same
  hypotheses as for one stage) is a closed tower over `ρ`.
* `MeshFamily.Hom.toPullback`, `MeshTower.Hom.toPullback` and `Hom.IsLevelInj.toPullback`: maps
  into pullbacks, over lifts of the base map.
* `refineLabMap`, `refineStratMap`, `toRefineHom`, **`MeshTower.refineHom`** and
  **`MeshTower.isLevelInj_refineHom`**: the pieces map into the refined tower, levelwise
  injectively.
* **`subdivTower`**, **`isClosedTower_subdivTower`**, **`subdivHom`** and
  **`isLevelInj_subdivHom`**: for a framed subdivision `F : CStr Y → CStr X` of a flat `X` with
  levelwise injective cellwise maps, the refinement of `cellMsh X` along the cell meshes of the
  closed cells of `Y` is a closed `n`-mesh, and each cell mesh `cellMsh (Y^{≥ y})` maps into it
  levelwise injectively.

The top space and the top strata are identified with those of `Y` in
`FCT.Realization.SubdivTop`, and the framings in `FCT.Realization.SubdivFramed`, which proves DD
Lemma 4.133 (`framedSubdivFlat`).
-/

@[expose] public section

noncomputable section

open Set FCT.Geometry

universe u v w

namespace FCT.Mesh

attribute [local instance] MeshTower.ImgPiece.top₀

/-! ### Pullbacks of towers -/

namespace MeshTower

/-- **The pullback of a mesh tower** along a stratified map of bases: the bottom family pulls back
along `G`, and the upper tower along the map of total spaces. -/
def pullback : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    MeshTower n σ → (G : B'' → B) → Continuous G → (g : S'' → S) →
    (∀ b, σ (G b) = g (σ'' b)) → MeshTower n σ''
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, S'', _, ⟨F, T⟩, _, hG, g, hσ =>
    ⟨F.pullback hG hσ, pullback T _ MeshFamily.continuous_pullbackMap
      (fun t : S'' × ℕ => (g t.1, t.2)) MeshFamily.tot_pullbackMap⟩

/-- **Closed towers pull back to closed towers.** -/
theorem IsClosedTower.pullback : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    (T : MeshTower n σ) → T.IsClosedTower → (G : B'' → B) → (hG : Continuous G) →
    (g : S'' → S) → (hσ : ∀ b, σ (G b) = g (σ'' b)) → (T.pullback G hG g hσ).IsClosedTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, S'', _, ⟨F, T⟩, h, _, hG, g, hσ =>
    ⟨MeshFamily.IsClosedBundle.pullback F hG hσ h.1,
      IsClosedTower.pullback T h.2 _ MeshFamily.continuous_pullbackMap
        (fun t : S'' × ℕ => (g t.1, t.2)) MeshFamily.tot_pullbackMap⟩

end MeshTower

/-! ### The refined labels on the unrefined total space -/

namespace MeshFamily

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}
  (c : ∀ i, Hom (F i) F' (β i))
  [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type*} {ρ : B' → R}
  (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))

/-- **The refined labels**, read on the total space of `F'` (which is that of the refined stage,
`total_refineData`). -/
def refineLab (q : F'.total) : R × ℕ :=
  (refineData c hF' hF hβ hc hρ hT).toFamily.tot ⟨q.1, by rw [total_refineData]; exact q.2⟩

lemma refineLab_apply {i : ι} (x : (F i).total) :
    refineLab c hF' hF hβ hc hρ hT ((c i).toFun x) =
      (refineData c hF' hF hβ hc hρ hT).toFamily.tot (toRefine c hF' hF hβ hc hρ hT x) := rfl

section Lab

variable (hρ' : ∀ i v v', σ i v = σ i v' → ρ ((β i).toFun v) = ρ ((β i).toFun v'))
  (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r}))

include hρ' hpc

/-- A refined stratum through the image of a sheet of a piece lies in the image of that sheet
(`exists_of_tot_toRefine_eq`, on the total space of `F'`). -/
theorem refineLab_sat (i : ι) (x : (F i).total) (q : F'.total)
    (h : refineLab c hF' hF hβ hc hρ hT q = refineLab c hF' hF hβ hc hρ hT ((c i).toFun x)) :
    ∃ x', (F i).tot x' = (F i).tot x ∧ (c i).toFun x' = q := by
  obtain ⟨x', hx', hx'q⟩ := exists_of_tot_toRefine_eq c hF' hF hβ hc hρ hT hρ' hpc _ h
  exact ⟨x', hx', Subtype.ext hx'q⟩

/-- The image of a sheet of a piece lies in one refined stratum (`tot_toRefine_eq`, on the total
space of `F'`). -/
theorem refineLab_comp (i : ι) (x x' : (F i).total) (h : (F i).tot x = (F i).tot x') :
    refineLab c hF' hF hβ hc hρ hT ((c i).toFun x) =
      refineLab c hF' hF hβ hc hρ hT ((c i).toFun x') :=
  tot_toRefine_eq c hF' hF hβ hc hρ hT hρ' hpc h

/-- **The refined strata are preconnected**, if the strata of the bases of the pieces are: each
refined stratum is the image of a preconnected sheet of a piece. -/
theorem isPreconnected_refineLab (hpc₀ : ∀ i s, IsPreconnected (σ i ⁻¹' {s})) (r : R × ℕ) :
    IsPreconnected (refineLab c hF' hF hβ hc hρ hT ⁻¹' {r}) := by
  rcases (refineLab c hF' hF hβ hc hρ hT ⁻¹' {r}).eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [he]; exact isPreconnected_empty
  obtain ⟨i, x, rfl⟩ := hT.1 q
  have hq : refineLab c hF' hF hβ hc hρ hT ((c i).toFun x) = r := hq
  have himg : refineLab c hF' hF hβ hc hρ hT ⁻¹' {r} = (c i).toFun '' ((F i).tot ⁻¹' {(F i).tot x}) := by
    ext q'
    refine ⟨fun hq' => ?_, ?_⟩
    · obtain ⟨x', hx', rfl⟩ := refineLab_sat c hF' hF hβ hc hρ hT hρ' hpc i x q'
        ((mem_singleton_iff.1 hq').trans hq.symm)
      exact ⟨x', hx', rfl⟩
    · rintro ⟨x', hx', rfl⟩
      exact (refineLab_comp c hF' hF hβ hc hρ hT hρ' hpc i x' x hx').trans hq
  rw [himg]
  exact (isPreconnected_tot_preimage (hF i).2 (hpc₀ i) _).image _ (c i).continuous.continuousOn

end Lab

/-- The map of the refined total space onto the total space of `F'` (the identity on points). -/
def ofRefine (q : (refineData c hF' hF hβ hc hρ hT).toFamily.total) : F'.total :=
  ⟨q.1, by rw [← total_refineData c hF' hF hβ hc hρ hT]; exact q.2⟩

lemma continuous_ofRefine : Continuous (ofRefine c hF' hF hβ hc hρ hT) :=
  continuous_subtypeVal.subtype_mk _

lemma refineLab_ofRefine (q : (refineData c hF' hF hβ hc hρ hT).toFamily.total) :
    refineLab c hF' hF hβ hc hρ hT (ofRefine c hF' hF hβ hc hρ hT q) =
      id ((refineData c hF' hF hβ hc hρ hT).toFamily.tot q) := rfl

end MeshFamily

/-! ### Maps into pullbacks and into refined stages -/

namespace MeshFamily

section ToPullback

variable {B₀ : Type u} [TopologicalSpace B₀] {S₀ : Type v} {σ₀ : B₀ → S₀}
  {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B'' : Type u} [TopologicalSpace B''] {S'' : Type v} {σ'' : B'' → S''}
  {F₀ : MeshFamily σ₀} {F : MeshFamily σ} {β : StratMap σ₀ σ}

/-- The underlying map of `Hom.toPullback`. -/
def Hom.toPullbackFun (c : Hom F₀ F β) {G : B'' → B} (hG : Continuous G) {g : S'' → S}
    (hσ : ∀ b, σ (G b) = g (σ'' b)) (β'' : StratMap σ₀ σ'')
    (hβ : ∀ x, G (β''.toFun x) = β.toFun x) (x : F₀.total) : (F.pullback hG hσ).total :=
  ⟨(β''.toFun x.1.1, (c.toFun x).1.2), by
    show (c.toFun x).1.2 ∈ (F.pullback hG hσ).supp (β''.toFun x.1.1)
    rw [mem_supp_pullback, hβ, ← c.fst]; exact (c.toFun x).2⟩

/-- **A map into a pullback**: a map of families `F₀ → F` over `β` factors through the pullback of
`F` along `G`, over any lift `β''` of `β` along `G`. -/
def Hom.toPullback (c : Hom F₀ F β) {G : B'' → B} (hG : Continuous G) {g : S'' → S}
    (hσ : ∀ b, σ (G b) = g (σ'' b)) (β'' : StratMap σ₀ σ'')
    (hβ : ∀ x, G (β''.toFun x) = β.toFun x) : Hom F₀ (F.pullback hG hσ) β'' where
  toFun := c.toPullbackFun hG hσ β'' hβ
  continuous := ((β''.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_snd.comp (continuous_subtypeVal.comp c.continuous))).subtype_mk _
  lab t := (β''.lab t.1, (c.lab t).2)
  comm x := by
    refine Prod.ext ?_ ?_
    · exact β''.comm x.1.1
    show (F.pullback hG hσ).height (β''.toFun x.1.1) (c.toFun x).1.2 = (c.lab (F₀.tot x)).2
    rw [height_pullback, hβ, ← c.fst]
    exact congrArg Prod.snd (c.comm x)
  fst _ := rfl
  mono p q h hle := c.mono p q h hle

lemma Hom.pullbackMap_toPullback (c : Hom F₀ F β) {G : B'' → B} (hG : Continuous G) {g : S'' → S}
    (hσ : ∀ b, σ (G b) = g (σ'' b)) (β'' : StratMap σ₀ σ'')
    (hβ : ∀ x, G (β''.toFun x) = β.toFun x) (x : F₀.total) :
    pullbackMap ((c.toPullback hG hσ β'' hβ).toFun x) = c.toFun x :=
  Subtype.ext (Prod.ext (show G (β''.toFun x.1.1) = (c.toFun x).1.1 from
    (hβ _).trans (c.fst x).symm) rfl)

end ToPullback

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}
  (c : ∀ i, Hom (F i) F' (β i))
  [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type v} {ρ : B' → R}
  (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))
  (hρ' : ∀ i v v', σ i v = σ i v' → ρ ((β i).toFun v) = ρ ((β i).toFun v'))
  (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r}))

open Classical in
/-- The map of labels of a piece into the refined labels (well defined on the labels of points by
`refineLab_comp`; `lab` serves as a default on the others). -/
def refineLabMap (i : ι) (lab : S i → R) (t : S i × ℕ) : R × ℕ :=
  if h : ∃ x : (F i).total, (F i).tot x = t then refineLab c hF' hF hβ hc hρ hT ((c i).toFun h.choose)
  else (lab t.1, 0)

include hρ' hpc in
lemma refineLabMap_tot (i : ι) (lab : S i → R) (x : (F i).total) :
    refineLabMap c hF' hF hβ hc hρ hT i lab ((F i).tot x) =
      refineLab c hF' hF hβ hc hρ hT ((c i).toFun x) := by
  have h : ∃ x' : (F i).total, (F i).tot x' = (F i).tot x := ⟨x, rfl⟩
  simp only [refineLabMap, h, ↓reduceDIte]
  exact refineLab_comp c hF' hF hβ hc hρ hT hρ' hpc i _ _ h.choose_spec

/-- **A piece, as a stratified map into the refined labels** on the total space of `F'`. -/
def refineStratMap (i : ι) (lab : S i → R) : StratMap (F i).tot (refineLab c hF' hF hβ hc hρ hT) :=
  ⟨(c i).toFun, (c i).continuous, refineLabMap c hF' hF hβ hc hρ hT i lab,
    fun x => (refineLabMap_tot c hF' hF hβ hc hρ hT hρ' hpc i lab x).symm⟩

/-- **A piece, as a map of families into the refined stage**, over any stratified map `β'` into
`ρ` with the same underlying map as `β i`. -/
def toRefineHom (i : ι) (β' : StratMap (σ i) ρ) (hβ' : ∀ v, β'.toFun v = (β i).toFun v) :
    Hom (F i) (refineData c hF' hF hβ hc hρ hT).toFamily β' where
  toFun := toRefine c hF' hF hβ hc hρ hT
  continuous := (isClosedEmbedding_toRefine c hF' hF hβ hc hρ hT i).continuous
  lab := refineLabMap c hF' hF hβ hc hρ hT i β'.lab
  comm x := (refineLabMap_tot c hF' hF hβ hc hρ hT hρ' hpc i β'.lab x).symm
  fst x := ((c i).fst x).trans (hβ' _).symm
  mono p q h hle := (c i).mono p q h hle

end MeshFamily

namespace MeshTower

/-- **Maps into pullbacks of towers**: a map of towers `T₀ → T` over `β` factors through the
pullback of `T` along `G`, over any lift `β''` of `β` along `G`. -/
def Hom.toPullback : {n : ℕ} → {B₀ : Type u} → [TopologicalSpace B₀] → {S₀ : Type v} →
    {σ₀ : B₀ → S₀} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T₀ : MeshTower n σ₀} → {T : MeshTower n σ} → {β : StratMap σ₀ σ} → T₀.Hom T β →
    (G : B'' → B) → (hG : Continuous G) → (g : S'' → S) → (hσ : ∀ b, σ (G b) = g (σ'' b)) →
    (β'' : StratMap σ₀ σ'') → (∀ x, G (β''.toFun x) = β.toFun x) →
    T₀.Hom (T.pullback G hG g hσ) β''
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, _, _, S'', _, _, _, _, h, _, hG, g, hσ, β'', hβ =>
    ⟨h.1.toPullback hG hσ β'' hβ, Hom.toPullback h.2 _ MeshFamily.continuous_pullbackMap
      (fun t : S'' × ℕ => (g t.1, t.2)) MeshFamily.tot_pullbackMap _
      (MeshFamily.Hom.pullbackMap_toPullback h.1 hG hσ β'' hβ)⟩

/-- Maps into pullbacks keep levelwise injectivity. -/
theorem Hom.IsLevelInj.toPullback : {n : ℕ} → {B₀ : Type u} → [TopologicalSpace B₀] →
    {S₀ : Type v} → {σ₀ : B₀ → S₀} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T₀ : MeshTower n σ₀} → {T : MeshTower n σ} → {β : StratMap σ₀ σ} → (h : T₀.Hom T β) →
    h.IsLevelInj → (G : B'' → B) → (hG : Continuous G) → (g : S'' → S) →
    (hσ : ∀ b, σ (G b) = g (σ'' b)) → (β'' : StratMap σ₀ σ'') →
    (hβ : ∀ x, G (β''.toFun x) = β.toFun x) → (h.toPullback G hG g hσ β'' hβ).IsLevelInj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, S'', _, _, _, _, h, hi, _, hG, g, hσ, β'', hβ =>
    ⟨fun x y hxy => hi.1 (by
      rw [← MeshFamily.Hom.pullbackMap_toPullback h.1 hG hσ β'' hβ x,
        ← MeshFamily.Hom.pullbackMap_toPullback h.1 hG hσ β'' hβ y]
      exact congrArg MeshFamily.pullbackMap hxy),
      Hom.IsLevelInj.toPullback h.2 hi.2 _ MeshFamily.continuous_pullbackMap
        (fun t : S'' × ℕ => (g t.1, t.2)) MeshFamily.tot_pullbackMap _
        (MeshFamily.Hom.pullbackMap_toPullback h.1 hG hσ β'' hβ)⟩

end MeshTower

/-! ### The refined tower -/

namespace MeshTower

/-- **The refined tower** of a closed mesh tower `T'` along a finite family of good pieces whose
images of strata partition every level (DD's outline for Lemma 4.133): over a stratification `ρ`
of the base of `T'` such that a `ρ`-stratum through the image of a point of the base of a piece
lies in the image of its stratum, the image of a stratum lies in one `ρ`-stratum, and the
`ρ`-strata are preconnected, the bottom stage is `refineData` and the upper tower is the refined
tower of the upper part of `T'` over the refined labels (`refineLab`), pulled back to the refined
total space (`ofRefine`). -/
def refineTower {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} → [TopologicalSpace B'] →
    [T2Space B'] → {S' : Type v} → {σ' : B' → S'} → (T' : MeshTower n σ') → T'.IsClosedTower →
    (P : ι → ImgPiece T') → (∀ i, (P i).IsGood) → ImgPiece.LevelPartition P →
    {R : Type v} → (ρ : B' → R) →
    (∀ i v b', ρ b' = ρ ((P i).β.toFun v) → ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (∀ r, IsPreconnected (ρ ⁻¹' {r})) → (∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) →
    MeshTower n ρ
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀ =>
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    ⟨(MeshFamily.refineData (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base).toFamily,
      (refineTower T'.2 hT'.2 (fun i => (P i).down) (fun i => (hP i).down) hLP.2
        (MeshFamily.refineLab (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
          (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
        (MeshFamily.refineLab_sat _ _ _ _ _ _ _ hρ' hpc)
        (MeshFamily.refineLab_comp _ _ _ _ _ _ _ hρ' hpc)
        (MeshFamily.isPreconnected_refineLab _ _ _ _ _ _ _ hρ' hpc hpc₀)
        (fun i => MeshFamily.isPreconnected_tot_preimage (hP i).closed.1.2 (hpc₀ i))).pullback
        _ (MeshFamily.continuous_ofRefine _ _ _ _ _ _ _) id
        (MeshFamily.refineLab_ofRefine _ _ _ _ _ _ _)⟩

/-- **The refined tower is closed**: each refined stage is a closed 1-mesh bundle
(`MeshFamily.isClosedBundle_refineData`), and closed towers pull back to closed towers. -/
theorem isClosedTower_refineTower {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} →
    [TopologicalSpace B'] → [T2Space B'] → {S' : Type v} → {σ' : B' → S'} →
    (T' : MeshTower n σ') → (hT' : T'.IsClosedTower) →
    (P : ι → ImgPiece T') → (hP : ∀ i, (P i).IsGood) → (hLP : ImgPiece.LevelPartition P) →
    {R : Type v} → (ρ : B' → R) →
    (hρ : ∀ i v b', ρ b' = ρ ((P i).β.toFun v) →
      ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (hρ' : ∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) →
    (hpc₀ : ∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) →
    (refineTower T' hT' P hP hLP ρ hρ hρ' hpc hpc₀).IsClosedTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀ => by
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    exact ⟨MeshFamily.isClosedBundle_refineData _ _ _ _ _ _ _ hρ' hpc,
      IsClosedTower.pullback _ (isClosedTower_refineTower T'.2 hT'.2 _ _ hLP.2 _ _ _ _ _) _ _ _ _⟩

/-- **The maps of the pieces into the refined tower**: levelwise the image map of a piece into the
refined stage (`MeshFamily.toRefineHom`), read through the pullbacks; over the base, any
stratified map `β'` into `ρ` with the same underlying map as the base map of the piece. -/
def refineHom {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} → [TopologicalSpace B'] →
    [T2Space B'] → {S' : Type v} → {σ' : B' → S'} → (T' : MeshTower n σ') →
    (hT' : T'.IsClosedTower) → (P : ι → ImgPiece T') → (hP : ∀ i, (P i).IsGood) →
    (hLP : ImgPiece.LevelPartition P) → {R : Type v} → (ρ : B' → R) →
    (hρ : ∀ i v b', ρ b' = ρ ((P i).β.toFun v) →
      ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (hρ' : ∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) →
    (hpc₀ : ∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) → (i : ι) →
    (β' : StratMap (P i).σ₀ ρ) → (∀ v, β'.toFun v = (P i).β.toFun v) →
    (P i).T₀.Hom (refineTower T' hT' P hP hLP ρ hρ hρ' hpc hpc₀) β'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀, i, β', hβ' =>
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    ⟨MeshFamily.toRefineHom (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base hρ' hpc i β' hβ',
      Hom.toPullback (refineHom T'.2 hT'.2 (fun i => (P i).down) (fun i => (hP i).down) hLP.2
          (MeshFamily.refineLab (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
            (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
          (MeshFamily.refineLab_sat _ _ _ _ _ _ _ hρ' hpc)
          (MeshFamily.refineLab_comp _ _ _ _ _ _ _ hρ' hpc)
          (MeshFamily.isPreconnected_refineLab _ _ _ _ _ _ _ hρ' hpc hpc₀)
          (fun i => MeshFamily.isPreconnected_tot_preimage (hP i).closed.1.2 (hpc₀ i)) i
          (MeshFamily.refineStratMap (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
            (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base hρ' hpc i β'.lab)
          (fun _ => rfl))
        _ (MeshFamily.continuous_ofRefine _ _ _ _ _ _ _) id
        (MeshFamily.refineLab_ofRefine _ _ _ _ _ _ _) _ (fun _ => rfl)⟩

/-- **The maps of the pieces into the refined tower are levelwise injective.** -/
theorem isLevelInj_refineHom {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} →
    [TopologicalSpace B'] → [T2Space B'] → {S' : Type v} → {σ' : B' → S'} →
    (T' : MeshTower n σ') → (hT' : T'.IsClosedTower) → (P : ι → ImgPiece T') →
    (hP : ∀ i, (P i).IsGood) → (hLP : ImgPiece.LevelPartition P) → {R : Type v} → (ρ : B' → R) →
    (hρ : ∀ i v b', ρ b' = ρ ((P i).β.toFun v) →
      ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (hρ' : ∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) →
    (hpc₀ : ∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) → (i : ι) →
    (β' : StratMap (P i).σ₀ ρ) → (hβ' : ∀ v, β'.toFun v = (P i).β.toFun v) →
    (refineHom T' hT' P hP hLP ρ hρ hρ' hpc hpc₀ i β' hβ').IsLevelInj
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀, i, β', hβ' => by
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    exact ⟨(MeshFamily.isClosedEmbedding_toRefine (fun i => (P i).b.1) hT'.1
      (fun i => (hP i).closed.1) (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base
      i).injective,
      Hom.IsLevelInj.toPullback _ (isLevelInj_refineHom T'.2 hT'.2 _ _ hLP.2 _ _ _ _ _ i _ _)
        _ _ _ _ _ _⟩

end MeshTower

/-! ### The refined tower of a framed subdivision -/

variable {n : ℕ}

/-- The pieces `cellImgPiece` of a framed subdivision with levelwise injective cellwise maps are
good. -/
theorem isGood_cellImgPiece (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj) (y : Y.X) : (cellImgPiece Y X h y).IsGood :=
  ⟨isClosedTower_cellMsh _, inferInstanceAs (CompactSpace PUnit),
    inferInstanceAs (T2Space PUnit), hinj y, fun a b _ => Subsingleton.elim (α := PUnit) a b⟩

open Classical in
/-- **The refined tower of a framed subdivision** (DD's outline for Lemma 4.133): for a framed
subdivision `F : CStr Y → CStr X` of a flat `X` with levelwise injective cellwise maps of meshes
`h y : cellMsh (Y^{≥ y}) → cellMsh X`, the refinement of `cellMsh X` along the pieces
`cellImgPiece Y X h` (`MeshTower.refineTower` over the point). -/
def subdivTower (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) : NMesh n :=
  have : Finite Y.X := inferInstance
  MeshTower.refineTower (cellMsh X) (isClosedTower_cellMsh X) (cellImgPiece Y X h)
    (isGood_cellImgPiece Y X h hinj) (levelPartition_cellImgPiece Y X F h hinj htop) pointStrat
    (fun _ _ b' _ => ⟨b', rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ => Set.subsingleton_of_subsingleton.isPreconnected)
    (fun _ _ => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim (α := PUnit) a b)

open Classical in
/-- **The refined tower of a framed subdivision is a closed `n`-mesh.** -/
theorem isClosedTower_subdivTower (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) :
    (subdivTower Y X F h hinj htop).IsClosedTower :=
  MeshTower.isClosedTower_refineTower _ _ _ _ _ _ _ _ _ _

open Classical in
/-- **The cellwise maps into the refined tower of a framed subdivision**: the cell mesh of each
closed cell `Y^{≥ y}` maps into `subdivTower` (`MeshTower.refineHom`). -/
def subdivHom (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X) :
    (cellMsh (Y.flSubcell y)).Hom (subdivTower Y X F h hinj htop) (StratMap.id pointStrat) :=
  MeshTower.refineHom (cellMsh X) (isClosedTower_cellMsh X) (cellImgPiece Y X h)
    (isGood_cellImgPiece Y X h hinj) (levelPartition_cellImgPiece Y X F h hinj htop) pointStrat
    (fun _ _ b' _ => ⟨b', rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ => Set.subsingleton_of_subsingleton.isPreconnected)
    (fun _ _ => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim (α := PUnit) a b)
    y (StratMap.id pointStrat) fun _ => rfl

open Classical in
/-- **The cellwise maps into the refined tower are levelwise injective.** -/
theorem isLevelInj_subdivHom (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X) :
    (subdivHom Y X F h hinj htop y).IsLevelInj :=
  MeshTower.isLevelInj_refineHom (cellMsh X) (isClosedTower_cellMsh X) (cellImgPiece Y X h)
    (isGood_cellImgPiece Y X h hinj) (levelPartition_cellImgPiece Y X F h hinj htop) pointStrat
    (fun _ _ b' _ => ⟨b', rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ => Set.subsingleton_of_subsingleton.isPreconnected)
    (fun _ _ => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim (α := PUnit) a b)
    y _ _

end FCT.Mesh
