module

public import FCT.Realization.MeshSubdiv
public import FCT.Realization.HomCrsDegFaith
public import FCT.Realization.MapGen
public import FCT.Realization.CrsMshGen
public import FCT.Realization.FullTower

/-!
# Fullness of `ETrs` on mesh coarsenings and mesh degeneracies, and the mixed case

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Rmk 4.101 with Prop 4.99 and
Prop 4.82: the fibres of the entrance path truss functor on mesh coarsenings and on mesh
degeneracies (Term 4.59) over truss coarsenings and truss degeneracies are nonempty, so with the
contractions of FCT/Realization/HomCrsDegFaith.lean these spaces are homotopy equivalent, through
`ETrs`, to discrete sets of truss maps.

* **`NMesh.exists_isCoarsening_etrs_of_regEndsMono`**: for `n`-meshes with singular limits whose
  entrance path trusses have monotone regular ends below the top, every endpoint-preserving
  coarsening of the entrance path trusses is the entrance path truss map of a mesh coarsening
  (F7's `CrsMshGenAux`, conjugated by the isomorphisms of conservativity). In particular for open
  `n`-meshes (**`NMesh.exists_isCoarsening_etrs_open`**) and for all `n`-meshes with singular
  limits, `n ≤ 2` (**`NMesh.exists_isCoarsening_etrs_of_le_two`**).
* `MeshFamily.Hom.fibSurj_of_ends`, `MeshFamily.Hom.exists_eq_of_odd`,
  `MeshFamily.Hom.fibSurj_of_entrMap`: into closed fibres, a map whose entrance path truss map is
  surjective on fibres is surjective on fibres (its image of a fibre contains both ends, and fibres
  are intervals). So **`MeshTower.Hom.isDegeneracy_iff_etrs`**: between closed mesh towers, a map
  is a mesh degeneracy exactly when its entrance path truss map is a truss degeneracy, and
  **`NMesh.exists_isDegeneracy_etrs`**: every degeneracy of the entrance path trusses of closed
  `n`-meshes is the entrance path truss map of a mesh degeneracy.
* Open coarsenings: **`NMesh.contractibleSpace_crsMshFib_open_full`** (nonempty and contractible
  fibres), **`NMesh.etrsCrsMshMapOpen_homotopyEquiv`**, **`NMesh.zerothHomotopyCrsOpenEquiv`**,
  **`NMesh.subsingleton_homotopyGroup_crs_open`**, bundled as **`meshCrsWeakEquivOpen`**.
* Closed degeneracies: **`NMesh.contractibleSpace_degMshFib_full`**,
  **`NMesh.etrsDegMshMap_homotopyEquiv`**, **`NMesh.zerothHomotopyDegEquiv`**,
  **`NMesh.subsingleton_homotopyGroup_deg`**, bundled as **`meshDegWeakEquivClosed`**.
* Mixed `n`-meshes (neither closed nor open), with singular limits and entrance path trusses with
  monotone regular ends below the top (automatic for `n ≤ 2`), **when the stage totals of the
  source are locally compact** (`MeshTower.HasLCTotals`):
  **`NMesh.contractibleSpace_homFib_mixed`** and **`NMesh.contractibleSpace_regFib_mixed`** (the
  fibres of `ETrs` on all maps, and on regular maps over regular truss maps, are nonempty and
  contractible), `NMesh.contractibleSpace_homFib_of_le_two`, and
  **`NMesh.contractibleSpace_degMshFib_mixed`** (nonempty fibres on mesh degeneracies are
  contractible).

**Hypotheses and gaps.**
* The local compactness of the stage totals is an added hypothesis in the mixed case. It is what
  makes a continuous family of maps jointly continuous; open towers over locally compact bases have
  it, but mixed towers need not (FCT/Realization/NotLocallyCompact.lean: a mixed 2-mesh whose top
  total space is not locally compact). It holds when every stage of the source, the top
  included, has monotone open ends, in particular for all 1-meshes
  (FCT/Realization/LCTotals.lean, `MeshTower.hasLCTotals_of_allRegEndsMono`).
* Mixed `n`-meshes: the hom spaces of all maps and of regular maps are not homotopy equivalent to
  discrete sets of truss maps, since `ETrs` on them is not locally constant (counterexamples in
  FCT/Realization/HomRigidMixed.lean, formalized in FCT/Realization/HomRigidCex.lean; it is only
  continuous into the specialization topology, Prop 4.80). HomRigidMixed.lean packages the rigid
  classes instead: singular maps with regular open ends, regular maps with singular closed ends,
  and balanced maps (mesh degeneracies of mixed meshes are packaged in DegMshGen.lean). Weak
  faithfulness on mesh coarsenings of mixed meshes is in FCT/Realization/HomCrsMixed.lean: out of
  any mesh bundle tower, over a homeomorphism of bases, a map bijective on fibres is a
  homeomorphism (`MeshTower.Hom.isCoarsening_of_isFibBij_bundle`).
* Fullness on degeneracies of open and mixed meshes is in FCT/Realization/DegMshGen.lean. Out of
  open fibres
  a map whose entrance path truss map is surjective on fibres need not be surjective on fibres
  (`x ↦ x / 2` on `(0, 1)` with no cuts), and the realization of truss maps (`CMshGenAux.map`) is
  not, since it factors through the retraction of the completed stages; there the degeneracy is
  completed, sending new ends to new ends, before it is realized.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss FCT.Geometry CategoryTheory

universe u v w

/-- Truss degeneracies are singular. -/
theorem FCT.Truss.Tower.Hom.IsDegeneracy.isSingular : {n : ℕ} → {B B' : PartOrd.{u}} →
    {T : Tower n B} → {T' : Tower n B'} → {α : B →o B'} → {c : T.Hom T' α} → c.IsDegeneracy →
    c.IsSingular
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, _⟩, ⟨hc, hh⟩ =>
    ⟨(Bundle.HomOver.isSingular_iff_fib c).2 fun x ↦ (hc x).1,
      FCT.Truss.Tower.Hom.IsDegeneracy.isSingular hh⟩

namespace FCT.Mesh

/-! ### Surjectivity on fibres into closed fibres -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f : StratMap σ σ'}

/-- **Into closed fibres, a map whose image of every fibre contains both ends is surjective on
fibres** (intermediate value theorem on the interval between the two preimages). -/
lemma Hom.fibSurj_of_ends (c : Hom F F' f)
    (hlo : ∀ b, ∃ p : F.total, p.1.1 = b ∧ (c.toFun p).1.2 = F'.lo (f.toFun b))
    (hhi : ∀ b, ∃ p : F.total, p.1.1 = b ∧ (c.toFun p).1.2 = F'.hi (f.toFun b)) :
    c.FibSurj := by
  intro b q hq
  obtain ⟨p₁, hp₁, hpq₁⟩ := hlo b
  obtain ⟨p₂, hp₂, hpq₂⟩ := hhi b
  set a := min p₁.1.2 p₂.1.2
  set a' := max p₁.1.2 p₂.1.2
  have hy₁ : p₁.1.2 ∈ F.supp b := hp₁ ▸ p₁.2
  have hy₂ : p₂.1.2 ∈ F.supp b := hp₂ ▸ p₂.2
  have hmem : ∀ y ∈ Icc a a', y ∈ F.supp b := fun y hy ↦ by
    rcases le_total p₁.1.2 p₂.1.2 with h | h
    · exact mem_supp_of_between hy₁ hy₂ ((min_eq_left h).symm ▸ hy.1)
        ((max_eq_right h).symm ▸ hy.2)
    · exact mem_supp_of_between hy₂ hy₁ ((min_eq_right h).symm ▸ hy.1)
        ((max_eq_left h).symm ▸ hy.2)
  let e : Icc a a' → F.total := fun y ↦ ⟨(b, y.1), hmem y.1 y.2⟩
  have he : Continuous e :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  let φ : Icc a a' → ℝ := fun y ↦ (c.toFun (e y)).1.2
  have hφ : Continuous φ :=
    continuous_snd.comp (continuous_subtypeVal.comp (c.continuous.comp he))
  have : PreconnectedSpace (Icc a a') := Subtype.preconnectedSpace isPreconnected_Icc
  let y₁ : Icc a a' := ⟨p₁.1.2, min_le_left _ _, le_max_left _ _⟩
  let y₂ : Icc a a' := ⟨p₂.1.2, min_le_right _ _, le_max_right _ _⟩
  have e₁ : e y₁ = p₁ := Subtype.ext (Prod.ext hp₁.symm rfl)
  have e₂ : e y₂ = p₂ := Subtype.ext (Prod.ext hp₂.symm rfl)
  have hqm : q.1.2 ∈ Icc (φ y₁) (φ y₂) := by
    change q.1.2 ∈ Icc (c.toFun (e y₁)).1.2 (c.toFun (e y₂)).1.2
    rw [e₁, e₂, hpq₁, hpq₂, ← hq]
    exact ⟨F'.lo_le_of_mem q.2, F'.le_hi_of_mem q.2⟩
  obtain ⟨y, hy⟩ := intermediate_value_univ _ _ hφ hqm
  refine ⟨e y, rfl, Subtype.ext (Prod.ext ?_ hy)⟩
  rw [c.fst, hq]

variable [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')]
  (c : Hom F F' f) (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle)

include hF hF' in
/-- **A cut over `f b` is the image of a point over `b`** when the entrance path truss map is
surjective on fibres: its sheet is the image of a sheet over the stratum of `b`, and over `f b`
that sheet is the single point. -/
lemma Hom.exists_eq_of_odd (hs : ∀ x, Function.Surjective ((c.entrMap hF hF').fib x).toFun)
    (b : B) (q : F'.total) (hq : q.1.1 = f.toFun b)
    (hodd : F'.height q.1.1 q.1.2 % 2 = 1) :
    ∃ p : F.total, p.1.1 = b ∧ c.toFun p = q := by
  let x : FPos σ := ⟨σ b, b, rfl⟩
  have hfb : σ' (f.toFun b) = (f.fpos x).1 := by rw [f.comm]; rfl
  let t : F'.Fib (f.fpos x) := ⟨⟨F'.tot q, ⟨q, rfl⟩⟩, Subtype.ext (by
    change σ' q.1.1 = _
    rw [hq, hfb])⟩
  obtain ⟨s, hst⟩ := hs x t
  obtain ⟨y, hy, he⟩ := exists_height (F := F) b (k := ht s) (ht_mem s).1 (ht_mem s).2
  set p : F.total := ⟨(b, y), hy⟩
  have hps : F.tot p = s.1.1 := by rw [Fib.eq s]; exact Prod.ext rfl he
  have hlab : F'.tot (c.toFun p) = F'.tot q := by
    rw [tot_toFun, hps]
    exact congrArg (fun r : F'.Fib (f.fpos x) ↦ r.1.1) hst
  have hb : (c.toFun p).1.1 = q.1.1 := by rw [c.fst, hq]
  refine ⟨p, rfl, Subtype.ext (Prod.ext hb ?_)⟩
  have hh : F'.height q.1.1 (c.toFun p).1.2 = F'.height q.1.1 q.1.2 := by
    have := congrArg Prod.snd hlab
    change F'.height (c.toFun p).1.1 (c.toFun p).1.2 = F'.height q.1.1 q.1.2 at this
    rwa [hb] at this
  exact F'.eq_of_height_eq_odd hh (by rw [hh]; exact hodd)

include hF hF' in
/-- **Into a closed family, a map whose entrance path truss map is surjective on fibres is
surjective on fibres.** -/
lemma Hom.fibSurj_of_entrMap (hcl : ∀ b, F'.loClosed (σ' b) ∧ F'.hiClosed (σ' b))
    (hs : ∀ x, Function.Surjective ((c.entrMap hF hF').fib x).toFun) : c.FibSurj := by
  refine c.fibSurj_of_ends (fun b ↦ ?_) (fun b ↦ ?_)
  · have hl := (hcl (f.toFun b)).1
    obtain ⟨hpos, hcut⟩ := F'.lo_cut (f.toFun b) hl
    have hm : F'.lo (f.toFun b) ∈ F'.supp (f.toFun b) :=
      ⟨Or.inr ⟨hl, rfl⟩, by
        rcases eq_or_lt_of_le (F'.lo_le_hi (f.toFun b)) with h | h
        · exact Or.inr ⟨(F'.closed_of_eq _ h).2, h⟩
        · exact Or.inl h⟩
    have h1 : F'.height (f.toFun b) (F'.lo (f.toFun b)) = 2 * 0 + 1 :=
      (F'.height_eq_odd_iff (i := 0)).2 ⟨hpos, hcut.symm⟩
    obtain ⟨p, hp, hpq⟩ := c.exists_eq_of_odd hF hF' hs b ⟨(f.toFun b, _), hm⟩ rfl
      (by change F'.height (f.toFun b) _ % 2 = 1; rw [h1])
    exact ⟨p, hp, by rw [hpq]⟩
  · have hl := (hcl (f.toFun b)).2
    obtain ⟨hpos, hcut⟩ := F'.hi_cut (f.toFun b) hl
    have hm : F'.hi (f.toFun b) ∈ F'.supp (f.toFun b) :=
      ⟨by
        rcases eq_or_lt_of_le (F'.lo_le_hi (f.toFun b)) with h | h
        · exact Or.inr ⟨(F'.closed_of_eq _ h).1, h.symm⟩
        · exact Or.inl h, Or.inr ⟨hl, rfl⟩⟩
    have h1 : F'.height (f.toFun b) (F'.hi (f.toFun b)) =
        2 * (F'.ncut (σ' (f.toFun b)) - 1) + 1 :=
      (F'.height_eq_odd_iff (i := F'.ncut (σ' (f.toFun b)) - 1)).2 ⟨by omega, hcut.symm⟩
    obtain ⟨p, hp, hpq⟩ := c.exists_eq_of_odd hF hF' hs b ⟨(f.toFun b, _), hm⟩ rfl
      (by change F'.height (f.toFun b) _ % 2 = 1; rw [h1]; omega)
    exact ⟨p, hp, by rw [hpq]⟩

end MeshFamily

/-! ### Mesh degeneracies between closed mesh towers -/

namespace MeshTower

/-- **Between closed mesh towers, a map is a mesh degeneracy exactly when its entrance path truss
map is a truss degeneracy.** -/
theorem Hom.isDegeneracy_iff_etrs : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → (hT : T.IsClosedTower) →
    (hT' : T'.IsClosedTower) → {f : StratMap σ σ'} → (h : T.Hom T' f) →
    ((ETrsGen.map (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') h).IsDegeneracy ↔ h.IsDegeneracy)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩ => by
    have hE := MeshFamily.isEntrBundle_of_isClosedBundle hF
    have hE' := MeshFamily.isEntrBundle_of_isClosedBundle hF'
    change ((∀ x, ((c.entrMap hE hE').fib x).IsSingular ∧
        Function.Surjective ((c.entrMap hE hE').fib x).toFun ∧
        ((c.entrMap hE hE').fib x).SameEnds) ∧ _) ↔ c.IsDegeneracy ∧ _
    refine and_congr ⟨fun hd ↦ ⟨?_, ?_, c.sameEnds_of_closed hF.2 hF'.2⟩,
      fun hd x ↦ c.entrMap_fib_isDegeneracy hE hE' hd x⟩ (Hom.isDegeneracy_iff_etrs hT hT' h)
    · exact (c.isSingular_entrMap_iff hE hE').1
        ((Bundle.HomOver.isSingular_iff_fib _).2 fun x ↦ (hd x).1)
    · exact c.fibSurj_of_entrMap hE hE' hF'.2 fun x ↦ (hd x).2.1

end MeshTower

/-! ### Fullness -/

namespace NMesh

variable {n : ℕ}

/-- **Every degeneracy of the entrance path trusses of two closed `n`-meshes is the entrance path
truss map of a mesh degeneracy**: by fullness on singular maps (`etrsFullClosed`), since between
closed meshes a map is a mesh degeneracy when its entrance path truss map is a truss degeneracy. -/
theorem exists_isDegeneracy_etrs (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsDegeneracy ∧ ETrsGen.map _ _ h = c := by
  have hs : c.IsSingular := Tower.Hom.IsDegeneracy.isSingular hc
  obtain ⟨h, rfl⟩ := etrsFullClosed n M M' hM hM' c hs
  exact ⟨h, (MeshTower.Hom.isDegeneracy_iff_etrs hM hM' h).1 hc, rfl⟩

/-- The partial cellular model of the point by its entrance path poset is compatible with the
identity, as a homeomorphism. -/
lemma _root_.FCT.Mesh.PCellModel.crsCompat_fposPointModel :
    fposPointModel.{0, 0}.toPCell.CrsCompat fposPointModel.{0, 0}.toPCell
      (CrsMap.refl pointStrat) OrderHom.id where
  leastVertex_apply _ := rfl
  lab_ι _ _ := rfl

/-- **Fullness of `ETrs` on coarsenings, for `n`-meshes with monotone regular ends**: for
`n`-meshes with singular limits whose entrance path trusses have monotone regular ends below the
top, every endpoint-preserving coarsening of the entrance path trusses is the entrance path truss
map of a mesh coarsening, namely F7's mesh coarsening `CrsMshGenAux` between the classifying
meshes, conjugated by the isomorphisms of conservativity (DD Constr 4.125 with Prop 4.83). -/
theorem exists_isCoarsening_etrs_of_regEndsMono (M M' : NMesh n) (hM : M.IsBundleTower)
    (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
    (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsCoarsening) (hep : c.IsEndPres) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsCoarsening ∧ ETrsGen.map _ _ h = c := by
  let hΦ := MeshTower.hasEntrBundles_of_isBundleTower M hM hL
  let hΦ' := MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL'
  let U := ETrsGen M hΦ
  let U' := ETrsGen M' hΦ'
  let N := fposPointModel.{0, 0}.toPCell
  obtain ⟨a, a', ha, ha', na, -⟩ := exists_iso_CMshGenAux M hM hL hΦ U hU OrderHom.id OrderHom.id
    (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl U).cast (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _))
    (hasEntrBundles_CMshGenAux U _ _ _ N)
  obtain ⟨b, b', hb, hb', -, nb'⟩ := exists_iso_CMshGenAux M' hM' hL' hΦ' U' hU' OrderHom.id
    OrderHom.id (fun _ ↦ rfl) (fun _ ↦ isLowerSet_range_id) N (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl U').cast (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _))
    (hasEntrBundles_CMshGenAux U' _ _ _ N)
  let g := CrsMshGenAux c hc hep hU' (i := OrderHom.id) (r := OrderHom.id) (fun _ ↦ rfl)
    (i' := OrderHom.id) (r' := OrderHom.id) (fun _ ↦ rfl) (β := OrderHom.id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun y _ ↦ ⟨y, rfl⟩) (fun _ ↦ isLowerSet_range_id) (M := N) (M' := N)
    PCellModel.crsCompat_fposPointModel
  refine ⟨a.comp (g.comp b'), ?_, ?_⟩
  · exact (MeshTower.Hom.isCoarsening_of_inv a a' ha ha').comp
      ((isCoarsening_CrsMshGenAux c hc hep hU' (i := OrderHom.id) (r := OrderHom.id)
        (fun _ ↦ rfl) (i' := OrderHom.id) (r' := OrderHom.id) (fun _ ↦ rfl) (β := OrderHom.id)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun y _ ↦ ⟨y, rfl⟩) (fun _ ↦ isLowerSet_range_id)
        PCellModel.crsCompat_fposPointModel).comp
        (MeshTower.Hom.isCoarsening_of_inv b' b hb' hb))
  have hnat := na.comp ((isNatSq_etrsCrsMshGenAux c hc hep hU' (i := OrderHom.id)
    (r := OrderHom.id) (fun _ ↦ rfl) (i' := OrderHom.id) (r' := OrderHom.id) (fun _ ↦ rfl)
    (β := OrderHom.id) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun y _ ↦ ⟨y, rfl⟩)
    (fun _ ↦ isLowerSet_range_id) PCellModel.crsCompat_fposPointModel
    (hasEntrBundles_CMshGenAux U _ _ _ N) (hasEntrBundles_CMshGenAux U' _ _ _ N)).comp nb')
  have hE := Tower.Hom.IsNatSq.eqv_of_refl
    (Tower.Hom.IsNatSq.of_cast_right _ (Tower.Hom.IsNatSq.of_cast_left _ hnat))
  rw [Tower.Hom.id_comp, Tower.Hom.comp_id] at hE
  have e₁ : ETrsGen.map hΦ hΦ' (a.comp (g.comp b')) =
      (ETrsGen.map hΦ (hasEntrBundles_CMshGenAux U _ _ _ N) a).comp
        ((ETrsGen.map _ (hasEntrBundles_CMshGenAux U' _ _ _ N) g).comp
          (ETrsGen.map _ hΦ' b')) :=
    (ETrsGen.map_comp hΦ (hasEntrBundles_CMshGenAux U _ _ _ N) hΦ' a (g.comp b')).trans
      (congrArg _ (ETrsGen.map_comp _ (hasEntrBundles_CMshGenAux U' _ _ _ N) hΦ' g b'))
  rw [← e₁] at hE
  exact Tower.Hom.eq_of_eqv _ _ hE

/-- **Fullness of `ETrs` on coarsenings of open `n`-meshes**: every endpoint-preserving coarsening
of the entrance path trusses of open `n`-meshes with singular limits is the entrance path truss map
of a mesh coarsening. -/
theorem exists_isCoarsening_etrs_open (M M' : NMesh n) (hM : M.IsOpenTower)
    (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hc : c.IsCoarsening) (hep : c.IsEndPres) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsCoarsening ∧ ETrsGen.map _ _ h = c :=
  exists_isCoarsening_etrs_of_regEndsMono M M' (MeshTower.isBundleTower_of_isOpenTower hM)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL hL'
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen M hM _))
    (Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen M' hM' _)) c hc hep

/-- **Fullness of `ETrs` on coarsenings of `n`-meshes, `n ≤ 2`**, of any end types with singular
limits. -/
theorem exists_isCoarsening_etrs_of_le_two (hn : n ≤ 2) (M M' : NMesh n)
    (hM : M.IsBundleTower) (hM' : M'.IsBundleTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsCoarsening) (hep : c.IsEndPres) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsCoarsening ∧ ETrsGen.map _ _ h = c :=
  exists_isCoarsening_etrs_of_regEndsMono M M' hM hM' hL hL' (Tower.regEndsMono_of_le_two _ hn)
    (Tower.regEndsMono_of_le_two _ hn) c hc hep

/-! ### Mesh coarsenings of open `n`-meshes -/

/-- **Weak faithfulness and fullness on mesh coarsenings of open `n`-meshes** (DD Rmk 4.101, open
case): over every endpoint-preserving coarsening of entrance path trusses the fibre of `ETrs` on
mesh coarsenings is nonempty and contractible. -/
theorem contractibleSpace_crsMshFib_open_full (M M' : NMesh n) (hM : M.IsOpenTower)
    (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id)
    (hc : c.IsCoarsening) (hep : c.IsEndPres) :
    (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isCoarsening_etrs_open M M' hM hM' hL hL' c hc hep
  have hne : (MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsCrsMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_crsMshFib_open M M' hM hM' hL hL' c hne⟩

section CrsOpen

variable (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
  (hL' : M'.HasSingularLimits)

/-- The endpoint-preserving coarsenings of the entrance path trusses of two open `n`-meshes with
singular limits, as a discrete space. -/
def CrsTrussHomOpen : Type :=
  {c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
    (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id //
      c.IsCoarsening ∧ c.IsEndPres}

instance : TopologicalSpace (CrsTrussHomOpen M M' hM hM' hL hL') := ⊥

instance : DiscreteTopology (CrsTrussHomOpen M M' hM hM' hL hL') := ⟨rfl⟩

/-- The entrance path truss functor on mesh coarsenings of open `n`-meshes, into the discrete space
of truss coarsenings; continuous by DD Prop 4.82 (`isLocallyConstant_etrsCrsMsh`). -/
def etrsCrsMshMapOpen :
    C(MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat), CrsTrussHomOpen M M' hM hM' hL hL') where
  toFun e := ⟨MeshTower.etrsCrsMsh _ _ e, MeshTower.etrsCrsMsh_isEPC _ _ (fun _ _ h ↦ h) e⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsCrsMsh
      (MeshTower.hasEntrBundles_of_isOpenTower hM hL)
      (MeshTower.hasEntrBundles_of_isOpenTower hM' hL') (f := StratMap.id pointStrat)
      (fun _ _ h ↦ h)).isOpen_fiber b.1 using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsCrsMshMapOpen (d : CrsTrussHomOpen M M' hM hM' hL hL') :
    etrsCrsMshMapOpen M M' hM hM' hL hL' ⁻¹' {d} =
      MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **The space of mesh coarsenings of open `n`-meshes with singular limits is homotopy
equivalent, through `ETrs`, to the discrete set of endpoint-preserving coarsenings of their
entrance path trusses** (DD Rmk 4.101 and Prop 4.82, open case). -/
theorem etrsCrsMshMapOpen_homotopyEquiv : ∃ g : C(CrsTrussHomOpen M M' hM hM' hL hL',
      MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsCrsMshMapOpen M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
      ((etrsCrsMshMapOpen M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_crsMshFib_open_full M M' hM hM' hL hL' d.1 d.2.1 d.2.2).2
    exact (Homeomorph.setCongr (preimage_etrsCrsMshMapOpen M M' hM hM' hL hL' d)).contractibleSpace

/-- **The path components of the space of mesh coarsenings of open `n`-meshes with singular
limits are the endpoint-preserving coarsenings of their entrance path trusses.** -/
def zerothHomotopyCrsOpenEquiv :
    ZerothHomotopy (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) ≃
      CrsTrussHomOpen M M' hM hM' hL hL' :=
  zerothHomotopyEquivOfFibres (etrsCrsMshMapOpen M M' hM hM' hL hL')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ := contractibleSpace_crsMshFib_open_full M M' hM hM' hL hL' d.1 d.2.1
        d.2.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_crsMshFib_open_full M M' hM hM' hL hL' _
        (etrsCrsMshMapOpen M M' hM hM' hL hL' b).2.1
        (etrsCrsMshMapOpen M M' hM hM' hL hL' b).2.2).2
      have ha : a ∈ MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _
          (etrsCrsMshMapOpen M M' hM hM' hL hL' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.CrsMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyCrsOpenEquiv_mk
    (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyCrsOpenEquiv M M' hM hM' hL hL' (ZerothHomotopy.mk e) =
      etrsCrsMshMapOpen M M' hM hM' hL hL' e := rfl

include hM hM' hL hL' in
/-- **All homotopy groups of the space of mesh coarsenings of open `n`-meshes with singular limits
vanish**, at every base point and in every positive dimension. -/
theorem subsingleton_homotopyGroup_crs_open (N : Type w) [Nonempty N]
    (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.CrsMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsCrsMsh (MeshTower.hasEntrBundles_of_isOpenTower hM hL)
        (MeshTower.hasEntrBundles_of_isOpenTower hM' hL') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_crsMshFib_open hM (M.hasPCells hM hL)
    (MeshTower.isBundleTower_of_isOpenTower hM') hL' _ _ (Homeomorph.refl _) (fun _ ↦ rfl) _
    ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsCrsMshMapOpen M M' hM hM' hL hL').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

end CrsOpen

/-! ### Mesh degeneracies of closed `n`-meshes -/

/-- **Weak faithfulness and fullness on mesh degeneracies of closed `n`-meshes** (DD Rmk 4.101 for
degeneracies): over every degeneracy of entrance path trusses the fibre of `ETrs` on mesh
degeneracies is nonempty and contractible. -/
theorem contractibleSpace_degMshFib_full (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsDegeneracy) :
    (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isDegeneracy_etrs M M' hM hM' c hc
  have hne : (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsDegMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_degMshFib M M' hM hM' c hne⟩

section Deg

variable (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)

/-- The degeneracies of the entrance path trusses of two closed `n`-meshes, as a discrete
space. -/
def DegTrussHom : Type :=
  {c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
    (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id // c.IsDegeneracy}

instance : TopologicalSpace (DegTrussHom M M' hM hM') := ⊥

instance : DiscreteTopology (DegTrussHom M M' hM hM') := ⟨rfl⟩

/-- The entrance path truss functor on mesh degeneracies of closed `n`-meshes, into the discrete
space of truss degeneracies; continuous by DD Prop 4.82 (`isLocallyConstant_etrsDegMsh`). -/
def etrsDegMshMap :
    C(MeshTower.DegMshHomSp M M' (StratMap.id pointStrat), DegTrussHom M M' hM hM') where
  toFun e := ⟨MeshTower.etrsDegMsh _ _ e, MeshTower.etrsDegMsh_isDegeneracy _ _ e⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsDegMsh (M.hasEntrBundles_of_isClosedTower hM)
      (M'.hasEntrBundles_of_isClosedTower hM') (f := StratMap.id pointStrat)).isOpen_fiber b.1
      using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsDegMshMap (d : DegTrussHom M M' hM hM') :
    etrsDegMshMap M M' hM hM' ⁻¹' {d} =
      MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **The space of mesh degeneracies of closed `n`-meshes is homotopy equivalent, through `ETrs`,
to the discrete set of degeneracies of their entrance path trusses** (DD Rmk 4.101 and
Prop 4.82). -/
theorem etrsDegMshMap_homotopyEquiv : ∃ g : C(DegTrussHom M M' hM hM',
      MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsDegMshMap M M' hM hM')).Homotopic (ContinuousMap.id _) ∧
      ((etrsDegMshMap M M' hM hM').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_degMshFib_full M M' hM hM' d.1 d.2).2
    exact (Homeomorph.setCongr (preimage_etrsDegMshMap M M' hM hM' d)).contractibleSpace

/-- **The path components of the space of mesh degeneracies of closed `n`-meshes are the
degeneracies of their entrance path trusses.** -/
def zerothHomotopyDegEquiv :
    ZerothHomotopy (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) ≃
      DegTrussHom M M' hM hM' :=
  zerothHomotopyEquivOfFibres (etrsDegMshMap M M' hM hM')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ := contractibleSpace_degMshFib_full M M' hM hM' d.1 d.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_degMshFib_full M M' hM hM' _
        (etrsDegMshMap M M' hM hM' b).2).2
      have ha : a ∈ MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _
          (etrsDegMshMap M M' hM hM' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.DegMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyDegEquiv_mk
    (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyDegEquiv M M' hM hM' (ZerothHomotopy.mk e) = etrsDegMshMap M M' hM hM' e := rfl

include hM hM' in
/-- **All homotopy groups of the space of mesh degeneracies of closed `n`-meshes vanish**, at every
base point and in every positive dimension. -/
theorem subsingleton_homotopyGroup_deg (N : Type w) [Nonempty N]
    (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton (HomotopyGroup N (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsDegMsh (M.hasEntrBundles_of_isClosedTower hM)
        (M'.hasEntrBundles_of_isClosedTower hM') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_degMshFib hM hM' (M.hasCells hM) _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsDegMshMap M M' hM hM').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

end Deg

/-! ### Mixed `n`-meshes -/

section Mixed

variable (M M' : NMesh n) (hM : M.IsBundleTower) (hM' : M'.IsBundleTower)
  (hL : M.HasSingularLimits) (hL' : M'.HasSingularLimits)
  (hU : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).RegEndsMono)
  (hU' : (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')).RegEndsMono)

include hU hU' in
/-- **Weak faithfulness and fullness of `ETrs` for mixed `n`-meshes** (DD Prop 4.99 via
Prop 4.102, with the fullness of `etrsFull_of_regEndsMono`): for `n`-meshes with singular limits
whose entrance path trusses have monotone regular ends below the top, when the stage totals of the
source are locally compact, the fibre of `ETrs` on all maps over every map of entrance path trusses
is nonempty and contractible. -/
theorem contractibleSpace_homFib_mixed (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, he⟩ := etrsFull_of_regEndsMono M M' hM hM' hL hL' hU hU' c
  have hne : (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, rfl⟩, (MeshTower.etrsSp_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, MeshTower.contractibleSpace_homFib_lc hLC (M.hasPCells_of_regEndsMono hM hL hU) hM'
    hL' _ _ c hne⟩

include hU hU' in
/-- **Weak faithfulness and fullness of `ETrs` on regular maps of mixed `n`-meshes**: under the
hypotheses of `contractibleSpace_homFib_mixed`, the fibre of `ETrs` on regular maps over every
regular map of entrance path trusses is nonempty and contractible. -/
theorem contractibleSpace_regFib_mixed (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hc : c.IsRegular) :
    (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.RegFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, rfl⟩ := etrsFull_of_regEndsMono M M' hM hM' hL hL' hU hU' c
  have hne : (MeshTower.RegFib (f := StratMap.id pointStrat) _ _
      (ETrsGen.map (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)
        (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL') h)).Nonempty :=
    ⟨⟨h.data, h, (MeshTower.isRegular_map_iff _ _ h).1 hc, rfl⟩,
      MeshTower.etrsReg_eq _ _ _ h rfl⟩
  exact ⟨hne, MeshTower.contractibleSpace_regFib_lc hLC (M.hasPCells_of_regEndsMono hM hL hU) hM'
    hL' _ _ _ hne⟩

include hU in
/-- **Weak faithfulness on mesh degeneracies of mixed `n`-meshes** (DD Rmk 4.101 for
degeneracies): out of an `n`-mesh with singular limits whose entrance path truss has monotone
regular ends below the top and whose stage totals are locally compact, into an `n`-mesh with
singular limits, the nonempty fibres of `ETrs` on mesh degeneracies are contractible. -/
theorem contractibleSpace_degMshFib_mixed (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id)
    (hne : (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty) :
    ContractibleSpace (MeshTower.DegMshFib (f := StratMap.id pointStrat) _ _ c) :=
  MeshTower.contractibleSpace_degMshFib_lc hLC (M.hasPCells_of_regEndsMono hM hL hU) hM' hL' _ _ c
    hne

/-- **Weak faithfulness and fullness of `ETrs` for mixed `n`-meshes, `n ≤ 2`**: for `n`-meshes with
singular limits of any end types, when the stage totals of the source are locally compact, the
fibre of `ETrs` on all maps over every map of entrance path trusses is nonempty and
contractible. -/
theorem contractibleSpace_homFib_of_le_two (hn : n ≤ 2) (hLC : M.HasLCTotals)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isBundleTower M hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isBundleTower M' hM' hL')) OrderHom.id) :
    (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.HomFib (f := StratMap.id pointStrat) _ _ c) :=
  contractibleSpace_homFib_mixed M M' hM hM' hL hL' (Tower.regEndsMono_of_le_two _ hn)
    (Tower.regEndsMono_of_le_two _ hn) hLC c

end Mixed

end NMesh

/-- **`ETrs` on mesh coarsenings of open `n`-meshes is a weak equivalence onto truss
coarsenings**: for open `n`-meshes `M`, `M'` with singular limits, the map `ETrs` from the space of
mesh coarsenings `M → M'` to the discrete set of endpoint-preserving coarsenings of entrance path
trusses is a homotopy equivalence and a bijection on path components, and all homotopy groups of
positive dimension of the space of mesh coarsenings vanish. -/
def MeshCrsWeakEquivOpen (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    (∃ g : C(NMesh.CrsTrussHomOpen M M' hM hM' hL hL',
        MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsCrsMshMapOpen M M' hM hM' hL hL')).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsCrsMshMapOpen M M' hM hM' hL hL').comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.CrsTrussHomOpen M M' hM hM' hL hL',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsCrsMshMapOpen M M' hM hM' hL hL' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)),
      Subsingleton (HomotopyGroup N (MeshTower.CrsMshHomSp M M' (StratMap.id pointStrat)) e)

/-- `ETrs` on mesh coarsenings of open `n`-meshes is a weak equivalence onto truss coarsenings. -/
theorem meshCrsWeakEquivOpen (n : ℕ) : MeshCrsWeakEquivOpen n := fun M M' hM hM' hL hL' ↦
  ⟨NMesh.etrsCrsMshMapOpen_homotopyEquiv M M' hM hM' hL hL',
    ⟨NMesh.zerothHomotopyCrsOpenEquiv M M' hM hM' hL hL', fun _ ↦ rfl⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_crs_open M M' hM hM' hL hL' N e⟩

/-- **`ETrs` on mesh degeneracies of closed `n`-meshes is a weak equivalence onto truss
degeneracies**: for closed `n`-meshes `M`, `M'`, the map `ETrs` from the space of mesh
degeneracies `M → M'` to the discrete set of degeneracies of entrance path trusses is a homotopy
equivalence and a bijection on path components, and all homotopy groups of positive dimension of
the space of mesh degeneracies vanish. -/
def MeshDegWeakEquivClosed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower),
    (∃ g : C(NMesh.DegTrussHom M M' hM hM', MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsDegMshMap M M' hM hM')).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsDegMshMap M M' hM hM').comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.DegTrussHom M M' hM hM',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsDegMshMap M M' hM hM' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)),
      Subsingleton (HomotopyGroup N (MeshTower.DegMshHomSp M M' (StratMap.id pointStrat)) e)

/-- `ETrs` on mesh degeneracies of closed `n`-meshes is a weak equivalence onto truss
degeneracies. -/
theorem meshDegWeakEquivClosed (n : ℕ) : MeshDegWeakEquivClosed n := fun M M' hM hM' ↦
  ⟨NMesh.etrsDegMshMap_homotopyEquiv M M' hM hM',
    ⟨NMesh.zerothHomotopyDegEquiv M M' hM hM', fun _ ↦ rfl⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_deg M M' hM hM' N e⟩

end FCT.Mesh
