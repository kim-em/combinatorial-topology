module

public import FCT.Realization.FullTower
public import FCT.Truss.ZIter

/-!
# The weak equivalence of meshes and trusses, open case: statement and essential surjectivity

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Thm 4.69, open case, in its
1-categorical shadow, with regular maps (Def 2.16).

* `Bundle.HomOver.IsRegular`, `Tower.Hom.IsRegular`: maps not lowering dimensions.
* `MeshTower.isBundleTower_of_isOpenTower`, `MeshTower.hasEntrBundles_of_isOpenTower`: open towers with
  singular limits have entrance path trusses. An **open `n`-mesh** is here an open tower with singular
  limits (`MeshTower.HasSingularLimits`); see the remark below.
* `ETrsEssSurjOpen`, `ETrsConservOpen`, `ETrsFullOpen`, **`FCT.Mesh.MeshTrussEquivOpen`**: the
  statement.
* **`FCT.Mesh.isOpenTower_CMshGenAux`**: the classifying mesh of an open truss tower is open. The
  bottom and top of a completed fibre over an open fibre are new (`bot_stage_not_mem`).
* **`FCT.Mesh.etrsEssSurjOpen`**: `ETrs` is essentially surjective on open `n`-meshes.

The singular-limits hypothesis: `MeshFamily.IsBundle` alone admits a bundle over the circle whose
cut runs into an open end (`Tests.circ`, FCT/Mesh/Compact.lean), whose compactification is not a
bundle; DD's reduction of open bundles to closed ones by fibrewise compactification (after
Prop 4.86) needs it, and the entrance path truss of a
general bundle is only constructed under it (`MeshFamily.isEntrBundle_of_isOpenBundle`).
-/

@[expose] public section

noncomputable section

open Set FCT.Truss FCT.Truss.Bundle

/-! ### Regular maps of trusses -/

namespace FCT.Truss

universe u

/-- A map of 1-truss bundles is **regular** if it sends regular elements to regular elements,
that is, it does not lower dimensions (DD Def 2.16, fibrewise). -/
def Bundle.HomOver.IsRegular {E E' F F' : Type u} [PartialOrder E] [PartialOrder E']
    [PartialOrder F] [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}
    (c : p.HomOver p' a) : Prop :=
  ∀ e, p.dim e ≤ p'.dim (c.toFun e)

/-- A map of truss towers is **regular** if each of its levels is. -/
def Tower.Hom.IsRegular : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => c.IsRegular ∧ Tower.Hom.IsRegular h

end FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Open towers have entrance path trusses -/

namespace MeshTower

theorem isBundleTower_of_isOpenTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {T : MeshTower n σ} → T.IsOpenTower → T.IsBundleTower
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, _⟩, ⟨hF, hT⟩ => ⟨hF.1, isBundleTower_of_isOpenTower hT⟩

/-- Open towers with singular limits have entrance path trusses. -/
theorem hasEntrBundles_of_isOpenTower {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} [Fact (IsEntrAntisymm σ)] {T : MeshTower n σ} (hT : T.IsOpenTower)
    (hL : T.HasSingularLimits) : T.HasEntrBundles :=
  hasEntrBundles_of_isBundleTower T (isBundleTower_of_isOpenTower hT) hL

end MeshTower

/-! ### The statement -/

/-- **Essential surjectivity** of `ETrs` on open `n`-meshes: every open `n`-truss is the
entrance path truss of an open `n`-mesh with singular limits. -/
def ETrsEssSurjOpen (n : ℕ) : Prop :=
  ∀ T : Truss.Tower n (PartOrd.of PUnit.{1}), T.IsOpen →
    ∃ (M : NMesh n) (hM : M.IsOpenTower) (hL : M.HasSingularLimits),
      Nonempty (Tower.Iso (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)) T
        pointModel.{0, 0, 0}.fposIso)

/-- **Conservativity** of `ETrs` on open `n`-meshes (DD Prop 4.83 over the point, open
case): open `n`-meshes with isomorphic entrance path trusses are isomorphic. -/
def ETrsConservOpen (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits),
    Nonempty (Tower.Iso (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL))
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) (OrderIso.refl _)) →
    M.Isomorphic M'

/-- **Fullness** of `ETrs` on open `n`-meshes and regular maps: every regular map of the
entrance path trusses is the entrance path truss map of a map of meshes (the `π₀`-part of weak
faithfulness, DD §4.2.3). -/
def ETrsFullOpen (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsOpenTower) (hM' : M'.IsOpenTower) (hL : M.HasSingularLimits)
    (hL' : M'.HasSingularLimits)
    (c : (ETrsGen M (MeshTower.hasEntrBundles_of_isOpenTower hM hL)).Hom
      (ETrsGen M' (MeshTower.hasEntrBundles_of_isOpenTower hM' hL')) OrderHom.id), c.IsRegular →
    ∃ h : M.Hom M' (StratMap.id pointStrat), ETrsGen.map _ _ h = c

/-- **The weak equivalence of meshes and trusses, open case** (DD Thm 4.69), in its
`1`-categorical shadow. -/
def MeshTrussEquivOpen (n : ℕ) : Prop :=
  ETrsEssSurjOpen n ∧ ETrsConservOpen n ∧ ETrsFullOpen n

/-! ### Realizations of open towers are open -/

section Stage

variable {B E C : Type} [PartialOrder B] [PartialOrder E] [PartialOrder C] (p : Bundle B E)
  {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)

/-- Over an open fibre, the bottom of the completed fibre is new. -/
lemma bot_stage_not_mem {b : B} (hb : (p.fibre b).IsOpen) :
    MeshFamily.bot (p.stage r) (i b) ∉ range (p.stageIncl r i hri) := by
  rintro ⟨g, hg⟩
  have hpg : p.proj g = b := by
    have h1 : (p.stage r).proj (p.stageIncl r i hri g) = i (p.proj g) := rfl
    have h2 : (p.stage r).proj (MeshFamily.bot (p.stage r) (i b)) = i b :=
      ((p.stage r).fibre (i b)).fmin.2
    rw [hg] at h1
    have := congrArg r (h1.symm.trans h2)
    rwa [hri, hri] at this
  subst hpg
  have hd : (p.stage r).dim (MeshFamily.bot (p.stage r) (i (p.proj g))) = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (p.stage_fibre_isClosed _)).1
  rw [← hg, stage_dim_stageIncl, dim_mk (s := ⟨g, rfl⟩)] at hd
  obtain ⟨⟨a, hlt⟩, -⟩ := hb ⟨g, rfl⟩ hd
  have hle := (stage_fLE_stageIncl p hri (f := g) (g := a.1) a.2.symm).1 (by
    have h := ((p.stage r).fibre (i (p.proj g))).fmin_fLE
      ⟨p.stageIncl r i hri a.1, by rw [stage_proj_stageIncl, a.2]⟩
    have e : ((p.stage r).fibre (i (p.proj g))).fmin = ⟨p.stageIncl r i hri g, rfl⟩ :=
      Subtype.ext hg.symm
    rwa [e] at h)
  exact (p.fibre _).not_fLT_of_fLE hle hlt

/-- Over an open fibre, the top of the completed fibre is new. -/
lemma top_stage_not_mem {b : B} (hb : (p.fibre b).IsOpen) :
    MeshFamily.top (p.stage r) (i b) ∉ range (p.stageIncl r i hri) := by
  rintro ⟨g, hg⟩
  have hpg : p.proj g = b := by
    have h1 : (p.stage r).proj (p.stageIncl r i hri g) = i (p.proj g) := rfl
    have h2 : (p.stage r).proj (MeshFamily.top (p.stage r) (i b)) = i b :=
      ((p.stage r).fibre (i b)).fmax.2
    rw [hg] at h1
    have := congrArg r (h1.symm.trans h2)
    rwa [hri, hri] at this
  subst hpg
  have hd : (p.stage r).dim (MeshFamily.top (p.stage r) (i (p.proj g))) = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (p.stage_fibre_isClosed _)).2
  rw [← hg, stage_dim_stageIncl, dim_mk (s := ⟨g, rfl⟩)] at hd
  obtain ⟨-, ⟨a, hlt⟩⟩ := hb ⟨g, rfl⟩ hd
  have hle := (stage_fLE_stageIncl p hri (f := a.1) (g := g) a.2).1 (by
    have h := ((p.stage r).fibre (i (p.proj g))).fLE_fmax
      ⟨p.stageIncl r i hri a.1, by rw [stage_proj_stageIncl, a.2]⟩
    have e : ((p.stage r).fibre (i (p.proj g))).fmax = ⟨p.stageIncl r i hri g, rfl⟩ :=
      Subtype.ext hg.symm
    rw [e] at h
    exact (fibre_fLE_congr (p.stage r) (congrArg i a.2.symm) _ _).1 h)
  exact (p.fibre _).not_fLT_of_fLE ((fibre_fLE_congr p a.2 _ _).1 hle) hlt

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S} [Fintype C] [DecidableEq C]
  (M : PCellModel τ C (range i)) [Fintype (p.pullback r).CplTot]

/-- **The realization of an open stage is an open 1-mesh bundle.** -/
theorem isOpenBundle_stageMesh (hp : ∀ b, (p.fibre b).IsOpen) :
    (stageMesh p r hri M).IsOpenBundle := by
  refine ⟨isBundle_stageMesh p hri M, fun x ↦ ?_⟩
  obtain ⟨b, hb⟩ := M.leastVertex_mem x
  dsimp only [stageMesh, MeshFamily.genStage]
  rw [M.lift_label, M.lift_label, ← hb]
  exact ⟨bot_stage_not_mem p hri (hp b), top_stage_not_mem p hri (hp b)⟩

end Stage

/-- **The classifying mesh of an open truss tower is an open tower.** -/
theorem isOpenTower_CMshGenAux : {n : ℕ} → {B : PartOrd.{0}} → (T : Truss.Tower n B) →
    T.IsOpen → {C : Type} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : PCellModel τ C (range i)) →
    (CMshGenAux T i r hri M).IsOpenTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, t⟩, ⟨hp, ht⟩, _, _, _, _, i, r, hri, _, _, _, _, M =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    ⟨isOpenBundle_stageMesh p hri M hp, isOpenTower_CMshGenAux t ht (p.stageIncl r i hri)
      (p.stageRetr r) (stageRetr_stageIncl p hri) (stageModel p r hri M)⟩

theorem isOpenTower_CMshGen {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) (hT : T.IsOpen) :
    (CMshGen T).IsOpenTower :=
  isOpenTower_CMshGenAux (B := PartOrd.of PUnit.{1}) T hT _ _ _ _

theorem hasSingularLimits_CMshGen {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) :
    (CMshGen T).HasSingularLimits :=
  hasSingularLimits_CMshGenAux (B := PartOrd.of PUnit.{1}) T _ _ _ _

/-- **`ETrs` is essentially surjective on open `n`-meshes**, by the classifying mesh of general
trusses (DD Def 4.115, Obs 4.121). -/
theorem etrsEssSurjOpen (n : ℕ) : ETrsEssSurjOpen n := fun T hT ↦
  ⟨CMshGen T, isOpenTower_CMshGen T hT, hasSingularLimits_CMshGen T,
    ⟨(etrsCMshGenIso T).cast (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩⟩

end FCT.Mesh
