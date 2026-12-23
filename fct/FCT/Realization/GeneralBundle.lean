module

public import FCT.Realization.EntranceTrussGen

/-!
# Classifying meshes of general truss towers are mesh bundles

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Def 4.115 (the classifying
mesh of a general truss is an `n`-mesh; over a base poset, an `n`-mesh bundle, our extension);
`docs/ReferenceResults.md` row DD8.

* **`MeshFamily.isBundle_genStage`**: the realization of a closed 1-truss bundle restricted to old
  elements is a 1-mesh bundle when singular lifts of old singular elements over the old base are
  old.  Constructibility is read through the partial cellular model of the total space: formal
  entrance paths are the order of the closed bundle, where singular lifts are unique.
* **`up_mem_stage`**: in a completed stage the singular lift of an old singular element over an
  old base point is old, by the bordism condition of the truss bundle.
* **`isBundle_stageMesh`**, **`isBundleTower_CMshGenAux`**, **`isBundleTower_CMshGen`**,
  **`isBundleTower_CMshGenOver`**: classifying meshes of general truss towers are mesh bundle
  towers.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Geometry FCT.Truss FCT.Truss.Bundle

namespace FCT.Mesh

universe u v w

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {C D : Type w} [PartialOrder C] [PartialOrder D]
  {q : Bundle C D} {A : Set C} {M : PCellModel τ C A} {O : Set D}
  [Fintype C] [DecidableEq C] {hc : ∀ y, (q.fibre y).IsClosed} {hO : IsOldPart q A O}

/-- The singular sheets of the restricted realization are the sheets of singular elements. -/
lemma isSing_genLabel {e : D} (heO : e ∈ O) (heA : q.proj e ∈ A) :
    (genStage q M O hc hO).IsSing (genLabel q M O e) ↔ q.dim e = 0 := by
  have hd := dim_eq_fpos_mod (p := q) e (hc _)
  have hlt := fpos_lt (p := q) e
  have hodd := fmax_fcard_odd hc (q.proj e)
  have hl := loN_le (q := q) (O := O) (q.proj e)
  have hh := hiN_le (q := q) (O := O) (q.proj e)
  have hl1 : loN q O (q.proj e) = 1 → 1 ≤ q.fpos e := fpos_pos_of_loN heO
  have hh1 : hiN q O (q.proj e) = 1 → q.fpos e + 2 ≤ q.fcard (q.proj e) := fpos_lt_of_hiN heO
  simp only [IsSing, genLabel, genStage_lift_ncut heA]
  constructor
  · rintro ⟨i, -, hi⟩
    ext; rw [hd, Fin.val_zero]; omega
  · intro h
    rw [h, Fin.val_zero] at hd
    exact ⟨q.fpos e / 2 - loN q O (q.proj e), by omega, by omega⟩

/-- **The restricted realization is a 1-mesh bundle** when singular lifts of old singular
elements over `A` are old. -/
theorem isBundle_genStage [Fintype D]
    (hup : ∀ g ∈ O, q.proj g ∈ A → q.dim g = 0 → ∀ c ∈ A, q.proj g ≤ c → q.up g c ∈ O) :
    (genStage q M O hc hO).IsBundle where
  continuous_lo := continuous_const
  continuous_hi := by
    show Continuous fun x ↦ q.topHeight q.fh (M.φ x)
    simp_rw [topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp M.isEmbedding.continuous).mul
        continuous_const
  constructible r s hrs z hz hsing := by
    set N := genCellModel q M O hc hO
    set g := OrdReal.leastVertex (N.φ z)
    have hg : g ∈ O ∩ q.proj ⁻¹' A := N.leastVertex_mem z
    have hzl : (genStage q M O hc hO).tot z = genLabel q M O g := N.label z
    have hr : r = M.ι (q.proj g) := by rw [← hz]; exact congrArg Prod.fst hzl
    subst hr
    obtain ⟨c', hc', rfl, hgc⟩ := (M.entr_iff hg.2).1 hrs
    rw [hzl, isSing_genLabel hg.1 hg.2] at hsing
    obtain ⟨hup₁, hup₂⟩ := up_spec hc hsing hgc
    have he : q.up g c' ∈ O ∩ q.proj ⁻¹' A :=
      ⟨hup g hg.1 hg.2 hsing c' hc' hgc, by rw [mem_preimage, hup₁]; exact hc'⟩
    refine ⟨genLabel q M O (q.up g c'), ⟨by simp [genLabel, hup₁], ?_, ?_⟩, ?_⟩
    · rw [hzl]; exact (N.entr_label_iff hg he).2 hup₂
    · exact (isSing_genLabel he.1 he.2).2 (dim_up hc hsing hgc)
    · intro v hv hzv
      rw [hzl] at hzv
      obtain ⟨e, he', rfl, hge⟩ := (N.entr_iff hg).1 hzv
      have hpe : q.proj e = c' := M.injOn he'.2 hc' hv
      rw [(existsUnique_up hc hsing hgc).unique ⟨hpe, hge⟩ ⟨hup₁, hup₂⟩]
      rfl


omit [Fintype C] [DecidableEq C] in
/-- The singular element realized by the cut `i` over the cell `c`, for `i` below the number of
cuts, is old. -/
lemma elt_mem_old (hc : ∀ y, (q.fibre y).IsClosed) (hO : IsOldPart q A O) {c : C} (hcA : c ∈ A)
    {i : ℕ} (hi : i < (q.fcard c + 1) / 2 - loN q O c - hiN q O c) :
    q.elt c (2 * (i + loN q O c)) ∈ O := by
  have hodd := fmax_fcard_odd hc c
  have hlt : 2 * (i + loN q O c) < q.fcard c := by omega
  by_contra hn
  have hp : q.proj (q.elt c (2 * (i + loN q O c))) = c := proj_elt _ _
  rcases hO.ends _ (by rw [hp]; exact hcA) hn with h | h
  · rw [hp] at h
    have := congrArg q.fpos h
    rw [fpos_elt hlt, fpos_bot] at this
    have h0 : loN q O c = 0 := by omega
    exact hn (h ▸ loN_eq_zero.1 h0)
  · rw [hp] at h
    have := congrArg q.fpos h
    rw [fpos_elt hlt, fpos_top] at this
    have hh : hiN q O c = 0 := by
      have := hiN_le (q := q) (O := O) c; omega
    exact hn (h ▸ hiN_eq_zero.1 hh)

/-- **The restricted realization has singular limits** when singular lifts of old singular
elements over `A` are old: the cut sheets are the sheets of old singular elements, whose sheet
heights are continuous on all of `|Δ C|` and agree, above a vertex, with the sheet height of the
lift. -/
theorem hasSingularLimits_genStage
    (hup : ∀ g ∈ O, q.proj g ∈ A → q.dim g = 0 → ∀ c ∈ A, q.proj g ≤ c → q.up g c ∈ O) :
    (genStage q M O hc hO).HasSingularLimits := by
  intro r i hi b hb
  -- the stratum is a cell `c` of `A`
  obtain ⟨c, hcA, rfl⟩ : ∃ c ∈ A, M.ι c = r := by
    by_contra h
    have : τ ⁻¹' {r} = ∅ := by
      by_contra hne
      exact h (M.nonempty_iff.1 (ne_empty_iff_nonempty.1 hne))
    rw [this, closure_empty] at hb
    exact hb
  rw [genStage_lift_ncut hcA] at hi
  set g := q.elt c (2 * (i + loN q O c))
  have hgO : g ∈ O := elt_mem_old hc hO hcA hi
  have hodd := fmax_fcard_odd hc c
  have hgd : q.dim g = 0 := dim_elt_two_mul hc (by omega)
  have hgp : q.proj g = c := proj_elt _ _
  -- the base point lies over a cell above `c`
  rw [M.closure_preimage_label hcA] at hb
  obtain ⟨c', hc'⟩ : ∃ c', OrdReal.leastVertex (M.φ b) = c' := ⟨_, rfl⟩
  have hcc' : c ≤ c' := hc' ▸ hb (OrdReal.leastVertex_mem _)
  have hc'A : c' ∈ A := hc' ▸ M.leastVertex_mem b
  have hgc : q.proj g ≤ c' := by rw [hgp]; exact hcc'
  have heO : q.up g c' ∈ O := hup g hgO (by rw [hgp]; exact hcA) hgd c' hc'A hgc
  have hep : q.proj (q.up g c') = c' := (up_spec hc hgd hgc).1
  have hed : q.dim (q.up g c') = 0 := dim_up hc hgd hgc
  obtain ⟨e, rfl⟩ : ∃ e, e = q.up g c' := ⟨_, rfl⟩
  obtain ⟨j, hj, hje⟩ := (isSing_genLabel (M := M) (hc := hc) (hO := hO) heO
    (by rw [hep]; exact hc'A)).2 hed
  simp only [genLabel] at hj hje
  rw [hep] at hj hje
  have hl1 : loN q O c' = 1 → 1 ≤ q.fpos (q.up g c') :=
    fun h ↦ fpos_pos_of_loN heO (by rw [hep]; exact h)
  have hl := loN_le (q := q) (O := O) c'
  have hfe : q.fpos (q.up g c') = 2 * (j + loN q O c') := by omega
  have hncut : (genStage q M O hc hO).ncut (τ b) = (genStage q M O hc hO).ncut (M.ι c') := by
    rw [M.label b, hc']
  refine ⟨j, by rw [hncut]; exact hj, ?_⟩
  have hcut : (genStage q M O hc hO).cut (τ b) j b = q.sheetHeight q.fh g (M.φ b) := by
    show M.lift (fun c ↦ q.sheetHeight q.fh (q.elt c (2 * (j + loN q O c))) (M.φ b)) 0 (τ b) = _
    have hel : q.elt c' (q.fpos (q.up g c')) = q.up g c' := by
      have := elt_fpos (p := q) (q.up g c'); rwa [hep] at this
    rw [M.lift_label, hc', ← hfe, hel]
    exact sheetHeight_up hc hgd hgc fun v hv ↦ hc' ▸ OrdReal.leastVertex_le _ hv
  rw [hcut]
  refine (((continuous_sheetHeight g).comp M.isEmbedding.continuous).tendsto b).mono_left
    nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : τ x = M.ι c)
  have hxc : OrdReal.leastVertex (M.φ x) = c :=
    M.injOn (M.leastVertex_mem x) hcA ((M.label x).symm.trans hx)
  show _ = M.lift (fun c ↦ q.sheetHeight q.fh (q.elt c (2 * (i + loN q O c))) (M.φ x)) 0 (M.ι c)
  rw [M.lift_ι _ _ hcA]
  rfl

end MeshFamily

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {B E C : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder C] [Fintype C] [DecidableEq C]
  (p : Bundle B E) {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)
  (M : PCellModel τ C (range i))

omit [Fintype C] [DecidableEq C] in
/-- Singular lifts of old singular elements of a completed stage over the old base are old. -/
theorem up_mem_stage {g : (p.pullback r).CplTot} (hg : g ∈ range (p.stageIncl r i hri))
    (hd : (p.stage r).dim g = 0) {c : C} (hc : c ∈ range i) (hgc : (p.stage r).proj g ≤ c) :
    (p.stage r).up g c ∈ range (p.stageIncl r i hri) := by
  obtain ⟨f, rfl⟩ := hg
  obtain ⟨b', rfl⟩ := hc
  rw [stage_dim_stageIncl] at hd
  have hfb : p.proj f ≤ b' := by
    have := r.monotone hgc
    rwa [stage_proj_stageIncl, hri, hri] at this
  obtain ⟨⟨f', hf'⟩, hd', hff'⟩ := (p.arrow hfb).sing_exists ⟨f, rfl⟩ hd
  have hcl : ∀ y, ((p.stage r).fibre y).IsClosed := fun y ↦ p.stage_fibre_isClosed y
  have hd0 : (p.stage r).dim (p.stageIncl r i hri f) = 0 := by rw [stage_dim_stageIncl]; exact hd
  refine ⟨f', ((existsUnique_up hcl hd0 hgc).unique (up_spec hcl hd0 hgc) ⟨?_, ?_⟩).symm⟩
  · rw [stage_proj_stageIncl, hf']
  · exact (p.stageIncl r i hri).monotone hff'

/-- **The realization of a general stage is a 1-mesh bundle.** -/
theorem isBundle_stageMesh [Fintype (p.pullback r).CplTot] : (stageMesh p r hri M).IsBundle :=
  MeshFamily.isBundle_genStage fun _ hg _ hd _ hc hgc ↦ up_mem_stage p hri hg hd hc hgc

/-- **Classifying meshes of general truss towers are mesh bundle towers.** -/
theorem isBundleTower_CMshGenAux : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : PCellModel τ C (range i)) →
    (CMshGenAux T i r hri M).IsBundleTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    ⟨isBundle_stageMesh p hri M, isBundleTower_CMshGenAux t (p.stageIncl r i hri)
      (p.stageRetr r) (stageRetr_stageIncl p hri) (stageModel p r hri M)⟩

theorem isBundleTower_CMshGen {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) :
    (CMshGen T).IsBundleTower :=
  isBundleTower_CMshGenAux (B := PartOrd.of PUnit.{1}) T _ _ _ _

theorem isBundleTower_CMshGenOver {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B]
    (T : Truss.Tower n B) : (CMshGenOver T).IsBundleTower :=
  isBundleTower_CMshGenAux T _ _ _ _


/-- **The realization of a general stage has singular limits.** -/
theorem hasSingularLimits_stageMesh [Fintype (p.pullback r).CplTot] :
    (stageMesh p r hri M).HasSingularLimits :=
  MeshFamily.hasSingularLimits_genStage fun _ hg _ hd _ hc hgc ↦ up_mem_stage p hri hg hd hc hgc

/-- **Classifying meshes of general truss towers have singular limits** at every stage. -/
theorem hasSingularLimits_CMshGenAux : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) →
    {C : Type w} → [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) →
    (r : C →o B) → (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : PCellModel τ C (range i)) →
    (CMshGenAux T i r hri M).HasSingularLimits
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    ⟨hasSingularLimits_stageMesh p hri M, hasSingularLimits_CMshGenAux t (p.stageIncl r i hri)
      (p.stageRetr r) (stageRetr_stageIncl p hri) (stageModel p r hri M)⟩

/-- **The entrance path truss of the realization exists intrinsically**: each stage is a 1-mesh
bundle with singular limits, so `MeshFamily.isEntrBundle_of_isBundle` applies.  (`HasEntrBundles` is a
proposition, so `ETrsGen` does not depend on which proof is used; `hasEntrBundles_CMshGenAux` goes
through the identification with the truss tower instead.) -/
theorem hasEntrBundles_CMshGenAux_of_isBundle {n : ℕ} {B : PartOrd.{w}} (T : Truss.Tower n B)
    {C : Type w} [PartialOrder C] [Fintype C] [DecidableEq C] (i : B →o C) (r : C →o B)
    (hri : ∀ x, r (i x) = x) {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
    (M : PCellModel τ C (range i)) [Fact (IsEntrAntisymm τ)] :
    (CMshGenAux T i r hri M).HasEntrBundles :=
  MeshTower.hasEntrBundles_of_isBundleTower _ (isBundleTower_CMshGenAux T i r hri M)
    (hasSingularLimits_CMshGenAux T i r hri M)

end FCT.Mesh
