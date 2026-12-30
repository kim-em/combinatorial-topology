module

public import FCT.Coarsening.HauptCounter

/-!
# Padding: the flat framed Hauptvermutung fails in every dimension `n ≥ 3`

Stagewise supports `Z k ⊆ ℝᵏ` (`k ≤ n`) are padded to stagewise supports in dimension `n + 1` by a
point fibre at the bottom: `padSupp Z 0 = ℝ⁰` and
`padSupp Z (k + 1) = {v | v 0 = 0 ∧ tail v ∈ Z k}`.
Everything carries over.

* `NMesh.padMesh M`: the `(n + 1)`-mesh whose first family is the point `0` over the point
  (`ptFam`), followed by `M` pulled back along the homeomorphism of the one-point total space with
  the point.  It is a bundle tower (`isBundleTower_padMesh`, from
  **`MeshTower.IsBundleTower.comap_homeo_injOn`**: pullbacks of bundle towers along homeomorphisms
  of bases whose stratum relabelling is injective on the strata that occur) and refines the padded
  stratification (`refines_padMesh`).
* `IsPLStrat.pad`: piecewise linear stratifications pad to piecewise linear stratifications, by the
  image of the complex under the linear isometry `v ↦ cons 0 v` (`consZero`).
* `NMesh.FramedHomeo.pad`, `NMesh.FramedHomeo.trunc`: framed homeomorphisms pad and truncate;
  truncation keeps piecewise linearity (`FramedHomeo.IsPL.trunc`).

**`NMesh.FlatFramedHauptvermutung.of_succ`**: `FlatFramedHauptvermutung (n + 1)` implies
`FlatFramedHauptvermutung n`.  With `HauptCounter.not_flatFramedHauptvermutung_three`, this gives
**`NMesh.not_flatFramedHauptvermutung`**: `¬ FlatFramedHauptvermutung n` for every `n ≥ 3`.
-/

@[expose] public section

noncomputable section

open Set Function Topology

namespace FCT.Mesh

universe u v

/-- An entrance path starting in the range of the stratification ends in its range. -/
lemma Entr.eq_or_mem_range {X I : Type*} [TopologicalSpace X] {τ : X → I} {a c : I}
    (h : Entr τ a c) : a = c ∨ c ∈ range τ := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc _ =>
    obtain ⟨x, -, hx⟩ := hbc
    exact Or.inr ⟨x, hx⟩

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}
  {B' : Type*} [TopologicalSpace B'] {S' : Type*} {σ' : B' → S'}

section Homeo

variable (F : MeshFamily σ) (e : B' ≃ₜ B) {g : S' → S} (hσ : ∀ b', σ (e b') = g (σ' b'))

/-- The map of total spaces of the pullback along a homeomorphism (with any relabelling of the
strata), as a homeomorphism. -/
def pullbackHomeoG : (F.pullback e.continuous hσ).total ≃ₜ F.total where
  toFun := pullbackMap
  invFun q := ⟨(e.symm q.1.1, q.1.2), (mem_supp_pullback (F := F) (hG := e.continuous)
    (hσ := hσ)).2 (by rw [e.apply_symm_apply]; exact q.2)⟩
  left_inv p := Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
  right_inv q := Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)
  continuous_toFun := continuous_pullbackMap
  continuous_invFun := (((e.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

variable {F} in
/-- **1-mesh bundles pull back along homeomorphisms** of bases, for any relabelling of the strata
that is injective on the strata that occur. -/
theorem IsBundle.pullback_homeo_injOn (hF : F.IsBundle) (hg : InjOn g (range σ')) :
    (F.pullback e.continuous hσ).IsBundle := by
  set P := F.pullback e.continuous hσ
  set h := pullbackHomeoG F e hσ
  set gm : S' × ℕ → S × ℕ := fun t ↦ (g t.1, t.2)
  have hc : ∀ q, F.tot (h q) = gm (P.tot q) := tot_pullbackMap
  have hR : ∀ q, P.tot q ∈ range σ' ×ˢ (univ : Set ℕ) := fun q ↦ ⟨⟨q.1.1, rfl⟩, trivial⟩
  have hinj : InjOn gm (range σ' ×ˢ (univ : Set ℕ)) := fun a ha b hb hab ↦ by
    have h1 : g a.1 = g b.1 := congrArg Prod.fst hab
    have h2 : (gm a).2 = (gm b).2 := congrArg Prod.snd hab
    exact Prod.ext (hg ha.1 hb.1 h1) h2
  refine ⟨hF.continuous_lo.comp e.continuous, hF.continuous_hi.comp e.continuous, ?_⟩
  intro r s hrs p hpr hsing
  have : Nonempty S' := ⟨r⟩
  obtain ⟨ψ, hψinv⟩ : ∃ ψ : S × ℕ → S' × ℕ, ∀ x ∈ range σ' ×ˢ (univ : Set ℕ), ψ (gm x) = x :=
    ⟨invFunOn gm _, fun x hx ↦ hinj.leftInvOn_invFunOn hx⟩
  have hψ : ∀ y, P.tot (h.symm y) = ψ (F.tot y) := fun y ↦ by
    have := hc (h.symm y)
    rw [h.apply_symm_apply] at this
    rw [this, hψinv _ (hR _)]
  have hbase : Entr σ (g r) (g s) := Entr.map (ψ := g) e.continuous hσ hrs
  have hs : s ∈ range σ' := (Entr.eq_or_mem_range hrs).elim (fun h' ↦ h' ▸ ⟨p.1.1, hpr⟩) id
  have hp : σ (h p).1.1 = g r := by
    show σ (e p.1.1) = g r
    rw [hσ, hpr]
  obtain ⟨u, ⟨hu1, hu2, hu3⟩, huniq⟩ :=
    hF.constructible (g r) (g s) hbase (h p) hp (by rw [hc]; exact hsing)
  refine ⟨(s, u.2), ⟨rfl, ?_, ?_⟩, fun v hv hpv ↦ ?_⟩
  · rw [hc] at hu2
    have := Entr.map (ψ := ψ) h.symm.continuous hψ hu2
    rwa [hψinv _ (hR p), show u = gm (s, u.2) from Prod.ext hu1 rfl,
      hψinv _ ⟨hs, trivial⟩] at this
  · obtain ⟨i, hi, h2⟩ := hu3
    exact ⟨i, by rw [hu1] at hi; exact hi, h2⟩
  · have e₁ := Entr.map (ψ := gm) h.continuous hc hpv
    have := huniq (gm v) (by simp only [gm, hv]) (by rw [hc]; exact e₁)
    have h2 : v.2 = u.2 := congrArg Prod.snd this
    exact Prod.ext hv h2

end Homeo

end MeshFamily

namespace MeshTower

/-- **Pullbacks of bundle towers along homeomorphisms** of bases, for any relabelling of the strata
that is injective on the strata that occur, are bundle towers. -/
theorem IsBundleTower.comap_homeo_injOn : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {M : MeshTower n σ} → M.IsBundleTower → (e : B' ≃ₜ B) → (g : S' → S) →
    (hσ : ∀ b', σ (e b') = g (σ' b')) → InjOn g (range σ') →
    (M.comap e e.continuous g hσ).IsBundleTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, S', σ', ⟨F, _⟩, ⟨hF, hT⟩, e, g, hσ, hg =>
    ⟨hF.pullback_homeo_injOn e hσ hg,
      IsBundleTower.comap_homeo_injOn hT (F.pullbackHomeoG e hσ) (fun t : S' × ℕ ↦ (g t.1, t.2))
        MeshFamily.tot_pullbackMap (by
          rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hqq
          have h1 : g (σ' q.1.1) = g (σ' q'.1.1) := congrArg Prod.fst hqq
          have h2 := congrArg Prod.snd hqq
          exact Prod.ext (hg ⟨q.1.1, rfl⟩ ⟨q'.1.1, rfl⟩ h1) h2)⟩

end MeshTower

/-! ### The point family -/

/-- The family of 1-meshes over the point whose fibre is the point `0`. -/
def ptFam : MeshFamily pointStrat.{0, 0} :=
  HauptCounter.apexFam PUnit.unit (fun _ ↦ iff_of_true rfl (Subsingleton.elim _ _)) (fun _ ↦ 0)
    continuous_const rfl (fun b hb ↦ absurd (Subsingleton.elim b _) hb)

lemma mem_supp_ptFam {b : PUnit} {y : ℝ} : y ∈ ptFam.supp b ↔ y = 0 := by
  rw [ptFam, HauptCounter.mem_supp_apexFam]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd (Subsingleton.elim _ _) h
  · intro h; exact Or.inl ⟨Subsingleton.elim _ _, h⟩

lemma isBundle_ptFam : ptFam.IsBundle := HauptCounter.isBundle_apexFam

instance : Subsingleton ptFam.total :=
  ⟨fun p q ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    ((mem_supp_ptFam.1 p.2).trans (mem_supp_ptFam.1 q.2).symm))⟩

/-- The one-point total space of `ptFam` is the point. -/
def ptHomeo : ptFam.total ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨(PUnit.unit, 0), mem_supp_ptFam.2 rfl⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-! ### Padding -/

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- **Padding of an `n`-mesh** by a point fibre at the bottom: the first family is the point `0`
over the point, followed by `M` pulled back to the one-point total space. -/
def padMesh (M : NMesh n) : NMesh (n + 1) :=
  ⟨ptFam, M.comap ptHomeo ptHomeo.continuous (fun _ ↦ PUnit.unit) (fun _ ↦ rfl)⟩

theorem isBundleTower_padMesh {M : NMesh n} (hM : M.IsBundleTower) :
    M.padMesh.IsBundleTower :=
  ⟨isBundle_ptFam, IsBundleTower.comap_homeo_injOn hM ptHomeo _ _ fun a ha b hb _ ↦ by
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    rw [Subsingleton.elim p q]⟩

lemma mem_padMesh (M : NMesh n) (k : ℕ) (v : Fin (k + 1) → ℝ) :
    M.padMesh.Mem (k + 1) ((), v) ↔ v 0 = 0 ∧ M.Mem k ((), Fin.tail v) := by
  change (∃ h : ((), v 0) ∈ ptFam.total, _) ↔ _
  constructor
  · rintro ⟨h, hT⟩
    exact ⟨mem_supp_ptFam.1 h, (mem_comap M _ _ _ _ k _).1 hT⟩
  · rintro ⟨h, hT⟩
    exact ⟨mem_supp_ptFam.2 h, (mem_comap M _ _ _ _ k _).2 hT⟩

lemma rel_padMesh (M : NMesh n) (k : ℕ) (v w : Fin (k + 1) → ℝ) :
    M.padMesh.Rel (k + 1) ((), v) ((), w) ↔
      v 0 = 0 ∧ w 0 = 0 ∧ M.Rel k ((), Fin.tail v) ((), Fin.tail w) := by
  change (∃ (hv : ((), v 0) ∈ ptFam.total) (hw : ((), w 0) ∈ ptFam.total), _) ↔ _
  have hk := rel_comap (σ' := ptFam.tot) M ptHomeo ptHomeo.continuous (fun _ ↦ PUnit.unit)
    (fun _ ↦ rfl)
    (fun b b' _ ↦ by rw [Subsingleton.elim b b'])
  constructor
  · rintro ⟨hv, hw, hT⟩
    exact ⟨mem_supp_ptFam.1 hv, mem_supp_ptFam.1 hw, (hk k _ _).1 hT⟩
  · rintro ⟨hv, hw, hT⟩
    exact ⟨mem_supp_ptFam.2 hv, mem_supp_ptFam.2 hw, (hk k _ _).2 hT⟩

/-- **Padded stagewise supports**: `ℝ⁰`, then `{v | v 0 = 0 ∧ tail v ∈ Z k}`. -/
def padSupp (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) : ∀ k : Fin (n + 2), Set (Fin k → ℝ)
  | ⟨0, _⟩ => univ
  | ⟨k + 1, hk⟩ => {v | v 0 = 0 ∧ Fin.tail v ∈ Z ⟨k, by omega⟩}

variable {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}

lemma mem_padSupp {k : ℕ} {hk : k + 1 < n + 2} {v : Fin (k + 1) → ℝ} :
    v ∈ padSupp Z ⟨k + 1, hk⟩ ↔ v 0 = 0 ∧ Fin.tail v ∈ Z ⟨k, by omega⟩ := Iff.rfl

lemma cons_zero_mem_padSupp {k : ℕ} {hk : k + 1 < n + 2} {v : Fin k → ℝ}
    (hv : v ∈ Z ⟨k, by omega⟩) : (Fin.cons 0 v : Fin (k + 1) → ℝ) ∈ padSupp Z ⟨k + 1, hk⟩ :=
  ⟨rfl, by rw [Fin.tail_cons]; exact hv⟩

/-- The padded stratification. -/
def padStrat (f : Z (Fin.last n) → I) : padSupp Z (Fin.last (n + 1)) → I :=
  fun z ↦ f ⟨Fin.tail z.1, z.2.2⟩

theorem refines_padMesh {f : Z (Fin.last n) → I} {M : NMesh n} (hR : M.Refines Z f) :
    M.padMesh.Refines (padSupp Z) (padStrat f) where
  supp := by
    rintro ⟨_ | k, hk⟩ v
    · exact iff_of_true (mem_zero _ _) trivial
    · rw [mem_padMesh, mem_padSupp, hR.supp ⟨k, by omega⟩]
  le x y := by
    rintro (rfl | h)
    · rfl
    · obtain ⟨-, -, h⟩ := (rel_padMesh M n x.1 y.1).1 h
      exact hR.le (x := ⟨Fin.tail x.1, x.2.2⟩) (y := ⟨Fin.tail y.1, y.2.2⟩) (Or.inr h)

/-! ### Padding piecewise linear stratifications -/

/-- The linear isometry `v ↦ cons 0 v` of `ℝᵏ` into `ℝ^(k+1)` (sup norms). -/
def consZero (k : ℕ) : (Fin k → ℝ) →ₗᵢ[ℝ] (Fin (k + 1) → ℝ) where
  toFun v := Fin.cons 0 v
  map_add' v w := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c v := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' v := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simpa using norm_le_pi_norm v j
    · simpa using norm_le_pi_norm (Fin.cons 0 v : Fin (k + 1) → ℝ) i.succ

lemma consZero_apply {k : ℕ} (v : Fin k → ℝ) : consZero k v = Fin.cons 0 v := rfl

/-- **Piecewise linear stratifications pad**: the image of the complex under `consZero`. -/
theorem _root_.FCT.Mesh.IsPLStrat.pad {f : Z (Fin.last n) → I} (hf : IsPLStrat f) :
    IsPLStrat (padStrat f) := by
  classical
  obtain ⟨K, hK, hKf⟩ := hf
  set ι := consZero n
  set K' := K.map ι ι.injective.injOn fun s _ ↦ ⟨ι.toLinearMap.toAffineMap, fun _ _ ↦ rfl⟩
  have himg : ∀ s : Finset (Fin n → ℝ),
      intrinsicInterior ℝ (convexHull ℝ ((s.image ι : Finset _) : Set (Fin (n + 1) → ℝ))) =
        ι '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) := fun s ↦ by
    rw [Finset.coe_image, show convexHull ℝ (ι '' (s : Set (Fin n → ℝ))) =
      ι '' convexHull ℝ (s : Set (Fin n → ℝ)) from (ι.toLinearMap.image_convexHull _).symm]
    exact ι.toAffineIsometry.intrinsicInterior_image _
  refine ⟨K', (Geometry.SimplicialComplex.finite_faces_map_iff).2 hK, fun z ↦ ?_⟩
  have hz : z.1 = ι (Fin.tail z.1) := by
    rw [consZero_apply, ← z.2.1, Fin.cons_self_tail]
  obtain ⟨s, hs, hzs, hv⟩ := hKf ⟨Fin.tail z.1, z.2.2⟩
  refine ⟨s.image ι, Geometry.SimplicialComplex.image_mem_map_faces hs, ?_, fun w hw ↦ ?_⟩
  · rw [himg, hz]; exact mem_image_of_mem _ hzs
  · rw [himg] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨hu', hfu⟩ := hv u hu
    refine ⟨cons_zero_mem_padSupp hu', ?_⟩
    simp only [padStrat]
    rw [← hfu]
    congr 1

/-! ### Padding and truncating framed homeomorphisms -/

/-- The padded stage `k + 1` is the stage `k`. -/
def padHomeo (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (k : ℕ) (hk : k < n + 1) :
    padSupp Z ⟨k + 1, by omega⟩ ≃ₜ Z ⟨k, hk⟩ where
  toFun v := ⟨Fin.tail v.1, v.2.2⟩
  invFun z := ⟨Fin.cons 0 z.1, cons_zero_mem_padSupp z.2⟩
  left_inv v := Subtype.ext (by
    change Fin.cons 0 (Fin.tail v.1) = v.1
    rw [← v.2.1, Fin.cons_self_tail])
  right_inv z := Subtype.ext (Fin.tail_cons (α := fun _ ↦ ℝ) 0 z.1)
  continuous_toFun :=
    ((continuous_pi fun i ↦ continuous_apply _).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((consZero k).continuous.comp continuous_subtypeVal).subtype_mk _

lemma padHomeo_apply (k : ℕ) (hk : k < n + 1) (v : padSupp Z ⟨k + 1, by omega⟩) :
    (padHomeo Z k hk v).1 = Fin.tail v.1 := rfl

lemma padHomeo_symm_apply (k : ℕ) (hk : k < n + 1) (z : Z ⟨k, hk⟩) :
    ((padHomeo Z k hk).symm z).1 = Fin.cons 0 z.1 := rfl

lemma init_cons_zero {k : ℕ} (v : Fin (k + 1) → ℝ) :
    Fin.init (Fin.cons 0 v : Fin (k + 2) → ℝ) = Fin.cons 0 (Fin.init v) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Fin.init]
  · simp only [Fin.init, Fin.cons_succ]
    rw [← Fin.succ_castSucc, Fin.cons_succ]

namespace FramedHomeo

/-- **Padding a framed homeomorphism.** -/
def pad (E : FramedHomeo Z W) : FramedHomeo (padSupp Z) (padSupp W) where
  e k := match k with
    | ⟨0, _⟩ => Homeomorph.refl (univ : Set (Fin 0 → ℝ))
    | ⟨k + 1, hk⟩ => (padHomeo Z k (by omega)).trans ((E.e ⟨k, by omega⟩).trans
        (padHomeo W k (by omega)).symm)
  framed k hk z hz := by
    match k, hk with
    | 0, _ => exact funext fun i ↦ i.elim0
    | j + 1, hk =>
      change Fin.init (Fin.cons 0 (E.e ⟨j + 1, by omega⟩ ⟨Fin.tail z.1, z.2.2⟩).1 :
          Fin (j + 2) → ℝ) =
        Fin.cons 0 (E.e ⟨j, by omega⟩ ⟨Fin.tail (Fin.init z.1), hz.2⟩).1
      rw [init_cons_zero,
        E.framed j (by omega) _ (by rw [← Fin.tail_init_eq_init_tail]; exact hz.2)]
      congr 3
  mono k hk z z' hzz hlt := by
    match k, hk with
    | 0, _ =>
      exfalso
      have h1 : z.1 (Fin.last 0) = 0 := z.2.1
      have h2 : z'.1 (Fin.last 0) = 0 := z'.2.1
      rw [h1, h2] at hlt
      exact lt_irrefl _ hlt
    | j + 1, hk =>
      change (Fin.cons 0 (E.e ⟨j + 1, by omega⟩ ⟨Fin.tail z.1, z.2.2⟩).1 : Fin (j + 2) → ℝ)
          (Fin.last (j + 1)) <
        (Fin.cons 0 (E.e ⟨j + 1, by omega⟩ ⟨Fin.tail z'.1, z'.2.2⟩).1 : Fin (j + 2) → ℝ)
          (Fin.last (j + 1))
      rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_succ]
      refine E.mono j (by omega) _ _ ?_ ?_
      · change Fin.init (Fin.tail z.1) = Fin.init (Fin.tail z'.1)
        rw [← Fin.tail_init_eq_init_tail, ← Fin.tail_init_eq_init_tail, hzz]
      · change z.1 (Fin.last j).succ < z'.1 (Fin.last j).succ
        rwa [Fin.succ_last]

lemma pad_e_succ (E : FramedHomeo Z W) (k : ℕ) (hk : k + 1 < n + 2)
    (z : padSupp Z ⟨k + 1, hk⟩) :
    (E.pad.e ⟨k + 1, hk⟩ z).1 = Fin.cons 0 (E.e ⟨k, by omega⟩ ⟨Fin.tail z.1, z.2.2⟩).1 := rfl

/-- **Truncating a framed homeomorphism** of padded supports. -/
def trunc (E : FramedHomeo (padSupp Z) (padSupp W)) : FramedHomeo Z W where
  e k := (padHomeo Z k.1 k.2).symm.trans ((E.e ⟨k.1 + 1, by omega⟩).trans (padHomeo W k.1 k.2))
  framed k hk z hz := by
    change Fin.init (Fin.tail (E.e ⟨k + 2, by omega⟩ ⟨Fin.cons 0 z.1, _⟩).1) =
      Fin.tail (E.e ⟨k + 1, by omega⟩ ⟨Fin.cons 0 (Fin.init z.1), _⟩).1
    have hi : Fin.init (α := fun _ ↦ ℝ) (Fin.cons 0 z.1) ∈ padSupp Z ⟨k + 1, by omega⟩ := by
      rw [init_cons_zero]; exact cons_zero_mem_padSupp hz
    rw [← Fin.tail_init_eq_init_tail, E.framed (k + 1) (by omega) _ hi]
    congr 3
    exact Subtype.ext (init_cons_zero _)
  mono k hk z z' hzz hlt := by
    change (Fin.tail (E.e ⟨k + 2, by omega⟩ ⟨Fin.cons 0 z.1, _⟩).1) (Fin.last k) <
      (Fin.tail (E.e ⟨k + 2, by omega⟩ ⟨Fin.cons 0 z'.1, _⟩).1) (Fin.last k)
    simp only [Fin.tail, Fin.succ_last]
    refine E.mono (k + 1) (by omega) _ _ ?_ ?_
    · change Fin.init (α := fun _ ↦ ℝ) (Fin.cons 0 z.1) =
        Fin.init (α := fun _ ↦ ℝ) (Fin.cons 0 z'.1)
      rw [init_cons_zero, init_cons_zero, hzz]
    · change (Fin.cons 0 z.1 : Fin (k + 2) → ℝ) (Fin.last (k + 1)) <
        (Fin.cons 0 z'.1 : Fin (k + 2) → ℝ) (Fin.last (k + 1))
      rwa [← Fin.succ_last, Fin.cons_succ, Fin.cons_succ]

lemma trunc_e_apply (E : FramedHomeo (padSupp Z) (padSupp W)) (k : Fin (n + 1)) (z : Z k) :
    (E.trunc.e k z).1 =
      Fin.tail (E.e ⟨k.1 + 1, by omega⟩ ⟨Fin.cons 0 z.1, cons_zero_mem_padSupp z.2⟩).1 := rfl

/-- **Truncation keeps piecewise linearity.** -/
theorem IsPL.trunc {E : FramedHomeo (padSupp Z) (padSupp W)} (hE : E.IsPL) : E.trunc.IsPL := by
  intro k
  obtain ⟨F, hF, hFE⟩ := hE ⟨k.1 + 1, by omega⟩
  set T : (Fin (k.1 + 1) → ℝ) →L[ℝ] (Fin k.1 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.succ
  refine ⟨T ∘ F ∘ consZero k.1, ?_, fun z ↦ ?_⟩
  · refine (TauCeti.isPLOn_continuousAffineMap T.toContinuousAffineMap univ).comp
      (hF.comp (TauCeti.isPLOn_continuousAffineMap
        (consZero k.1).toContinuousLinearMap.toContinuousAffineMap _) ?_) fun _ _ ↦ trivial
    intro v hv
    rw [mem_preimage, consZero_apply]
    exact cons_zero_mem_padSupp hv
  · rw [trunc_e_apply, ← hFE]
    rfl

end FramedHomeo

/-! ### The Hauptvermutung in dimension `n + 1` implies it in dimension `n` -/

/-- **The flat framed Hauptvermutung descends in dimension**: pad the data by a point fibre at the
bottom, apply the statement in dimension `n + 1`, and truncate. -/
theorem FlatFramedHauptvermutung.of_succ (h : FlatFramedHauptvermutung (n + 1)) :
    FlatFramedHauptvermutung n := by
  rintro Z W I f g hf hg ⟨M, hMB, hMR⟩ ⟨N, hNB, hNR⟩ E hE
  obtain ⟨E', hE'PL, hE'⟩ := h (padSupp Z) (padSupp W) I (padStrat f) (padStrat g) hf.pad hg.pad
    ⟨M.padMesh, isBundleTower_padMesh hMB, refines_padMesh hMR⟩
    ⟨N.padMesh, isBundleTower_padMesh hNB, refines_padMesh hNR⟩ E.pad (fun z ↦ by
      simp only [padStrat]
      rw [← hE ⟨Fin.tail z.1, z.2.2⟩]
      congr 1)
  refine ⟨E'.trunc, hE'PL.trunc, fun z ↦ ?_⟩
  have := hE' ⟨Fin.cons 0 z.1, cons_zero_mem_padSupp z.2⟩
  simp only [padStrat] at this
  exact (congrArg g (Subtype.ext rfl)).trans
    (this.trans (congrArg f (Subtype.ext (Fin.tail_cons (α := fun _ ↦ ℝ) 0 z.1))))

/-- **The flat framed Hauptvermutung fails in every dimension `n ≥ 3`** (for supports that are not
locally closed): the example of `HauptCounter.not_flatFramedHauptvermutung_three`, padded by point
fibres. -/
theorem not_flatFramedHauptvermutung {n : ℕ} (hn : 3 ≤ n) : ¬ FlatFramedHauptvermutung n := by
  induction n, hn using Nat.le_induction with
  | base => exact HauptCounter.not_flatFramedHauptvermutung_three
  | succ n _ ih => exact fun h ↦ ih h.of_succ

end NMesh

end FCT.Mesh
