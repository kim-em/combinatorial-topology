module

public import FCT.Realization.FullTower
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Spaces of maps of meshes

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, §4.1 (Notn 4.62) and §4.2
(Prop 4.81). Hom sets of `n`-meshes are topologized as subspaces of the product of the spaces of
continuous maps between their stages, each with the compact-open topology.

* **`FCT.Mesh.MeshTower.MapData`**: the product `C(M₁, M'₁) × ⋯ × C(Mₙ, M'ₙ)` of the spaces of
  continuous maps between the total spaces of two mesh towers, stage by stage. The base of a tower
  is fixed and is not part of the data; over the point (`NMesh`) this is the product of the book.
* **`MeshTower.Hom.data`**: the total maps of a map of mesh towers. Maps with the same data agree
  (`Hom.eqv_of_data_eq`), so the label maps carry no further information on nonempty strata.
* **`MeshTower.HomSp`**, **`MeshTower.SingHomSp`**: the hom space, and the space of singular maps
  (singular strata go to singular strata, `MeshTower.Hom.IsSingular`), as subspaces of `MapData`.
* **`MeshTower.etrsSp`**, **`MeshTower.etrsSing`**: the entrance path truss functor on hom spaces,
  `etrsSp_data`: it is `ETrsGen.map` on each map. `MeshTower.SingFib`: its fibres on singular
  maps.
* **`MeshTower.isLocallyConstant_etrsSing`** (DD Prop 4.81, closed case): on singular maps of
  closed mesh towers over a base with finitely many strata, the entrance path truss map is locally
  constant. Equivalently (`continuous_etrsSing`) it is continuous into the discrete set of truss
  maps.
* **`MeshTower.isSingular_map_iff`**: a map of mesh towers is singular exactly when its
  entrance path truss map is.
* **`FCT.Mesh.exists_etrsSing_eq`**: for closed `n`-meshes, every singular map of entrance path
  trusses is the image of a point of the singular hom space. The fibres of `etrsSing` over
  singular truss maps are nonempty.

The local constancy rests on `MeshFamily.Hom.eventually_tot_eq`. Near any map out of a family
with closed fibres, every nearby singular map sends a given point to the same stratum. If the image
point is regular, or the point is singular, this follows from the continuity of the cuts over a
stratum. If a regular point goes to a singular one, then so do the two cuts bracketing it in its
fibre, and these stay put; the image of the point is then squeezed between them.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

universe u v

namespace FCT.Mesh

/-! ### Strata near a point of a closed family -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}

/-- A point strictly between two consecutive cuts has the height of the interval between them. -/
lemma height_eq_two_mul_of_between {b : B} {y : ℝ} {j : ℕ} (hj : j < F.ncut (σ b)) (hj0 : 1 ≤ j)
    (h₁ : F.cut (σ b) (j - 1) b < y) (h₂ : y < F.cut (σ b) j b) : F.height b y = 2 * j := by
  have e₁ := (F.cut_le_iff_height (b := b) (y := y) (j := j - 1) (by omega)).not
  have e₂ := (F.cut_le_iff_height (b := b) (y := y) (j := j) hj).not
  have e₃ := (F.le_cut_iff_height (b := b) (y := y) (j := j - 1) (by omega)).not
  rw [not_le] at e₁ e₂ e₃
  have := e₂.1 h₂
  have := e₃.1 h₁
  omega

/-- In a fibre with closed ends, a regular point lies strictly between two consecutive cuts. -/
lemma between_of_height {b : B} {y : ℝ} (hcl : F.loClosed (σ b) ∧ F.hiClosed (σ b))
    (hy : y ∈ F.supp b) {j : ℕ} (hh : F.height b y = 2 * j) :
    1 ≤ j ∧ j < F.ncut (σ b) ∧ F.cut (σ b) (j - 1) b < y ∧ y < F.cut (σ b) j b := by
  have h₁ := minH_le_height (F := F) hy
  have h₂ := height_le_maxH (F := F) hy
  simp only [minH, maxH, hcl.1, hcl.2, ite_true] at h₁ h₂
  have hj : 1 ≤ j ∧ j < F.ncut (σ b) := by omega
  refine ⟨hj.1, hj.2, ?_, ?_⟩
  · rw [← not_le, F.le_cut_iff_height (by omega)]; omega
  · rw [← not_le, F.cut_le_iff_height hj.2]; omega

/-- A point has height `2 * j` exactly when it lies above the cut `j - 1` and below the cut `j`,
as far as these exist. -/
lemma height_eq_two_mul_iff {b : B} {y : ℝ} {j : ℕ} (hj : j ≤ F.ncut (σ b)) :
    F.height b y = 2 * j ↔
      (1 ≤ j → F.cut (σ b) (j - 1) b < y) ∧ (j < F.ncut (σ b) → y < F.cut (σ b) j b) := by
  constructor
  · intro h
    refine ⟨fun hj0 ↦ ?_, fun hj1 ↦ ?_⟩
    · rw [← not_le, F.le_cut_iff_height (by omega)]; omega
    · rw [← not_le, F.cut_le_iff_height hj1]; omega
  · rintro ⟨h₁, h₂⟩
    have e₁ : 2 * j ≤ F.height b y := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · omega
      · have := (F.le_cut_iff_height (b := b) (y := y) (j := j - 1) (by omega)).not.1
          (not_le.2 (h₁ h0))
        omega
    have e₂ : F.height b y ≤ 2 * j := by
      rcases hj.lt_or_eq with h1 | h1
      · have := (F.cut_le_iff_height (b := b) (y := y) h1).not.1 (not_le.2 (h₂ h1))
        omega
      · have := height_le_two_ncut (F := F) b y
        omega
    omega

/-- A point of the total space is singular exactly when its height is odd. -/
lemma isSing_tot_iff_odd (z : F.total) : F.IsSing (F.tot z) ↔ (F.tot z).2 % 2 = 1 := by
  constructor
  · rintro ⟨i, -, hi⟩; omega
  · intro h
    have hh : F.height z.1.1 z.1.2 = 2 * ((F.tot z).2 / 2) + 1 := by
      change (F.tot z).2 = _; omega
    exact ⟨_, (F.height_eq_odd_iff.1 hh).1, by change F.height z.1.1 z.1.2 = _; exact hh⟩

/-- **Strata near a point of a family.** Near a point `q`, points over the same base stratum lie
in the stratum of `q`, if `q` is regular, or if they are singular themselves. -/
theorem eventually_tot_eq (q : F.total) :
    ∀ᶠ q' in 𝓝 q, σ q'.1.1 = σ q.1.1 → (F.IsSing (F.tot q') ∨ ¬ F.IsSing (F.tot q)) →
      F.tot q' = F.tot q := by
  set s := σ q.1.1 with hs
  set A : Set F.total := {q' | σ q'.1.1 = s}
  have hqA : q ∈ A := rfl
  -- the cuts over `s`, read on the total space, are continuous on `A`
  have hcut : ∀ i, i < F.ncut s → ContinuousWithinAt (fun q' : F.total ↦ F.cut s i q'.1.1) A q :=
    fun i hi ↦ ((F.continuousOn_cut s i hi).comp continuous_base.continuousOn
      (fun _ h ↦ h)).continuousWithinAt hqA
  have hy : Continuous fun q' : F.total ↦ q'.1.2 := continuous_snd.comp continuous_subtypeVal
  by_cases hq : F.IsSing (F.tot q)
  · -- `q` is the `j`-th cut; nearby singular points over `s` are not on any other cut
    obtain ⟨j, hj, hjq⟩ := hq
    have hqj : q.1.2 = F.cut s j q.1.1 := (F.height_eq_odd_iff.1 hjq).2
    have hne : ∀ i ∈ Finset.range (F.ncut s), i ≠ j →
        ∀ᶠ q' in 𝓝[A] q, q'.1.2 - F.cut s i q'.1.1 ≠ 0 := by
      intro i hi hij
      have ht := (hy.continuousAt.continuousWithinAt.sub (hcut i (Finset.mem_range.1 hi))).tendsto
      refine ht.eventually_ne ?_
      change q.1.2 - F.cut s i q.1.1 ≠ 0
      rw [sub_ne_zero, hqj]
      exact fun h ↦ hij (F.cut_injective' rfl hj (Finset.mem_range.1 hi) h).symm
    have hall := (eventually_all_finset (Finset.range (F.ncut s))).2
      (fun i hi ↦ (eventually_imp_distrib_left.2 fun hij ↦ hne i hi hij))
    filter_upwards [eventually_nhdsWithin_iff.1 hall] with q' hq' hq's hsing
    have hsing : F.IsSing (F.tot q') := hsing.resolve_right (not_not.2 ⟨j, hj, hjq⟩)
    obtain ⟨i, hi, hiq⟩ := hsing
    have hq's' : σ q'.1.1 = s := hq's
    have hi' : i < F.ncut s := hq's' ▸ hi
    have hiy := (F.height_eq_odd_iff.1 hiq).2
    rw [hq's'] at hiy
    have hij : i = j := by
      by_contra hij
      exact hq' hq's i (Finset.mem_range.2 hi') hij (by rw [hiy]; ring)
    subst hij
    exact Prod.ext hq's' (hiq.trans hjq.symm)
  · -- `q` is regular, between two consecutive cuts (as far as they exist); nearby points over
    -- `s` stay between them
    have hodd : (F.tot q).2 % 2 = 0 := by
      by_contra h; exact hq ((isSing_tot_iff_odd q).2 (by omega))
    obtain ⟨j, hjq⟩ : ∃ j, F.height q.1.1 q.1.2 = 2 * j := ⟨(F.tot q).2 / 2, by
      change (F.tot q).2 = _; omega⟩
    have hjn : j ≤ F.ncut s := by
      have := height_le_two_ncut (F := F) q.1.1 q.1.2
      change j ≤ F.ncut (σ q.1.1)
      omega
    obtain ⟨h₁, h₂⟩ := (height_eq_two_mul_iff hjn).1 hjq
    have e₁ : ∀ᶠ q' in 𝓝[A] q, 1 ≤ j → 0 < q'.1.2 - F.cut s (j - 1) q'.1.1 := by
      by_cases hj0 : 1 ≤ j
      · exact ((hy.continuousAt.continuousWithinAt.sub
          (hcut _ (by omega))).tendsto.eventually_const_lt (by simpa using h₁ hj0)).mono
          fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hj0
    have e₂ : ∀ᶠ q' in 𝓝[A] q, j < F.ncut s → 0 < F.cut s j q'.1.1 - q'.1.2 := by
      by_cases hj1 : j < F.ncut s
      · exact (((hcut _ hj1).sub hy.continuousAt.continuousWithinAt).tendsto.eventually_const_lt
          (by simpa using h₂ hj1)).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hj1
    filter_upwards [eventually_nhdsWithin_iff.1 (e₁.and e₂)] with q' hq' hq's _
    obtain ⟨e₁, e₂⟩ := hq' hq's
    have hq's' : σ q'.1.1 = s := hq's
    have hh : F.height q'.1.1 q'.1.2 = 2 * j := by
      refine (height_eq_two_mul_iff (by rw [hq's']; exact hjn)).2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [hq's']; linarith [e₁ h]
      · rw [hq's'] at h ⊢; linarith [e₂ h]
    exact Prod.ext hq's' (hh.trans hjq.symm)

/-! ### Singular maps of families -/

variable {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} {F' : MeshFamily σ'}

/-- A map of 1-mesh families is **singular** if it sends singular strata to singular strata (DD
Term 4.26). -/
def Hom.IsSingular {f : StratMap σ σ'} (c : Hom F F' f) : Prop :=
  ∀ z : F.total, F.IsSing (F.tot z) → F'.IsSing (F'.tot (c.toFun z))

/-- The map of total spaces, as a continuous map. -/
def Hom.cmap {f : StratMap σ σ'} (c : Hom F F' f) : C(F.total, F'.total) :=
  ⟨c.toFun, c.continuous⟩

@[simp] lemma Hom.cmap_apply {f : StratMap σ σ'} (c : Hom F F' f) (z : F.total) :
    c.cmap z = c.toFun z := rfl

/-- The entrance path poset of the total space of a family over a base with finitely many strata
is finite. -/
instance finite_fpos_tot [Finite (FPos σ)] (F : MeshFamily σ) : Finite (FPos F.tot) := by
  refine Finite.of_injective (β := Σ s : FPos σ, Fin (2 * F.ncut s.1 + 1))
    (fun t ↦ ⟨⟨t.1.1, ?_⟩, ⟨t.1.2, ?_⟩⟩) ?_
  · obtain ⟨z, hz⟩ := t.2
    exact ⟨z.1.1, congrArg Prod.fst hz⟩
  · obtain ⟨z, hz⟩ := t.2
    have hz : F.tot z = t.1 := hz
    have := height_le_two_ncut (F := F) z.1.1 z.1.2
    have e₁ : t.1.1 = σ z.1.1 := by rw [← hz]; rfl
    have e₂ : t.1.2 = F.height z.1.1 z.1.2 := by rw [← hz]; rfl
    show t.1.2 < 2 * F.ncut t.1.1 + 1
    rw [e₁, e₂]
    omega
  · intro t t' h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    have h₁' : t.1.1 = t'.1.1 := congrArg Subtype.val h₁
    have h₂' : t.1.2 = t'.1.2 :=
      (Fin.heq_ext_iff (congrArg (fun s ↦ 2 * F.ncut s + 1) h₁')).1 h₂
    exact Subtype.ext (Prod.ext h₁' h₂')

/-- The point at the cut `i` of the fibre of `z`. -/
lemma cut_mem_total (z : F.total) {i : ℕ} (hi : i < F.ncut (σ z.1.1)) :
    (z.1.1, F.cut (σ z.1.1) i z.1.1) ∈ F.total :=
  F.cut_mem z.1.1 hi

/-- **Strata of images near a map** (DD Prop 4.81, the local step). Let `c` be a map out of a family
with closed fibres. Near `c`, in the compact-open topology, every singular
map over a base map that keeps the stratum of the base point of `z` sends `z` to the stratum of
`c z`. -/
theorem Hom.eventually_tot_eq (hF : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
    {f : StratMap σ σ'} (c : Hom F F' f)
    (z : F.total) :
    ∀ᶠ e in 𝓝 c.cmap, ∀ (g : StratMap σ σ') (d : Hom F F' g), d.IsSingular → d.cmap = e →
      σ' (g.toFun z.1.1) = σ' (f.toFun z.1.1) → F'.tot (d.toFun z) = F'.tot (c.toFun z) := by
  -- evaluation at a point is continuous
  have ev : ∀ w : F.total, ∀ᶠ e in 𝓝 c.cmap, σ' (e w).1.1 = σ' (c.toFun w).1.1 →
      (F'.IsSing (F'.tot (e w)) ∨ ¬ F'.IsSing (F'.tot (c.toFun w))) →
        F'.tot (e w) = F'.tot (c.toFun w) := fun w ↦
    ((continuous_eval_const w).tendsto c.cmap).eventually
      (MeshFamily.eventually_tot_eq (c.toFun w))
  -- the base point of an image
  have hbase : ∀ (g : StratMap σ σ') (d : Hom F F' g) (w : F.total), w.1.1 = z.1.1 →
      σ' (g.toFun z.1.1) = σ' (f.toFun z.1.1) → σ' (d.toFun w).1.1 = σ' (c.toFun w).1.1 := by
    intro g d w hw hg
    rw [d.fst, c.fst, hw, hg]
  by_cases hq : F'.IsSing (F'.tot (c.toFun z))
  swap
  · filter_upwards [ev z] with e he g d _ hde hg
    subst hde
    exact he (hbase g d z rfl hg) (Or.inr hq)
  by_cases hz : F.IsSing (F.tot z)
  · filter_upwards [ev z] with e he g d hd hde hg
    subst hde
    exact he (hbase g d z rfl hg) (Or.inl (hd z hz))
  -- a regular point going to a singular one: bracket it by the cuts of its fibre
  set b := z.1.1
  obtain ⟨i, hiz⟩ : ∃ i, F.height b z.1.2 = 2 * i := ⟨(F.tot z).2 / 2, by
    have := (isSing_tot_iff_odd z).not.1 hz
    change (F.tot z).2 = _; omega⟩
  obtain ⟨hi0, hi, h₁, h₂⟩ := between_of_height (hF b) (show z.1.2 ∈ F.supp b from z.2) hiz
  set z₁ : F.total := ⟨_, cut_mem_total z (i := i - 1) (lt_of_le_of_lt (Nat.sub_le i 1) hi)⟩
  set z₂ : F.total := ⟨_, cut_mem_total z hi⟩
  have hz₁ : F.IsSing (F.tot z₁) :=
    (F.isSing_tot_iff z₁).2 (F.mem_cutSet.2 ⟨i - 1, lt_of_le_of_lt (Nat.sub_le i 1) hi, rfl⟩)
  have hz₂ : F.IsSing (F.tot z₂) := (F.isSing_tot_iff z₂).2 (F.mem_cutSet.2 ⟨i, hi, rfl⟩)
  -- the image of the open interval of `z` is the cut sheet of `c z`
  have hsheet : ∀ w : F.total, w.1.1 = b →
      w ∈ closure (F.tot ⁻¹' {F.tot z}) → F'.tot (c.toFun w) = F'.tot (c.toFun z) := by
    intro w hw hcl
    have hmap : MapsTo c.toFun (F.tot ⁻¹' {F.tot z}) (F'.tot ⁻¹' {F'.tot (c.toFun z)}) := by
      intro x hx
      have hx : F.tot x = F.tot z := hx
      change F'.tot (c.toFun x) = _
      rw [c.comm, c.comm, hx]
    have hcl' := map_mem_closure c.continuous hcl hmap
    obtain ⟨k, hk, hkq⟩ := hq
    have hkq' : F'.tot (c.toFun z) = (σ' (c.toFun z).1.1, 2 * k + 1) := Prod.ext rfl hkq
    rw [hkq'] at hcl' ⊢
    have hbw : σ' (c.toFun w).1.1 = σ' (c.toFun z).1.1 := by rw [c.fst, c.fst, hw]
    have hrel := height_of_mem_closure_sheet hcl' hbw
    unfold FibRel at hrel
    exact Prod.ext hbw (by change F'.height _ _ = _; omega)
  have hseg : ∀ {y₀ y₁ : ℝ}, F.cut (σ b) (i - 1) b ≤ y₀ → y₀ ≤ F.cut (σ b) i b →
      F.cut (σ b) (i - 1) b < y₁ → y₁ < F.cut (σ b) i b → ∀ t ∈ Ioo (0 : ℝ) 1,
      ∃ p : F.total, F.tot p = (σ b, 2 * i) ∧ p.1 = (b, (1 - t) * y₁ + t * y₀) := by
    intro y₀ y₁ a₀ a₀' a₁ a₁' t ht
    obtain ⟨ht₀, ht₁⟩ := ht
    set y := (1 - t) * y₁ + t * y₀
    have hy₁ : F.cut (σ b) (i - 1) b < y := by
      simp only [y]; nlinarith
    have hy₂ : y < F.cut (σ b) i b := by
      simp only [y]; nlinarith
    have hlo := F.lo_le_of_mem (F.cut_mem b (i := i - 1) (by omega))
    have hhi := F.le_hi_of_mem (F.cut_mem b hi)
    refine ⟨⟨(b, y), Or.inl (by linarith), Or.inl (by linarith)⟩, Prod.ext rfl ?_, rfl⟩
    exact height_eq_two_mul_of_between hi hi0 hy₁ hy₂
  have hzt : F.tot z = (σ b, 2 * i) := Prod.ext rfl hiz
  have hc₁ : F'.tot (c.toFun z₁) = F'.tot (c.toFun z) := by
    refine hsheet z₁ rfl ?_
    rw [hzt]
    exact mem_closure_of_segment (hseg le_rfl (F.cut_lt b (by omega) hi).le h₁ h₂) z₁ rfl
  have hc₂ : F'.tot (c.toFun z₂) = F'.tot (c.toFun z) := by
    refine hsheet z₂ rfl ?_
    rw [hzt]
    exact mem_closure_of_segment (hseg (F.cut_lt b (by omega) hi).le le_rfl h₁ h₂) z₂ rfl
  filter_upwards [ev z₁, ev z₂] with e he₁ he₂ g d hd hde hg
  subst hde
  have hd₁ := he₁ (hbase g d z₁ rfl hg) (Or.inl (hd z₁ hz₁))
  have hd₂ := he₂ (hbase g d z₂ rfl hg) (Or.inl (hd z₂ hz₂))
  simp only [Hom.cmap_apply] at hd₁ hd₂
  rw [hc₁] at hd₁
  rw [hc₂] at hd₂
  obtain ⟨k, hk, hkq⟩ := hq
  set s' := σ' (c.toFun z).1.1
  have hkq' : F'.tot (c.toFun z) = (s', 2 * k + 1) := Prod.ext rfl hkq
  rw [hkq'] at hd₁ hd₂ ⊢
  obtain ⟨-, -, hy₁⟩ := F'.tot_eq_sing_iff.1 hd₁
  obtain ⟨-, -, hy₂⟩ := F'.tot_eq_sing_iff.1 hd₂
  have hm₁ := d.mono z₁ z rfl h₁.le
  have hm₂ := d.mono z z₂ rfl h₂.le
  have hb₁ : (d.toFun z₁).1.1 = (d.toFun z).1.1 := by rw [d.fst, d.fst]
  have hb₂ : (d.toFun z₂).1.1 = (d.toFun z).1.1 := by rw [d.fst, d.fst]
  rw [hy₁, hb₁] at hm₁
  rw [hy₂, hb₂] at hm₂
  have hbz : σ' (d.toFun z).1.1 = s' := hbase g d z rfl hg
  exact F'.tot_eq_sing_iff.2 ⟨hbz, by exact hk, le_antisymm hm₂ hm₁⟩

/-- **The strata of all images near a map.** Over a base with finitely many strata, near a map `c`
out of a family with closed fibres, every singular map over a base map that keeps
all base strata sends every point to the stratum of its image under `c`. -/
theorem Hom.eventually_forall_tot_eq [Finite (FPos σ)]
    (hF : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) {f : StratMap σ σ'} (c : Hom F F' f) :
    ∀ᶠ e in 𝓝 c.cmap, ∀ (g : StratMap σ σ') (d : Hom F F' g), d.IsSingular → d.cmap = e →
      (∀ b, σ' (g.toFun b) = σ' (f.toFun b)) → ∀ z, F'.tot (c.toFun z) = F'.tot (d.toFun z) := by
  have hall := eventually_all.2 fun t : FPos F.tot ↦ c.eventually_tot_eq hF t.2.some
  filter_upwards [hall] with e he g d hd hde hg z
  set t : FPos F.tot := ⟨F.tot z, z, rfl⟩
  have hw : F.tot t.2.some = F.tot z := t.2.some_mem
  have := he t g d hd hde (hg _)
  rw [c.comm, ← hw, ← c.comm, ← this, d.comm, hw, ← d.comm]

end MeshFamily

/-! ### The product of the spaces of maps of stages -/

namespace MeshTower

/-- The **product of the spaces of continuous maps** between the total spaces of two mesh towers,
stage by stage (DD Notn 4.62). The bases are not part of the data. -/
def MapData : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    MeshTower n σ → MeshTower n σ' → Type u
  | 0, _, _, _, _, _, _, _, _, _, _ => PUnit
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩ => C(F.total, F'.total) × MapData T T'

/-- The product topology of the compact-open topologies. -/
@[instance_reducible]
def MapData.topology : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → (T' : MeshTower n σ') → TopologicalSpace (MapData T T')
  | 0, _, _, _, _, _, _, _, _, _, _ => ⊥
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, T⟩, ⟨_, T'⟩ =>
    @instTopologicalSpaceProd _ _ _ (MapData.topology T T')

instance {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {B' : Type u}
    [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} (T : MeshTower n σ)
    (T' : MeshTower n σ') : TopologicalSpace (MapData T T') :=
  MapData.topology T T'

/-- The maps of total spaces of a map of mesh towers. -/
def Hom.data : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f →
    MapData T T'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ => (c.cmap, Hom.data h)

/-- Maps of mesh towers with the same maps of total spaces agree. -/
theorem Hom.eqv_of_data_eq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → (h : T.Hom T' f) →
    (k : T.Hom T' g) → h.data = k.data → h.Eqv k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩, e =>
    ⟨fun z ↦ DFunLike.congr_fun (congrArg Prod.fst e) z,
      Hom.eqv_of_data_eq h k (congrArg Prod.snd e)⟩

/-- A map of mesh towers is **singular** if each of its stages is (DD Term 4.57). -/
def Hom.IsSingular : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ => c.IsSingular ∧ Hom.IsSingular h

/-- Two maps of mesh towers send every point to the same stratum, stage by stage. -/
def Hom.LabEq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → T.Hom T' f →
    T.Hom T' g → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ =>
    (∀ z, MeshFamily.tot _ (c.toFun z) = MeshFamily.tot _ (d.toFun z)) ∧ Hom.LabEq h k

/-- **The strata of images are locally constant on singular maps** (DD Prop 4.81, closed case).
Near any map `h` out of a closed mesh tower, over a base with finitely many strata, every
singular map over a base map that keeps the base strata sends every point of every stage to the
stratum of its image under `h`. -/
theorem Hom.eventually_labEq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Finite (FPos σ)] → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.IsClosedTower →
    {f : StratMap σ σ'} → (h : T.Hom T' f) →
    ∀ᶠ e in 𝓝 h.data, ∀ (g : StratMap σ σ') (k : T.Hom T' g), k.IsSingular → k.data = e →
      (∀ b, σ' (g.toFun b) = σ' (f.toFun b)) → h.LabEq k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Eventually.of_forall fun _ _ _ _ _ _ ↦
    trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, ⟨hF, hT⟩, _, ⟨c, h⟩ => by
    have E₁ := MeshFamily.Hom.eventually_forall_tot_eq hF.2 c
    have E₂ := Hom.eventually_labEq hT h
    have E := E₁.prod_mk E₂
    rw [← nhds_prod_eq] at E
    refine E.mono ?_
    rintro ⟨e₁, e₂⟩ ⟨H₁, H₂⟩ g ⟨d, k⟩ ⟨hd, hk⟩ hdk hb
    have L := H₁ g d hd (congrArg Prod.fst hdk) hb
    exact ⟨L, H₂ d.toStratMap k hk (congrArg Prod.snd hdk) fun z ↦ (L z).symm⟩

/-! ### Hom spaces -/

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- The **hom space** of two mesh towers over a base map: the maps of total spaces of the maps
of mesh towers, as a subspace of the product of the spaces of maps of stages (DD Notn 4.62). -/
def HomSp (T : MeshTower n σ) (T' : MeshTower n σ') (f : StratMap σ σ') : Set (MapData T T') :=
  range (Hom.data (f := f))

/-- The **space of singular maps** of two mesh towers over a base map (DD Notn 4.61, 4.62). -/
def SingHomSp (T : MeshTower n σ) (T' : MeshTower n σ') (f : StratMap σ σ') :
    Set (MapData T T') :=
  {e | ∃ h : T.Hom T' f, h.IsSingular ∧ h.data = e}

lemma singHomSp_subset (T : MeshTower n σ) (T' : MeshTower n σ') (f : StratMap σ σ') :
    SingHomSp T T' f ⊆ HomSp T T' f := fun _ ⟨h, _, he⟩ ↦ ⟨h, he⟩

variable [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **The entrance path truss functor on hom spaces**: a point of the hom space goes to the
entrance path truss map of any map of mesh towers with these maps of stages. -/
def etrsSp (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : HomSp T T' f) :
    (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos :=
  ETrsGen.map hT hT' e.2.choose

/-- `etrsSp` is `ETrsGen.map`. -/
theorem etrsSp_eq (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : HomSp T T' f) (h : T.Hom T' f)
    (he : h.data = e.1) : etrsSp hT hT' e = ETrsGen.map hT hT' h :=
  Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_congr hT hT'
    (Hom.eqv_of_data_eq _ _ (e.2.choose_spec.trans he.symm)))

theorem etrsSp_data (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (h : T.Hom T' f) :
    etrsSp hT hT' ⟨h.data, h, rfl⟩ = ETrsGen.map hT hT' h :=
  etrsSp_eq hT hT' _ h rfl

/-- The entrance path truss functor on singular maps. -/
def etrsSing (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : SingHomSp T T' f) :
    (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos :=
  etrsSp hT hT' ⟨e.1, singHomSp_subset T T' f e.2⟩

theorem etrsSing_eq (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : SingHomSp T T' f) (h : T.Hom T' f)
    (he : h.data = e.1) : etrsSing hT hT' e = ETrsGen.map hT hT' h :=
  etrsSp_eq hT hT' _ h he

/-- The **fibre** of the entrance path truss functor on singular maps over a truss map. -/
def SingFib (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (c : (ETrsGen T hT).Hom (ETrsGen T' hT') f.fpos) :
    Set (SingHomSp T T' f) :=
  etrsSing hT hT' ⁻¹' {c}

end MeshTower

/-! ### Stratum labels and the entrance path truss map -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'} {f g : StratMap σ σ'}

/-- Maps of families sending each point to the same stratum have the same label map on the labels
of nonempty strata. -/
lemma Hom.lab_eq_of_tot {c : Hom F F' f} {d : Hom F F' g}
    (h : ∀ z, F'.tot (c.toFun z) = F'.tot (d.toFun z)) {t : S × ℕ}
    (ht : (F.tot ⁻¹' {t}).Nonempty) : c.lab t = d.lab t := by
  obtain ⟨z, rfl⟩ := ht
  rw [← c.comm, ← d.comm, h]

variable [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')]

/-- The dimension of an element of the entrance path 1-truss bundle: odd heights are singular. -/
lemma entrBundleGen_dim (hF : F.IsEntrBundle) (e : FPos F.tot) :
    (F.entrBundleGen hF).dim e = if e.1.2 % 2 = 0 then 1 else 0 := rfl

/-- **A map of families is singular exactly when its entrance path truss map is.** -/
theorem Hom.isSingular_entrMap_iff (c : Hom F F' f) (hF : F.IsEntrBundle) (hF' : F'.IsEntrBundle) :
    (c.entrMap hF hF').IsSingular ↔ c.IsSingular := by
  have key : ∀ m k : ℕ, ((if m % 2 = 0 then (1 : Fin 2) else 0) ≤ if k % 2 = 0 then 1 else 0) ↔
      (m % 2 = 0 → k % 2 = 0) := by
    intro m k
    by_cases hm : m % 2 = 0 <;> by_cases hk : k % 2 = 0 <;> simp [hm, hk]
  constructor
  · intro h z hz
    have := h ⟨F.tot z, z, rfl⟩
    rw [isSing_tot_iff_odd] at hz ⊢
    change (if (c.lab (F.tot z)).2 % 2 = 0 then (1 : Fin 2) else 0) ≤
      if (F.tot z).2 % 2 = 0 then 1 else 0 at this
    rw [← c.comm, key] at this
    omega
  · intro h e
    obtain ⟨z, hz⟩ := e.2
    have hz : F.tot z = e.1 := hz
    change (if (c.lab e.1).2 % 2 = 0 then (1 : Fin 2) else 0) ≤
      if e.1.2 % 2 = 0 then 1 else 0
    rw [key]
    intro hl
    by_contra he
    have hs : F.IsSing (F.tot z) := (isSing_tot_iff_odd z).2 (by rw [hz]; omega)
    have := (isSing_tot_iff_odd _).1 (h z hs)
    rw [c.comm, hz] at this
    omega

end MeshFamily

namespace MeshTower

/-- Maps of mesh towers sending every point to the same stratum have the same entrance path truss
map. -/
theorem ETrsGen.map_eqv_of_labEq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) →
    {f g : StratMap σ σ'} → {h : T.Hom T' f} → {k : T.Hom T' g} → h.LabEq k →
    (ETrsGen.map hT hT' h).Eqv (ETrsGen.map hT hT' k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, hT⟩, ⟨_, hT'⟩, _, _, ⟨_, _⟩, ⟨_, _⟩,
    ⟨he, hk⟩ =>
    ⟨fun t ↦ Subtype.ext (MeshFamily.Hom.lab_eq_of_tot he t.2),
      ETrsGen.map_eqv_of_labEq hT hT' hk⟩

/-- **A map of mesh towers is singular exactly when its entrance path truss map is.** -/
theorem isSingular_map_iff : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) →
    {f : StratMap σ σ'} → (h : T.Hom T' f) → ((ETrsGen.map hT hT' h).IsSingular ↔ h.IsSingular)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩ =>
    and_congr (c.isSingular_entrMap_iff hF hF') (isSingular_map_iff hT hT' h)

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- The entrance path truss map of a singular map is singular. -/
theorem isSingular_etrsSing (hT : T.HasEntrBundles) (hT' : T'.HasEntrBundles) (e : SingHomSp T T' f) :
    (etrsSing hT hT' e).IsSingular := by
  obtain ⟨h, hs, he⟩ := e.2
  rw [etrsSing_eq hT hT' e h he]
  exact (isSingular_map_iff hT hT' h).2 hs

/-- **Continuity of the entrance path truss functor on singular maps of closed towers** (DD Prop
4.81): over a base with finitely many strata, the entrance path truss map is locally constant on the
space of singular maps of closed mesh towers. -/
theorem isLocallyConstant_etrsSing [Finite (FPos σ)] (hT : T.IsClosedTower)
    (hT' : T'.IsClosedTower) :
    IsLocallyConstant (etrsSing (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') (f := f)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨h, -, hx⟩ := x.2
  have E := Hom.eventually_labEq hT h
  rw [hx] at E
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually E] with y hy
  obtain ⟨k, hk, hky⟩ := y.2
  rw [etrsSing_eq _ _ y k hky, etrsSing_eq _ _ x h hx]
  exact (Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_eqv_of_labEq _ _ (hy f k hk hky fun _ ↦ rfl))).symm

/-- **The entrance path truss functor is continuous on singular maps of closed towers**, into the
discrete set of truss maps (DD Prop 4.81). -/
theorem continuous_etrsSing [Finite (FPos σ)] (hT : T.IsClosedTower) (hT' : T'.IsClosedTower) :
    @Continuous _ _ _ ⊥ (etrsSing (T.hasEntrBundles_of_isClosedTower hT)
      (T'.hasEntrBundles_of_isClosedTower hT') (f := f)) :=
  @IsLocallyConstant.continuous _ _ _ ⊥ _ (isLocallyConstant_etrsSing hT hT')

end MeshTower

/-! ### Nonempty fibres over singular truss maps -/

/-- **Every singular map of entrance path trusses of closed `n`-meshes lies in the image of the
singular hom space**: the fibres of `etrsSing` over singular truss maps are nonempty. This is the
nonemptiness half of DD Prop 4.99 together with Rmk 4.100, via the mesh realization of truss maps
(`etrsFullClosed`). -/
theorem exists_etrsSing_eq {n : ℕ} (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsSingular) :
    ∃ e : MeshTower.SingHomSp M M' (StratMap.id pointStrat),
      MeshTower.etrsSing _ _ e = c := by
  obtain ⟨h, rfl⟩ := etrsFullClosed n M M' hM hM' c hc
  exact ⟨⟨h.data, h, (MeshTower.isSingular_map_iff _ _ h).1 hc, rfl⟩,
    MeshTower.etrsSing_eq _ _ _ h rfl⟩

end FCT.Mesh
