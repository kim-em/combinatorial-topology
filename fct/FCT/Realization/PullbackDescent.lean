module

public import FCT.Realization.PullbackGen

/-!
# Descending isomorphisms of mesh towers along pullbacks

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, §4. Maps of mesh towers are
compared with their inductive pullbacks along a homeomorphism of base spaces. This finishes the
reduction of conservativity of the entrance path truss functor over a base that refines to a
cellular one, to the cellular case.

* **`FCT.Mesh.MeshFamily.Hom.height_eq_of_inv`**: mutually inverse maps of 1-mesh families
  preserve heights. On each fibre they restrict to an increasing bijection that respects the
  strata. So it carries cuts to cuts (a cut is the only point of its height, while every other
  point has a neighbour of the same height), and hence keeps the number of cuts below a point.
* **`FCT.Mesh.MeshFamily.Hom.descend`**: a map of pullbacks along homeomorphisms descends to a map
  of the original families, with the same label on heights.
* **`FCT.Mesh.MeshTower.isomorphic_of_isomorphic_pull`**: if the inductive pullbacks of two mesh
  towers along a homeomorphism of bases are isomorphic, then so are the towers.
* **`FCT.Mesh.etrsConservOver_of_refine`**: conservativity over a base that refines to a
  stratification with a cellular model. Mesh bundle towers with singular limits and isomorphic
  entrance path trusses over the identity, the second with monotone open ends below the top, are
  isomorphic.
-/

@[expose] public section

noncomputable section

open Set FCT.Truss

universe u v

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-! ### Heights in a fibre, order-theoretically -/

section Fibre

variable (F : MeshFamily σ)

/-- The number of cuts below a point, counted on the cut set. (`FCT.Coarsening.Transport` has the
same statement as `MeshFamily.below_eq_card`; this copy avoids importing it.) -/
lemma below_eq_card_cutSet (b : B) (y : ℝ) : F.below b y = ((F.cutSet b).filter (· < y)).card := by
  unfold below cutSet
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hj
  exact F.cut_injective hi.1 hj.1 h

lemma cutSet_subset_supp (b : B) : ↑(F.cutSet b) ⊆ F.supp b := (F.fib b).cut_subset

variable {F}

/-- A cut is the only point of its height. -/
lemma eq_of_height_eq_of_mem_cutSet {b : B} {y z : ℝ} (hy : y ∈ F.cutSet b)
    (h : F.height b z = F.height b y) : z = y := by
  obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 hy
  rw [(F.height_eq_odd_iff (i := i)).2 ⟨hi, rfl⟩] at h
  exact (F.height_eq_odd_iff.1 h).2

/-- **A point that is not a cut has a neighbour of the same height** in its fibre. -/
theorem exists_ne_height_eq {b : B} {y : ℝ} (hy : y ∈ F.supp b) (hc : y ∉ F.cutSet b) :
    ∃ z ∈ F.supp b, z ≠ y ∧ F.height b z = F.height b y := by
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, ∀ c ∈ F.cutSet b, ε ≤ |c - y| := by
    by_cases hne : (F.cutSet b).Nonempty
    · refine ⟨((F.cutSet b).image fun c ↦ |c - y|).min' (hne.image _), ?_,
        fun c hc ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)⟩
      rw [gt_iff_lt, Finset.lt_min'_iff]
      intro d hd
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hd
      exact abs_pos.2 (sub_ne_zero.2 fun h ↦ hc (h ▸ hc'))
    · exact ⟨1, one_pos, fun c hc ↦ absurd ⟨c, hc⟩ hne⟩
  have hlohi : F.lo b < F.hi b := by
    refine (F.lo_le_hi b).lt_of_ne fun h ↦ hc ?_
    obtain ⟨h₁, -⟩ := F.closed_of_eq b h
    obtain ⟨hpos, h0⟩ := F.lo_cut b h₁
    have hy' : y = F.lo b := le_antisymm (h ▸ F.le_hi_of_mem hy) (F.lo_le_of_mem hy)
    exact F.mem_cutSet.2 ⟨0, hpos, h0.trans hy'.symm⟩
  -- a point `z` within `ε` of `y`, strictly inside the support
  obtain ⟨z, hz₁, hz₂, hzy, hzε⟩ : ∃ z, F.lo b < z ∧ z < F.hi b ∧ z ≠ y ∧ |z - y| < ε := by
    rcases (F.le_hi_of_mem hy).lt_or_eq with h | h
    · refine ⟨y + min ε (F.hi b - y) / 2, ?_, ?_, ?_, ?_⟩
      · have := F.lo_le_of_mem hy
        have : 0 < min ε (F.hi b - y) := lt_min hε (by linarith)
        linarith
      · have := min_le_right ε (F.hi b - y)
        have : 0 < min ε (F.hi b - y) := lt_min hε (by linarith)
        linarith
      · have : 0 < min ε (F.hi b - y) := lt_min hε (by linarith)
        intro h'; linarith
      · have := min_le_left ε (F.hi b - y)
        have : 0 < min ε (F.hi b - y) := lt_min hε (by linarith)
        rw [abs_of_pos (by linarith)]; linarith
    · refine ⟨y - min ε (y - F.lo b) / 2, ?_, ?_, ?_, ?_⟩
      · have := min_le_right ε (y - F.lo b)
        have : 0 < min ε (y - F.lo b) := lt_min hε (by linarith)
        linarith
      · have : 0 < min ε (y - F.lo b) := lt_min hε (by linarith)
        linarith
      · have : 0 < min ε (y - F.lo b) := lt_min hε (by linarith)
        intro h'; linarith
      · have := min_le_left ε (y - F.lo b)
        have : 0 < min ε (y - F.lo b) := lt_min hε (by linarith)
        rw [abs_of_neg (by linarith)]; linarith
  have hiff : ∀ c ∈ F.cutSet b, c < z ↔ c < y := fun c hc ↦ by
    have h₁ := hεc c hc
    constructor
    · intro hcz
      by_contra hcy
      rw [abs_of_nonneg (by linarith)] at h₁
      rw [abs_lt] at hzε
      linarith [hzε.2]
    · intro hcy
      rw [abs_of_neg (by linarith)] at h₁
      rw [abs_lt] at hzε
      linarith [hzε.1]
  have hzc : z ∉ F.cutSet b := fun hz ↦ by
    have := hεc z hz
    linarith
  refine ⟨z, ⟨Or.inl hz₁, Or.inl hz₂⟩, hzy, ?_⟩
  rw [F.height_even_of_notMem hzc, F.height_even_of_notMem hc, below_eq_card_cutSet, below_eq_card_cutSet,
    Finset.filter_congr hiff]

variable {F' : MeshFamily σ'}

/-- Inverse fibre maps that respect heights carry non-cuts to non-cuts, hence cuts back to cuts. -/
lemma mem_cutSet_of_fibreMap {b : B} {b' : B'} (φ ψ : ℝ → ℝ) (hψφ : ∀ y ∈ F.supp b, ψ (φ y) = y)
    (hφh : ∀ y ∈ F.supp b, ∀ z ∈ F.supp b, F.height b y = F.height b z →
      F'.height b' (φ y) = F'.height b' (φ z))
    {y : ℝ} (hy : y ∈ F.supp b) (h : φ y ∈ F'.cutSet b') : y ∈ F.cutSet b := by
  by_contra hc
  obtain ⟨z, hz, hzy, hzh⟩ := exists_ne_height_eq hy hc
  refine hzy ?_
  rw [← hψφ z hz, ← hψφ y hy, eq_of_height_eq_of_mem_cutSet h (hφh z hz y hy hzh)]

/-- **Inverse fibre maps that are increasing and respect heights preserve heights.** -/
theorem height_eq_of_fibreMap {b : B} {b' : B'} (φ ψ : ℝ → ℝ)
    (hφ : MapsTo φ (F.supp b) (F'.supp b')) (hψ : MapsTo ψ (F'.supp b') (F.supp b))
    (hψφ : ∀ y ∈ F.supp b, ψ (φ y) = y) (hφψ : ∀ y ∈ F'.supp b', φ (ψ y) = y)
    (hφm : ∀ y ∈ F.supp b, ∀ z ∈ F.supp b, y ≤ z → φ y ≤ φ z)
    (hψm : ∀ y ∈ F'.supp b', ∀ z ∈ F'.supp b', y ≤ z → ψ y ≤ ψ z)
    (hφh : ∀ y ∈ F.supp b, ∀ z ∈ F.supp b, F.height b y = F.height b z →
      F'.height b' (φ y) = F'.height b' (φ z))
    (hψh : ∀ y ∈ F'.supp b', ∀ z ∈ F'.supp b', F'.height b' y = F'.height b' z →
      F.height b (ψ y) = F.height b (ψ z))
    {y : ℝ} (hy : y ∈ F.supp b) : F'.height b' (φ y) = F.height b y := by
  have hcut : ∀ y ∈ F.supp b, φ y ∈ F'.cutSet b' ↔ y ∈ F.cutSet b := fun y hy ↦
    ⟨mem_cutSet_of_fibreMap φ ψ hψφ hφh hy, fun h ↦
      mem_cutSet_of_fibreMap ψ φ hφψ hψh (hφ hy) (by rw [hψφ y hy]; exact h)⟩
  have hbelow : F'.below b' (φ y) = F.below b y := by
    rw [below_eq_card_cutSet, below_eq_card_cutSet]
    symm
    refine Finset.card_nbij' φ ψ (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    · rw [Finset.coe_filter] at hc ⊢
      have hcs := F.cutSet_subset_supp b hc.1
      refine ⟨(hcut c hcs).2 hc.1, (hφm c hcs y hy hc.2.le).lt_of_ne fun he ↦ ?_⟩
      have := congrArg ψ he
      rw [hψφ c hcs, hψφ y hy] at this
      exact hc.2.ne this
    · rw [Finset.coe_filter] at hc ⊢
      have hcs := F'.cutSet_subset_supp b' hc.1
      refine ⟨(hcut (ψ c) (hψ hcs)).1 (by rw [hφψ c hcs]; exact hc.1), ?_⟩
      have hle := hψm c hcs (φ y) (hφ hy) hc.2.le
      rw [hψφ y hy] at hle
      refine hle.lt_of_ne fun he ↦ hc.2.ne ?_
      rw [← hφψ c hcs, he]
    · exact hψφ c (F.cutSet_subset_supp b (Finset.mem_filter.1 hc).1)
    · exact hφψ c (F'.cutSet_subset_supp b' (Finset.mem_filter.1 hc).1)
  unfold height
  rw [hbelow]
  by_cases h : y ∈ F.cutSet b
  · rw [ite_eq_left h, ite_eq_left ((hcut y hy).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((hcut y hy).1 h')]

end Fibre

/-! ### Mutually inverse maps of families preserve heights -/

variable {F : MeshFamily σ} {F' : MeshFamily σ'}

/-- The point over `b` at height coordinate `y`, or a junk value. -/
def fibreVal (F : MeshFamily σ) {F' : MeshFamily σ'} (c : StratMap F.tot F'.tot) (b : B)
    (y : ℝ) : ℝ :=
  open Classical in if hy : y ∈ F.supp b then (c.toFun ⟨(b, y), hy⟩).1.2 else 0

lemma fibreVal_of_mem (c : StratMap F.tot F'.tot) {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    fibreVal F c b y = (c.toFun ⟨(b, y), hy⟩).1.2 := dite_eq_left hy

/-- **Mutually inverse maps of 1-mesh families preserve heights.** -/
theorem Hom.height_eq_of_inv {f : StratMap σ σ'} {f' : StratMap σ' σ} (h : Hom F F' f)
    (k : Hom F' F f') (hkh : ∀ z, k.toFun (h.toFun z) = z) (hhk : ∀ z, h.toFun (k.toFun z) = z)
    (p : F.total) : F'.height (h.toFun p).1.1 (h.toFun p).1.2 = F.height p.1.1 p.1.2 := by
  obtain ⟨⟨b, y⟩, hy⟩ := p
  change y ∈ F.supp b at hy
  set b' := f.toFun b with hb'
  have hbb : f'.toFun b' = b := by
    have := congrArg (fun z ↦ z.1.1) (hkh ⟨(b, y), hy⟩)
    simp only at this
    rw [k.fst, h.fst] at this
    exact this
  have hpt : ∀ {y} (hy : y ∈ F.supp b), (h.toFun ⟨(b, y), hy⟩).1 =
      (b', fibreVal F h.toStratMap b y) := fun hy ↦
    Prod.ext (h.fst _) (fibreVal_of_mem _ hy).symm
  have hpt' : ∀ {y} (hy : y ∈ F'.supp b'), (k.toFun ⟨(b', y), hy⟩).1 =
      (b, fibreVal F' k.toStratMap b' y) := fun hy ↦
    Prod.ext ((k.fst _).trans hbb) (fibreVal_of_mem _ hy).symm
  have hmem : ∀ {y} (hy : y ∈ F.supp b), fibreVal F h.toStratMap b y ∈ F'.supp b' := fun hy ↦ by
    have := (h.toFun ⟨(b, _), hy⟩).2
    rw [Subtype.ext_iff.mp rfl, hpt hy] at this
    exact this
  have hmem' : ∀ {y} (hy : y ∈ F'.supp b'), fibreVal F' k.toStratMap b' y ∈ F.supp b :=
    fun hy ↦ by
      have := (k.toFun ⟨(b', _), hy⟩).2
      rw [hpt' hy] at this
      exact this
  have hinv : ∀ {y} (hy : y ∈ F.supp b),
      fibreVal F' k.toStratMap b' (fibreVal F h.toStratMap b y) = y := fun hy ↦ by
    rw [fibreVal_of_mem _ (hmem hy)]
    have he : (⟨(b', fibreVal F h.toStratMap b _), hmem hy⟩ : F'.total) =
        h.toFun ⟨(b, _), hy⟩ := Subtype.ext (hpt hy).symm
    rw [he, hkh]
  have hinv' : ∀ {y} (hy : y ∈ F'.supp b'),
      fibreVal F h.toStratMap b (fibreVal F' k.toStratMap b' y) = y := fun hy ↦ by
    rw [fibreVal_of_mem _ (hmem' hy)]
    have he : (⟨(b, fibreVal F' k.toStratMap b' _), hmem' hy⟩ : F.total) =
        k.toFun ⟨(b', _), hy⟩ := Subtype.ext (hpt' hy).symm
    rw [he, hhk]
  have hht : ∀ {y} (hy : y ∈ F.supp b), F'.height b' (fibreVal F h.toStratMap b y) =
      (h.lab (σ b, F.height b y)).2 := fun hy ↦ by
    have := congrArg Prod.snd (h.comm ⟨(b, _), hy⟩)
    simp only [tot] at this
    rwa [hpt hy] at this
  have hht' : ∀ {y} (hy : y ∈ F'.supp b'), F.height b (fibreVal F' k.toStratMap b' y) =
      (k.lab (σ' b', F'.height b' y)).2 := fun hy ↦ by
    have := congrArg Prod.snd (k.comm ⟨(b', _), hy⟩)
    simp only [tot] at this
    rwa [hpt' hy] at this
  have key := height_eq_of_fibreMap (F := F) (F' := F') (b := b) (b' := b')
    (fibreVal F h.toStratMap b) (fibreVal F' k.toStratMap b')
    (fun _ hy ↦ hmem hy) (fun _ hy ↦ hmem' hy) (fun _ hy ↦ hinv hy) (fun _ hy ↦ hinv' hy)
    (fun y hy z hz hyz ↦ by
      rw [fibreVal_of_mem _ hy, fibreVal_of_mem _ hz]; exact h.mono _ _ rfl hyz)
    (fun y hy z hz hyz ↦ by
      rw [fibreVal_of_mem _ hy, fibreVal_of_mem _ hz]; exact k.mono _ _ rfl hyz)
    (fun y hy z hz hyz ↦ by rw [hht hy, hht hz, hyz])
    (fun y hy z hz hyz ↦ by rw [hht' hy, hht' hz, hyz]) hy
  rw [hpt hy]
  exact key

/-! ### Descending maps along pullbacks by homeomorphisms -/

section Descend

variable {B₂ : Type u} [TopologicalSpace B₂] {S₂ : Type v} {σ₂ : B₂ → S₂}
  {B₂' : Type u} [TopologicalSpace B₂'] {S₂' : Type v} {σ₂' : B₂' → S₂'}
  {G : B₂ → B} {hG : Continuous G} {g : S₂ → S} {hσ : ∀ b, σ (G b) = g (σ₂ b)}
  {G' : B₂' → B'} {hG' : Continuous G'} {g' : S₂' → S'} {hσ' : ∀ b, σ' (G' b) = g' (σ₂' b)}

variable (F hG hσ) in
/-- The inverse of the map of total spaces of a pullback, along a map with a right inverse. -/
def pullbackInv (Gi : B → B₂) (hGi : ∀ b, G (Gi b) = b) : F.total → (F.pullback hG hσ).total :=
  fun p ↦ ⟨(Gi p.1.1, p.1.2),
    (mem_supp_pullback (F := F) (hG := hG) (hσ := hσ)).2 (by rw [hGi]; exact p.2)⟩

lemma continuous_pullbackInv {Gi : B → B₂} (hGic : Continuous Gi) (hGi : ∀ b, G (Gi b) = b) :
    Continuous (F.pullbackInv hG hσ Gi hGi) :=
  ((hGic.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

lemma pullbackMap_pullbackInv {Gi : B → B₂} (hGi : ∀ b, G (Gi b) = b) (p : F.total) :
    pullbackMap (F.pullbackInv hG hσ Gi hGi p) = p :=
  Subtype.ext (Prod.ext (hGi _) rfl)

lemma pullbackInv_pullbackMap {Gi : B → B₂} (hGi : ∀ b, G (Gi b) = b)
    (hGiG : ∀ b, Gi (G b) = b) (z : (F.pullback hG hσ).total) :
    F.pullbackInv hG hσ Gi hGi (pullbackMap z) = z :=
  Subtype.ext (Prod.ext (hGiG _) rfl)

/-- **Maps of pullbacks along homeomorphisms descend.** A map of the pullbacks of two 1-mesh
families, with an inverse, descends to a map of the families over a compatible base map, with the
same heights. -/
def Hom.descend {f₂ : StratMap σ₂ σ₂'} {f₂' : StratMap σ₂' σ₂}
    (c : Hom (F.pullback hG hσ) (F'.pullback hG' hσ') f₂)
    (d : Hom (F'.pullback hG' hσ') (F.pullback hG hσ) f₂')
    (hdc : ∀ z, d.toFun (c.toFun z) = z) (hcd : ∀ z, c.toFun (d.toFun z) = z)
    (Gi : B → B₂) (hGic : Continuous Gi) (hGi : ∀ b, G (Gi b) = b) (f : StratMap σ σ')
    (hf : ∀ x, G' (f₂.toFun x) = f.toFun (G x)) : Hom F F' f where
  toFun p := pullbackMap (c.toFun (F.pullbackInv hG hσ Gi hGi p))
  continuous := continuous_pullbackMap.comp (c.continuous.comp (continuous_pullbackInv hGic hGi))
  lab t := (f.lab t.1, t.2)
  comm p := by
    have hb : G' (c.toFun (F.pullbackInv hG hσ Gi hGi p)).1.1 = f.toFun p.1.1 := by
      rw [c.fst, hf]; exact congrArg f.toFun (hGi _)
    have hh := c.height_eq_of_inv d hdc hcd (F.pullbackInv hG hσ Gi hGi p)
    rw [height_pullback, height_pullback] at hh
    refine Prod.ext ?_ ?_
    · change σ' (G' (c.toFun (F.pullbackInv hG hσ Gi hGi p)).1.1) = f.lab (σ p.1.1)
      rw [hb, f.comm]
    · change F'.height (G' (c.toFun (F.pullbackInv hG hσ Gi hGi p)).1.1)
        (c.toFun (F.pullbackInv hG hσ Gi hGi p)).1.2 = F.height p.1.1 p.1.2
      rw [hh]
      change F.height (G (Gi p.1.1)) p.1.2 = _
      rw [hGi]
  fst p := by
    change G' (c.toFun (F.pullbackInv hG hσ Gi hGi p)).1.1 = f.toFun p.1.1
    rw [c.fst, hf]; exact congrArg f.toFun (hGi _)
  mono p q hpq h := c.mono _ _ (by
    change Gi p.1.1 = Gi q.1.1
    rw [hpq]) h

/-- Descended inverse maps are inverse. -/
lemma Hom.descend_inv {f₂ : StratMap σ₂ σ₂'} {f₂' : StratMap σ₂' σ₂}
    (c : Hom (F.pullback hG hσ) (F'.pullback hG' hσ') f₂)
    (d : Hom (F'.pullback hG' hσ') (F.pullback hG hσ) f₂')
    (hdc : ∀ z, d.toFun (c.toFun z) = z) (hcd : ∀ z, c.toFun (d.toFun z) = z)
    (Gi : B → B₂) (hGic : Continuous Gi) (hGi : ∀ b, G (Gi b) = b) (f : StratMap σ σ')
    (hf : ∀ x, G' (f₂.toFun x) = f.toFun (G x))
    (Gi' : B' → B₂') (hGic' : Continuous Gi') (hGi' : ∀ b, G' (Gi' b) = b)
    (hGiG' : ∀ b, Gi' (G' b) = b) (f' : StratMap σ' σ)
    (hf' : ∀ x, G (f₂'.toFun x) = f'.toFun (G' x)) (p : F.total) :
    (d.descend c hcd hdc Gi' hGic' hGi' f' hf').toFun
      ((c.descend d hdc hcd Gi hGic hGi f hf).toFun p) = p := by
  change pullbackMap (d.toFun (F'.pullbackInv hG' hσ' Gi' hGi'
    (pullbackMap (c.toFun (F.pullbackInv hG hσ Gi hGi p))))) = p
  rw [pullbackInv_pullbackMap hGi' hGiG', hdc, pullbackMap_pullbackInv]

end Descend

end MeshFamily

namespace MeshTower

/-- **Inverse maps of inductive pullbacks along homeomorphisms descend** to inverse maps of the
original towers, over compatible base maps. -/
theorem exists_inv_of_pull (n : ℕ) : ∀ {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
    {B₂ : Type u} [TopologicalSpace B₂] {S₂ : Type v} {σ₂ : B₂ → S₂}
    {B₂' : Type u} [TopologicalSpace B₂'] {S₂' : Type v} {σ₂' : B₂' → S₂'}
    (T : MeshTower n σ) (T' : MeshTower n σ') {G : B₂ → B} (hG : Continuous G) {g : S₂ → S}
    (hσ : ∀ b, σ (G b) = g (σ₂ b)) {G' : B₂' → B'} (hG' : Continuous G') {g' : S₂' → S'}
    (hσ' : ∀ b, σ' (G' b) = g' (σ₂' b))
    (Gi : B → B₂) (_ : Continuous Gi) (_ : ∀ b, G (Gi b) = b) (_ : ∀ b, Gi (G b) = b)
    (Gi' : B' → B₂') (_ : Continuous Gi') (_ : ∀ b, G' (Gi' b) = b) (_ : ∀ b, Gi' (G' b) = b)
    {f₂ : StratMap σ₂ σ₂'} {f₂' : StratMap σ₂' σ₂} (f : StratMap σ σ') (f' : StratMap σ' σ)
    (_ : ∀ x, G' (f₂.toFun x) = f.toFun (G x)) (_ : ∀ x, G (f₂'.toFun x) = f'.toFun (G' x))
    (h : (T.pull hG hσ).Hom (T'.pull hG' hσ') f₂) (k : (T'.pull hG' hσ').Hom (T.pull hG hσ) f₂'),
    (h.comp k).Eqv (Hom.id _) → (k.comp h).Eqv (Hom.id _) →
    ∃ (a : T.Hom T' f) (b : T'.Hom T f'), (a.comp b).Eqv (Hom.id T) ∧ (b.comp a).Eqv (Hom.id T') := by
  induction n with
  | zero => intros; exact ⟨PUnit.unit, PUnit.unit, trivial, trivial⟩
  | succ n ih =>
    rintro B _ S σ B' _ S' σ' B₂ _ S₂ σ₂ B₂' _ S₂' σ₂' ⟨F, T⟩ ⟨F', T'⟩ G hG g hσ G' hG' g' hσ'
      Gi hGic hGi hGiG Gi' hGic' hGi' hGiG' f₂ f₂' f f' hf hf' ⟨c, h⟩ ⟨d, k⟩ ⟨e₁, ek⟩ ⟨e₂, eh⟩
    have hdc : ∀ z, d.toFun (c.toFun z) = z := e₁
    have hcd : ∀ z, c.toFun (d.toFun z) = z := e₂
    let a := c.descend d hdc hcd Gi hGic hGi f hf
    let b := d.descend c hcd hdc Gi' hGic' hGi' f' hf'
    obtain ⟨a₁, b₁, h₁, h₂⟩ := ih T T' MeshFamily.continuous_pullbackMap
      (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))
      MeshFamily.continuous_pullbackMap
      (MeshFamily.tot_pullbackMap (F := F') (hG := hG') (hσ := hσ'))
      (F.pullbackInv hG hσ Gi hGi) (MeshFamily.continuous_pullbackInv hGic hGi)
      (MeshFamily.pullbackMap_pullbackInv hGi) (MeshFamily.pullbackInv_pullbackMap hGi hGiG)
      (F'.pullbackInv hG' hσ' Gi' hGi') (MeshFamily.continuous_pullbackInv hGic' hGi')
      (MeshFamily.pullbackMap_pullbackInv hGi') (MeshFamily.pullbackInv_pullbackMap hGi' hGiG')
      a.toStratMap b.toStratMap
      (fun z ↦ by
        change _ = MeshFamily.pullbackMap (c.toFun (F.pullbackInv hG hσ Gi hGi _))
        rw [MeshFamily.pullbackInv_pullbackMap hGi hGiG])
      (fun z ↦ by
        change _ = MeshFamily.pullbackMap (d.toFun (F'.pullbackInv hG' hσ' Gi' hGi' _))
        rw [MeshFamily.pullbackInv_pullbackMap hGi' hGiG'])
      h k ek eh
    exact ⟨⟨a, a₁⟩, ⟨b, b₁⟩,
      ⟨MeshFamily.Hom.descend_inv c d hdc hcd Gi hGic hGi f hf Gi' hGic' hGi' hGiG' f' hf', h₁⟩,
      ⟨MeshFamily.Hom.descend_inv d c hcd hdc Gi' hGic' hGi' f' hf' Gi hGic hGi hGiG f hf, h₂⟩⟩

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B₂ : Type u} [TopologicalSpace B₂] {S₂ : Type v} {σ₂ : B₂ → S₂}

/-- **Isomorphisms of inductive pullbacks along a homeomorphism descend**: if the pullbacks of two
mesh towers along a homeomorphism of bases are isomorphic, then so are the towers. -/
theorem isomorphic_of_isomorphic_pull {n : ℕ} (T T' : MeshTower n σ) (e : B₂ ≃ₜ B) {g : S₂ → S}
    (hσ : ∀ b, σ (e b) = g (σ₂ b)) (h : (T.pull e.continuous hσ).Isomorphic (T'.pull e.continuous hσ)) :
    T.Isomorphic T' := by
  obtain ⟨h, k, eh, ek⟩ := h
  exact exists_inv_of_pull n T T' e.continuous hσ e.continuous hσ e.symm e.symm.continuous
    e.apply_symm_apply e.symm_apply_apply e.symm e.symm.continuous e.apply_symm_apply
    e.symm_apply_apply (StratMap.id σ) (StratMap.id σ) (fun _ ↦ rfl) (fun _ ↦ rfl) h k eh ek

/-- **Isomorphisms of pullbacks to a refinement descend**: if two mesh towers become isomorphic
after pulling back along the identity of the base to a refining stratification, they are
isomorphic. -/
theorem isomorphic_of_isomorphic_pull_id {n : ℕ} (T T' : MeshTower n σ) {σ' : B → S₂}
    {g : S₂ → S} (hσ : ∀ b, σ (id b) = g (σ' b))
    (h : (T.pull continuous_id hσ).Isomorphic (T'.pull continuous_id hσ)) : T.Isomorphic T' :=
  isomorphic_of_isomorphic_pull T T' (Homeomorph.refl B) hσ h

end MeshTower

/-- **Conservativity over a base that refines to a cellular one.** Let `c` refine the base
stratification `τ` (`τ = g ∘ c`) and have a cellular model. Mesh bundle towers over `τ` with
singular limits and isomorphic entrance path trusses over the identity, the second with monotone
open ends below the top, are isomorphic. -/
theorem etrsConservOver_of_refine {n : ℕ} {X : Type u} [TopologicalSpace X] {I J : Type}
    {τ : X → I} [Fact (IsEntrAntisymm τ)] {c : X → J} [Fact (IsEntrAntisymm c)] {g : J → I}
    (hcg : ∀ x, τ (id x) = g (c x)) {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (N : PCellModel c P (range (OrderHom.id : P →o P))) (T T' : MeshTower n τ)
    (hT : T.IsBundleTower) (hT' : T'.IsBundleTower) (hL : T.HasSingularLimits)
    (hL' : T'.HasSingularLimits) (hE' : T'.RegEndsMono)
    (Jt : Tower.Iso (ETrsGen T (MeshTower.hasEntrBundles_of_isBundleTower T hT hL))
      (ETrsGen T' (MeshTower.hasEntrBundles_of_isBundleTower T' hT' hL')) (OrderIso.refl _)) :
    T.Isomorphic T' :=
  MeshTower.isomorphic_of_isomorphic_pull_id T T' hcg
    (etrsConservOver_refine hcg N T T' hT hT' hL hL' hE' Jt)

end FCT.Mesh
