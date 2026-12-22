module

public import FCT.Geometry.RayCertificate
public import FCT.Geometry.AmbientDisk
public import FCT.Geometry.StarChart
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Standard links at apices from ray certificates

Let `T` be a fibrewise open tower of height `n` over a one-point base, and `t` a cell of `T` of
total dimension `0`.  This file turns a finite certificate (`FCT.Geometry.IsRayCert`) on the lower
link `Iio t` into the statement that the lower link of `t`, with the cells of a marked set `M`,
is a standard `(n, s)` sphere pair (`STower.standardSpherePair_of_isRayCert`).  This is the
geometric input of the link tests of Wei's Prop 3.28 (`isTangle_iff_normalisedLinks`,
`isTangle_iff_reducedLinks`) at the critical points of concrete tangles.

The certificate consists of vectors `u v ∈ ℝⁿ` for the cells `v < t` and a family of facets: chains
of `Iio t`, covering every chain of `Iio t`, separated pairwise (or in convex position,
`FCT.Geometry.isRayCert_of_normals`).  The map `Λ = ∑ v, w v • u v` of barycentric weights is then
nonzero and injective on rays (`FCT.Geometry.IsRayCert`).  It also meets every ray.  In the
completion, `t` has nothing above it, because its upper link is a sphere of dimension `-1`
(`Ioi_completion_incl_eq_empty`).  So the open star of `t` is the open cone on the link, and `Λ`
extends to a continuous injection of it into `ℝⁿ` with the apex sent to `0`.  The open star lies
in the old part, which is an open `n`-cube (`STower.exists_closedDisk`, Wei's Prop 3.34).
Invariance of domain (Tau Ceti `IsOpen.image_of_continuousOn_of_injOn`) makes the image of the open
star a neighbourhood of `0` (`rayMap_image_mem_nhds`).  The pseudo-radial projection of
`FCT.Geometry.standardSpherePair_of_cone` then charts the link.  Marks are checked facet by facet
(`FCT.Geometry.rayMap_mem_iff`).

`standardSpherePair_of_isRayCert_orderIso` reads the certificate through an order isomorphism
`e : T.top ≃o Y`, so the data can live on a concrete decidable poset.
`forall_chain_cover_of_triples` reduces the covering condition to triples when ranks bound the
chains by three.
-/

@[expose] public section

open Set Topology Filter FCT.Geometry FCT.Geometry.OrdReal TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

/-- The coordinate plane `ℝˢ ⊆ ℝʳ` as a submodule. -/
def coordinateSubmodule (r s : ℕ) : Submodule ℝ (Fin r → ℝ) where
  carrier := coordinatePlane r s
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' := zero_mem_coordinatePlane r s
  smul_mem' c x hx i hi := by simp [hx i hi]

@[simp] lemma mem_coordinateSubmodule {r s : ℕ} {x : Fin r → ℝ} :
    x ∈ coordinateSubmodule r s ↔ x ∈ coordinatePlane r s := Iff.rfl

/-- **Covering chains by triples.**  If a rank function bounds the chains of `S` by three and every
weakly increasing triple of `S` lies in one facet, then every chain of `S` lies in one facet. -/
theorem forall_chain_cover_of_triples {Y ι : Type*} [PartialOrder Y] [DecidableEq Y]
    [Nonempty ι] {S : Set Y} {Fc : ι → Finset Y} (ρ : Y → ℕ)
    (hρ : ∀ a ∈ S, ∀ b ∈ S, a < b → ρ a < ρ b) (hρ3 : ∀ a ∈ S, ρ a < 3)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≤ b → b ≤ c → ∃ i, a ∈ Fc i ∧ b ∈ Fc i ∧ c ∈ Fc i) :
    ∀ c : Finset Y, (c : Set Y) ⊆ S → IsChain (· ≤ ·) (c : Set Y) → ∃ i, c ⊆ Fc i := by
  intro c hcS hc
  have hinj : InjOn ρ (c : Set Y) := fun a ha b hb hab => by
    by_contra hne
    rcases hc.total ha hb with h1 | h1
    · exact (hρ a (hcS ha) b (hcS hb) (lt_of_le_of_ne h1 hne)).ne hab
    · exact (hρ b (hcS hb) a (hcS ha) (lt_of_le_of_ne h1 (Ne.symm hne))).ne hab.symm
  have hcard : c.card ≤ 3 := by
    have := Finset.card_le_card_of_injOn ρ (t := Finset.range 3)
      (fun a ha => Finset.mem_coe.2 (Finset.mem_range.2 (hρ3 a (hcS ha)))) hinj
    simpa using this
  have key : ∀ a b d : Y, a ∈ c → b ∈ c → d ∈ c → a ≤ b → b ≤ d →
      (∀ x ∈ c, x = a ∨ x = b ∨ x = d) → ∃ i, c ⊆ Fc i := by
    intro a b d ha hb hd hab hbd hall
    obtain ⟨i, hai, hbi, hdi⟩ := h a (hcS ha) b (hcS hb) d (hcS hd) hab hbd
    refine ⟨i, fun x hx => ?_⟩
    rcases hall x hx with rfl | rfl | rfl <;> assumption
  have tot : ∀ {a b}, a ∈ c → b ∈ c → a ≤ b ∨ b ≤ a := fun ha hb => hc.total ha hb
  interval_cases hk : c.card
  · obtain rfl := Finset.card_eq_zero.1 hk
    exact ⟨Classical.arbitrary ι, Finset.empty_subset _⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hk
    exact key a a a (Finset.mem_singleton_self a) (Finset.mem_singleton_self a)
      (Finset.mem_singleton_self a) le_rfl le_rfl fun x hx => Or.inl (Finset.mem_singleton.1 hx)
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 hk
    have ha : a ∈ ({a, b} : Finset Y) := by simp
    have hb : b ∈ ({a, b} : Finset Y) := by simp
    have hall : ∀ x ∈ ({a, b} : Finset Y), x = a ∨ x = b ∨ x = b := by simp
    have hall' : ∀ x ∈ ({a, b} : Finset Y), x = b ∨ x = a ∨ x = a := by
      intro x hx; simp at hx; tauto
    rcases tot ha hb with h1 | h1
    · exact key a b b ha hb hb h1 le_rfl hall
    · exact key b a a hb ha ha h1 le_rfl hall'
  · obtain ⟨a, b, d, -, -, -, rfl⟩ := Finset.card_eq_three.1 hk
    have ha : a ∈ ({a, b, d} : Finset Y) := by simp
    have hb : b ∈ ({a, b, d} : Finset Y) := by simp
    have hd : d ∈ ({a, b, d} : Finset Y) := by simp
    have hall : ∀ x ∈ ({a, b, d} : Finset Y), ∀ p q r : Y, ({p, q, r} : Set Y) = {a, b, d} →
        x = p ∨ x = q ∨ x = r := by
      intro x hx p q r hpqr
      have : x ∈ ({p, q, r} : Set Y) := by rw [hpqr]; simpa using hx
      simpa using this
    rcases tot ha hb with h1 | h1 <;> rcases tot hb hd with h2 | h2 <;>
      rcases tot ha hd with h3 | h3
    · exact key a b d ha hb hd h1 h2 fun x hx => hall x hx a b d rfl
    · exact key a b d ha hb hd h1 h2 fun x hx => hall x hx a b d rfl
    · exact key a d b ha hd hb h3 h2 fun x hx => hall x hx a d b (by ext; simp; tauto)
    · exact key d a b hd ha hb h3 h1 fun x hx => hall x hx d a b (by ext; simp; tauto)
    · exact key b a d hb ha hd h1 h3 fun x hx => hall x hx b a d (by ext; simp; tauto)
    · exact key b d a hb hd ha h2 h3 fun x hx => hall x hx b d a (by ext; simp; tauto)
    · exact key d b a hd hb ha h2 h1 fun x hx => hall x hx d b a (by ext; simp; tauto)
    · exact key d b a hd hb ha h2 h1 fun x hx => hall x hx d b a (by ext; simp; tauto)

end FCT.Geometry

namespace FCT.Truss.STower

open STower.Completion

universe u

variable {B : PartOrd.{u}} {n : ℕ} {F : PartOrd.{u}}

/-- **An old cell of total dimension `0` has nothing above it in the completion**: its upper link
is a sphere of dimension `-1` (`completion_standardSpherePair`), hence empty. -/
lemma Ioi_completion_incl_eq_empty [Finite B] [Subsingleton B] (T : STower B n F) {t : F}
    (ht : totalDim (T.dimSig t) = 0) : Ioi (T.completion.incl t) = ∅ := by
  classical
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  have hup := completion_standardSpherePair T (T.completion.incl t)
  rw [completion_dimSig_incl, ht] at hup
  obtain ⟨φ, -, -⟩ := hup
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have hv := vertex_mem_spanned (z := p) (M := Ioi (T.completion.incl t)) hp
  have h1 := mem_sphere_zero_iff_norm.1 (φ ⟨_, hv⟩).2
  rw [Subsingleton.elim (φ ⟨_, hv⟩ : Fin 0 → ℝ) 0, norm_zero] at h1
  exact zero_ne_one h1

variable [Finite B] [Subsingleton B] [Nonempty B] {ι : Type*}

section Link

variable (T : STower B n F) (hT : T.IsFibOpen) {t : F} (ht : totalDim (T.dimSig t) = 0)
  (u : F → (Fin n → ℝ)) (Fc : ι → Finset F)
  (hcov : ∀ c : Finset F, (c : Set F) ⊆ Iio t → IsChain (· ≤ ·) (c : Set F) → ∃ i, c ⊆ Fc i)

include hT ht hcov in
/-- **The cone over the link is a neighbourhood of `0`.**  Under a ray certificate on the lower
link of a cell `t` of total dimension `0`, the image of the cone weights under `rayMap u` is a
neighbourhood of `0`, by invariance of domain on the open star of `t` in the completion. -/
theorem rayMap_image_mem_nhds [Fintype F] (hc : IsRayCert u Fc) :
    rayMap u '' {w | InCone Fc w} ∈ 𝓝 (0 : Fin n → ℝ) := by
  classical
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  set z := T.completion.incl t
  have hmax : ∀ p, ¬ z < p := fun p hp => by
    have := Ioi_completion_incl_eq_empty T ht
    exact this.subset hp
  have hlow := T.isLowerSet_range_completion_incl hT
  -- the cells of the completion below `z` are the old cells below `t`
  have hbelow : ∀ p, p < z → ∃ v, v < t ∧ T.completion.incl v = p := fun p hp => by
    obtain ⟨v, rfl⟩ := hlow hp.le (mem_range_self t)
    exact ⟨v, lt_of_le_of_ne (T.completion.incl_le_iff.1 hp.le) (by rintro rfl; exact hp.ne rfl),
      rfl⟩
  -- the restriction of weights of the completion to the old cells below `t`
  let r : (T.completion.top → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun w v => if v < t then w (T.completion.incl v) else 0
      map_add' := fun w w' => funext fun v => by split_ifs <;> simp_all
      map_smul' := fun c w => funext fun v => by split_ifs <;> simp_all }
  have hr (w : T.completion.top → ℝ) (v : F) :
      r w v = if v < t then w (T.completion.incl v) else 0 := rfl
  let G : T.completion.space → (Fin n → ℝ) := fun x => rayMap u (r (coords x))
  have hGc : Continuous G :=
    (LinearMap.continuous_of_finiteDimensional ((rayMap u).comp r)).comp continuous_coords
  have hsupp (x : T.completion.space) (hx : x ∈ openStar z) (p : T.completion.top)
      (hp : coords x p ≠ 0) : p ≤ z := by
    rcases le_total_of_mem_openStar hx (Finsupp.mem_support_iff.2 hp) with h | h
    · exact h
    · exact (lt_or_eq_of_le h).elim (fun h' => (hmax p h').elim) fun h' => h'.symm ▸ le_rfl
  have hcone (x : T.completion.space) : InCone Fc (r (coords x)) := by
    refine ⟨fun v => ?_, ?_⟩
    · rw [hr]; split_ifs
      · exact coords_nonneg x _
      · exact le_rfl
    have hch : IsChain (· ≤ ·) ((Finset.univ.filter fun v =>
        v < t ∧ coords x (T.completion.incl v) ≠ 0 : Finset F) : Set F) := by
      intro v hv v' hv' _
      have h1 := (Finset.mem_filter.1 hv).2.2
      have h2 := (Finset.mem_filter.1 hv').2.2
      rcases (support_isChain x).total (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h1))
        (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h2)) with h | h
      · exact Or.inl (T.completion.incl_le_iff.1 h)
      · exact Or.inr (T.completion.incl_le_iff.1 h)
    obtain ⟨i, hi⟩ := hcov _ (fun v hv => (Finset.mem_filter.1 hv).2.1) hch
    refine ⟨i, fun v hv => hi (Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩)⟩
    rw [hr] at hv
    split_ifs at hv with h
    · exact ⟨h, hv⟩
    · exact (hv rfl).elim
  -- `G` is injective on the open star of `z`
  have hGinj : InjOn G (openStar z) := by
    intro x hx x' hx' hxx
    have hrr := hc.injOn (hcone x) (hcone x') hxx
    have hoff : ∀ p, p ≠ z → coords x p = coords x' p := by
      intro p hpz
      by_cases hp : p < z
      · obtain ⟨v, hv, rfl⟩ := hbelow p hp
        have := congrFun hrr v
        rwa [hr, hr, ite_eq_left hv, ite_eq_left hv] at this
      · have h0 : ∀ y ∈ openStar z, coords y p = 0 := fun y hy => by
          by_contra h
          exact hp (lt_of_le_of_ne (hsupp y hy p h) hpz)
        rw [h0 x hx, h0 x' hx']
    refine coords_injective (funext fun p => ?_)
    by_cases hpz : p = z
    · subst hpz
      have h1 := sum_coords x
      have h2 := sum_coords x'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at h1 h2
      have h3 : ∑ q ∈ Finset.univ.erase z, coords x q = ∑ q ∈ Finset.univ.erase z, coords x' q :=
        Finset.sum_congr rfl fun q hq => hoff q (Finset.ne_of_mem_erase hq)
      linarith
    · exact hoff p hpz
  -- the apex is sent to `0`
  have hvz : AbstractSimplicialComplex.vertex (orderComplex T.completion.top) z ∈ openStar z := by
    change 0 < coords _ z
    rw [coords_vertex_apply, ite_eq_left rfl]
    exact one_pos
  have hG0 : G (AbstractSimplicialComplex.vertex (orderComplex T.completion.top) z) = 0 := by
    have : r (coords (AbstractSimplicialComplex.vertex (orderComplex T.completion.top) z)) = 0 := by
      funext v
      rw [hr, coords_vertex_apply]
      split_ifs with h1 h2
      · exact (h1.ne (T.completion.incl_injective h2)).elim
      · rfl
      · rfl
    change rayMap u _ = 0
    rw [this, map_zero]
  -- invariance of domain through the closed cube chart of the completion
  obtain ⟨φ, -, hφo⟩ := T.exists_closedDisk hT
  have hold : openStar z ⊆ T.completion.oldPart := fun x hx => by
    change leastVertex x ∈ range T.completion.incl
    exact hlow (leastVertex_le x (mem_openStar_iff.1 hx)) (mem_range_self t)
  let ψ : closedDisk n → T.completion.space := fun v => (φ.symm v : T.completion.space)
  have hψc : Continuous ψ := continuous_subtypeVal.comp φ.symm.continuous
  obtain ⟨U', hU', hU'eq⟩ := isOpen_induced_iff.1 ((isOpen_openStar z).preimage hψc)
  let W : Set (Fin n → ℝ) := Subtype.val '' (ψ ⁻¹' openStar z)
  have hWopen : W ⊆ openDisk n := by
    rintro _ ⟨v, hv, rfl⟩
    have := (hφo (φ.symm v)).1 (hold hv)
    rwa [Homeomorph.apply_symm_apply] at this
  have hWeq : W = openDisk n ∩ U' := by
    ext v
    constructor
    · intro hv
      refine ⟨hWopen hv, ?_⟩
      obtain ⟨v', hv', rfl⟩ := hv
      rw [← hU'eq] at hv'
      exact hv'
    · rintro ⟨hv, hvU⟩
      refine ⟨⟨v, Metric.ball_subset_closedBall hv⟩, ?_, rfl⟩
      rw [← hU'eq]
      exact hvU
  have hW : IsOpen W := hWeq ▸ (isOpen_openDisk n).inter hU'
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun v =>
    if hv : v ∈ closedDisk n then G (ψ ⟨v, hv⟩) else 0
  have hf : ContinuousOn f (closedDisk n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hGc.comp hψc).congr fun v => ?_
    simp only [domRestrict_apply, f, dite_eq_left v.2, Function.comp_apply]
  have hWcl : W ⊆ closedDisk n := fun _ hv => Metric.ball_subset_closedBall (hWopen hv)
  have hfinj : InjOn f W := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    simp only [f, dite_eq_left v.2, dite_eq_left v'.2, Subtype.coe_eta] at h
    have := hGinj hv hv' h
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext this))
  have himg : f '' W = G '' openStar z := by
    ext q
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨ψ v, hv, by simp only [f, dite_eq_left v.2, Subtype.coe_eta]⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : ψ (φ ⟨x, mem_univ x⟩) = x := by
        simp only [ψ, Homeomorph.symm_apply_apply]
      refine ⟨φ ⟨x, mem_univ x⟩, ⟨φ ⟨x, mem_univ x⟩, by rw [mem_preimage, hx']; exact hx, rfl⟩, ?_⟩
      simp only [f, dite_eq_left (φ ⟨x, mem_univ x⟩).2, Subtype.coe_eta, hx']
  have hopen : IsOpen (G '' openStar z) :=
    himg ▸ hW.image_of_continuousOn_of_injOn (E := Fin n → ℝ) (F := Fin n → ℝ) (hf.mono hWcl)
      hfinj rfl
  refine mem_of_superset (hopen.mem_nhds ⟨_, hvz, hG0⟩) ?_
  rintro _ ⟨x, -, rfl⟩
  exact ⟨_, hcone x, rfl⟩

include hT ht hcov in
/-- **A ray certificate at a cell of total dimension `0` makes its lower link standard.**  Let `T`
be a fibrewise open tower of height `n` over a one-point base, and `t` a cell of total dimension
`0`.  Let `u` assign vectors of `ℝⁿ` to the cells, and let the facets `Fc i` be chains of `Iio t`
covering every chain of `Iio t`, forming a ray certificate.  Suppose the vectors of the marked
cells of each facet lie in `ℝˢ`, and each facet has a linear form vanishing on `ℝˢ` and positive at
its unmarked cells.  Then the lower link of `t`, with the cells of `M`, is a standard `(n, s)`
sphere pair. -/
theorem standardSpherePair_of_isRayCert
    (hFc : ∀ i, (Fc i : Set F) ⊆ Iio t ∧ IsChain (· ≤ ·) (Fc i : Set F))
    (hc : IsRayCert u Fc) (M : Set F) (s : ℕ)
    (hM : ∀ i, ∀ v ∈ Fc i, v ∈ M → u v ∈ coordinatePlane n s)
    (hℓ : ∀ i, ∃ ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ coordinatePlane n s, ℓ x = 0) ∧
      ∀ v ∈ Fc i, v ∉ M → 0 < ℓ (u v)) :
    StandardSpherePair (spanned (Iio t)) (spanned (M ∩ Iio t)) n s := by
  classical
  have := T.finite_top
  let := Fintype.ofFinite F
  have hcone (y : OrdReal F) (hy : y ∈ spanned (Iio t)) : InCone Fc (coords y) := by
    refine ⟨coords_nonneg y, ?_⟩
    obtain ⟨i, hi⟩ := hcov y.val.support hy (support_isChain y)
    exact ⟨i, fun v hv => hi (Finsupp.mem_support_iff.2 hv)⟩
  refine standardSpherePair_of_cone (Λ := rayMap u)
    (TauCeti.isPLOn_continuousAffineMap
      (LinearMap.toContinuousLinearMap (rayMap u)).toContinuousAffineMap _)
    (fun y hy => hc.rayMap_ne_zero (hcone y hy) (sum_coords y))
    (fun y hy y' hy' c hc0 h => coords_injective
      (hc.eq_of_rayMap_eq_smul (hcone y hy) (hcone y' hy') (sum_coords y) (sum_coords y') hc0 h))
    (fun q hq => ?_) (fun y hy => ?_)
  · obtain ⟨w, hw, hw1, c, hc0, hwq⟩ :=
      exists_rayMap_eq_smul (rayMap_image_mem_nhds T hT ht u Fc hcov hc) hq
    obtain ⟨i, hi⟩ := hw.2
    let w' : F →₀ ℝ := Finsupp.equivFunOnFinite.symm w
    have hsupp : (w'.support : Set F) ⊆ Fc i := fun v hv =>
      hi v (by simpa [w'] using Finsupp.mem_support_iff.1 hv)
    let y := ofWeights w' (fun v => by simpa [w'] using hw.1 v)
      (by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; simpa [w'] using hw1)
      ((hFc i).2.mono hsupp)
    refine ⟨y, hsupp.trans (hFc i).1, c, hc0, ?_⟩
    have : coords y = w := funext fun v => by simp [y, coords, w']
    rw [this, hwq]
  · rw [← mem_coordinateSubmodule,
      rayMap_mem_iff (coordinateSubmodule n s) M hM hℓ (hcone y hy)]
    constructor
    · intro h v hv
      exact (h (Finsupp.mem_support_iff.2 hv)).1
    · intro h v hv
      exact ⟨h v (Finsupp.mem_support_iff.1 hv), hy hv⟩

end Link

/-- **Ray certificates read through an order isomorphism.**  The same as
`standardSpherePair_of_isRayCert`, with the certificate given on a poset `Y` identified with the
top of `T` by `e`, and the marked set `M` of `T` read off a set `MY` of `Y`. -/
theorem standardSpherePair_of_isRayCert_orderIso (T : STower B n F) (hT : T.IsFibOpen) {t : F}
    (ht : totalDim (T.dimSig t) = 0) {Y : Type*} [PartialOrder Y] (e : F ≃o Y)
    (u : Y → (Fin n → ℝ)) (Fc : ι → Finset Y)
    (hcov : ∀ c : Finset Y, (c : Set Y) ⊆ Iio (e t) → IsChain (· ≤ ·) (c : Set Y) →
      ∃ i, c ⊆ Fc i)
    (hFc : ∀ i, (Fc i : Set Y) ⊆ Iio (e t) ∧ IsChain (· ≤ ·) (Fc i : Set Y))
    (hc : IsRayCert u Fc) {M : Set F} {MY : Set Y} (hMe : ∀ a, a ∈ M ↔ e a ∈ MY) (s : ℕ)
    (hM : ∀ i, ∀ v ∈ Fc i, v ∈ MY → u v ∈ coordinatePlane n s)
    (hℓ : ∀ i, ∃ ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ coordinatePlane n s, ℓ x = 0) ∧
      ∀ v ∈ Fc i, v ∉ MY → 0 < ℓ (u v)) :
    StandardSpherePair (spanned (Iio t)) (spanned (M ∩ Iio t)) n s := by
  have hmem (i : ι) (a : F) : a ∈ (Fc i).map e.symm.toEquiv.toEmbedding ↔ e a ∈ Fc i := by
    simp [Finset.mem_map_equiv]
  refine standardSpherePair_of_isRayCert T hT ht (u ∘ e)
    (fun i => (Fc i).map e.symm.toEquiv.toEmbedding) ?_ ?_ ?_ M s ?_ ?_
  · intro c hcS hch
    classical
    obtain ⟨i, hi⟩ := hcov (c.map e.toEquiv.toEmbedding) (by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
        exact e.lt_iff_lt.2 (hcS ha))
      (by
        intro y hy y' hy' hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hy'
        rcases hch.total ha ha' with h | h
        · exact Or.inl (e.le_iff_le.2 h)
        · exact Or.inr (e.le_iff_le.2 h))
    exact ⟨i, fun a ha => (hmem i a).2 (hi (Finset.mem_map_of_mem _ ha))⟩
  · intro i
    refine ⟨fun a ha => ?_, fun a ha a' ha' hne => ?_⟩
    · exact e.lt_iff_lt.1 ((hFc i).1 ((hmem i a).1 ha))
    · rcases (hFc i).2 ((hmem i a).1 ha) ((hmem i a').1 ha') (e.injective.ne hne) with h | h
      · exact Or.inl (e.le_iff_le.1 h)
      · exact Or.inr (e.le_iff_le.1 h)
  · exact hc.comp_equiv e.toEquiv
  · intro i a ha haM
    exact hM i _ ((hmem i a).1 ha) ((hMe a).1 haM)
  · intro i
    obtain ⟨ℓ, hℓ0, hℓpos⟩ := hℓ i
    exact ⟨ℓ, hℓ0, fun a ha haM => hℓpos _ ((hmem i a).1 ha) fun h => haM ((hMe a).2 h)⟩

end FCT.Truss.STower
