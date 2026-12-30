module

public import FCT.Realization.Interp
public import FCT.Realization.Conservativity

/-!
# The bundle isomorphism of conservativity, one stage

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Prop 4.86 (isomorphisms
between constructible 1-mesh bundles) and Constr 4.92 (the bundle isomorphism `κ`), closed case,
over a base with a cellular model.

* `FCT.Mesh.StratHomeo`: homeomorphisms carrying strata to strata both ways, their induced
  isomorphisms of entrance path posets (`StratHomeo.fposIso`), and `CellModel.comap`.
* **`FCT.Mesh.MeshFamily.IsoOver.ht_eq`**: an isomorphism of the entrance path 1-truss bundles of
  closed 1-mesh bundles over an isomorphism of bases keeps heights and numbers of cuts; over a
  stratified homeomorphism it sends the sheet `(s, k)` to `(lab s, k)` (`isoOver_val`).
* **`FCT.Mesh.MeshFamily.land_eq`**: the cuts of both bundles land on cuts of the same index
  (`land_eq_of_val`, for any families with singular limits and an isomorphism of entrance path
  posets taking `(s, k)` to `(lab s, k)`).
* `MeshFamily.LandData`: these two facts, which are all the construction below uses of the truss
  isomorphism (`LandData.of_isoOver`, `LandData.of_val`).
* `MeshFamily.cutPair`: the cut pair (FCT/Realization/Interp.lean) of two closed bundles with
  landing data, over the cellular model of the base.
* **`MeshFamily.kappaStrat`**: the bundle isomorphism, a stratified homeomorphism of total spaces
  taking the sheet `(s, k)` to `(lab s, k)`: the fibre maps of the cut pair, continuous and
  bijective, hence a homeomorphism (the total space of a closed bundle over a compact base is
  compact). `kappaHom`, `kappaInvHom`, and
* **`MeshFamily.exists_hom_of_isoOver`**: closed 1-mesh bundles with isomorphic entrance path
  1-truss bundles over a regular cell base are isomorphic.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

universe u v w

/-! ### Stratified homeomorphisms -/

/-- A **stratified homeomorphism**: a homeomorphism carrying strata to strata, with a map of labels
each way. -/
structure StratHomeo {X : Type u} [TopologicalSpace X] {I : Type v} (τ : X → I)
    {Y : Type u} [TopologicalSpace Y] {J : Type v} (τ' : Y → J) where
  /-- The homeomorphism. -/
  toHomeomorph : X ≃ₜ Y
  /-- The map of labels. -/
  lab : I → J
  /-- The inverse map of labels. -/
  labInv : J → I
  comm : ∀ x, τ' (toHomeomorph x) = lab (τ x)
  comm_symm : ∀ y, τ (toHomeomorph.symm y) = labInv (τ' y)

namespace StratHomeo

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {Y : Type u} [TopologicalSpace Y] {J : Type v} {τ' : Y → J} (h : StratHomeo τ τ')

lemma labInv_lab (x : X) : h.labInv (h.lab (τ x)) = τ x := by
  rw [← h.comm, ← h.comm_symm, Homeomorph.symm_apply_apply]

lemma lab_labInv (y : Y) : h.lab (h.labInv (τ' y)) = τ' y := by
  rw [← h.comm_symm, ← h.comm, Homeomorph.apply_symm_apply]

/-- The identity. -/
def refl (τ : X → I) : StratHomeo τ τ :=
  ⟨Homeomorph.refl X, id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The inverse. -/
def symm : StratHomeo τ' τ :=
  ⟨h.toHomeomorph.symm, h.labInv, h.lab, h.comm_symm, fun y ↦ by
    rw [Homeomorph.symm_symm, h.comm]⟩

/-- The stratified map. -/
def toStratMap : StratMap τ τ' := ⟨h.toHomeomorph, h.toHomeomorph.continuous, h.lab, h.comm⟩

@[simp] lemma toStratMap_toFun (x : X) : h.toStratMap.toFun x = h.toHomeomorph x := rfl

@[simp] lemma toStratMap_lab : h.toStratMap.lab = h.lab := rfl

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')]

/-- **The isomorphism of entrance path posets** of a stratified homeomorphism. -/
def fposIso : FPos τ ≃o FPos τ' where
  toFun := h.toStratMap.fpos
  invFun := h.symm.toStratMap.fpos
  left_inv t := Subtype.ext (by
    obtain ⟨x, hx⟩ := t.2
    change h.labInv (h.lab t.1) = t.1
    rw [← show τ x = t.1 from hx, h.labInv_lab])
  right_inv t := Subtype.ext (by
    obtain ⟨y, hy⟩ := t.2
    change h.lab (h.labInv t.1) = t.1
    rw [← show τ' y = t.1 from hy, h.lab_labInv])
  map_rel_iff' {s t} := by
    constructor
    · intro hst
      have := h.symm.toStratMap.fpos.monotone hst
      have e₁ : h.symm.toStratMap.fpos (h.toStratMap.fpos s) = s := Subtype.ext (by
        obtain ⟨x, hx⟩ := s.2
        change h.labInv (h.lab s.1) = s.1
        rw [← show τ x = s.1 from hx, h.labInv_lab])
      have e₂ : h.symm.toStratMap.fpos (h.toStratMap.fpos t) = t := Subtype.ext (by
        obtain ⟨x, hx⟩ := t.2
        change h.labInv (h.lab t.1) = t.1
        rw [← show τ x = t.1 from hx, h.labInv_lab])
      change h.symm.toStratMap.fpos (h.toStratMap.fpos s) ≤
        h.symm.toStratMap.fpos (h.toStratMap.fpos t) at this
      rwa [e₁, e₂] at this
    · exact fun hst ↦ h.toStratMap.fpos.monotone hst

@[simp] lemma fposIso_val (t : FPos τ) : (h.fposIso t).1 = h.lab t.1 := rfl

end StratHomeo

/-- A cellular model pulled back along a stratified homeomorphism. -/
def CellModel.comap {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
    {Y : Type u} [TopologicalSpace Y] {J : Type v} {τ' : Y → J} {P : Type w} [PartialOrder P]
    (M : CellModel τ' P) (h : StratHomeo τ τ') : CellModel τ P where
  φ := h.toHomeomorph.trans M.φ
  ι := h.labInv ∘ M.ι
  injective a b hab := M.injective (by
    have e := congrArg h.lab hab
    simp only [Function.comp_apply] at e
    rwa [← M.label_pt a, ← M.label_pt b, h.lab_labInv, h.lab_labInv, M.label_pt,
      M.label_pt] at e)
  label x := by
    have := h.comm_symm (h.toHomeomorph x)
    rw [Homeomorph.symm_apply_apply, M.label] at this
    exact this

/-! ### Isomorphisms of entrance path 1-truss bundles keep heights -/

/-- A strictly monotone map of `[1, b]` onto `[1, b']` is the identity. -/
lemma eq_self_of_strictMonoOn {ψ : ℕ → ℕ} {b b' : ℕ} (hmono : StrictMonoOn ψ (Icc 1 b))
    (hmaps : MapsTo ψ (Icc 1 b) (Icc 1 b')) (hsurj : SurjOn ψ (Icc 1 b) (Icc 1 b')) :
    ∀ m ∈ Icc 1 b, ψ m = m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨hm₁, hm₂⟩ := hm
    have hge : m ≤ ψ m := by
      rcases Nat.lt_or_ge 1 m with h1 | h1
      · have hm1 : m - 1 ∈ Icc 1 b := ⟨by omega, by omega⟩
        have e := ih (m - 1) (by omega) hm1
        have := hmono hm1 ⟨hm₁, hm₂⟩ (by omega)
        omega
      · obtain rfl : m = 1 := by omega
        exact (hmaps ⟨hm₁, hm₂⟩).1
    have hmb' : m ∈ Icc 1 b' := ⟨hm₁, hge.trans (hmaps ⟨hm₁, hm₂⟩).2⟩
    obtain ⟨m', hm', he⟩ := hsurj hmb'
    rcases lt_trichotomy m' m with hlt | rfl | hlt
    · have := ih m' hlt hm'; omega
    · exact he
    · have := hmono ⟨hm₁, hm₂⟩ hm' hlt; omega

namespace MeshFamily

section HtEq

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
  {α : FPos τ ≃o FPos τ'}

lemma fLE_iff {x : FPos τ} {a b : F.Fib x} : (F.fibStr x).FLE a b ↔ ht a ≤ ht b := Iff.rfl

/-- The image of a sheet over `x` lies over `α x`. -/
def isoFib (c : (F.entrBundle hF).IsoOver (F'.entrBundle hF') α) {x : FPos τ}
    (e : F.Fib x) : F'.Fib (α x) :=
  ⟨c.toOrderIso e.1, by
    have := c.proj_apply e.1
    change F'.fproj _ = _ at this
    rw [this]; exact congrArg α e.2⟩

include hF hF' in
/-- **Isomorphisms of entrance path 1-truss bundles of closed bundles keep heights.** -/
theorem IsoOver.ht_eq (c : (F.entrBundle hF).IsoOver (F'.entrBundle hF') α) {x : FPos τ}
    (e : F.Fib x) : ht (isoFib hF hF' c e) = ht e ∧ F'.ncut (α x).1 = F.ncut x.1 := by
  obtain ⟨hn, hmin, hmax⟩ := minH_maxH_of_closed hF.2 x
  obtain ⟨hn', hmin', hmax'⟩ := minH_maxH_of_closed hF'.2 (α x)
  classical
  let ψ : ℕ → ℕ := fun m ↦ if h : F.minH x.1 ≤ m ∧ m ≤ F.maxH x.1 then
    ht (isoFib hF hF' c (Fib.mk x h.1 h.2)) else 0
  have hψ : ∀ e : F.Fib x, ψ (ht e) = ht (isoFib hF hF' c e) := fun e ↦ by
    have h := ht_mem e
    simp only [ψ, h, and_self, dite_true]
    congr 2
    exact ht_injective (by simp)
  have hmem : ∀ m ∈ Icc 1 (2 * F.ncut x.1 - 1), ∃ e : F.Fib x, ht e = m := fun m hm ↦
    exists_ht_iff.2 ⟨hmin ▸ hm.1, hmax ▸ hm.2⟩
  have hframe : ∀ a b : F.Fib x, ht (isoFib hF hF' c a) ≤ ht (isoFib hF hF' c b) ↔ ht a ≤ ht b :=
    fun a b ↦ c.frame_iff (b := x) a b
  have hmono : StrictMonoOn ψ (Icc 1 (2 * F.ncut x.1 - 1)) := by
    intro m hm m' hm' hlt
    obtain ⟨a, rfl⟩ := hmem m hm
    obtain ⟨b, rfl⟩ := hmem m' hm'
    rw [hψ, hψ]
    refine lt_of_le_of_ne ((hframe a b).2 hlt.le) fun he ↦ hlt.ne ?_
    have h1 : (isoFib hF hF' c a).1 = (isoFib hF hF' c b).1 :=
      congrArg Subtype.val (ht_injective he)
    rw [show a = b from Subtype.ext (c.toOrderIso.injective h1)]
  have hmaps : MapsTo ψ (Icc 1 (2 * F.ncut x.1 - 1)) (Icc 1 (2 * F'.ncut (α x).1 - 1)) := by
    intro m hm
    obtain ⟨a, rfl⟩ := hmem m hm
    rw [hψ]
    have := ht_mem (isoFib hF hF' c a)
    rw [hmin', hmax'] at this
    exact this
  have hsurj : SurjOn ψ (Icc 1 (2 * F.ncut x.1 - 1)) (Icc 1 (2 * F'.ncut (α x).1 - 1)) := by
    intro m hm
    obtain ⟨b, rfl⟩ := exists_ht_iff.2 ⟨hmin' ▸ hm.1, hmax' ▸ hm.2⟩
    set a := c.toOrderIso.symm b.1
    have ha : F.fproj a = x := by
      have h1 := c.proj_apply a
      rw [show c.toOrderIso a = b.1 from c.toOrderIso.apply_symm_apply _] at h1
      change F'.fproj b.1 = _ at h1
      exact α.injective (h1.symm.trans b.2)
    refine ⟨ht (⟨a, ha⟩ : F.Fib x), ⟨hmin ▸ (ht_mem _).1, hmax ▸ (ht_mem _).2⟩, ?_⟩
    rw [hψ]
    exact congrArg ht (Subtype.ext (c.toOrderIso.apply_symm_apply b.1))
  have hid := eq_self_of_strictMonoOn hmono hmaps hsurj
  refine ⟨(hψ e).symm.trans (hid _ ⟨hmin ▸ (ht_mem e).1, hmax ▸ (ht_mem e).2⟩), ?_⟩
  -- the numbers of cuts
  obtain ⟨m', hm', he⟩ := hsurj (show 2 * F'.ncut (α x).1 - 1 ∈ Icc 1 (2 * F'.ncut (α x).1 - 1)
    from ⟨by omega, le_rfl⟩)
  have h1 := hid m' hm'
  have h2 := (hmaps (show 2 * F.ncut x.1 - 1 ∈ Icc 1 (2 * F.ncut x.1 - 1) from
    ⟨by omega, le_rfl⟩)).2
  rw [hid _ ⟨by omega, le_rfl⟩] at h2
  have := hm'.2
  omega

end HtEq

/-! ### Singular sheets -/

section Sheets

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {F : MeshFamily τ}

/-- The singular sheet of the `i`-th cut through a point. -/
def sheet (F : MeshFamily τ) (b : X) {i : ℕ} (hi : i < F.ncut (τ b)) : FPos F.tot :=
  ⟨(τ b, 2 * i + 1), ⟨⟨(b, F.cut (τ b) i b), F.cut_mem b hi⟩, F.tot_eq_sing_iff.2 ⟨rfl, hi, rfl⟩⟩⟩

/-- A cut converging to a cut gives a formal entrance path between their sheets. -/
lemma closureMeets_of_tendsto {r : I} {j : ℕ} (hj : j < F.ncut r) {b : X}
    (hb : b ∈ closure (τ ⁻¹' {r})) {m : ℕ} (hm : m < F.ncut (τ b))
    (hlim : Tendsto (F.cut r j) (𝓝[τ ⁻¹' {r}] b) (𝓝 (F.cut (τ b) m b))) :
    ClosureMeets F.tot (r, 2 * j + 1) (τ b, 2 * m + 1) := by
  have : NeBot (𝓝[τ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  refine ⟨⟨(b, F.cut (τ b) m b), F.cut_mem b hm⟩, ?_, F.tot_eq_sing_iff.2 ⟨rfl, hm, rfl⟩⟩
  rw [closure_subtype]
  refine mem_closure_of_tendsto
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : τ x = r)
  refine ⟨⟨(x, F.cut r j x), hx ▸ F.cut_mem x (hx ▸ hj)⟩, ?_, rfl⟩
  exact F.tot_eq_sing_iff.2 ⟨hx, hj, rfl⟩

end Sheets

section Transport

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
  (h : StratHomeo τ τ') (c : (F.entrBundle hF).IsoOver (F'.entrBundle hF') h.fposIso)

include hF hF' c in
/-- **The sheets correspond**: an isomorphism of entrance path 1-truss bundles over a stratified
homeomorphism sends the sheet `(s, k)` to `(lab s, k)`. -/
lemma isoOver_val (a : FPos F.tot) : (c.toOrderIso a).1 = (h.lab a.1.1, a.1.2) := by
  have h1 := (IsoOver.ht_eq hF hF' c (x := F.fproj a) ⟨a, rfl⟩).1
  have h2 := c.proj_apply a
  change F'.fproj (c.toOrderIso a) = h.fposIso (F.fproj a) at h2
  refine Prod.ext ?_ h1
  have := congrArg Subtype.val h2
  simpa using this

include hF hF' c in
lemma ncut_eq_of_isoOver (x : X) : F'.ncut (τ' (h.toHomeomorph x)) = F.ncut (τ x) := by
  have hx : (τ ⁻¹' {τ x}).Nonempty := ⟨x, rfl⟩
  have e := (IsoOver.ht_eq hF hF' c (x := ⟨τ x, hx⟩)
    (Fib.mk _ (minH_le_maxH _) le_rfl)).2
  change F'.ncut (h.lab (τ x)) = F.ncut (τ x) at e
  rwa [h.comm]

end Transport

section TransportGen

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hL : F.HasSingularLimits)
  (hL' : F'.HasSingularLimits) (hB' : F'.IsBundle) (h : StratHomeo τ τ')
  (e : FPos F.tot ≃o FPos F'.tot) (he : ∀ a, (e a).1 = (h.lab a.1.1, a.1.2))
  (hn : ∀ x, F'.ncut (τ' (h.toHomeomorph x)) = F.ncut (τ x))

include hL hL' hB' he hn in
/-- **Landing indices agree** for an isomorphism of entrance path posets taking the sheet `(s, k)`
to `(lab s, k)`, when both families have singular limits: the cut `j` over the stratum `r` lands,
at a point `x` of the closure of `r`, on the cut of the same index for `F` and for `F'` at
`h x`. -/
theorem land_eq_of_val {r : I} {j : ℕ} (hj : j < F.ncut r) {x : X} (hx : x ∈ closure (τ ⁻¹' {r}))
    (hx' : h.toHomeomorph x ∈ closure (τ' ⁻¹' {h.lab r})) (hr : (τ ⁻¹' {r}).Nonempty) :
    ∃ m < F.ncut (τ x), F.extendCut r j x = F.cut (τ x) m x ∧
      F'.extendCut (h.lab r) j (h.toHomeomorph x) =
        F'.cut (τ' (h.toHomeomorph x)) m (h.toHomeomorph x) := by
  obtain ⟨b₀, hb₀⟩ := hr
  have hb₀ : τ b₀ = r := hb₀
  have hj' : j < F'.ncut (h.lab r) := by
    rw [← hb₀, ← h.comm, hn, hb₀]; exact hj
  obtain ⟨m, hm, hem, hlim⟩ := hL.extendCut_eq hj hx
  obtain ⟨m', hm', hem', hlim'⟩ := hL'.extendCut_eq hj' hx'
  refine ⟨m, hm, hem, ?_⟩
  rw [hem']
  suffices hmm : m' = m by rw [hmm]
  -- the entrance path in `F`, transported to `F'`
  have hA : (F.tot ⁻¹' {(r, 2 * j + 1)}).Nonempty :=
    ⟨⟨(b₀, F.cut r j b₀), hb₀ ▸ F.cut_mem b₀ (hb₀ ▸ hj)⟩,
      F.tot_eq_sing_iff.2 ⟨hb₀, hj, by simp⟩⟩
  set A : FPos F.tot := ⟨(r, 2 * j + 1), hA⟩
  set B : FPos F.tot := F.sheet x hm
  have hAB : A ≤ B := Relation.ReflTransGen.single (closureMeets_of_tendsto hj hx hm hlim)
  have hcAB := e.monotone hAB
  have hcA : (e A).1 = (h.lab r, 2 * j + 1) := he A
  have hcB : (e B).1 = (τ' (h.toHomeomorph x), 2 * m + 1) := by
    rw [he B, h.comm]; rfl
  -- the entrance path in `F'`
  set A' : FPos F'.tot := e A
  set B' : FPos F'.tot := F'.sheet (h.toHomeomorph x) hm'
  have hAB' : A' ≤ B' := by
    refine Relation.ReflTransGen.single ?_
    rw [hcA]
    exact closureMeets_of_tendsto hj' hx' hm' hlim'
  -- uniqueness of singular lifts in `F'`
  set x₀ := F'.fproj A'
  set y₀ := F'.fproj B'
  have hy₀ : F'.fproj (e B) = y₀ := Subtype.ext (by
    change (e B).1.1 = B'.1.1
    rw [hcB]; rfl)
  have hxy : x₀ ≤ y₀ := F'.fproj.monotone hAB'
  have := Fib.uniq hB' hxy (⟨A', rfl⟩ : F'.Fib x₀) ⟨B', rfl⟩ ⟨e B, hy₀⟩
    (by rw [fibStr_dim]; simp [ht, A', hcA]) (by rw [fibStr_dim]; simp [ht, B', sheet])
    (by rw [fibStr_dim]; simp [ht, hcB]) hAB' hcAB
  have := congrArg (fun e : F'.Fib y₀ ↦ ht e) this
  simp only [ht, B', sheet, hcB] at this
  omega

end TransportGen

section Transport

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
  (h : StratHomeo τ τ') (c : (F.entrBundle hF).IsoOver (F'.entrBundle hF') h.fposIso)

include hF hF' c in
/-- **Landing indices agree**: the cut `j` over the stratum `r` lands, at a point `x` of the
closure of `r`, on the cut of the same index for `F` and for `F'` at `h x`. -/
theorem land_eq {r : I} {j : ℕ} (hj : j < F.ncut r) {x : X} (hx : x ∈ closure (τ ⁻¹' {r}))
    (hx' : h.toHomeomorph x ∈ closure (τ' ⁻¹' {h.lab r})) (hr : (τ ⁻¹' {r}).Nonempty) :
    ∃ m < F.ncut (τ x), F.extendCut r j x = F.cut (τ x) m x ∧
      F'.extendCut (h.lab r) j (h.toHomeomorph x) =
        F'.cut (τ' (h.toHomeomorph x)) m (h.toHomeomorph x) :=
  land_eq_of_val hF.hasSingularLimits hF'.hasSingularLimits hF'.1 h c.toOrderIso
    (isoOver_val hF hF' h c) (ncut_eq_of_isoOver hF hF' h c) hj hx hx' hr

end Transport

/-! ### Landing data -/

section Land

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}

/-- **Landing data** of two 1-mesh families over a stratified homeomorphism of their bases: the
numbers of cuts agree, and the cut `j` over a stratum `r` lands, at a point of the closure of `r`,
on cuts of the same index in both families. This is all the bundle isomorphism uses of an
isomorphism of entrance path 1-truss bundles. -/
structure LandData (F : MeshFamily τ) (F' : MeshFamily τ') (h : StratHomeo τ τ') : Prop where
  ncut : ∀ x : X, F'.ncut (τ' (h.toHomeomorph x)) = F.ncut (τ x)
  land : ∀ {r : I} {j : ℕ}, j < F.ncut r → ∀ {x : X}, x ∈ closure (τ ⁻¹' {r}) →
    h.toHomeomorph x ∈ closure (τ' ⁻¹' {h.lab r}) → (τ ⁻¹' {r}).Nonempty →
    ∃ m < F.ncut (τ x), F.extendCut r j x = F.cut (τ x) m x ∧
      F'.extendCut (h.lab r) j (h.toHomeomorph x) =
        F'.cut (τ' (h.toHomeomorph x)) m (h.toHomeomorph x)

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')]

/-- The landing data of an isomorphism of entrance path posets taking the sheet `(s, k)` to
`(lab s, k)` and keeping numbers of cuts, between families with singular limits. -/
lemma LandData.of_val {F : MeshFamily τ} {F' : MeshFamily τ'} (hL : F.HasSingularLimits)
    (hL' : F'.HasSingularLimits) (hB' : F'.IsBundle) (h : StratHomeo τ τ')
    (e : FPos F.tot ≃o FPos F'.tot) (he : ∀ a, (e a).1 = (h.lab a.1.1, a.1.2))
    (hn : ∀ x, F'.ncut (τ' (h.toHomeomorph x)) = F.ncut (τ x)) : LandData F F' h :=
  ⟨hn, fun hj _ hx hx' hr ↦ land_eq_of_val hL hL' hB' h e he hn hj hx hx' hr⟩

/-- The landing data of an isomorphism of entrance path 1-truss bundles of closed bundles. -/
lemma LandData.of_isoOver {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle)
    (hF' : F'.IsClosedBundle) (h : StratHomeo τ τ')
    (c : (F.entrBundle hF).IsoOver (F'.entrBundle hF') h.fposIso) : LandData F F' h :=
  ⟨ncut_eq_of_isoOver hF hF' h c, fun hj _ hx hx' hr ↦ land_eq hF hF' h c hj hx hx' hr⟩

end Land

/-! ### The cut pair of two closed bundles -/

section Cuts

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {F : MeshFamily τ}
  {P : Type w} [PartialOrder P]

lemma closedSupp (hF : F.IsClosedBundle) (x : X) : F.supp x = Icc (F.lo x) (F.hi x) := by
  obtain ⟨hlo, hhi⟩ := hF.2 x
  ext y
  simp only [supp, mem_Icc]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.elim le_of_lt fun h ↦ h.2.ge, h₂.elim le_of_lt fun h ↦ h.2.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.lt_or_eq.imp id fun h ↦ ⟨hlo, h.symm⟩, h₂.lt_or_eq.imp id fun h ↦ ⟨hhi, h⟩⟩

lemma label_symm (M : CellModel τ P) (v : OrdReal P) :
    τ (M.φ.symm v) = M.ι (OrdReal.leastVertex v) := by
  rw [M.label, Homeomorph.apply_symm_apply]

lemma mem_closure_symm (M : CellModel τ P) {z : P} {v : OrdReal P} (hv : v ∈ spanned (Ici z)) :
    M.φ.symm v ∈ closure (τ ⁻¹' {M.ι z}) := by
  rw [M.closure_preimage_label]
  simp only [mem_preimage, Homeomorph.apply_symm_apply]
  exact hv

lemma extendCut_self (M : CellModel τ P) {v : OrdReal P} {m : ℕ}
    (hm : m < F.ncut (M.ι (OrdReal.leastVertex v))) :
    F.extendCut (M.ι (OrdReal.leastVertex v)) m (M.φ.symm v) =
      F.cut (M.ι (OrdReal.leastVertex v)) m (M.φ.symm v) :=
  extendCut_eq_cut_of_continuousOn hm (label_symm M v)

/-- Heights agree where comparisons with the cuts agree. -/
lemma height_eq_of_cmp' {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
    {F' : MeshFamily τ'} {b : X} {b' : X'} (hk : F.ncut (τ b) = F'.ncut (τ' b')) {y y' : ℝ}
    (hlt : ∀ i < F.ncut (τ b), F.cut (τ b) i b < y ↔ F'.cut (τ' b') i b' < y')
    (heq : ∀ i < F.ncut (τ b), F.cut (τ b) i b = y ↔ F'.cut (τ' b') i b' = y') :
    F.height b y = F'.height b' y' := by
  have hb : F.below b y = F'.below b' y' := by
    unfold below
    rw [← hk]
    exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ hlt i (Finset.mem_range.1 hi))
  have hc : y ∈ F.cutSet b ↔ y' ∈ F'.cutSet b' := by
    rw [mem_cutSet, mem_cutSet, ← hk]
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ heq i hi
  unfold height
  rw [hb]
  by_cases h : y ∈ F.cutSet b
  · simp [h, hc.1 h]
  · simp [h, mt hc.2 h]

end Cuts

section CutPairOf

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
  (h : StratHomeo τ τ') (L : LandData F F' h)
  {P : Type w} [PartialOrder P] (M : CellModel τ' P)

lemma comap_symm_apply (v : OrdReal P) :
    h.toHomeomorph ((M.comap h).φ.symm v) = M.φ.symm v := by
  change h.toHomeomorph (h.toHomeomorph.symm (M.φ.symm v)) = _
  rw [Homeomorph.apply_symm_apply]

lemma comap_apply (x : X) : (M.comap h).φ x = M.φ (h.toHomeomorph x) := rfl

lemma lab_comap_ι (z : P) : h.lab ((M.comap h).ι z) = M.ι z := by
  change h.lab (h.labInv (M.ι z)) = M.ι z
  rw [← M.label_pt z, h.lab_labInv]

include L in
lemma ncut_comap (z : P) : F'.ncut (M.ι z) = F.ncut ((M.comap h).ι z) := by
  have := L.ncut ((M.comap h).pt z)
  rwa [h.comm, (M.comap h).label_pt, lab_comap_ι] at this

include L in
/-- The cuts of the second bundle are strictly increasing over each open dual cell. -/
lemma cutPair_g_lt (z : P) {i j : ℕ} (hij : i < j) (hj : j < F.ncut ((M.comap h).ι z))
    {v : OrdReal P} (hv : v ∈ dualCell z) :
    F'.extendCut (M.ι z) i (M.φ.symm v) < F'.extendCut (M.ι z) j (M.φ.symm v) := by
  have hτ : τ' (M.φ.symm v) = M.ι z := by rw [label_symm M v]; exact congrArg _ hv
  have hj' : j < F'.ncut (M.ι z) := by rw [ncut_comap h L M]; exact hj
  rw [extendCut_eq_cut_of_continuousOn (hij.trans hj') hτ,
    extendCut_eq_cut_of_continuousOn hj' hτ]
  have := F'.cut_lt (M.φ.symm v) hij (by rw [hτ]; exact hj')
  rwa [hτ] at this

/-- **The cut pair of two closed 1-mesh bundles with isomorphic entrance path 1-truss bundles**,
over the cellular model of the base of the second. -/
def cutPair [Finite P] : Interp.CutPair P where
  A := univ
  isLowerSet_A := isLowerSet_univ
  n z := F.ncut ((M.comap h).ι z)
  f z j v := F.extendCut ((M.comap h).ι z) j ((M.comap h).φ.symm v)
  g z j v := F'.extendCut (M.ι z) j (M.φ.symm v)
  n_pos z _ := (minH_maxH_of_closed hF.2 ((M.comap h).stratum z)).1
  continuousOn_f z _ j hj := (hF.hasSingularLimits.continuousOn_extendCut hj).comp
    (M.comap h).φ.symm.continuous.continuousOn fun _ hv ↦ mem_closure_symm _ hv.1
  continuousOn_g z _ j hj := ((hF'.hasSingularLimits.continuousOn_extendCut
    (by rw [ncut_comap h L M]; exact hj)).comp
    M.φ.symm.continuous.continuousOn fun _ hv ↦ mem_closure_symm _ hv).mono inter_subset_left
  bdd_g z _ j hj := Interp.bdd_of_continuousOn ((hF'.hasSingularLimits.continuousOn_extendCut
    (by rw [ncut_comap h L M]; exact hj)).comp
    M.φ.symm.continuous.continuousOn fun _ hv ↦ mem_closure_symm _ hv) _
  f_lt z _ i j hij hj v hv := by
    have hτ : τ ((M.comap h).φ.symm v) = (M.comap h).ι z := by
      rw [label_symm (M.comap h) v]; exact congrArg _ hv
    rw [extendCut_eq_cut_of_continuousOn (hij.trans hj) hτ,
      extendCut_eq_cut_of_continuousOn hj hτ]
    have := F.cut_lt ((M.comap h).φ.symm v) hij (by rw [hτ]; exact hj)
    rwa [hτ] at this
  g_mono z _ _ _ hij hj _ hv := (cutPair_g_lt h L M z hij hj hv).le
  land z _ j hj v hv := by
    have hv := hv.1
    have hx := mem_closure_symm (M.comap h) hv
    have hx' : h.toHomeomorph ((M.comap h).φ.symm v) ∈
        closure (τ' ⁻¹' {h.lab ((M.comap h).ι z)}) := by
      rw [comap_symm_apply, lab_comap_ι]; exact mem_closure_symm M hv
    obtain ⟨m, hm, he, he'⟩ := L.land hj hx hx'
      ⟨(M.comap h).pt z, (M.comap h).label_pt z⟩
    rw [label_symm (M.comap h) v] at hm he
    rw [comap_symm_apply, lab_comap_ι, label_symm M v] at he'
    refine ⟨m, hm, ?_, ?_⟩
    · rw [he, extendCut_self _ hm]
    · rw [he', extendCut_self _ (by rw [ncut_comap h L M]; exact hm)]
  land_zero z _ v hv := by
    have hv := hv.1
    have hx := mem_closure_symm (M.comap h) hv
    have hxs := subset_closure (show (M.comap h).φ.symm v ∈
      τ ⁻¹' {(M.comap h).ι (OrdReal.leastVertex v)} from label_symm _ v)
    have hy := mem_closure_symm M hv
    have hys := subset_closure (show M.φ.symm v ∈ τ' ⁻¹' {M.ι (OrdReal.leastVertex v)} from
      label_symm _ v)
    refine ⟨?_, ?_⟩
    · rw [extendCut_zero_eq_lo hF hx ((minH_maxH_of_closed hF.2 ((M.comap h).stratum z)).1),
        extendCut_zero_eq_lo hF hxs
          ((minH_maxH_of_closed hF.2 ((M.comap h).stratum (OrdReal.leastVertex v))).1)]
    · rw [extendCut_zero_eq_lo hF' hy ((minH_maxH_of_closed hF'.2 (M.stratum z)).1),
        extendCut_zero_eq_lo hF' hys
          ((minH_maxH_of_closed hF'.2 (M.stratum (OrdReal.leastVertex v))).1)]
  land_last z _ v hv := by
    have hv := hv.1
    have hx := mem_closure_symm (M.comap h) hv
    have hxs := subset_closure (show (M.comap h).φ.symm v ∈
      τ ⁻¹' {(M.comap h).ι (OrdReal.leastVertex v)} from label_symm _ v)
    have hy := mem_closure_symm M hv
    have hys := subset_closure (show M.φ.symm v ∈ τ' ⁻¹' {M.ι (OrdReal.leastVertex v)} from
      label_symm _ v)
    refine ⟨?_, ?_⟩
    · rw [extendCut_last_eq_hi hF hx ((minH_maxH_of_closed hF.2 ((M.comap h).stratum z)).1),
        extendCut_last_eq_hi hF hxs
          ((minH_maxH_of_closed hF.2 ((M.comap h).stratum (OrdReal.leastVertex v))).1)]
    · rw [← ncut_comap h L M, ← ncut_comap h L M,
        extendCut_last_eq_hi hF' hy ((minH_maxH_of_closed hF'.2 (M.stratum z)).1),
        extendCut_last_eq_hi hF' hys
          ((minH_maxH_of_closed hF'.2 (M.stratum (OrdReal.leastVertex v))).1)]

lemma cutPair_gStrict [Finite P] : (cutPair hF hF' h L M).GStrict :=
  fun z _ _ _ hij hj _ hv ↦ cutPair_g_lt h L M z hij hj hv

end CutPairOf

/-! ### The bundle isomorphism -/

/-! ### Homeomorphisms from local compactness -/

/-- **A continuous bijection is a homeomorphism** if every point of the target has a
neighbourhood that is the image of a compact set: the inverse is continuous on each such image
(compact to Hausdorff).  This replaces compactness of the whole source for bundle isomorphisms
over non-compact (partial cellular) bases. -/
theorem continuous_symm_of_isCompact_image_mem_nhds {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space W] (e : Z ≃ W) (he : Continuous e)
    (hloc : ∀ w, ∃ T : Set Z, IsCompact T ∧ e '' T ∈ 𝓝 w) : Continuous e.symm := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  obtain ⟨T, hT, hTw⟩ := hloc w
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  let g : T → e '' T := fun z ↦ ⟨e z, mem_image_of_mem _ z.2⟩
  have hg : Continuous g := (he.comp continuous_subtypeVal).subtype_mk _
  have hbij : Function.Bijective g :=
    ⟨fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab)),
      fun ⟨_, z, hz, hzw⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
  set G := Equiv.ofBijective g hbij
  have hG : Continuous G.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := G) hg).symm.continuous
  have hon : ContinuousOn e.symm (e '' T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (e '' T).domRestrict e.symm = Subtype.val ∘ G.symm := by
      funext w'
      exact e.symm_apply_eq.2 (congrArg Subtype.val (G.apply_symm_apply w')).symm
    rw [this]
    exact continuous_subtypeVal.comp hG
  exact hon.continuousAt hTw

section Kappa

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}

lemma isCompact_total {F : MeshFamily τ} (hF : F.IsClosedBundle) [CompactSpace X] :
    IsCompact F.total := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := F.lo) hF.1.continuous_lo.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := F.hi) hF.1.continuous_hi.continuousOn
  have hcl : IsClosed {q : X × ℝ | F.lo q.1 ≤ q.2 ∧ q.2 ≤ F.hi q.1} :=
    (isClosed_le (hF.1.continuous_lo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hF.1.continuous_hi.comp continuous_fst))
  have heq : F.total = {q : X × ℝ | F.lo q.1 ≤ q.2 ∧ q.2 ≤ F.hi q.1} := by
    ext q
    change q.2 ∈ F.supp q.1 ↔ _
    rw [closedSupp hF]
    rfl
  rw [heq]
  refine (isCompact_univ.prod (isCompact_Icc (a := -A) (b := B))).of_isClosed_subset hcl ?_
  rintro q ⟨h1, h2⟩
  have e1 := hA q.1 trivial
  have e2 := hB q.1 trivial
  rw [Real.norm_eq_abs, abs_le] at e1 e2
  exact ⟨trivial, by linarith, by linarith⟩

variable {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
  (h : StratHomeo τ τ') (L : LandData F F' h)
  {P : Type w} [PartialOrder P] [Finite P] (M : CellModel τ' P)

/-- The cut pair, read at a point of the base. -/
lemma cutPair_f (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPair hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ x)) i ((M.comap h).φ x) =
      F.cut (τ x) i x := by
  change F.extendCut _ i ((M.comap h).φ.symm ((M.comap h).φ x)) = _
  rw [Homeomorph.symm_apply_apply, ← (M.comap h).label x]
  exact extendCut_eq_cut_of_continuousOn hi rfl

lemma cutPair_g (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (cutPair hF hF' h L M).g (OrdReal.leastVertex ((M.comap h).φ x)) i ((M.comap h).φ x) =
      F'.cut (τ' (h.toHomeomorph x)) i (h.toHomeomorph x) := by
  change F'.extendCut _ i (M.φ.symm (M.φ (h.toHomeomorph x))) = _
  rw [Homeomorph.symm_apply_apply, comap_apply, ← M.label (h.toHomeomorph x)]
  exact extendCut_eq_cut_of_continuousOn
    (by rw [L.ncut]; exact hi) rfl

lemma cutPair_n (x : X) :
    (cutPair hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ x)) = F.ncut (τ x) := by
  change F.ncut _ = _
  rw [← (M.comap h).label x]

lemma supp_eq_cutPair (x : X) : F.supp x =
    Icc ((cutPair hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ x)) 0 ((M.comap h).φ x))
      ((cutPair hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ x))
        ((cutPair hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ x)) - 1)
        ((M.comap h).φ x)) := by
  have hpos := (F.lo_cut x (hF.2 x).1).1
  rw [cutPair_n, cutPair_f hF hF' h L M x hpos, cutPair_f hF hF' h L M x (by omega),
    closedSupp hF, (F.lo_cut x (hF.2 x).1).2, (F.hi_cut x (hF.2 x).2).2]

lemma supp_eq_cutPair' (x : X) : F'.supp (h.toHomeomorph x) =
    Icc ((cutPair hF hF' h L M).g (OrdReal.leastVertex ((M.comap h).φ x)) 0 ((M.comap h).φ x))
      ((cutPair hF hF' h L M).g (OrdReal.leastVertex ((M.comap h).φ x))
        ((cutPair hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ x)) - 1)
        ((M.comap h).φ x)) := by
  have hpos := (F.lo_cut x (hF.2 x).1).1
  have hk := L.ncut x
  rw [cutPair_n, cutPair_g hF hF' h L M x hpos, cutPair_g hF hF' h L M x (by omega),
    closedSupp hF', (F'.lo_cut _ (hF'.2 _).1).2, ← hk, (F'.hi_cut _ (hF'.2 _).2).2]

variable [Fintype P] [DecidableEq P]

/-- **The bundle isomorphism**, as a map of total spaces. -/
def kappa (q : F.total) : F'.total :=
  ⟨(h.toHomeomorph q.1.1, (cutPair hF hF' h L M).G ((M.comap h).φ q.1.1) q.1.2), by
    change _ ∈ F'.supp _
    rw [supp_eq_cutPair' hF hF' h L M]
    have := q.2
    change q.1.2 ∈ F.supp q.1.1 at this
    rw [supp_eq_cutPair hF hF' h L M] at this
    exact (cutPair hF hF' h L M).G_mem_Icc trivial rfl this⟩

lemma continuous_kappa : Continuous (kappa hF hF' h L M) :=
  Continuous.subtype_mk ((h.toHomeomorph.continuous.comp (continuous_fst.comp
    continuous_subtypeVal)).prodMk (((cutPair hF hF' h L M).continuous_Gp rfl).comp
      (((M.comap h).φ.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal)))) _

omit [Fintype P] [DecidableEq P] in
lemma mem_Icc_kappa (q : F.total) : q.1.2 ∈ Icc
    ((cutPair hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ q.1.1)) 0 ((M.comap h).φ q.1.1))
    ((cutPair hF hF' h L M).f (OrdReal.leastVertex ((M.comap h).φ q.1.1))
      ((cutPair hF hF' h L M).n (OrdReal.leastVertex ((M.comap h).φ q.1.1)) - 1)
      ((M.comap h).φ q.1.1)) := by
  have := q.2
  change q.1.2 ∈ F.supp q.1.1 at this
  rwa [supp_eq_cutPair hF hF' h L M] at this

/-- **The bundle isomorphism keeps heights.** -/
lemma height_kappa (q : F.total) :
    F'.height (kappa hF hF' h L M q).1.1 (kappa hF hF' h L M q).1.2 = F.height q.1.1 q.1.2 := by
  set D := cutPair hF hF' h L M
  set x := q.1.1
  have hy := mem_Icc_kappa hF hF' h L M q
  have hk := L.ncut x
  refine (height_eq_of_cmp' hk.symm (fun i hi ↦ ?_) (fun i hi ↦ ?_)).symm
  · rw [← cutPair_f hF hF' h L M x hi, ← cutPair_g hF hF' h L M x hi]
    exact D.lt_iff_lt_G (cutPair_gStrict hF hF' h L M) trivial rfl hy
      (by rw [cutPair_n]; exact hi)
  · rw [← cutPair_f hF hF' h L M x hi, ← cutPair_g hF hF' h L M x hi]
    exact D.eq_iff_eq_G (cutPair_gStrict hF hF' h L M) trivial rfl hy
      (by rw [cutPair_n]; exact hi)

lemma kappa_strictMono {q q' : F.total} (hb : q.1.1 = q'.1.1) (hlt : q.1.2 < q'.1.2) :
    (kappa hF hF' h L M q).1.2 < (kappa hF hF' h L M q').1.2 := by
  have hy := mem_Icc_kappa hF hF' h L M q
  have hy' := mem_Icc_kappa hF hF' h L M q'
  rw [← hb] at hy'
  change (cutPair hF hF' h L M).G _ q.1.2 < (cutPair hF hF' h L M).G _ q'.1.2
  rw [← hb]
  exact (cutPair hF hF' h L M).strictMonoOn_G (cutPair_gStrict hF hF' h L M) trivial rfl hy hy'
    hlt

lemma kappa_injective : Function.Injective (kappa hF hF' h L M) := by
  intro q q' he
  have he' := congrArg Subtype.val he
  simp only [kappa, Prod.mk.injEq, h.toHomeomorph.injective.eq_iff] at he'
  obtain ⟨hb, hy⟩ := he'
  refine Subtype.ext (Prod.ext hb ?_)
  rcases lt_trichotomy q.1.2 q'.1.2 with hlt | heq | hlt
  · exact absurd hy (kappa_strictMono hF hF' h L M hb hlt).ne
  · exact heq
  · exact absurd hy (kappa_strictMono hF hF' h L M hb.symm hlt).ne'

lemma kappa_surjective : Function.Surjective (kappa hF hF' h L M) := by
  rintro ⟨⟨x', y'⟩, hq⟩
  set x := h.toHomeomorph.symm x'
  have hx : h.toHomeomorph x = x' := h.toHomeomorph.apply_symm_apply x'
  have hq' : y' ∈ F'.supp (h.toHomeomorph x) := by rw [hx]; exact hq
  rw [supp_eq_cutPair' hF hF' h L M] at hq'
  obtain ⟨y, hy, hGy⟩ := (cutPair hF hF' h L M).exists_G_eq trivial rfl hq'
  have hyx : y ∈ F.supp x := by rw [supp_eq_cutPair hF hF' h L M]; exact hy
  exact ⟨⟨(x, y), hyx⟩, Subtype.ext (Prod.ext hx hGy)⟩

/-- **The bundle isomorphism is a homeomorphism** of total spaces (compact to Hausdorff). -/
def kappaHomeo : F.total ≃ₜ F'.total :=
  haveI : CompactSpace X := (M.comap h).φ.symm.compactSpace
  haveI : T2Space X' := M.φ.isEmbedding.t2Space
  haveI : CompactSpace F.total := isCompact_iff_compactSpace.1 (isCompact_total hF)
  (continuous_kappa hF hF' h L M).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨kappa_injective hF hF' h L M, kappa_surjective hF hF' h L M⟩)

@[simp] lemma kappaHomeo_apply (q : F.total) :
    kappaHomeo hF hF' h L M q = kappa hF hF' h L M q := rfl

/-- **The bundle isomorphism as a stratified homeomorphism** of total stratifications: the sheet
`(s, k)` goes to `(lab s, k)`. -/
def kappaStrat : StratHomeo F.tot F'.tot where
  toHomeomorph := kappaHomeo hF hF' h L M
  lab t := (h.lab t.1, t.2)
  labInv t := (h.labInv t.1, t.2)
  comm q := Prod.ext (h.comm q.1.1) (height_kappa hF hF' h L M q)
  comm_symm q' := by
    obtain ⟨q, rfl⟩ := kappa_surjective hF hF' h L M q'
    have hq : (kappaHomeo hF hF' h L M).symm (kappa hF hF' h L M q) = q :=
      (kappaHomeo hF hF' h L M).symm_apply_apply q
    rw [hq]
    refine Prod.ext ?_ (height_kappa hF hF' h L M q).symm
    change τ q.1.1 = h.labInv (τ' (h.toHomeomorph q.1.1))
    rw [h.comm, h.labInv_lab]

lemma kappaStrat_fst (q : F.total) :
    ((kappaStrat hF hF' h L M).toHomeomorph q).1.1 = h.toHomeomorph q.1.1 := rfl

lemma kappaStrat_symm_fst (q' : F'.total) :
    ((kappaStrat hF hF' h L M).toHomeomorph.symm q').1.1 = h.toHomeomorph.symm q'.1.1 := by
  obtain ⟨q, rfl⟩ := kappa_surjective hF hF' h L M q'
  change ((kappaHomeo hF hF' h L M).symm (kappaHomeo hF hF' h L M q)).1.1 = _
  rw [Homeomorph.symm_apply_apply]
  exact (h.toHomeomorph.symm_apply_apply q.1.1).symm

/-- **The bundle isomorphism** (DD Constr 4.92, closed case, over a regular cell base) as a map of
1-mesh bundles over the stratified homeomorphism of the bases. -/
def kappaHom : Hom F F' h.toStratMap where
  toStratMap := (kappaStrat hF hF' h L M).toStratMap
  fst _ := rfl
  mono q q' hb hle := by
    rcases hle.lt_or_eq with hlt | heq
    · exact (kappa_strictMono hF hF' h L M hb hlt).le
    · have : q = q' := Subtype.ext (Prod.ext hb heq)
      rw [this]

/-- **The inverse bundle isomorphism.** -/
def kappaInvHom : Hom F' F h.symm.toStratMap where
  toStratMap := (kappaStrat hF hF' h L M).symm.toStratMap
  fst q' := kappaStrat_symm_fst hF hF' h L M q'
  mono q₁ q₂ hb hle := by
    set k := kappaStrat hF hF' h L M
    by_contra hlt
    push Not at hlt
    have hb' : (k.toHomeomorph.symm q₂).1.1 = (k.toHomeomorph.symm q₁).1.1 := by
      rw [kappaStrat_symm_fst, kappaStrat_symm_fst, hb]
    have := kappa_strictMono hF hF' h L M hb' hlt
    change (k.toHomeomorph (k.toHomeomorph.symm q₂)).1.2 <
      (k.toHomeomorph (k.toHomeomorph.symm q₁)).1.2 at this
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    exact absurd hle (not_le.2 this)

lemma kappaInvHom_kappaHom (q : F.total) :
    (kappaInvHom hF hF' h L M).toFun ((kappaHom hF hF' h L M).toFun q) = q :=
  (kappaStrat hF hF' h L M).toHomeomorph.symm_apply_apply q

lemma kappaHom_kappaInvHom (q' : F'.total) :
    (kappaHom hF hF' h L M).toFun ((kappaInvHom hF hF' h L M).toFun q') = q' :=
  (kappaStrat hF hF' h L M).toHomeomorph.apply_symm_apply q'

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm τ')] in
include M in
/-- **Conservativity for closed 1-mesh bundles over a regular cell base** (DD Prop 4.86,
closed case): closed 1-mesh bundles over stratified homeomorphic bases, one of them with a cellular
model, whose entrance path 1-truss bundles are isomorphic over the homeomorphism, are isomorphic
over it, by mutually inverse maps of 1-mesh bundles. -/
theorem exists_hom_of_isoOver (c : (F.entrBundle hF).IsoOver (F'.entrBundle hF') h.fposIso) :
    ∃ (k : Hom F F' h.toStratMap) (k' : Hom F' F h.symm.toStratMap),
      (∀ q, k'.toFun (k.toFun q) = q) ∧ ∀ q', k.toFun (k'.toFun q') = q' :=
  let L := LandData.of_isoOver hF hF' h c
  ⟨kappaHom hF hF' h L M, kappaInvHom hF hF' h L M, kappaInvHom_kappaHom hF hF' h L M,
    kappaHom_kappaInvHom hF hF' h L M⟩

end Kappa

end MeshFamily

end FCT.Mesh
