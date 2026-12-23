module

public import FCT.Realization.BundleGen

/-!
# Entrance path trusses of closed meshes

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Constr 4.74 (entrance path 1-truss
bundles), Def 4.76 (entrance path truss bundles), Notn 4.78 (the functor `ETrs`);
`docs/ReferenceResults.md` row DD6.

Let `F` be a family of 1-meshes over `(B, σ)`, with `Entr σ` antisymmetric.  Its total entrance path
poset `FPos F.tot` (the nonempty sheets, ordered by entrance paths) maps to `FPos σ` by the base
label (`MeshFamily.fproj`).

* **The fibres are 1-trusses** (`MeshFamily.fibStr`), for every family.  The fibre over a base
  stratum `s` is the set of nonempty heights over `s`, an interval of `ℕ` (`tot_nonempty_iff`).
  The frame order is the order of heights and the dimension is the parity: odd heights (cuts) are
  singular.  The face order is `FibRel` (`MeshFamily.closureMeets_same_iff`).
* **The arrow fibres are bordisms**, for closed 1-mesh bundles (`MeshFamily.entrBundle`).  Over
  one formal entrance path `r → s` the relation is the interval relation of the landing map `ψ` of
  cuts (**`MeshFamily.closureMeets_iff_intRel`**): the extended section of the cut `i` over `r`
  lands on the cut `ψ i` over every point of `s` in the closure of `r`
  (`IsBundle.extendCut_eq_of_eq`), and the closure of a sheet is the region between the extended
  sections of its walls (`HasSingularLimits.closure_between`).  It is a bordism by
  `FCT.Truss.isBordism_of_heights`.  Over a chain the arrow fibre is a bordism by
  `FCT.Truss.isBordism_of_generators`, with uniqueness of singular lifts from constructibility.
* **`FCT.Mesh.ETrs`**: the entrance path truss of a closed `n`-mesh bundle over a posetal base, an
  `n`-truss bundle over the entrance path poset of the base (`FCT.Truss.Tower`).  Over the point,
  `ETrs` of a closed `n`-mesh is an `n`-truss over the point.

The closed case is a narrowing: DD's construction applies to all 1-mesh bundles.  For open ends
the walls of the outer interval sheets are framing bounds rather than cuts.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Mesh

universe u v

section Instances

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}

/-- The entrance path poset of a posetal stratification. -/
instance FPos.instPartialOrder [h : Fact (IsEntrAntisymm τ)] : PartialOrder (FPos τ) :=
  FPos.partialOrder h.out

lemma FPos.le_def [Fact (IsEntrAntisymm τ)] {a b : FPos τ} : a ≤ b ↔ Entr τ a.1 b.1 := Iff.rfl

end Instances

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

namespace MeshFamily

instance fact_tot [Fact (IsEntrAntisymm σ)] (F : MeshFamily σ) :
    Fact (IsEntrAntisymm F.tot) :=
  ⟨F.isEntrAntisymm_tot Fact.out⟩

variable (F : MeshFamily σ)

/-! ### Small lemmas with the base stratum named -/

variable {F} in
lemma cut_le_cut_iff' {b : B} {s : S} (hb : σ b = s) {j k : ℕ} (hj : j < F.ncut s)
    (hk : k < F.ncut s) : F.cut s j b ≤ F.cut s k b ↔ j ≤ k := by
  subst hb; exact F.cut_le_cut_iff hj hk

variable {F} in
lemma cut_le_iff_height' {b : B} {s : S} (hb : σ b = s) {y : ℝ} {j : ℕ} (hj : j < F.ncut s) :
    F.cut s j b ≤ y ↔ 2 * j + 1 ≤ F.height b y := by
  subst hb; exact F.cut_le_iff_height hj

variable {F} in
lemma le_cut_iff_height' {b : B} {s : S} (hb : σ b = s) {y : ℝ} {j : ℕ} (hj : j < F.ncut s) :
    y ≤ F.cut s j b ↔ F.height b y ≤ 2 * j + 1 := by
  subst hb; exact F.le_cut_iff_height hj

variable {F} in
lemma cut_injective' {b : B} {s : S} (hb : σ b = s) {j k : ℕ} (hj : j < F.ncut s)
    (hk : k < F.ncut s) (h : F.cut s j b = F.cut s k b) : j = k := by
  subst hb; exact F.cut_injective hj hk h

/-! ### The fibres -/

variable [Fact (IsEntrAntisymm σ)]

/-- The projection of entrance path posets, by the base label. -/
def fproj : FPos F.tot →o FPos σ where
  toFun t := ⟨t.1.1, by
    obtain ⟨p, hp⟩ := t.2
    have hp : F.tot p = t.1 := hp
    exact ⟨p.1.1, congrArg Prod.fst hp⟩⟩
  monotone' _ _ h := entr_fst h

@[simp] lemma fproj_val (t : FPos F.tot) : (F.fproj t).1 = t.1.1 := rfl

/-- The fibre of the entrance path poset over a base stratum. -/
abbrev Fib (x : FPos σ) : Type v := {e : FPos F.tot // F.fproj e = x}

variable {F} {x : FPos σ}

/-- The height of a sheet of the fibre. -/
def ht (e : F.Fib x) : ℕ := e.1.1.2

lemma Fib.fst (e : F.Fib x) : e.1.1.1 = x.1 := by
  rw [← fproj_val]; exact congrArg Subtype.val e.2

lemma Fib.eq (e : F.Fib x) : e.1.1 = (x.1, ht e) := Prod.ext (Fib.fst e) rfl

lemma Fib.nonempty (e : F.Fib x) : (F.tot ⁻¹' {(x.1, ht e)}).Nonempty := by
  have := e.1.2; rwa [Fib.eq e] at this

lemma ht_injective : Function.Injective (ht (F := F) (x := x)) := fun a b h ↦
  Subtype.ext (Subtype.ext (by rw [Fib.eq a, Fib.eq b, h]))

lemma ht_mem (e : F.Fib x) : F.minH x.1 ≤ ht e ∧ ht e ≤ F.maxH x.1 :=
  (tot_nonempty_iff.1 (Fib.nonempty e)).2

/-- The sheet of a given height in the fibre. -/
def Fib.mk (x : FPos σ) {k : ℕ} (h₁ : F.minH x.1 ≤ k) (h₂ : k ≤ F.maxH x.1) : F.Fib x :=
  ⟨⟨(x.1, k), tot_nonempty_iff.2 ⟨x.2, h₁, h₂⟩⟩, Subtype.ext rfl⟩

@[simp] lemma ht_mk {k : ℕ} (h₁ : F.minH x.1 ≤ k) (h₂ : k ≤ F.maxH x.1) :
    ht (Fib.mk (F := F) x h₁ h₂) = k := rfl

lemma exists_ht_iff {k : ℕ} : (∃ e : F.Fib x, ht e = k) ↔ F.minH x.1 ≤ k ∧ k ≤ F.maxH x.1 :=
  ⟨fun ⟨e, he⟩ ↦ he ▸ ht_mem e, fun ⟨h₁, h₂⟩ ↦ ⟨Fib.mk x h₁ h₂, rfl⟩⟩

omit [Fact (IsEntrAntisymm σ)] in
lemma minH_le_maxH (x : FPos σ) : F.minH x.1 ≤ F.maxH x.1 := by
  obtain ⟨b, hb⟩ := x.2
  have hb : σ b = x.1 := hb
  obtain ⟨y, hy⟩ := (F.fib b).nonempty
  have h₁ := minH_le_height (F := F) hy
  have h₂ := height_le_maxH (F := F) hy
  rw [hb] at h₁ h₂
  omega

/-- The face order of a fibre is `FibRel` on heights. -/
lemma Fib.le_iff {a b : F.Fib x} : a ≤ b ↔ FibRel (ht a) (ht b) := by
  change Entr F.tot a.1.1 b.1.1 ↔ _
  rw [Fib.eq a, Fib.eq b]
  exact entr_same_iff Fact.out (Fib.nonempty a) (Fib.nonempty b)

lemma Fib.lt_iff {a b : F.Fib x} : a < b ↔ FibRel (ht a) (ht b) ∧ ht a ≠ ht b := by
  rw [lt_iff_le_and_ne, Fib.le_iff]
  exact and_congr_right' ⟨fun h e ↦ h (ht_injective e), fun h e ↦ h (e ▸ rfl)⟩

variable (F) in
/-- **The fibre 1-truss** over a base stratum: heights ordered as numbers, odd heights singular. -/
def fibStr (x : FPos σ) : OneTrussStr (F.Fib x) where
  frame := LinearOrder.lift' ht ht_injective
  dim e := if ht e % 2 = 0 then 1 else 0
  finite := by
    refine Finite.of_injective (β := Fin (2 * F.ncut x.1 + 1))
      (fun e ↦ ⟨ht e, ?_⟩) fun a b h ↦ ht_injective (congrArg Fin.val h)
    have := (ht_mem e).2
    unfold maxH at this
    omega
  nonempty := ⟨Fib.mk x le_rfl (minH_le_maxH x)⟩
  dim_of_lt a b h := by
    obtain ⟨h₁, h₂⟩ := Fib.lt_iff.1 h
    unfold FibRel at h₁
    constructor
    · simp only [show ht a % 2 = 0 by omega, ite_true]
    · simp only [show ¬ ht b % 2 = 0 by omega, ite_false]
  lt_or_gt_iff a b := by
    have hcov : ∀ a b : F.Fib x,
        @CovBy _ (LinearOrder.lift' ht ht_injective).toLT a b ↔ ht b = ht a + 1 := by
      intro a b
      change (ht a < ht b ∧ ∀ ⦃c : F.Fib x⦄, ht a < ht c → ¬ ht c < ht b) ↔ _
      constructor
      · rintro ⟨h₁, h₂⟩
        by_contra hne
        have hm := ht_mem a
        have hm' := ht_mem b
        exact h₂ (c := Fib.mk x (k := ht a + 1) (by omega) (by omega)) (by simp) (by simp; omega)
      · intro h
        exact ⟨by omega, fun c h₁ h₂ ↦ by omega⟩
    rw [hcov, hcov, Fib.lt_iff, Fib.lt_iff]
    unfold FibRel
    omega

lemma fibStr_fLT {a b : F.Fib x} : (F.fibStr x).FLT a b ↔ ht a < ht b := Iff.rfl

lemma fibStr_dim (a : F.Fib x) : (F.fibStr x).dim a = if ht a % 2 = 0 then 1 else 0 := rfl

/-! ### Formal entrance paths over one base step, closed case -/

omit [Fact (IsEntrAntisymm σ)] in
/-- The minimal and maximal heights of a closed fibre. -/
lemma minH_maxH_of_closed (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (x : FPos σ) :
    1 ≤ F.ncut x.1 ∧ F.minH x.1 = 1 ∧ F.maxH x.1 = 2 * F.ncut x.1 - 1 := by
  obtain ⟨b, hb⟩ := x.2
  have hb : σ b = x.1 := hb
  obtain ⟨h₁, h₂⟩ := hcl b
  have := (F.lo_cut b h₁).1
  rw [hb] at h₁ h₂ this
  simp [minH, maxH, h₁, h₂]
  omega

omit [Fact (IsEntrAntisymm σ)] in
/-- The closure of a sheet of a closed family with singular limits, between its walls. -/
lemma closure_sheet_eq (hL : F.HasSingularLimits) {r : S} {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ 2 * F.ncut r - 1) :
    closure (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(r, k)})) =
      {p | p.1 ∈ closure (σ ⁻¹' {r}) ∧
        F.extendCut r (if k % 2 = 1 then k / 2 else k / 2 - 1) p.1 ≤ p.2 ∧
        p.2 ≤ F.extendCut r (k / 2) p.1} := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · have hi₁ : 1 ≤ i := by omega
    have hin : i < F.ncut r := by omega
    simp only [show ¬ (2 * i) % 2 = 1 by omega, ite_false, show 2 * i / 2 = i by omega]
    rw [image_reg_sheet hi₁ hin]
    refine hL.closure_between (by omega) hin (fun p hp ↦ ⟨hp.1, hp.2.1.le, hp.2.2.le⟩)
      fun a ha s hs ↦ ?_
    have hlt := F.cut_lt a (i := i - 1) (j := i) (by omega) (ha ▸ hin)
    rw [ha] at hlt
    have h3 := mul_pos hs.1 (sub_pos.2 hlt)
    have h4 := mul_pos (sub_pos.2 hs.2) (sub_pos.2 hlt)
    exact ⟨ha, by nlinarith, by nlinarith⟩
  · have hin : i < F.ncut r := by omega
    simp only [show (2 * i + 1) % 2 = 1 by omega, ite_true, show (2 * i + 1) / 2 = i by omega]
    rw [F.image_sheet hin]
    refine hL.closure_between le_rfl hin ?_ fun a ha s _ ↦ ⟨a, ha, Prod.ext rfl (by ring)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, le_rfl, le_rfl⟩

omit [Fact (IsEntrAntisymm σ)] in
/-- The extension of the first (last) cut of a closed family is the lower (upper) bound. -/
lemma extendCut_zero_eq_lo (hF : F.IsClosedBundle) {r : S} {b : B}
    (hb : b ∈ closure (σ ⁻¹' {r})) (hn : 0 < F.ncut r) : F.extendCut r 0 b = F.lo b := by
  have : NeBot (𝓝[σ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  refine tendsto_nhds_unique (hF.hasSingularLimits.tendsto_extendCut hn hb) ?_
  refine ((hF.1.continuous_lo.tendsto b).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : σ a = r)
  have := (F.lo_cut a (hF.2 a).1).2
  rw [ha] at this
  exact this.symm

omit [Fact (IsEntrAntisymm σ)] in
lemma extendCut_last_eq_hi (hF : F.IsClosedBundle) {r : S} {b : B}
    (hb : b ∈ closure (σ ⁻¹' {r})) (hn : 0 < F.ncut r) :
    F.extendCut r (F.ncut r - 1) b = F.hi b := by
  have : NeBot (𝓝[σ ⁻¹' {r}] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  refine tendsto_nhds_unique (hF.hasSingularLimits.tendsto_extendCut (by omega) hb) ?_
  refine ((hF.1.continuous_hi.tendsto b).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : σ a = r)
  have := (F.hi_cut a (hF.2 a).2).2
  rw [ha] at this
  exact this.symm

/-- **Formal entrance paths over one base step are an interval relation.**  Over a formal
entrance path `x → y` of the base, a closed 1-mesh bundle has a monotone landing map `ψ` of cut
indices preserving both ends, and the formal entrance paths from the sheets over `x` to those
over `y` are `IntRel ψ` on heights. -/
theorem closureMeets_iff_intRel (hF : F.IsClosedBundle) {x y : FPos σ}
    (hxy : ClosureMeets σ x.1 y.1) :
    ∃ ψ : ℕ → ℕ, (∀ i j, i ≤ j → j < F.ncut x.1 → ψ i ≤ ψ j) ∧ ψ 0 = 0 ∧
      ψ (F.ncut x.1 - 1) = F.ncut y.1 - 1 ∧
      ∀ (a : F.Fib x) (b : F.Fib y), ClosureMeets F.tot a.1.1 b.1.1 ↔ IntRel ψ (ht a) (ht b) := by
  have hL := hF.hasSingularLimits
  obtain ⟨hnx, hminx, hmaxx⟩ := minH_maxH_of_closed hF.2 x
  obtain ⟨hny, hminy, hmaxy⟩ := minH_maxH_of_closed hF.2 y
  obtain ⟨b₀, hb₀, hb₀y⟩ := hxy
  have hb₀y : σ b₀ = y.1 := hb₀y
  -- the landing map
  have hland : ∀ i, i < F.ncut x.1 → ∃ j < F.ncut y.1,
      F.extendCut x.1 i b₀ = F.cut y.1 j b₀ := fun i hi ↦ by
    obtain ⟨j, hj, he, -⟩ := hL.extendCut_eq hi hb₀
    rw [hb₀y] at hj he
    exact ⟨j, hj, he⟩
  classical
  let ψ : ℕ → ℕ := fun i ↦ if h : i < F.ncut x.1 then (hland i h).choose else 0
  have hψ : ∀ i (hi : i < F.ncut x.1), ψ i < F.ncut y.1 ∧
      ∀ b ∈ closure (σ ⁻¹' {x.1}), σ b = y.1 →
        F.extendCut x.1 i b = F.cut y.1 (ψ i) b := by
    intro i hi
    have hs := (hland i hi).choose_spec
    simp only [ψ, hi, dite_true]
    exact ⟨hs.1, fun b hb hby ↦ hF.1.extendCut_eq_of_eq hL hi hb₀ hb hb₀y hby hs.1 hs.2⟩
  have hmono : ∀ i j, i ≤ j → j < F.ncut x.1 → ψ i ≤ ψ j := by
    intro i j hij hj
    have hi : i < F.ncut x.1 := hij.trans_lt hj
    have := hL.extendCut_le hij hj hb₀
    rw [(hψ i hi).2 b₀ hb₀ hb₀y, (hψ j hj).2 b₀ hb₀ hb₀y] at this
    exact (cut_le_cut_iff' hb₀y (hψ i hi).1 (hψ j hj).1).1 this
  have h0 : ψ 0 = 0 := by
    have he := (hψ 0 (by omega)).2 b₀ hb₀ hb₀y
    rw [extendCut_zero_eq_lo hF hb₀ (by omega)] at he
    have hlo := (F.lo_cut b₀ (hF.2 b₀).1).2
    rw [hb₀y] at hlo
    exact cut_injective' hb₀y (hψ 0 (by omega)).1 (by omega) (he.symm.trans hlo.symm)
  have htop : ψ (F.ncut x.1 - 1) = F.ncut y.1 - 1 := by
    have he := (hψ (F.ncut x.1 - 1) (by omega)).2 b₀ hb₀ hb₀y
    rw [extendCut_last_eq_hi hF hb₀ (by omega)] at he
    have hhi := (F.hi_cut b₀ (hF.2 b₀).2).2
    rw [hb₀y] at hhi
    exact cut_injective' hb₀y (hψ _ (by omega)).1 (by omega) (he.symm.trans hhi.symm)
  refine ⟨ψ, hmono, h0, htop, fun a b ↦ ?_⟩
  -- the walls of the sheet of `a`
  set k := ht a
  set k' := ht b
  have hk := ht_mem a
  have hk' := ht_mem b
  rw [hminx, hmaxx] at hk
  rw [hminy, hmaxy] at hk'
  set l := if k % 2 = 1 then k / 2 else k / 2 - 1 with hl_def
  have hl : l < F.ncut x.1 := by rw [hl_def]; split_ifs <;> omega
  have hu : k / 2 < F.ncut x.1 := by omega
  have hIL : IL ψ k = 2 * ψ l + 1 := by simp only [IL, hl_def]; split_ifs <;> rfl
  have hIU : IU ψ k = 2 * ψ (k / 2) + 1 := rfl
  have hcl := closure_sheet_eq hL (r := x.1) hk.1 hk.2
  rw [Fib.eq a, Fib.eq b, IntRel, hIL, hIU]
  constructor
  · rintro ⟨q, hq, hqe⟩
    have hqe : F.tot q = (y.1, k') := hqe
    have hqs : σ q.1.1 = y.1 := congrArg Prod.fst hqe
    have hqh : F.height q.1.1 q.1.2 = k' := congrArg Prod.snd hqe
    rw [closure_subtype, hcl] at hq
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq
    rw [← hl_def, (hψ l hl).2 _ hq₁ hqs] at hq₂
    rw [(hψ _ hu).2 _ hq₁ hqs] at hq₃
    rw [cut_le_iff_height' hqs (hψ l hl).1, hqh] at hq₂
    rw [le_cut_iff_height' hqs (hψ _ hu).1, hqh] at hq₃
    exact ⟨hq₂, hq₃⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨y', hy', hy'k⟩ := exists_height (F := F) b₀ (k := k')
      (by rw [hb₀y, hminy]; exact hk'.1) (by rw [hb₀y, hmaxy]; exact hk'.2)
    have hmem : ((b₀, y') : B × ℝ) ∈
        closure (((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(x.1, k)})) := by
      rw [hcl]
      refine ⟨hb₀, ?_, ?_⟩
      · show F.extendCut x.1 l b₀ ≤ y'
        rw [(hψ l hl).2 _ hb₀ hb₀y, cut_le_iff_height' hb₀y (hψ l hl).1, hy'k]
        exact h₁
      · show y' ≤ F.extendCut x.1 (k / 2) b₀
        rw [(hψ _ hu).2 _ hb₀ hb₀y, le_cut_iff_height' hb₀y (hψ _ hu).1, hy'k]
        exact h₂
    refine ⟨⟨(b₀, y'), hy'⟩, ?_, ?_⟩
    · rw [closure_subtype]; exact hmem
    · show F.tot ⟨(b₀, y'), hy'⟩ = (y.1, k')
      simp [tot, hb₀y, hy'k]

/-! ### The entrance path 1-truss bundle -/

/-- Singular sheets have unique singular lifts, by constructibility. -/
lemma Fib.uniq (hF : F.IsBundle) {x y : FPos σ} (hxy : x ≤ y) (a : F.Fib x)
    (b b' : F.Fib y) (ha : (F.fibStr x).dim a = 0) (_hb : (F.fibStr y).dim b = 0)
    (_hb' : (F.fibStr y).dim b' = 0) (h : a.1 ≤ b.1) (h' : a.1 ≤ b'.1) : b = b' := by
  rw [fibStr_dim] at ha
  have ha : ht a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (ht a) with e | e
    · simp [e] at ha
    · exact e
  obtain ⟨p, hp⟩ := Fib.nonempty a
  have hp : F.tot p = (x.1, ht a) := hp
  have hpx : σ p.1.1 = x.1 := congrArg Prod.fst hp
  have hsing : F.IsSing (F.tot p) := by
    refine ⟨ht a / 2, ?_, by rw [hp]; simp only; omega⟩
    have := (ht_mem a).2
    unfold maxH at this
    rw [hp]; simp only; omega
  obtain ⟨u, -, huniq⟩ := hF.constructible x.1 y.1 hxy p hpx hsing
  have e₁ := huniq b.1.1 (Fib.fst b) (by rw [hp, ← Fib.eq a]; exact h)
  have e₂ := huniq b'.1.1 (Fib.fst b') (by rw [hp, ← Fib.eq a]; exact h')
  exact Subtype.ext (Subtype.ext (e₁.trans e₂.symm))

/-- Over one base stratum the formal entrance paths are the face order of the fibre, the identity
bordism. -/
lemma isBordism_self (x : FPos σ) :
    IsBordism (F.fibStr x) (F.fibStr x) (fun a b ↦ ClosureMeets F.tot a.1.1 b.1.1) :=
  (IsBordism.id _).congr fun a b ↦ by
    change a ≤ b ↔ _
    rw [Fib.le_iff, Fib.eq a, Fib.eq b, closureMeets_same_iff (Fib.nonempty a) (Fib.nonempty b)]

variable (F) in
/-- The entrance path 1-truss bundle of a family whose formal entrance paths over each base step are
bordisms, and whose singular sheets have unique singular lifts. -/
def entrBundleOf (hstep : ∀ x y : FPos σ, ClosureMeets σ x.1 y.1 →
      IsBordism (F.fibStr x) (F.fibStr y) (fun a b ↦ ClosureMeets F.tot a.1.1 b.1.1))
    (huniq : ∀ x y : FPos σ, x ≤ y → ∀ (a : F.Fib x) (b b' : F.Fib y),
      (F.fibStr x).dim a = 0 → (F.fibStr y).dim b = 0 → (F.fibStr y).dim b' = 0 →
        a.1 ≤ b.1 → a.1 ≤ b'.1 → b = b') :
    Truss.Bundle (FPos σ) (FPos F.tot) where
  proj := F.fproj
  fibre := F.fibStr
  arrow {_ _} hxy :=
    isBordism_of_generators (G := fun x y : FPos σ ↦ ClosureMeets σ x.1 y.1)
      (C := fun a b : FPos F.tot ↦ ClosureMeets F.tot a.1 b.1)
      (fun x y h ↦ FPos.reflTransGen_of_entr x h y.2)
      (fun a b h ↦ FPos.reflTransGen_of_entr a h b.2)
      (fun _ _ h ↦ Relation.ReflTransGen.single h)
      (fun _ _ h ↦ closureMeets_fst h) hstep huniq hxy

/-- Formal entrance paths over one base step of a closed 1-mesh bundle form a bordism. -/
theorem isBordism_step (hF : F.IsClosedBundle) {x y : FPos σ} (hxy : ClosureMeets σ x.1 y.1) :
    IsBordism (F.fibStr x) (F.fibStr y) (fun a b ↦ ClosureMeets F.tot a.1.1 b.1.1) := by
  obtain ⟨ψ, hmono, h0, htop, hR⟩ := closureMeets_iff_intRel hF hxy
  obtain ⟨hnx, hminx, hmaxx⟩ := minH_maxH_of_closed hF.2 x
  obtain ⟨hny, hminy, hmaxy⟩ := minH_maxH_of_closed hF.2 y
  exact isBordism_of_heights (F.fibStr x) (F.fibStr y) ht ht ht_injective ht_injective
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) fibStr_dim fibStr_dim
    (fun _ _ ↦ Fib.le_iff) (fun _ _ ↦ Fib.le_iff) (n := F.ncut x.1) (n' := F.ncut y.1)
    (fun k ↦ by rw [exists_ht_iff, hminx, hmaxx]) (fun k ↦ by rw [exists_ht_iff, hminy, hmaxy])
    hmono h0 htop _ hR

variable (F) in
/-- **The entrance path 1-truss bundle** of a closed 1-mesh bundle over a posetal base
(DD Constr 4.74). -/
def entrBundle (hF : F.IsClosedBundle) : Truss.Bundle (FPos σ) (FPos F.tot) :=
  F.entrBundleOf (fun _ _ ↦ isBordism_step hF) (fun _ _ hxy ↦ Fib.uniq hF.1 hxy)

variable (F) in
/-- The entrance path 1-truss bundle of any family over a base whose entrance path poset is discrete,
for instance the point. -/
def entrBundleDisc (hdisc : ∀ x y : FPos σ, x ≤ y → x = y) :
    Truss.Bundle (FPos σ) (FPos F.tot) :=
  F.entrBundleOf
    (fun x y hxy ↦ by
      obtain rfl := hdisc x y (Relation.ReflTransGen.single hxy)
      exact isBordism_self x)
    (fun x y hxy a b b' ha _ _ h h' ↦ by
      obtain rfl := hdisc x y hxy
      rw [fibStr_dim] at ha
      have ha : ht a % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (ht a) with e | e
        · simp [e] at ha
        · exact e
      have h₁ := Fib.le_iff.1 (show a ≤ b from h)
      have h₂ := Fib.le_iff.1 (show a ≤ b' from h')
      unfold FibRel at h₁ h₂
      exact ht_injective (by omega))

@[simp] lemma entrBundle_proj (hF : F.IsClosedBundle) (t : FPos F.tot) :
    ((F.entrBundle hF).proj t).1 = t.1.1 := rfl

@[simp] lemma entrBundle_fibre (hF : F.IsClosedBundle) (x : FPos σ) :
    (F.entrBundle hF).fibre x = F.fibStr x := rfl

end MeshFamily

/-! ### The entrance path truss functor on objects -/

/-- **The entrance path truss** `ETrs` of a closed `n`-mesh bundle over a posetal base
(DD Def 4.76): the tower of entrance path 1-truss bundles of its stages. -/
def ETrs : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.IsClosedTower →
    Truss.Tower n (PartOrd.of (FPos σ))
  | 0, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩ =>
    ⟨PartOrd.of (FPos F.tot), F.entrBundle hF, ETrs T hT⟩

instance : Fact (IsEntrAntisymm pointStrat.{u, v}) := ⟨isEntrAntisymm_pointStrat⟩

end FCT.Mesh
