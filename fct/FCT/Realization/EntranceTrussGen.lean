module

public import FCT.Realization.General
public import FCT.Mesh.Compact
public import FCT.Mesh.Unibranch

/-!
# Entrance path truss bundles of general 1-mesh bundles

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Constr 4.74 (entrance path 1-truss
bundles) and Def 4.76, for general (open, closed or mixed) 1-mesh bundles;
`docs/ReferenceResults.md` row DD6.

The sheets of a 1-mesh bundle `F` with singular limits are sheets of its fibrewise
compactification `F.compact` (F2, `image_tot_eq_image_compact`), which is a closed 1-mesh bundle
(`IsBundle.compact`), and formal entrance paths between them are the same
(**`MeshFamily.closureMeets_compact_iff`**).  So the fibres of the entrance path poset of `F` are
those of `F.compact` with the new frame ends removed (`fibCompact`, `exists_fibCompact`), and the
step bordisms of `F` are restrictions of those of `F.compact`:

* **`FCT.Truss.IsBordism.restrictTo`**: a bordism restricts to sub-1-trusses omitting only
  singular elements, provided singular elements of the source land in the target subtruss.  Here
  this is constructibility of `F`: the lift in `F.compact` of an old singular sheet is the shift of
  its lift in `F`.
* **`MeshFamily.isBordism_step_of_isBundle`**, generalizing `closureMeets_iff_intRel` and
  `isBordism_step` to open ends; **`MeshFamily.isEntrBundle_of_isBundle`**: every 1-mesh bundle with
  singular limits has an entrance path 1-truss bundle (`MeshFamily.entrBundleGen`), in particular
  every 1-mesh bundle over a unibranch base (**`isEntrBundle_of_isUnibranch`**, by F2's
  `IsBundle.hasSingularLimits_of_isUnibranch`).
* **`MeshTower.hasEntrBundles_of_isBundleTower`**: `ETrsGen` applies to mesh bundle towers whose stages
  have singular limits.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

/-! ### Restricting bordisms -/

namespace FCT.Truss.IsBordism

universe u v u' v'

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {T' : Type u'} [PartialOrder T'] {S' : Type v'} [PartialOrder S']
  {X : OneTrussStr T} {Y : OneTrussStr S} {X' : OneTrussStr T'} {Y' : OneTrussStr S'}
  {R' : T' → S' → Prop}

/-- **Restricting a bordism** to sub-1-trusses which omit only singular elements: if the
singular elements of the source land in the target subtruss, the restricted relation is a
bordism. -/
theorem restrictTo (h : IsBordism X' Y' R') (e : T → T') (f : S → S')
    (he : ∀ a b, e a ≤ e b ↔ a ≤ b) (hf : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (heF : ∀ a b, X'.FLT (e a) (e b) ↔ X.FLT a b) (hfF : ∀ a b, Y'.FLT (f a) (f b) ↔ Y.FLT a b)
    (hed : ∀ a, X'.dim (e a) = X.dim a) (hfd : ∀ a, Y'.dim (f a) = Y.dim a)
    (hreg : ∀ a', X'.dim a' = 1 → ∃ a, e a = a')
    (hsing : ∀ a b', X.dim a = 0 → Y'.dim b' = 0 → R' (e a) b' → ∃ b, f b = b')
    (hne : ∃ a b, R' (e a) (f b)) :
    IsBordism X Y (fun a b ↦ R' (e a) (f b)) where
  nonempty := hne
  mono _ _ _ _ ha hb hr := h.mono ((he _ _).2 ha) ((hf _ _).2 hb) hr
  sing_exists a ha := by
    obtain ⟨b', hb', hab⟩ := h.sing_exists (e a) (by rw [hed]; exact ha)
    obtain ⟨b, rfl⟩ := hsing a b' ha hb' hab
    exact ⟨b, by rw [← hfd]; exact hb', hab⟩
  sing_unique a b b' hb hb' h₁ h₂ ha := by
    have := h.sing_unique (e a) (f b) (f b') (by rw [hfd]; exact hb) (by rw [hfd]; exact hb')
      h₁ h₂ (by rw [hed]; exact ha)
    exact le_antisymm ((hf _ _).1 this.le) ((hf _ _).1 this.ge)
  reg_exists b hb := by
    obtain ⟨a', ha', hab⟩ := h.reg_exists (f b) (by rw [hfd]; exact hb)
    obtain ⟨a, rfl⟩ := hreg a' ha'
    exact ⟨a, by rw [← hed]; exact ha', hab⟩
  reg_unique a a' b ha ha' h₁ h₂ hb := by
    have := h.reg_unique (e a) (e a') (f b) (by rw [hed]; exact ha) (by rw [hed]; exact ha')
      h₁ h₂ (by rw [hfd]; exact hb)
    exact le_antisymm ((he _ _).1 this.le) ((he _ _).1 this.ge)
  bimono _ _ _ _ haa hbb h₁ h₂ := h.bimono ((heF _ _).2 haa) ((hfF _ _).2 hbb) h₁ h₂

end FCT.Truss.IsBordism

namespace FCT.Mesh

namespace MeshFamily

universe u v

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)

/-! ### Sheets of a family inside its compactification -/

omit [TopologicalSpace B] in
lemma closureMeets_subtype_iff {Y : Type*} [TopologicalSpace Y] {Z : Set Y} {I : Type*}
    (τ : Z → I) (r s : I) :
    ClosureMeets τ r s ↔ (closure (((↑) : Z → Y) '' (τ ⁻¹' {r})) ∩ (↑) '' (τ ⁻¹' {s})).Nonempty :=
  ⟨fun ⟨x, hx, hs⟩ ↦ ⟨x, closure_subtype.1 hx, x, hs, rfl⟩, by
    rintro ⟨_, h1, x, hs, rfl⟩; exact ⟨x, closure_subtype.2 h1, hs⟩⟩

variable {F}

/-- Formal entrance paths between strata of a family are those of its compactification. -/
theorem closureMeets_compact_iff {t u : S × ℕ} (ht : (F.tot ⁻¹' {t}).Nonempty)
    (hu : (F.tot ⁻¹' {u}).Nonempty) :
    ClosureMeets F.tot t u ↔ ClosureMeets F.compact.tot (F.shift t) (F.shift u) := by
  rw [closureMeets_subtype_iff, closureMeets_subtype_iff, image_tot_eq_image_compact ht,
    image_tot_eq_image_compact hu]

lemma nonempty_shift {t : S × ℕ} (ht : (F.tot ⁻¹' {t}).Nonempty) :
    (F.compact.tot ⁻¹' {F.shift t}).Nonempty := by
  have h := (ht.image ((↑) : F.total → B × ℝ))
  rw [image_tot_eq_image_compact ht] at h
  exact h.of_image

omit [TopologicalSpace B] in
lemma Entr.nonempty {Y : Type*} [TopologicalSpace Y] {I : Type*} {τ : Y → I} {t u : I}
    (h : Entr τ t u) (ht : (τ ⁻¹' {t}).Nonempty) : (τ ⁻¹' {u}).Nonempty := by
  induction h with
  | refl => exact ht
  | tail _ hs _ => exact hs.nonempty_right

theorem entr_compact {t u : S × ℕ} (_ht : (F.tot ⁻¹' {t}).Nonempty) (h : Entr F.tot t u) :
    Entr F.compact.tot (F.shift t) (F.shift u) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact ih.tail ((closureMeets_compact_iff hs.nonempty_left hs.nonempty_right).1 hs)

variable [Fact (IsEntrAntisymm σ)]

/-- A sheet of the fibre, as a sheet of the compactified fibre. -/
def fibCompact {x : FPos σ} (a : F.Fib x) : F.compact.Fib x :=
  ⟨⟨F.shift a.1.1, nonempty_shift a.1.2⟩, Subtype.ext (Fib.fst a)⟩

lemma ht_fibCompact {x : FPos σ} (a : F.Fib x) : ht (fibCompact a) = ht a + 2 * F.loNew x.1 := by
  change a.1.1.2 + 2 * F.loNew a.1.1.1 = _
  rw [Fib.fst a]; rfl

omit [Fact (IsEntrAntisymm σ)] in
lemma compact_minH (s : S) : F.compact.minH s = 1 := by
  unfold minH; simp [compact]

omit [Fact (IsEntrAntisymm σ)] in
lemma compact_maxH (s : S) :
    F.compact.maxH s = 2 * (F.loNew s + F.ncut s + F.hiNew s) - 1 := by
  unfold maxH; simp [compact]

/-- The sheets of the compactified fibre that are not new ends come from the fibre. -/
lemma exists_fibCompact {x : FPos σ} (a' : F.compact.Fib x)
    (h₁ : F.loNew x.1 = 1 → 2 ≤ ht a')
    (h₂ : F.hiNew x.1 = 1 → ht a' ≤ 2 * (F.loNew x.1 + F.ncut x.1)) :
    ∃ a, fibCompact a = a' := by
  have hm := ht_mem a'
  rw [compact_minH, compact_maxH] at hm
  have hl := F.loNew_le x.1
  have hh := F.hiNew_le x.1
  have hmin : F.minH x.1 ≤ ht a' - 2 * F.loNew x.1 := by
    unfold minH; unfold loNew at h₁ hl ⊢; split_ifs at h₁ hl ⊢ <;> omega
  have hmax : ht a' - 2 * F.loNew x.1 ≤ F.maxH x.1 := by
    unfold maxH; unfold hiNew at h₂ hh hm; split_ifs at h₂ hh hm ⊢ <;> omega
  refine ⟨Fib.mk x hmin hmax, ht_injective ?_⟩
  rw [ht_fibCompact, ht_mk]
  unfold loNew at h₁ ⊢; split_ifs at h₁ ⊢ <;> omega

lemma fibCompact_le_iff {x : FPos σ} (a b : F.Fib x) : fibCompact a ≤ fibCompact b ↔ a ≤ b := by
  rw [Fib.le_iff, Fib.le_iff, ht_fibCompact, ht_fibCompact]
  unfold FibRel; omega

lemma isSing_of_dim {x : FPos σ} {a : F.Fib x} (ha : (F.fibStr x).dim a = 0) :
    ht a % 2 = 1 := by
  rw [fibStr_dim] at ha
  rcases Nat.mod_two_eq_zero_or_one (ht a) with e | e
  · simp [e] at ha
  · exact e

/-- **Formal entrance paths over one base step of a 1-mesh bundle with singular limits form a
bordism**: they are the formal entrance paths of its compactification, a closed 1-mesh bundle,
between old sheets. -/
theorem isBordism_step_of_isBundle (hF : F.IsBundle) (hL : F.HasSingularLimits) {x y : FPos σ}
    (hxy : ClosureMeets σ x.1 y.1) :
    IsBordism (F.fibStr x) (F.fibStr y) (fun a b ↦ ClosureMeets F.tot a.1.1 b.1.1) := by
  obtain ⟨hFc, -⟩ := hF.compact hL
  have h' := isBordism_step hFc hxy
  have hsing : ∀ (a : F.Fib x) (b' : F.compact.Fib y), (F.fibStr x).dim a = 0 →
      (F.compact.fibStr y).dim b' = 0 →
      ClosureMeets F.compact.tot (fibCompact a).1.1 b'.1.1 → ∃ b, fibCompact b = b' := by
    intro a b' ha _ hab
    have hodd := isSing_of_dim ha
    obtain ⟨p, hp⟩ := a.1.2
    have hp : F.tot p = a.1.1 := hp
    have hpx : σ p.1.1 = x.1 := (congrArg Prod.fst hp).trans (Fib.fst a)
    have hsing : F.IsSing (F.tot p) := by
      refine ⟨ht a / 2, ?_, ?_⟩
      · have := (ht_mem a).2
        unfold maxH at this
        rw [hp, Fib.fst a]; omega
      · rw [hp]; change ht a = _; omega
    obtain ⟨u, ⟨hu₁, hu₂, -⟩, -⟩ := hF.constructible x.1 y.1 (.single hxy) p hpx hsing
    set pc : F.compact.total := ⟨p.1, total_subset_compact p.2⟩
    have hpc : F.compact.tot pc = F.shift (F.tot p) := compact_tot p
    have hsingc : F.compact.IsSing (F.compact.tot pc) := by
      obtain ⟨i, hi, hi'⟩ := hsing
      rw [hpc]
      refine ⟨F.loNew (F.tot p).1 + i, ?_, ?_⟩
      · show F.loNew (F.tot p).1 + i <
          F.loNew (F.tot p).1 + F.ncut (F.tot p).1 + F.hiNew (F.tot p).1
        omega
      · change (F.tot p).2 + 2 * F.loNew (F.tot p).1 = _; omega
    obtain ⟨uc, -, huniqc⟩ := hFc.1.constructible x.1 y.1 (.single hxy) pc hpx hsingc
    have e₁ : b'.1.1 = uc := huniqc _ (Fib.fst b') (by
      rw [hpc, hp]; exact .single hab)
    have e₂ : F.shift u = uc := huniqc _ hu₁ (by rw [hpc]; exact entr_compact ⟨p, rfl⟩ hu₂)
    obtain ⟨q, hq⟩ := Entr.nonempty hu₂ ⟨p, rfl⟩
    have hq : F.tot q = u := hq
    have hb' : ht b' = u.2 + 2 * F.loNew y.1 := by
      change b'.1.1.2 = _; rw [e₁, ← e₂, ← hu₁]; rfl
    refine exists_fibCompact b' (fun _ ↦ by omega) fun _ ↦ ?_
    have := height_le q
    have hqu : F.height q.1.1 q.1.2 = u.2 := congrArg Prod.snd hq
    have hqs : σ q.1.1 = y.1 := (congrArg Prod.fst hq).trans hu₁
    rw [hqs] at this
    omega
  refine (h'.restrictTo fibCompact fibCompact fibCompact_le_iff fibCompact_le_iff
      (fun a b ↦ by rw [fibStr_fLT, fibStr_fLT, ht_fibCompact, ht_fibCompact]; omega)
      (fun a b ↦ by rw [fibStr_fLT, fibStr_fLT, ht_fibCompact, ht_fibCompact]; omega)
      (fun a ↦ by
        have : (ht a + 2 * F.loNew x.1) % 2 = ht a % 2 := by omega
        rw [fibStr_dim, fibStr_dim, ht_fibCompact, this])
      (fun a ↦ by
        have : (ht a + 2 * F.loNew y.1) % 2 = ht a % 2 := by omega
        rw [fibStr_dim, fibStr_dim, ht_fibCompact, this])
      (fun a' ha' ↦ ?_) hsing ?_).congr fun a b ↦
    (closureMeets_compact_iff a.1.2 b.1.2).symm
  · -- regular sheets of the compactified fibre are old
    rw [fibStr_dim] at ha'
    have he : ht a' % 2 = 0 := by by_contra h; simp [h] at ha'
    have hm := ht_mem a'
    rw [compact_minH, compact_maxH] at hm
    exact exists_fibCompact a' (fun _ ↦ by omega) fun _ ↦ by omega
  · -- some sheets are related
    by_cases hs : ∃ a : F.Fib x, (F.fibStr x).dim a = 0
    · obtain ⟨a, ha⟩ := hs
      obtain ⟨b', hb', hab⟩ := h'.sing_exists (fibCompact a) (by
        have : (ht a + 2 * F.loNew x.1) % 2 = ht a % 2 := by omega
        rw [fibStr_dim, ht_fibCompact, this, ← fibStr_dim]; exact ha)
      obtain ⟨b, rfl⟩ := hsing a b' ha hb' hab
      exact ⟨a, b, hab⟩
    · simp only [not_exists] at hs
      obtain ⟨b₀, hb₀⟩ := x.2
      have hb₀ : σ b₀ = x.1 := hb₀
      have hmm := minH_le_maxH (F := F) x
      have hn : F.ncut x.1 = 0 := by
        by_contra hn
        have h1 : F.minH x.1 ≤ 1 := by unfold minH; split_ifs <;> omega
        have h2 : 1 ≤ F.maxH x.1 := by unfold maxH; split_ifs <;> omega
        exact hs (Fib.mk x h1 h2) (by rw [fibStr_dim, ht_mk]; rfl)
      have hlo : F.loNew x.1 = 1 := by
        unfold loNew; split_ifs with h
        · have := (F.lo_cut b₀ (hb₀ ▸ h)).1; rw [hb₀] at this; omega
        · rfl
      have hhi : F.hiNew x.1 = 1 := by
        unfold hiNew; split_ifs with h
        · have := (F.hi_cut b₀ (hb₀ ▸ h)).1; rw [hb₀] at this; omega
        · rfl
      obtain ⟨ψ, -, h0, htop, hR⟩ := closureMeets_iff_intRel hFc hxy
      have hmin : F.minH x.1 ≤ 0 := by
        unfold minH; unfold loNew at hlo; split_ifs at hlo ⊢; omega
      set a := Fib.mk x hmin (Nat.zero_le _)
      obtain ⟨b⟩ : Nonempty (F.Fib y) := ⟨Fib.mk y le_rfl (minH_le_maxH y)⟩
      refine ⟨a, b, (hR (fibCompact a) (fibCompact b)).2 ?_⟩
      have hm := ht_mem (fibCompact b)
      rw [compact_minH, compact_maxH] at hm
      have hx2 : F.compact.ncut x.1 = 2 := by
        change F.loNew x.1 + F.ncut x.1 + F.hiNew x.1 = 2; omega
      rw [hx2] at htop
      have ha2 : ht (fibCompact a) = 2 := by rw [ht_fibCompact, hlo, ht_mk]
      rw [ha2]
      refine ⟨?_, ?_⟩
      · have : IL ψ 2 = 1 := by simp [IL, h0]
        omega
      · simp only [IU]
        change _ ≤ 2 * ψ (2 - 1) + 1
        rw [htop]
        change _ ≤ 2 * (F.loNew y.1 + F.ncut y.1 + F.hiNew y.1 - 1) + 1
        omega

/-- **1-mesh bundles with singular limits have entrance path truss bundles** (DD Constr 4.74):
formal entrance paths over every base arrow form a bordism. -/
theorem isEntrBundle_of_isBundle (hF : F.IsBundle) (hL : F.HasSingularLimits) : F.IsEntrBundle :=
  (F.entrBundleOf (fun _ _ h ↦ isBordism_step_of_isBundle hF hL h)
    (fun _ _ hxy ↦ Fib.uniq hF hxy)).arrow

/-- **1-mesh bundles over unibranch bases have entrance path truss bundles.** -/
theorem isEntrBundle_of_isUnibranch (hF : F.IsBundle) (hU : IsUnibranch σ) : F.IsEntrBundle :=
  isEntrBundle_of_isBundle hF (hF.hasSingularLimits_of_isUnibranch hU)

/-- Open 1-mesh bundles with singular limits have entrance path truss bundles. -/
theorem isEntrBundle_of_isOpenBundle (hF : F.IsOpenBundle) (hL : F.HasSingularLimits) : F.IsEntrBundle :=
  isEntrBundle_of_isBundle hF.1 hL

end MeshFamily

end FCT.Mesh

namespace FCT.Mesh.MeshTower

universe u v

/-- Every stage of a mesh tower has singular limits. -/
def HasSingularLimits : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩ => F.HasSingularLimits ∧ HasSingularLimits T

/-- **Mesh bundle towers with singular limits have entrance path truss towers**, so `ETrsGen`
applies to them. -/
theorem hasEntrBundles_of_isBundleTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) →
    T.IsBundleTower → T.HasSingularLimits → T.HasEntrBundles
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩, ⟨hL, hLT⟩ =>
    ⟨MeshFamily.isEntrBundle_of_isBundle hF hL, hasEntrBundles_of_isBundleTower T hT hLT⟩

end FCT.Mesh.MeshTower
