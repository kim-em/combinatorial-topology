module

public import FCT.ManifoldDiagram.CornerModel
public import FCT.ManifoldDiagram.PlainTame

/-!
# Compact framed charts: regularity, corner points and radiality

MD arXiv:2208.13758, Rmk. 2.1.9 in the compact case (Defn. 2.1.11), the first steps of
"compact framed conical ⇒ compact tame framed conical" (the open case is `PlainTame`).

* Continuous maps of intervals that are locally injective are injective
  (`injOn_of_locallyInjOn`).
* Regularity of framed corner embeddings `U : 𝕀^σ → Z`, for arbitrary supports `Z`: every stage
  map is continuous (`FramedCornerEmb.continuous_val`) and injective
  (`FramedCornerEmb.injective_val`).  Local injectivity descends from the top stage
  (`FramedCornerEmb.locInj_of_succ`: near a point the fibre maps all pass through one value),
  and injectivity then ascends (the fibre maps are locally injective maps of intervals).  So every
  fibre map is strictly monotone on its corner interval, and on each level all fibre maps have the
  same orientation (`FramedCornerEmb.fib_orient`).
* Into supports of closed meshes (`NMesh.ClosedSupp`, whose projections are open maps) every stage
  map is open (`FramedCornerEmb.isOpenMap_φ`), so an embedding; open corner points go to interior
  points of fibres and closed corner ends to fibre ends (`fib_mem_Ioo`, `fib_neg_one`, `fib_one`).
  The chart restricts to a homeomorphism onto the preimage of a support (`preHomeo`), whose fibre
  bounds are continuous when the ends of that support lie in the image (`fibBdd_pre`).
* Shrinking charts: affine reparametrisations of corner cubes (`IsCornerAff`,
  `FramedCornerEmb.aff`) move a compact framed conical chart to one at a corner point
  (`CompactFramedConicalAt.cornerFramedConicalAt`), which can be made radial
  (`isCornerRadialChart_of_cone`) and increasing on every level
  (`CompactFramedConicalAt.exists_incrRadialChart`).
* Pushing meshes keeps singular limits (`exists_pushTower'`), and lower embeddings can be built from
  stage setoids without openness of the projections (`exists_lowerEmb_of_stageSetoid'`).
* The reduction: MD Thm. 2.3.8 holds for closed normalized meshes given `RadialCornerTame`, that
  increasing radial corner charts at corner points are compact tame
  (`IsClosedNormalizedOf.isCompactCombMDiag_iff_of_radialCornerTame`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss Set.Notation


/-- **Preimages of intervals under increasing maps of intervals**: if `f` is strictly increasing
and continuous on an interval `I` and takes the values `inf A`, `sup A` at `s₀`, `s₁`, the
preimage of the order connected set `A` has infimum `s₀` and supremum `s₁`. -/
theorem preimage_interval_bounds {I A : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : StrictMonoOn f I) (hc : ContinuousOn f I) (hA : A.OrdConnected) (hAne : A.Nonempty)
    (hAb : BddBelow A ∧ BddAbove A) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ I) (h₁ : s₁ ∈ I)
    (e₀ : f s₀ = sInf A) (e₁ : f s₁ = sSup A) :
    {t | t ∈ I ∧ f t ∈ A} ⊆ Icc s₀ s₁ ∧ {t | t ∈ I ∧ f t ∈ A}.Nonempty ∧
      sInf {t | t ∈ I ∧ f t ∈ A} = s₀ ∧ sSup {t | t ∈ I ∧ f t ∈ A} = s₁ := by
  set P := {t | t ∈ I ∧ f t ∈ A}
  have hsub : P ⊆ Icc s₀ s₁ := by
    rintro t ⟨ht, hA'⟩
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · have := hf ht h₀ hlt
      have := csInf_le hAb.1 hA'
      linarith
    · have := hf h₁ ht hlt
      have := le_csSup hAb.2 hA'
      linarith
  have hle : s₀ ≤ s₁ := by
    obtain ⟨c, hcA⟩ := hAne
    by_contra hlt
    have := hf h₁ h₀ (not_le.1 hlt)
    have := csInf_le hAb.1 hcA
    have := le_csSup hAb.2 hcA
    linarith
  have hIoo : Ioo s₀ s₁ ⊆ P := by
    intro t ht
    have htI : t ∈ I := hI.out h₀ h₁ (Ioo_subset_Icc_self ht)
    refine ⟨htI, ?_⟩
    have a₁ : sInf A < f t := e₀ ▸ hf h₀ htI ht.1
    have a₂ : f t < sSup A := e₁ ▸ hf htI h₁ ht.2
    obtain ⟨c₁, hc₁, hc₁t⟩ := exists_lt_of_csInf_lt hAne a₁
    obtain ⟨c₂, hc₂, htc₂⟩ := exists_lt_of_lt_csSup hAne a₂
    exact hA.out hc₁ hc₂ ⟨hc₁t.le, htc₂.le⟩
  have hne : P.Nonempty := by
    obtain ⟨c, hcA⟩ := hAne
    have hcon : ContinuousOn f (Icc s₀ s₁) := hc.mono (hI.out h₀ h₁)
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hle hcon
      ⟨e₀ ▸ csInf_le hAb.1 hcA, e₁ ▸ le_csSup hAb.2 hcA⟩
    exact ⟨t, hI.out h₀ h₁ ht, e ▸ hcA⟩
  refine ⟨hsub, hne, ?_, ?_⟩
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne (fun t ht => (hsub ht).1)
      fun w hw => ?_
    rcases hle.lt_or_eq with hlt | heq
    · refine ⟨(s₀ + min w s₁) / 2, hIoo ⟨?_, ?_⟩, ?_⟩
      · have := lt_min hw hlt; linarith
      · have := min_le_right w s₁; have := lt_min hw hlt; linarith
      · have := min_le_left w s₁; have := lt_min hw hlt; linarith
    · obtain ⟨t, ht⟩ := hne
      have := hsub ht
      exact ⟨t, ht, by rw [← heq] at this; linarith [this.1, this.2]⟩
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hne (fun t ht => (hsub ht).2)
      fun w hw => ?_
    rcases hle.lt_or_eq with hlt | heq
    · refine ⟨(max w s₀ + s₁) / 2, hIoo ⟨?_, ?_⟩, ?_⟩
      · have := le_max_right w s₀; have := max_lt hw hlt; linarith
      · have := max_lt hw hlt; linarith
      · have := le_max_left w s₀; have := max_lt hw hlt; linarith
    · obtain ⟨t, ht⟩ := hne
      have := hsub ht
      exact ⟨t, ht, by rw [heq] at this; linarith [this.1, this.2]⟩

/-! ### Corner intervals -/

namespace FCT.Truss.Corner

lemma Ioo_subset_interval (c : Corner) : Ioo (-1 : ℝ) 1 ⊆ c.interval := by
  intro t ht
  cases c
  · exact ht
  · exact Ioo_subset_Ico_self ht
  · exact Ioo_subset_Ioc_self ht

lemma interval_subset_Icc (c : Corner) : c.interval ⊆ Icc (-1 : ℝ) 1 := by
  cases c
  · exact Ioo_subset_Icc_self
  · exact Ico_subset_Icc_self
  · exact Ioc_subset_Icc_self

lemma zero_mem_interval (c : Corner) : (0 : ℝ) ∈ c.interval :=
  c.Ioo_subset_interval ⟨by norm_num, by norm_num⟩

lemma ordConnected_interval (c : Corner) : c.interval.OrdConnected := by
  cases c
  · exact ordConnected_Ioo
  · exact ordConnected_Ico
  · exact ordConnected_Ioc

lemma isPreconnected_interval (c : Corner) : IsPreconnected c.interval :=
  c.ordConnected_interval.isPreconnected

/-- Reflection of corner types: `lo ↔ hi`. -/
def flip : Corner → Corner
  | .mid => .mid
  | .lo => .hi
  | .hi => .lo

lemma mem_flip_interval (c : Corner) (t : ℝ) : t ∈ c.flip.interval ↔ -t ∈ c.interval := by
  cases c <;> simp only [flip, interval, mem_Ioo, mem_Ico, mem_Ioc] <;> constructor <;>
    rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma flip_eq_mid_iff (c : Corner) : c.flip = .mid ↔ c = .mid := by
  cases c <;> simp [flip]

end FCT.Truss.Corner

namespace FCT.Mesh

/-! ### Locally injective maps of intervals -/

/-- **A continuous locally injective function on an order connected set of reals is
injective**: an extremum strictly inside a segment with equal end values is a point near which
the function is not injective. -/
theorem injOn_of_locallyInjOn {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hc : ContinuousOn f I) (hl : ∀ x ∈ I, ∃ ε > 0, InjOn f (I ∩ Ioo (x - ε) (x + ε))) :
    InjOn f I := by
  -- an interior maximum `c` of `f` on `[s, t] ⊆ I` contradicts local injectivity at `c`
  have key : ∀ (g : ℝ → ℝ), ContinuousOn g I →
      (∀ x ∈ I, ∃ ε > 0, InjOn g (I ∩ Ioo (x - ε) (x + ε))) →
      ∀ s t c, s ∈ I → t ∈ I → c ∈ Ioo s t → (∀ u ∈ Icc s t, g u ≤ g c) → False := by
    intro g hgc hgl s t c hs ht hc' hmax
    have hsub : Icc s t ⊆ I := hI.out hs ht
    have hcI : c ∈ I := hsub (Ioo_subset_Icc_self hc')
    obtain ⟨ε, hε, hinj⟩ := hgl c hcI
    obtain ⟨η, hη, hη₁, hη₂, hη₃⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < c - s ∧ η < t - c := by
      refine ⟨min ε (min (c - s) (t - c)) / 2, ?_, ?_, ?_, ?_⟩
      · have : 0 < min ε (min (c - s) (t - c)) := lt_min hε (lt_min (by linarith [hc'.1])
          (by linarith [hc'.2]))
        positivity
      · have : min ε (min (c - s) (t - c)) ≤ ε := min_le_left _ _
        linarith
      · have : min ε (min (c - s) (t - c)) ≤ c - s := (min_le_right _ _).trans (min_le_left _ _)
        have : 0 < min ε (min (c - s) (t - c)) := lt_min hε (lt_min (by linarith [hc'.1])
          (by linarith [hc'.2]))
        linarith
      · have : min ε (min (c - s) (t - c)) ≤ t - c := (min_le_right _ _).trans (min_le_right _ _)
        have : 0 < min ε (min (c - s) (t - c)) := lt_min hε (lt_min (by linarith [hc'.1])
          (by linarith [hc'.2]))
        linarith
    have hmem : ∀ u, c - η ≤ u → u ≤ c + η → u ∈ I ∩ Ioo (c - ε) (c + ε) := fun u h₁ h₂ =>
      ⟨hsub ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hIcc : ∀ u, c - η ≤ u → u ≤ c + η → u ∈ Icc s t := fun u h₁ h₂ =>
      ⟨by linarith, by linarith⟩
    have hm : g (c - η) < g c := lt_of_le_of_ne (hmax _ (hIcc _ le_rfl (by linarith)))
      fun e => by
        have := hinj (hmem _ le_rfl (by linarith)) (hmem _ (by linarith) (by linarith)) e
        linarith
    have hp : g (c + η) < g c := lt_of_le_of_ne (hmax _ (hIcc _ (by linarith) le_rfl))
      fun e => by
        have := hinj (hmem _ (by linarith) le_rfl) (hmem _ (by linarith) (by linarith)) e
        linarith
    have hcon : ∀ a b, c - η ≤ a → b ≤ c + η → ContinuousOn g (Icc a b) := fun a b h₁ h₂ =>
      hgc.mono fun u hu => hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases le_total (g (c + η)) (g (c - η)) with h | h
    · obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc' (show c ≤ c + η by linarith)
        (hcon c (c + η) (by linarith) le_rfl) ⟨h, hm.le⟩
      have := hinj (hmem _ le_rfl (by linarith)) (hmem u (by linarith [hu.1]) hu.2) hgu.symm
      linarith [hu.1]
    · obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (show c - η ≤ c by linarith)
        (hcon (c - η) c le_rfl (by linarith)) ⟨h, hp.le⟩
      have := hinj (hmem _ (by linarith) le_rfl) (hmem u hu.1 (by linarith [hu.2])) hgu.symm
      linarith [hu.2]
  intro s hs t ht hst
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this ht hs hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have hcI : ContinuousOn f (Icc s t) := hc.mono hsub
  obtain ⟨c, hc₁, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) hcI
  obtain ⟨d, hd₁, hdmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hcI
  have hend : ∀ u ∈ Icc s t, u ∉ Ioo s t → f u = f s := fun u hu hu' => by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [h]
    · rcases eq_or_lt_of_le hu.2 with h' | h'
      · rw [h', hst]
      · exact (hu' ⟨h, h'⟩).elim
  by_cases hc' : c ∈ Ioo s t
  · exact key f hc hl s t c hs ht hc' fun u hu => hcmax hu
  by_cases hd' : d ∈ Ioo s t
  · refine key (fun u => -f u) hc.neg (fun x hx => ?_) s t d hs ht hd' fun u hu => ?_
    · obtain ⟨ε, hε, h⟩ := hl x hx
      exact ⟨ε, hε, fun a ha b hb e => h ha hb (neg_injective e)⟩
    · exact neg_le_neg (hdmin hu)
  -- otherwise `f` is constant on `[s, t]`, contradicting local injectivity at `s`
  have hconst : ∀ u ∈ Icc s t, f u = f s := fun u hu =>
    le_antisymm ((hcmax hu).trans (hend c hc₁ hc').le) ((hend d hd₁ hd').symm.le.trans (hdmin hu))
  obtain ⟨ε, hε, hinj⟩ := hl s hs
  obtain ⟨u, hu₁, hu₂, hu₃⟩ : ∃ u : ℝ, s < u ∧ u < s + ε ∧ u ≤ t :=
    ⟨s + min ε (t - s) / 2, by have := lt_min hε (sub_pos.2 hlt); linarith,
      by have := min_le_left ε (t - s); have := lt_min hε (sub_pos.2 hlt); linarith,
      by have := min_le_right ε (t - s); have := lt_min hε (sub_pos.2 hlt); linarith⟩
  have hmu : u ∈ Icc s t := ⟨hu₁.le, hu₃⟩
  have := hinj ⟨hs, by linarith, by linarith⟩ ⟨hsub hmu, by linarith, by linarith⟩
    (hconst u hmu).symm
  linarith

/-- **A continuous injective function on an order connected set of reals is strictly monotone
or strictly antitone.** -/
theorem strictMonoOn_or_strictAntiOn_of_injOn {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hc : ContinuousOn f I) (hinj : InjOn f I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    StrictMonoOn f I ∨ StrictAntiOn f I := by
  have H : ∀ s t, s ∈ I → t ∈ I → s ≤ t →
      StrictMonoOn f (Icc s t) ∨ StrictAntiOn f (Icc s t) := fun s t hs ht hst =>
    ContinuousOn.strictMonoOn_of_injOn_Icc' hst (hc.mono (hI.out hs ht)) (hinj.mono (hI.out hs ht))
  -- on every segment containing `[a, b]` the orientation is that on `[a, b]`
  have hseg : ∀ s t, s ∈ I → t ∈ I → s ≤ a → b ≤ t →
      (StrictMonoOn f (Icc a b) → StrictMonoOn f (Icc s t)) ∧
        (StrictAntiOn f (Icc a b) → StrictAntiOn f (Icc s t)) := by
    intro s t hs ht hsa hbt
    have hsub : Icc a b ⊆ Icc s t := Icc_subset_Icc hsa hbt
    have ha' : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have hb' : b ∈ Icc a b := right_mem_Icc.2 hab.le
    rcases H s t hs ht (hsa.trans (hab.le.trans hbt)) with h | h
    · refine ⟨fun _ => h, fun h' => ?_⟩
      exact absurd (h.mono hsub ha' hb' hab) (not_lt.2 (h' ha' hb' hab).le)
    · refine ⟨fun h' => ?_, fun _ => h⟩
      exact absurd (h.mono hsub ha' hb' hab) (not_lt.2 (h' ha' hb' hab).le)
  have hext : ∀ x y, x ∈ I → y ∈ I → x < y →
      Icc x y ⊆ Icc (min a x) (max b y) ∧ min a x ∈ I ∧ max b y ∈ I := by
    intro x y hx hy _
    refine ⟨Icc_subset_Icc (min_le_right _ _) (le_max_right _ _), ?_, ?_⟩
    · rcases min_choice a x with h | h <;> rw [h] <;> assumption
    · rcases max_choice b y with h | h <;> rw [h] <;> assumption
  rcases H a b ha hb hab.le with h | h
  · refine Or.inl fun x hx y hy hxy => ?_
    obtain ⟨hsub, hs, ht⟩ := hext x y hx hy hxy
    exact ((hseg _ _ hs ht (min_le_left _ _) (le_max_left _ _)).1 h) (hsub (left_mem_Icc.2 hxy.le))
      (hsub (right_mem_Icc.2 hxy.le)) hxy
  · refine Or.inr fun x hx y hy hxy => ?_
    obtain ⟨hsub, hs, ht⟩ := hext x y hx hy hxy
    exact ((hseg _ _ hs ht (min_le_left _ _) (le_max_left _ _)).2 h) (hsub (left_mem_Icc.2 hxy.le))
      (hsub (right_mem_Icc.2 hxy.le)) hxy



/-! ### Supports of closed meshes -/

namespace MeshTower

universe u v

/-- **The fibres of the stages of a closed tower are the closed intervals between `loAt` and
`hiAt`.** -/
theorem mem_flatFib_iff_of_isClosedTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → M.IsClosedTower → (k : ℕ) → k < n →
    (x : B × (Fin k → ℝ)) → M.Mem k x → ∀ a : ℝ,
      a ∈ M.flatFib k x ↔ M.loAt k x ≤ a ∧ a ≤ M.hiAt k x
  | 0, _, _, _, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, σ, ⟨F, T⟩, hC, 0, _, x, _, a => by
    rw [flatFib_cons_zero]
    have hc := hC.1.2 x.1
    change (F.lo x.1 < a ∨ (F.loClosed (σ x.1) ∧ a = F.lo x.1)) ∧
      (a < F.hi x.1 ∨ (F.hiClosed (σ x.1) ∧ a = F.hi x.1)) ↔ F.lo x.1 ≤ a ∧ a ≤ F.hi x.1
    constructor
    · rintro ⟨h₁, h₂⟩
      constructor
      · rcases h₁ with h₁ | ⟨-, h₁⟩
        · exact h₁.le
        · exact h₁.ge
      · rcases h₂ with h₂ | ⟨-, h₂⟩
        · exact h₂.le
        · exact h₂.le
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.lt_or_eq.imp id fun e => ⟨hc.1, e.symm⟩, h₂.lt_or_eq.imp id fun e => ⟨hc.2, e⟩⟩
  | _ + 1, _, _, _, σ, ⟨F, T⟩, hC, k + 1, hk, x, hx, a => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨h, hT⟩ := (mem_cons F T k b y w).1 hx
    rw [show ((b, Fin.cons y w) : _ × (Fin (k + 1) → ℝ)) =
      ((⟨(b, y), h⟩ : F.total).1.1, Fin.cons (⟨(b, y), h⟩ : F.total).1.2 w) from rfl,
      flatFib_cons_succ]
    have e₁ : loAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) =
        T.loAt k (⟨(b, y), h⟩, w) := by
      simp only [loAt, Fin.cons_zero, Fin.tail_cons, h, ↓reduceDIte]
    have e₂ : hiAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) =
        T.hiAt k (⟨(b, y), h⟩, w) := by
      simp only [hiAt, Fin.cons_zero, Fin.tail_cons, h, ↓reduceDIte]
    change _ ↔ loAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) ≤ a ∧
      a ≤ hiAt (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 1) (b, Fin.cons y w)
    rw [e₁, e₂]
    exact mem_flatFib_iff_of_isClosedTower T hC.2 k (by omega) _ hT a

end MeshTower


/-! ### Singular limits of pullbacks and pushforwards -/

namespace MeshFamily

universe u₁ v₁

variable {B : Type u₁} [TopologicalSpace B] {S : Type v₁} {σ : B → S}

/-- **Singular limits push forward** along fibre maps that are jointly continuous on the total
space. -/
theorem HasSingularLimits.pushFam {F : MeshFamily σ} (hF : F.HasSingularLimits)
    {φ : B → ℝ → ℝ} (hφ : F.BddFibPush φ) : (F.pushFam φ hφ).HasSingularLimits := by
  intro r i hi b hb
  obtain ⟨j, hj, ht⟩ := hF r i hi b hb
  refine ⟨j, hj, ?_⟩
  change Tendsto (fun b' => φ b' (F.cut r i b')) _ (𝓝 (φ b (F.cut (σ b) j b)))
  have hmem : ∀ b' ∈ σ ⁻¹' {r}, (b', F.cut r i b') ∈ F.total := fun b' hb' => by
    simp only [mem_preimage, mem_singleton_iff] at hb'
    subst hb'
    exact F.cut_mem b' hi
  have hT : Tendsto (fun b' => (b', F.cut r i b')) (𝓝[σ ⁻¹' {r}] b)
      (𝓝 ((b, F.cut (σ b) j b) : B × ℝ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds ht
  have hb₀ : (b, F.cut (σ b) j b) ∈ F.total := F.cut_mem b hj
  have hc : ContinuousOn (fun p : B × ℝ => φ p.1 p.2) F.total := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hφ.cont
  have hT' : Tendsto (fun b' => (b', F.cut r i b')) (𝓝[σ ⁻¹' {r}] b)
      (𝓝[F.total] ((b, F.cut (σ b) j b) : B × ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hT, eventually_nhdsWithin_of_forall hmem⟩
  exact ((hc _ hb₀).tendsto).comp hT'

end MeshFamily


namespace MeshTower

universe u v

/-- **Pushforwards of bundle towers with singular limits have singular limits.** -/
theorem hasSingularLimits_pushTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsBundleTower) →
    M.HasSingularLimits → (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsBddFramed ψ) →
    (pushTower M hM ψ hψ).HasSingularLimits
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, T⟩, hM, hL, _, hψ =>
    ⟨hL.1.pushFam hψ.1, (isBundleTower_comap (isBundleTower_pushTower T hM.2 _ hψ.2)
      (hasSingularLimits_pushTower T hM.2 hL.2 _ hψ.2) _ _ id _).2⟩

end MeshTower

namespace NMesh

open MeshTower

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Pushforward of `n`-meshes along framed homeomorphisms, keeping singular limits** (the
version of `exists_pushTower` recording singular limits). -/
theorem exists_pushTower' {M : NMesh n} (hM : M.IsBundleTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (E : FramedHomeo Z W) (hW : FibBdd W) :
    ∃ N : NMesh n, N.IsBundleTower ∧ (M.IsOpenTower → N.IsOpenTower) ∧
      (M.HasSingularLimits → N.HasSingularLimits) ∧
      (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k) ∧
      ∀ k : Fin (n + 1),
        N.stageSetoid k (W k) = Setoid.congrEquiv (E.e k).toEquiv (M.stageSetoid k (Z k)) := by
  have hZ := projClosed_of_mem hMZ
  have hψ := isBddFramed_of_isFlatBdd M E.ψ (isFramed_of_isFlatFramed M E.ψ (isFlatFramed_ψ hMZ E))
    (isFlatBdd_ψ hMZ E hW)
  have hfr : ∀ (k : Fin (n + 1)) (v : Z k), frameMap E.ψ k ((), v.1) = ((), (E.e k v).1) :=
    fun k v ↦ FramedHomeo.frameMap_ψ hZ k (Nat.lt_succ_iff.1 k.2) v.1 v.2
  set N := pushTower M hM E.ψ hψ
  have hNW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k := by
    intro k w
    constructor
    · intro h
      obtain ⟨⟨_, v⟩, hv, he⟩ := exists_of_mem_pushTower M hM E.ψ hψ k _ h
      have hv' := (hMZ k v).1 hv
      rw [hfr k ⟨v, hv'⟩] at he
      obtain rfl : (E.e k ⟨v, hv'⟩).1 = w := congrArg Prod.snd he
      exact (E.e k ⟨v, hv'⟩).2
    · intro hw
      set v := (E.e k).symm ⟨w, hw⟩
      have := mem_pushTower_of_mem M hM E.ψ hψ k ((), v.1) ((hMZ k v.1).2 v.2)
      rwa [hfr k v, Homeomorph.apply_symm_apply] at this
  refine ⟨N, isBundleTower_pushTower M hM E.ψ hψ, fun hO ↦ isOpenTower_pushTower M hM hO E.ψ hψ,
    fun hL ↦ hasSingularLimits_pushTower M hM hL E.ψ hψ, hNW, fun k ↦ Setoid.ext fun a c ↦ ?_⟩
  change NMesh.stageSetoid N k (W k) a c ↔
    M.stageSetoid k (Z k) ((E.e k).symm a) ((E.e k).symm c)
  rw [stageSetoid_iff (fun v hv ↦ (hNW k v).2 hv), stageSetoid_iff (fun v hv ↦ (hMZ k v).2 hv)]
  have ha := hfr k ((E.e k).symm a)
  have hc := hfr k ((E.e k).symm c)
  rw [Homeomorph.apply_symm_apply] at ha hc
  rw [← ha, ← hc]
  exact rel_pushTower M hM E.ψ hψ k _ _ ((hMZ k _).2 ((E.e k).symm a).2)
    ((hMZ k _).2 ((E.e k).symm c).2)

end NMesh

namespace NMesh

variable {n : ℕ}

/-- **Closed supports**: stagewise supports, projection closed, whose fibres are the closed
intervals between continuous bounds (the supports of closed meshes, `closedSupp_of_mem`). -/
structure ClosedSupp (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) where
  /-- The lower bounds of the fibres. -/
  lo : ∀ j : ℕ, (Fin j → ℝ) → ℝ
  /-- The upper bounds of the fibres. -/
  hi : ∀ j : ℕ, (Fin j → ℝ) → ℝ
  proj : FramedHomeo.ProjClosed Z
  continuousOn_lo : ∀ (j : ℕ) (hj : j < n), ContinuousOn (lo j) (Z ⟨j, by omega⟩)
  continuousOn_hi : ∀ (j : ℕ) (hj : j < n), ContinuousOn (hi j) (Z ⟨j, by omega⟩)
  le : ∀ (j : ℕ) (hj : j < n) (v : Fin j → ℝ), v ∈ Z ⟨j, by omega⟩ → lo j v ≤ hi j v
  mem_snoc : ∀ (j : ℕ) (hj : j < n) (v : Fin j → ℝ), v ∈ Z ⟨j, by omega⟩ → ∀ a : ℝ,
    (Fin.snoc v a : Fin (j + 1) → ℝ) ∈ Z ⟨j + 1, by omega⟩ ↔ lo j v ≤ a ∧ a ≤ hi j v

/-- **The supports of closed meshes are closed supports.** -/
def closedSupp_of_mem {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {M : NMesh n}
    (hC : M.IsClosedTower) (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) :
    ClosedSupp Z where
  lo j v := M.loAt j ((), v)
  hi j v := M.hiAt j ((), v)
  proj := projClosed_of_mem hMZ
  continuousOn_lo j hj := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hι : Continuous fun v : Z ⟨j, by omega⟩ =>
        (⟨((), v.1), (hMZ _ v.1).2 v.2⟩ : {x : PUnit.{1} × (Fin j → ℝ) // M.Mem j x}) :=
      (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
    exact (MeshTower.continuous_loAt M hC.isBundleTower j).1.comp hι
  continuousOn_hi j hj := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hι : Continuous fun v : Z ⟨j, by omega⟩ =>
        (⟨((), v.1), (hMZ _ v.1).2 v.2⟩ : {x : PUnit.{1} × (Fin j → ℝ) // M.Mem j x}) :=
      (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
    exact (MeshTower.continuous_loAt M hC.isBundleTower j).2.comp hι
  le j hj v hv := by
    obtain ⟨a, ha⟩ := (M.mem_iff_exists_snoc hj () v).1 ((hMZ ⟨j, by omega⟩ v).2 hv)
    have := (MeshTower.mem_flatFib_iff_of_isClosedTower M hC j hj ((), v)
      ((hMZ ⟨j, by omega⟩ v).2 hv) a).1 ha
    exact this.1.trans this.2
  mem_snoc j hj v hv a := by
    rw [← hMZ ⟨j + 1, by omega⟩]
    exact MeshTower.mem_flatFib_iff_of_isClosedTower M hC j hj ((), v)
      ((hMZ ⟨j, by omega⟩ v).2 hv) a

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Projections of closed supports are open maps**: clamp the fibre coordinate to the fibre. -/
theorem ClosedSupp.isOpenMap_init (hZ : ClosedSupp Z) (j : ℕ) (hj : j < n) :
    IsOpenMap (fun v : Z ⟨j + 1, by omega⟩ =>
      (⟨Fin.init v.1, hZ.proj j hj v.1 v.2⟩ : Z ⟨j, by omega⟩)) := by
  intro O hO
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  set u : Z ⟨j, by omega⟩ := ⟨Fin.init v.1, hZ.proj j hj v.1 v.2⟩
  set t := v.1 (Fin.last j)
  have hvt : v.1 = Fin.snoc u.1 t := (Fin.snoc_init_self v.1).symm
  have hmem := (hZ.mem_snoc j hj u.1 u.2 t).1 (by rw [← hvt]; exact v.2)
  let c : Z ⟨j, by omega⟩ → Fin (j + 1) → ℝ := fun u' =>
    Fin.snoc u'.1 (max (hZ.lo j u'.1) (min t (hZ.hi j u'.1)))
  have hc : Continuous c := Continuous.finSnoc (A := fun _ => ℝ) continuous_subtypeVal
    ((((hZ.continuousOn_lo j hj).domRestrict).max (continuous_const.min
      (hZ.continuousOn_hi j hj).domRestrict)))
  have hcZ : ∀ u', c u' ∈ Z ⟨j + 1, by omega⟩ := fun u' =>
    (hZ.mem_snoc j hj u'.1 u'.2 _).2 ⟨le_max_left _ _, max_le (hZ.le j hj u'.1 u'.2)
      (min_le_right _ _)⟩
  have hcu : c u = v.1 := by
    rw [hvt]
    change (Fin.snoc u.1 (max (hZ.lo j u.1) (min t (hZ.hi j u.1))) : Fin (j + 1) → ℝ) = _
    rw [min_eq_left hmem.2, max_eq_right hmem.1]
  filter_upwards [(hO'.preimage hc).mem_nhds (show c u ∈ O' by rw [hcu]; exact hv)] with u' hu'
  refine ⟨⟨c u', hcZ u'⟩, hu', Subtype.ext ?_⟩
  change Fin.init (Fin.snoc u'.1 _ : Fin (j + 1) → ℝ) = u'.1
  rw [Fin.init_snoc]

end NMesh

namespace NMesh

variable {n : ℕ}

lemma snoc_mem_cornerCube {σ : Fin n → Corner} {j : ℕ} (hj : j < n) {v : Fin j → ℝ}
    (hv : v ∈ cornerCube (Corner.restr σ ⟨j, by omega⟩)) {a : ℝ} (ha : a ∈ (σ ⟨j, hj⟩).interval) :
    (Fin.snoc v a : Fin (j + 1) → ℝ) ∈ cornerCube (Corner.restr σ ⟨j + 1, by omega⟩) := fun i => by
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp only [Fin.snoc_last]; exact ha
  · simp only [Fin.snoc_castSucc]; exact hv l

lemma zero_mem_cornerCube {k : ℕ} (τ : Fin k → Corner) : (0 : Fin k → ℝ) ∈ cornerCube τ :=
  fun i => (τ i).zero_mem_interval

lemma cornerCube_eq_pi {k : ℕ} (τ : Fin k → Corner) :
    cornerCube τ = Set.univ.pi fun i => (τ i).interval := by
  ext v
  simp [cornerCube]

instance {k : ℕ} (τ : Fin k → Corner) : PreconnectedSpace (cornerCube τ) :=
  Subtype.preconnectedSpace (by
    rw [cornerCube_eq_pi]
    exact isPreconnected_univ_pi fun i => (τ i).isPreconnected_interval)

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {σ : Fin n → Corner}

namespace FramedCornerEmb

variable (U : FramedCornerEmb Z σ)

/-! ### Regularity of framed corner embeddings -/

/-- The `j`-th stage map of a framed corner embedding, as a map into `ℝʲ`. -/
def val (j : ℕ) (hj : j ≤ n) (q : cornerCube (Corner.restr σ ⟨j, by omega⟩)) : Fin j → ℝ :=
  (U.φ ⟨j, by omega⟩ q).1

lemma val_init (j : ℕ) (hj : j < n) (p : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩)) :
    U.val j hj.le ⟨Fin.init p.1, init_mem_cornerCube hj p.2⟩ = Fin.init (U.val (j + 1) hj p) :=
  (U.framed j hj p).symm

/-- The point `(q, 0)` one level up. -/
def _root_.FCT.Mesh.NMesh.cornerUp (j : ℕ) (hj : j < n) (q : cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    cornerCube (Corner.restr σ ⟨j + 1, by omega⟩) :=
  ⟨Fin.snoc q.1 0, snoc_mem_cornerCube hj q.2 (σ ⟨j, hj⟩).zero_mem_interval⟩

lemma _root_.FCT.Mesh.NMesh.continuous_cornerUp (j : ℕ) (hj : j < n) : Continuous (cornerUp (σ := σ) j hj) :=
  Continuous.subtype_mk (Continuous.finSnoc (A := fun _ => ℝ) continuous_subtypeVal
    continuous_const) _

lemma val_eq_init_up (j : ℕ) (hj : j < n) (q : cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    U.val j hj.le q = Fin.init (U.val (j + 1) hj (cornerUp j hj q)) := by
  rw [← val_init]
  congr 1
  exact Subtype.ext (by simp only [cornerUp, Fin.init_snoc])

/-- **The stage maps of a framed corner embedding are continuous.** -/
theorem continuous_val : ∀ (d j : ℕ) (hj : j + d = n), Continuous (U.val j (by omega))
  | 0, j, hj => by
    subst hj
    exact continuous_subtypeVal.comp U.isOpenEmbedding.continuous
  | d + 1, j, hj => by
    have ih := continuous_val d (j + 1) (by omega)
    have e : U.val j (by omega) = fun q => Fin.init (U.val (j + 1) (by omega) (cornerUp j (by omega) q)) :=
      funext fun q => U.val_eq_init_up j (by omega) q
    rw [e]
    exact Continuous.finInit (ih.comp (continuous_cornerUp j _))

lemma continuous_val' (j : ℕ) (hj : j ≤ n) : Continuous (U.val j hj) :=
  U.continuous_val (n - j) j (by omega)

open Classical in
/-- **The fibre map of a framed corner embedding over a point of the `j`-th corner cube**, on the
`j`-th corner interval (and `0` off it). -/
def fib (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) (t : ℝ) : ℝ :=
  if ht : t ∈ (σ ⟨j, hj⟩).interval then
    U.val (j + 1) hj ⟨Fin.snoc x.1 t, snoc_mem_cornerCube hj x.2 ht⟩ (Fin.last j)
  else 0

lemma fib_of_mem (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) {t : ℝ}
    (ht : t ∈ (σ ⟨j, hj⟩).interval) :
    U.fib j hj x t = U.val (j + 1) hj ⟨Fin.snoc x.1 t, snoc_mem_cornerCube hj x.2 ht⟩ (Fin.last j) :=
  by simp only [fib, ht, ↓reduceDIte]

lemma val_snoc (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) {t : ℝ}
    (ht : t ∈ (σ ⟨j, hj⟩).interval) :
    U.val (j + 1) hj ⟨Fin.snoc x.1 t, snoc_mem_cornerCube hj x.2 ht⟩ =
      Fin.snoc (U.val j hj.le x) (U.fib j hj x t) := by
  rw [← Fin.snoc_init_self (U.val (j + 1) hj _), ← U.val_init j hj, U.fib_of_mem j hj x ht]
  congr 2
  exact Subtype.ext (by simp only [Fin.init_snoc])

lemma val_last_eq_fib (j : ℕ) (hj : j < n) (p : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩)) :
    U.val (j + 1) hj p (Fin.last j) =
      U.fib j hj ⟨Fin.init p.1, init_mem_cornerCube hj p.2⟩ (p.1 (Fin.last j)) := by
  rw [U.fib_of_mem j hj _ (p.2 (Fin.last j))]
  exact congrArg (fun r => U.val (j + 1) hj r (Fin.last j))
    (Subtype.ext (by simp only [Fin.snoc_init_self]))

lemma continuousOn_fib (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    ContinuousOn (U.fib j hj x) (σ ⟨j, hj⟩).interval := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := U.continuous_val' (j + 1) hj
  refine ((continuous_apply (Fin.last j)).comp (hc.comp (Continuous.subtype_mk
    (Continuous.finSnoc (A := fun _ => ℝ) continuous_const continuous_subtypeVal)
    fun t => snoc_mem_cornerCube hj x.2 t.2))).congr fun t => ?_
  exact (U.fib_of_mem j hj x t.2).symm

lemma continuous_fib_left (j : ℕ) (hj : j < n) {t : ℝ} (ht : t ∈ (σ ⟨j, hj⟩).interval) :
    Continuous fun x => U.fib j hj x t := by
  have hc := U.continuous_val' (j + 1) hj
  refine ((continuous_apply (Fin.last j)).comp (hc.comp (Continuous.subtype_mk
    (Continuous.finSnoc (A := fun _ => ℝ) continuous_subtypeVal continuous_const)
    fun x => snoc_mem_cornerCube hj x.2 ht))).congr fun x => ?_
  exact (U.fib_of_mem j hj x ht).symm

/-- Local injectivity of the `j`-th stage map. -/
def LocInj (j : ℕ) (hj : j ≤ n) : Prop :=
  ∀ x : cornerCube (Corner.restr σ ⟨j, by omega⟩), ∃ N ∈ 𝓝 x, InjOn (U.val j hj) N


lemma locInj_top : U.LocInj n le_rfl := fun _ =>
  ⟨univ, univ_mem, fun _ _ _ _ e => U.isOpenEmbedding.injective (Subtype.ext e)⟩

lemma injOn_fib_of_injOn (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩))
    {N : Set (cornerCube (Corner.restr σ ⟨j + 1, by omega⟩))} (hN : InjOn (U.val (j + 1) hj) N)
    {a b : ℝ} (ha : a ∈ (σ ⟨j, hj⟩).interval) (hb : b ∈ (σ ⟨j, hj⟩).interval)
    (haN : ⟨Fin.snoc x.1 a, snoc_mem_cornerCube hj x.2 ha⟩ ∈ N)
    (hbN : ⟨Fin.snoc x.1 b, snoc_mem_cornerCube hj x.2 hb⟩ ∈ N)
    (e : U.fib j hj x a = U.fib j hj x b) : a = b := by
  have h := hN haN hbN (by rw [U.val_snoc j hj x ha, U.val_snoc j hj x hb, e])
  have := congrFun (congrArg Subtype.val h) (Fin.last j)
  simpa only [Fin.snoc_last] using this

/-- **Local injectivity descends**: if the `(j+1)`-st stage map is injective near `(x, 0)`, the
fibre maps over points near `x` all pass through one value `s₀` near the parameter `0`, so two
points near `x` with the same image have points with the same image above them. -/
theorem locInj_of_succ (j : ℕ) (hj : j < n) (h : U.LocInj (j + 1) hj) : U.LocInj j hj.le := by
  intro x
  obtain ⟨N, hN, hinj⟩ := h (cornerUp j hj x)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  set I := (σ ⟨j, hj⟩).interval
  obtain ⟨δ, hδ, hδr, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ δ < 1 :=
    ⟨min r 1 / 2, by have := lt_min hr one_pos; positivity,
      by have := min_le_left r 1; have := lt_min hr one_pos; linarith,
      by have := min_le_right r 1; have := lt_min hr one_pos; linarith⟩
  have hI : ∀ t, |t| ≤ δ → t ∈ I := fun t ht =>
    (σ ⟨j, hj⟩).Ioo_subset_interval ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  -- points `(x', t)` with `x'` near `x` and `|t| ≤ δ` lie in `N`
  have hmemN : ∀ (x' : cornerCube (Corner.restr σ ⟨j, by omega⟩)) (t : ℝ) (ht : |t| ≤ δ),
      dist x' x < r → ⟨Fin.snoc x'.1 t, snoc_mem_cornerCube hj x'.2 (hI t ht)⟩ ∈ N := by
    intro x' t ht hx'
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hr]
    intro i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp only [cornerUp, Fin.snoc_last, Real.dist_eq, sub_zero]
      linarith
    · simp only [cornerUp, Fin.snoc_castSucc]
      rw [Subtype.dist_eq] at hx'
      exact lt_of_le_of_lt (dist_le_pi_dist x'.1 x.1 l) hx'
  have hδI : Icc (-δ) δ ⊆ I := fun t ht => hI t (abs_le.2 ht)
  have hcon : ∀ x', ContinuousOn (U.fib j hj x') (Icc (-δ) δ) := fun x' =>
    (U.continuousOn_fib j hj x').mono hδI
  have hinjx : InjOn (U.fib j hj x) (Icc (-δ) δ) := fun a ha b hb e =>
    U.injOn_fib_of_injOn j hj x hinj (hδI ha) (hδI hb)
      (hmemN x a (abs_le.2 ha) (by rw [dist_self]; exact hr))
      (hmemN x b (abs_le.2 hb) (by rw [dist_self]; exact hr)) e
  set s₀ := U.fib j hj x 0
  have h₀ : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hm : (-δ) ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hp : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hcl : Continuous fun x' => U.fib j hj x' (-δ) :=
    U.continuous_fib_left j hj (hδI hm)
  have hcr : Continuous fun x' => U.fib j hj x' δ :=
    U.continuous_fib_left j hj (hδI hp)
  -- near `x`, `s₀` lies between the values at `-δ` and `δ`
  have hev : ∀ᶠ x' in 𝓝 x, s₀ ∈ uIcc (U.fib j hj x' (-δ)) (U.fib j hj x' δ) := by
    rcases (hcon x).strictMonoOn_of_injOn_Icc' (by linarith) hinjx with hmo | han
    · have h₁ : U.fib j hj x (-δ) < s₀ := hmo hm h₀ (by linarith)
      have h₂ : s₀ < U.fib j hj x δ := hmo h₀ hp hδ
      filter_upwards [hcl.continuousAt.eventually (gt_mem_nhds h₁),
        hcr.continuousAt.eventually (lt_mem_nhds h₂)] with x' e₁ e₂
      exact Set.mem_uIcc.2 (Or.inl ⟨e₁.le, e₂.le⟩)
    · have h₁ : s₀ < U.fib j hj x (-δ) := han hm h₀ (by linarith)
      have h₂ : U.fib j hj x δ < s₀ := han h₀ hp hδ
      filter_upwards [hcl.continuousAt.eventually (lt_mem_nhds h₁),
        hcr.continuousAt.eventually (gt_mem_nhds h₂)] with x' e₁ e₂
      exact Set.mem_uIcc.2 (Or.inr ⟨e₂.le, e₁.le⟩)
  refine ⟨{x' | s₀ ∈ uIcc (U.fib j hj x' (-δ)) (U.fib j hj x' δ)} ∩ Metric.ball x r,
    inter_mem hev (Metric.ball_mem_nhds x hr), ?_⟩
  -- the fibre maps over such points hit `s₀` at a parameter in `[-δ, δ]`
  have hhit : ∀ x', s₀ ∈ uIcc (U.fib j hj x' (-δ)) (U.fib j hj x' δ) →
      ∃ t ∈ Icc (-δ) δ, U.fib j hj x' t = s₀ := by
    intro x' hx'
    have hu : uIcc (-δ) δ = Icc (-δ) δ := uIcc_of_le (by linarith)
    obtain ⟨t, ht, e⟩ := intermediate_value_uIcc (by rw [hu]; exact hcon x') hx'
    rw [hu] at ht
    exact ⟨t, ht, e⟩
  rintro x₁ ⟨h₁, hb₁⟩ x₂ ⟨h₂, hb₂⟩ e
  obtain ⟨t₁, ht₁, e₁⟩ := hhit x₁ h₁
  obtain ⟨t₂, ht₂, e₂⟩ := hhit x₂ h₂
  have hq := hinj (hmemN x₁ t₁ (abs_le.2 ht₁) hb₁) (hmemN x₂ t₂ (abs_le.2 ht₂) hb₂) (by
    rw [U.val_snoc j hj x₁ (hδI ht₁), U.val_snoc j hj x₂ (hδI ht₂), e₁, e₂]
    exact congrArg (fun v => (Fin.snoc v s₀ : Fin (j + 1) → ℝ)) e)
  apply Subtype.ext
  have := congrArg (fun q : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩) => Fin.init q.1) hq
  simpa only [Fin.init_snoc] using this

/-- **All stage maps of a framed corner embedding are locally injective.** -/
theorem locInj : ∀ (d j : ℕ) (hj : j + d = n), U.LocInj j (by omega)
  | 0, j, hj => by subst hj; exact U.locInj_top
  | d + 1, j, hj => U.locInj_of_succ j (by omega) (locInj d (j + 1) (by omega))

/-- **The stage maps of a framed corner embedding are injective**: injectivity ascends, since the
fibre maps over a level with injective stage map are locally injective continuous maps of an
interval (`injOn_of_locallyInjOn`). -/
theorem injective_val : ∀ (j : ℕ) (hj : j ≤ n), Function.Injective (U.val j hj)
  | 0, _ => fun p q _ => Subtype.ext (funext fun i => i.elim0)
  | j + 1, hj => by
    have ih := injective_val j (by omega)
    intro p p' hpp
    have hi : Fin.init p.1 = Fin.init p'.1 := by
      have e := congrArg Fin.init hpp
      rw [← U.val_init j hj p, ← U.val_init j hj p'] at e
      exact congrArg Subtype.val (ih e)
    set x : cornerCube (Corner.restr σ ⟨j, by omega⟩) := ⟨Fin.init p.1, init_mem_cornerCube hj p.2⟩
    have hloc := U.locInj (n - (j + 1)) (j + 1) (by omega)
    have hinj : InjOn (U.fib j hj x) (σ ⟨j, hj⟩).interval := by
      refine injOn_of_locallyInjOn (σ ⟨j, hj⟩).ordConnected_interval (U.continuousOn_fib j hj x)
        fun t ht => ?_
      obtain ⟨N, hN, hNi⟩ := hloc ⟨Fin.snoc x.1 t, snoc_mem_cornerCube hj x.2 ht⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨r, hr, fun a ha b hb e => U.injOn_fib_of_injOn j hj x hNi ha.1 hb.1 ?_ ?_ e⟩
      · refine hball ?_
        rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hr]
        intro i
        refine Fin.lastCases ?_ (fun l => ?_) i
        · simp only [Fin.snoc_last, Real.dist_eq]
          exact abs_sub_lt_iff.2 ⟨by linarith [ha.2.2], by linarith [ha.2.1]⟩
        · simp only [Fin.snoc_castSucc, dist_self]
          exact hr
      · refine hball ?_
        rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hr]
        intro i
        refine Fin.lastCases ?_ (fun l => ?_) i
        · simp only [Fin.snoc_last, Real.dist_eq]
          exact abs_sub_lt_iff.2 ⟨by linarith [hb.2.2], by linarith [hb.2.1]⟩
        · simp only [Fin.snoc_castSucc, dist_self]
          exact hr
    have e₁ := U.val_last_eq_fib j hj p
    have e₂ := U.val_last_eq_fib j hj p'
    have hx' : (⟨Fin.init p'.1, init_mem_cornerCube hj p'.2⟩ :
        cornerCube (Corner.restr σ ⟨j, by omega⟩)) = x := Subtype.ext hi.symm
    rw [hx'] at e₂
    have hl := hinj (p.2 (Fin.last j)) (p'.2 (Fin.last j))
      (e₁.symm.trans ((congrFun hpp (Fin.last j)).trans e₂))
    apply Subtype.ext
    rw [← Fin.snoc_init_self p.1, ← Fin.snoc_init_self p'.1, hi, hl]

/-- **The fibre maps of a framed corner embedding are injective on the corner intervals.** -/
theorem injOn_fib (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    InjOn (U.fib j hj x) (σ ⟨j, hj⟩).interval := fun _ ha _ hb e =>
  U.injOn_fib_of_injOn j hj x (N := univ) ((U.injective_val (j + 1) hj).injOn) ha hb trivial
    trivial e

/-- **The fibre maps of each level of a framed corner embedding are all strictly increasing or
all strictly decreasing** on the corner interval: they are injective, and the corner cube below
is connected. -/
theorem fib_orient (j : ℕ) (hj : j < n) :
    (∀ x, StrictMonoOn (U.fib j hj x) (σ ⟨j, hj⟩).interval) ∨
      (∀ x, StrictAntiOn (U.fib j hj x) (σ ⟨j, hj⟩).interval) := by
  set I := (σ ⟨j, hj⟩).interval
  have h0 : (0 : ℝ) ∈ I := (σ ⟨j, hj⟩).zero_mem_interval
  have h1 : (1 / 2 : ℝ) ∈ I := (σ ⟨j, hj⟩).Ioo_subset_interval ⟨by norm_num, by norm_num⟩
  have hmono : ∀ x, StrictMonoOn (U.fib j hj x) I ∨ StrictAntiOn (U.fib j hj x) I := fun x =>
    strictMonoOn_or_strictAntiOn_of_injOn (σ ⟨j, hj⟩).ordConnected_interval
      (U.continuousOn_fib j hj x) (U.injOn_fib j hj x) h0 h1 (by norm_num)
  let D : cornerCube (Corner.restr σ ⟨j, by omega⟩) → ℝ :=
    fun x => U.fib j hj x (1 / 2) - U.fib j hj x 0
  have hD : Continuous D := (U.continuous_fib_left j hj h1).sub (U.continuous_fib_left j hj h0)
  have hpos : ∀ x, StrictMonoOn (U.fib j hj x) I → 0 < D x := fun x h =>
    sub_pos.2 (h h0 h1 (by norm_num))
  have hneg : ∀ x, StrictAntiOn (U.fib j hj x) I → D x < 0 := fun x h =>
    sub_neg.2 (h h0 h1 (by norm_num))
  have hcov : (univ : Set (cornerCube (Corner.restr σ ⟨j, by omega⟩))) ⊆
      {x | 0 < D x} ∪ {x | D x < 0} := fun x _ => (hmono x).imp (hpos x) (hneg x)
  have hdis : Disjoint {x | 0 < D x} {x | D x < 0} :=
    Set.disjoint_left.2 fun x (h₁ : 0 < D x) (h₂ : D x < 0) => lt_asymm h₁ h₂
  have ho₁ : IsOpen {x | 0 < D x} := isOpen_lt continuous_const hD
  have ho₂ : IsOpen {x | D x < 0} := isOpen_lt hD continuous_const
  let x₀ : cornerCube (Corner.restr σ ⟨j, by omega⟩) := ⟨0, zero_mem_cornerCube _⟩
  rcases hmono x₀ with h | h
  · have hs := isPreconnected_univ.subset_left_of_subset_union ho₁ ho₂ hdis hcov
      ⟨x₀, trivial, hpos x₀ h⟩
    refine Or.inl fun x => (hmono x).resolve_right fun ha => ?_
    exact lt_asymm (hneg x ha) (hs trivial)
  · have hs := isPreconnected_univ.subset_right_of_subset_union ho₁ ho₂ hdis hcov
      ⟨x₀, trivial, hneg x₀ h⟩
    refine Or.inr fun x => (hmono x).resolve_left fun ha => ?_
    exact lt_asymm (hpos x ha) (hs trivial)



/-! ### Coordinatewise affine reparametrizations -/

/-- The coordinatewise affine map `v ↦ b • v + a` on the first `j` coordinates. -/
def affV (a b : Fin n → ℝ) (j : ℕ) (hj : j ≤ n) (v : Fin j → ℝ) : Fin j → ℝ :=
  fun i => b (Fin.castLE hj i) * v i + a (Fin.castLE hj i)

/-- **Coordinatewise affine maps of corners** `𝕀^σ' → 𝕀^σ`, `t ↦ b t + a` with `b ≠ 0`, whose
image in each coordinate is the part of the corner interval in an open set `O i`. -/
structure IsCornerAff (σ' σ : Fin n → Corner) (a b : Fin n → ℝ) (O : Fin n → Set ℝ) : Prop where
  ne : ∀ i, b i ≠ 0
  isOpen : ∀ i, IsOpen (O i)
  maps : ∀ i t, t ∈ (σ' i).interval → b i * t + a i ∈ (σ i).interval
  mapsO : ∀ i t, t ∈ (σ' i).interval → b i * t + a i ∈ O i
  back : ∀ i s, s ∈ (σ i).interval → s ∈ O i → (s - a i) / b i ∈ (σ' i).interval

variable {σ' : Fin n → Corner} {a b : Fin n → ℝ} {O : Fin n → Set ℝ}

lemma IsCornerAff.affV_mem (hA : IsCornerAff σ' σ a b O) (j : ℕ) (hj : j ≤ n) {v : Fin j → ℝ}
    (hv : v ∈ cornerCube (Corner.restr σ' ⟨j, by omega⟩)) :
    affV a b j hj v ∈ cornerCube (Corner.restr σ ⟨j, by omega⟩) := fun i =>
  hA.maps (Fin.castLE hj i) (v i) (hv i)

lemma init_affV (j : ℕ) (hj : j < n) (v : Fin (j + 1) → ℝ) :
    Fin.init (affV a b (j + 1) hj v) = affV a b j hj.le (Fin.init v) := rfl

/-- The top map of a coordinatewise affine map of corners. -/
def IsCornerAff.top (hA : IsCornerAff σ' σ a b O) :
    cornerCube (Corner.restr σ' (Fin.last n)) → cornerCube (Corner.restr σ (Fin.last n)) :=
  fun v => ⟨affV a b n le_rfl v.1, hA.affV_mem n le_rfl v.2⟩

/-- **Coordinatewise affine maps of corners are open embeddings.** -/
theorem IsCornerAff.isOpenEmbedding_top (hA : IsCornerAff σ' σ a b O) :
    IsOpenEmbedding hA.top := by
  let A : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    Homeomorph.piCongrRight fun i => affineHomeomorph (b i) (a i) (hA.ne i)
  have hAv : ∀ v, A v = affV a b n le_rfl v := fun v => rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_apply i).comp continuous_subtypeVal).const_mul _ |>.add continuous_const
  · intro v w e
    apply Subtype.ext
    have e' : A v.1 = A w.1 := congrArg Subtype.val e
    exact A.injective e'
  · intro S hS
    obtain ⟨S', hS', rfl⟩ := isOpen_induced_iff.1 hS
    refine isOpen_induced_iff.2 ⟨A '' S' ∩ Set.univ.pi O, (A.isOpenMap _ hS').inter
      (isOpen_set_pi finite_univ fun i _ => hA.isOpen i), ?_⟩
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_image, mem_univ_pi]
    constructor
    · rintro ⟨⟨v, hv, hvw⟩, hO⟩
      have hvc : v ∈ cornerCube (Corner.restr σ' (Fin.last n)) := by
        intro i
        have := hA.back i _ (w.2 i) (hO i)
        rw [← hvw] at this
        simpa [A, affineHomeomorph, hA.ne _, Corner.restr] using this
      refine ⟨⟨v, hvc⟩, hv, Subtype.ext ?_⟩
      rw [← hvw]
      rfl
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v.1, hv, rfl⟩, fun i => hA.mapsO i _ (v.2 i)⟩

/-- **A framed corner embedding precomposed with a coordinatewise affine map of corners.** -/
def aff (hA : IsCornerAff σ' σ a b O) : FramedCornerEmb Z σ' where
  φ k v := U.φ k ⟨affV a b k (Nat.lt_succ_iff.1 k.2) v.1,
    hA.affV_mem k (Nat.lt_succ_iff.1 k.2) v.2⟩
  framed k hk p := U.framed k hk ⟨affV a b (k + 1) hk p.1, hA.affV_mem (k + 1) hk p.2⟩
  isOpenEmbedding := U.isOpenEmbedding.comp hA.isOpenEmbedding_top

lemma aff_φ_last (hA : IsCornerAff σ' σ a b O) (v : cornerCube (Corner.restr σ' (Fin.last n))) :
    (U.aff hA).φ (Fin.last n) v = U.φ (Fin.last n) (hA.top v) := rfl



lemma affV_snoc (j : ℕ) (hj : j < n) (v : Fin j → ℝ) (t : ℝ) :
    affV a b (j + 1) hj (Fin.snoc v t) = Fin.snoc (affV a b j hj.le v) (b ⟨j, hj⟩ * t + a ⟨j, hj⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp only [affV, Fin.snoc_last]; rfl
  · simp only [affV, Fin.snoc_castSucc]; rfl

/-- The fibre maps of `U.aff hA` are those of `U` along the affine map. -/
lemma fib_aff (hA : IsCornerAff σ' σ a b O) (j : ℕ) (hj : j < n)
    (x : cornerCube (Corner.restr σ' ⟨j, by omega⟩)) {t : ℝ} (ht : t ∈ (σ' ⟨j, hj⟩).interval) :
    (U.aff hA).fib j hj x t =
      U.fib j hj ⟨affV a b j hj.le x.1, hA.affV_mem j hj.le x.2⟩ (b ⟨j, hj⟩ * t + a ⟨j, hj⟩) := by
  rw [(U.aff hA).fib_of_mem j hj x ht, U.fib_of_mem j hj _ (hA.maps _ t ht)]
  change (U.φ ⟨j + 1, _⟩ ⟨affV a b (j + 1) hj (Fin.snoc x.1 t), _⟩).1 (Fin.last j) = _
  simp only [affV_snoc]
  rfl

/-! ### Radial corner charts -/

section Radial

variable {I : Type*} {f : Z (Fin.last n) → I}

/-- **Radial corner charts**: framed corner embeddings `U` of `𝕀^σ` with `n = k + m` along which
`f` is constant on the open rays of the cone coordinates, and the cone point section carries no
label of a point off it (the corner analogue of `IsRadialChart`). -/
def IsCornerRadialChart (f : Z (Fin.last n) → I) {k m : ℕ} (h : k + m = n)
    (U : FramedCornerEmb Z σ) : Prop :=
  (∀ (p q : cornerCube (Corner.restr σ (Fin.last n))) (t : ℝ), 0 < t →
      cc h q.1 = t • cc h p.1 → f (U.φ _ q) = f (U.φ _ p)) ∧
    ∀ p q : cornerCube (Corner.restr σ (Fin.last n)), cc h q.1 = 0 → cc h p.1 ≠ 0 →
      f (U.φ _ p) ≠ f (U.φ _ q)

/-- **Compact framed conical charts are radial**: constancy on strata gives constancy on rays, and
conservativity, tested at the cone point section, which lies in the closure of every ray, keeps the
cone point section apart. -/
theorem isCornerRadialChart_of_cone {k m : ℕ} (h : k + m = n)
    (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) {J : Type*}
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g)
    (hs : ∀ p q, cornerConeLabel (σ := σ) k m h g p = cornerConeLabel k m h g q →
      f (U.φ _ p) = f (U.φ _ q))
    (hcons : ∀ p q, p ∈ closure {r | cornerConeLabel (σ := σ) k m h g r =
      cornerConeLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → cornerConeLabel k m h g p = cornerConeLabel k m h g q) :
    IsCornerRadialChart f h U := by
  have hcl : ∀ p : cornerCube (Corner.restr σ (Fin.last n)),
      cornerConeLabel k m h g p = g (cc h p.1) := fun _ => rfl
  refine ⟨fun p q t ht e => hs q p (by rw [hcl, hcl, e, hg.smul _ _ ht]), fun p q hq hp hf => ?_⟩
  -- the points `(q', l • p'')`, `l = 1 / (j + 1)`, tend to `q` inside the stratum of `p`
  let r : ℕ → cornerCube (Corner.restr σ (Fin.last n)) := fun j =>
    ⟨fun i => if k ≤ i.1 then (1 / ((j : ℝ) + 1)) * p.1 i else q.1 i, fun i => by
    by_cases hi : k ≤ i.1
    · simp only [hi, ↓reduceIte]
      have hmid : σ ⟨i.1, by simp only [Fin.val_last] at i; omega⟩ = .mid :=
        hσ _ (by simpa using hi)
      have hpi := p.2 i
      change p.1 i ∈ (σ _).interval at hpi
      change _ ∈ (σ _).interval
      rw [hmid] at hpi ⊢
      have h₁ : 0 < 1 / ((j : ℝ) + 1) := by positivity
      have h₂ : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      change p.1 i ∈ Ioo (-1 : ℝ) 1 at hpi
      change _ ∈ Ioo (-1 : ℝ) 1
      rw [mem_Ioo, ← abs_lt] at hpi ⊢
      rw [abs_mul, abs_of_pos h₁]
      nlinarith [abs_nonneg (p.1 i)]
    · simp only [hi, ↓reduceIte]
      exact q.2 i⟩
  have hrc : ∀ j, cc h (r j).1 = (1 / ((j : ℝ) + 1)) • cc h p.1 := fun j => funext fun i => by
    simp only [cc, r, show k ≤ k + i.1 by omega, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  have hmem : q ∈ closure {r | cornerConeLabel (σ := σ) k m h g r = cornerConeLabel k m h g p} := by
    refine mem_closure_of_tendsto (f := r) (b := atTop) ?_
      (Eventually.of_forall fun j => ?_)
    · rw [tendsto_subtype_rng]
      refine tendsto_pi_nhds.2 fun i => ?_
      by_cases hi : k ≤ i.1
      · have hqi : q.1 i = 0 := by
          have := congrFun hq ⟨i.1 - k, by simp only [Fin.val_last] at i; omega⟩
          simp only [cc, Pi.zero_apply] at this
          rw [← this]
          exact congrArg q.1 (Fin.ext (Nat.add_sub_cancel' hi).symm)
        simp only [r, hi, ↓reduceIte, hqi]
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (p.1 i)
      · simp only [r, hi, ↓reduceIte]
        exact tendsto_const_nhds
    · change g (cc h (r j).1) = g (cc h p.1)
      rw [hrc, hg.smul _ _ (by positivity)]
  have e := hcons q p hmem hf.symm
  rw [hcl, hcl, hq, hg.zero] at e
  exact hg.ne_zero _ hp e.symm

/-- **Radial charts stay radial along coordinatewise affine maps of corners that are linear on the
cone coordinates.** -/
theorem IsCornerRadialChart.aff {k m : ℕ} {h : k + m = n} (hU : IsCornerRadialChart f h U)
    (hA : IsCornerAff σ' σ a b O) (ha : ∀ j : Fin n, k ≤ j.val → a j = 0) :
    IsCornerRadialChart f h (U.aff hA) := by
  have hcc : ∀ v : cornerCube (Corner.restr σ' (Fin.last n)),
      cc h (hA.top v).1 = fun i : Fin m => b ⟨k + i.1, by omega⟩ * cc h v.1 i := fun v => by
    funext i
    change b _ * v.1 _ + a _ = _
    rw [show (Fin.castLE (le_refl n) ⟨k + i, _⟩ : Fin n) = ⟨k + i, by omega⟩ from rfl,
      ha _ (by simp), add_zero]
    rfl
  refine ⟨fun p q t ht e => hU.1 (hA.top p) (hA.top q) t ht ?_, fun p q hq hp =>
    hU.2 (hA.top p) (hA.top q) ?_ ?_⟩
  · rw [hcc, hcc, e]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hcc, hq]
    funext i
    simp
  · intro h0
    apply hp
    funext i
    have := congrFun h0 i
    rw [hcc] at this
    simp only [Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (hA.ne _)

end Radial

/-! ### Increasing framed corner embeddings -/

/-- **Increasing framed corner embeddings**: every fibre map is strictly increasing on its corner
interval. -/
def IsIncr : Prop :=
  ∀ (j : ℕ) (hj : j < n) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)),
    StrictMonoOn (U.fib j hj x) (σ ⟨j, hj⟩).interval

open Classical in
/-- **Every framed corner embedding becomes increasing after a reflection of some coordinates**,
which swaps the corner types `lo ↔ hi` of the reflected coordinates (`fib_orient`). -/
theorem exists_isIncr_reflect :
    ∃ (σ' : Fin n → Corner) (s : Fin n → ℝ) (hA : IsCornerAff σ' σ 0 s (fun _ => univ)),
      (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, σ' i = if s i = 1 then σ i else (σ i).flip) ∧
      (U.aff hA).IsIncr := by
  let P : Fin n → Prop := fun i =>
    ∀ x : cornerCube (Corner.restr σ ⟨i.1, by omega⟩), StrictMonoOn (U.fib i.1 i.2 x) (σ i).interval
  let s : Fin n → ℝ := fun i => if P i then 1 else -1
  let σ' : Fin n → Corner := fun i => if P i then σ i else (σ i).flip
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
    by_cases hi : P i
    · exact Or.inl (by simp only [s, hi, ↓reduceIte])
    · exact Or.inr (by simp only [s, hi, ↓reduceIte])
  have hσs : ∀ i, σ' i = if s i = 1 then σ i else (σ i).flip := fun i => by
    by_cases hi : P i
    · simp only [σ', s, hi, ↓reduceIte]
    · simp only [σ', s, hi, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]
  have hmaps : ∀ i t, t ∈ (σ' i).interval → s i * t + (0 : Fin n → ℝ) i ∈ (σ i).interval := by
    intro i t ht
    by_cases hi : P i
    · simp only [σ', s, hi, ↓reduceIte, one_mul, Pi.zero_apply, add_zero] at ht ⊢
      exact ht
    · simp only [σ', s, hi, ↓reduceIte, Pi.zero_apply, add_zero, neg_one_mul] at ht ⊢
      exact (Corner.mem_flip_interval _ _).1 ht
  have hA : IsCornerAff σ' σ 0 s (fun _ => univ) := by
    refine ⟨fun i => ?_, fun _ => isOpen_univ, hmaps, fun _ _ _ => mem_univ _, fun i t ht _ => ?_⟩
    · rcases hs i with h | h <;> rw [h] <;> norm_num
    · by_cases hi : P i
      · simp only [σ', s, hi, ↓reduceIte, Pi.zero_apply, sub_zero, div_one]
        exact ht
      · simp only [σ', s, hi, ↓reduceIte, Pi.zero_apply, sub_zero, div_neg, div_one]
        exact (Corner.mem_flip_interval _ _).2 (by rwa [neg_neg])
  refine ⟨σ', s, hA, hs, hσs, fun j hj x t ht t' ht' htt => ?_⟩
  rw [U.fib_aff hA j hj x ht, U.fib_aff hA j hj x ht']
  have hm := hmaps ⟨j, hj⟩ t ht
  have hm' := hmaps ⟨j, hj⟩ t' ht'
  by_cases hi : P ⟨j, hj⟩
  · simp only [s, hi, ↓reduceIte, one_mul, Pi.zero_apply, add_zero] at hm hm' ⊢
    exact hi _ hm hm' htt
  · simp only [s, hi, ↓reduceIte, neg_one_mul, Pi.zero_apply, add_zero] at hm hm' ⊢
    have hanti := ((U.fib_orient j hj).resolve_left hi)
      ⟨affV 0 s j hj.le x.1, hA.affV_mem j hj.le x.2⟩
    exact hanti hm' hm (neg_lt_neg htt)

/-! ### Framed corner embeddings into closed supports -/

/-- **The stage maps of a framed corner embedding into closed supports are open maps**:
openness descends along the projections of the supports, which are open
(`ClosedSupp.isOpenMap_init`). -/
theorem isOpenMap_φ (hZ : ClosedSupp Z) :
    ∀ (d j : ℕ) (hj : j + d = n), IsOpenMap (U.φ ⟨j, by omega⟩)
  | 0, j, hj => by
    subst hj
    exact U.isOpenEmbedding.isOpenMap
  | d + 1, j, hj => by
    have ih := isOpenMap_φ hZ d (j + 1) (by omega)
    intro S hS
    let π : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩) →
        cornerCube (Corner.restr σ ⟨j, by omega⟩) :=
      fun p => ⟨Fin.init p.1, init_mem_cornerCube (by omega) p.2⟩
    have hπ : Continuous π := Continuous.subtype_mk (Continuous.finInit continuous_subtypeVal) _
    have e : U.φ ⟨j, by omega⟩ '' S = (fun v : Z ⟨j + 1, by omega⟩ =>
        (⟨Fin.init v.1, hZ.proj j (by omega) v.1 v.2⟩ : Z ⟨j, by omega⟩)) ''
          (U.φ ⟨j + 1, by omega⟩ '' (π ⁻¹' S)) := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨_, ⟨cornerUp j (by omega) q, ?_, rfl⟩, Subtype.ext ?_⟩
        · have e : π (cornerUp j (by omega) q) = q :=
            Subtype.ext (Fin.init_snoc (α := fun _ => ℝ) (0 : ℝ) q.1)
          change π (cornerUp j _ q) ∈ S
          rw [e]
          exact hq
        · exact (U.val_eq_init_up j (by omega) q).symm
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨π p, hp, Subtype.ext (U.framed j (by omega) p).symm⟩
    rw [e]
    exact hZ.isOpenMap_init j (by omega) _ (ih _ (hS.preimage hπ))

/-- **Fibre maps land in the fibres of the supports.** -/
lemma fib_mem_Icc (hZ : ClosedSupp Z) (j : ℕ) (hj : j < n)
    (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) {t : ℝ} (ht : t ∈ (σ ⟨j, hj⟩).interval) :
    hZ.lo j (U.val j hj.le x) ≤ U.fib j hj x t ∧ U.fib j hj x t ≤ hZ.hi j (U.val j hj.le x) := by
  have h := (U.φ ⟨j + 1, by omega⟩ ⟨Fin.snoc x.1 t, snoc_mem_cornerCube hj x.2 ht⟩).2
  change U.val (j + 1) hj _ ∈ _ at h
  rw [U.val_snoc j hj x ht] at h
  exact (hZ.mem_snoc j hj _ (U.φ ⟨j, by omega⟩ x).2 _).1 h

/-- **Fibre maps send interior parameters to interior points of the fibres of the supports.** -/
lemma fib_mem_Ioo (hZ : ClosedSupp Z) (j : ℕ) (hj : j < n)
    (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    hZ.lo j (U.val j hj.le x) < U.fib j hj x t ∧ U.fib j hj x t < hZ.hi j (U.val j hj.le x) := by
  obtain ⟨t₁, t₂, h₁, h₂, ht₁, ht₂⟩ : ∃ t₁ t₂ : ℝ, t₁ ∈ Ioo (-1 : ℝ) 1 ∧ t₂ ∈ Ioo (-1 : ℝ) 1 ∧
      t₁ < t ∧ t < t₂ :=
    ⟨(t - 1) / 2, (t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  have hI := (σ ⟨j, hj⟩).Ioo_subset_interval
  have e₁ := U.fib_mem_Icc hZ j hj x (hI h₁)
  have e₂ := U.fib_mem_Icc hZ j hj x (hI h₂)
  rcases U.fib_orient j hj with hm | ha
  · have a₁ := hm x (hI h₁) (hI ht) ht₁
    have a₂ := hm x (hI ht) (hI h₂) ht₂
    exact ⟨by linarith [e₁.1], by linarith [e₂.2]⟩
  · have a₁ := ha x (hI h₁) (hI ht) ht₁
    have a₂ := ha x (hI ht) (hI h₂) ht₂
    exact ⟨by linarith [e₂.1], by linarith [e₁.2]⟩

/-- **Increasing framed corner embeddings into closed supports send closed lower ends to lower
ends**: at a coordinate of type `lo`, the fibre map sends `-1` to the lower bound of the fibre of
the supports (1-dimensional invariance of domain: otherwise points of the fibre just below the
image of `-1` are in the open image, but only over the same base point, by injectivity). -/
lemma fib_neg_one (hZ : ClosedSupp Z) (hI : U.IsIncr) (j : ℕ) (hj : j < n)
    (hlo : σ ⟨j, hj⟩ = .lo) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    U.fib j hj x (-1) = hZ.lo j (U.val j hj.le x) := by
  have hm : (-1 : ℝ) ∈ (σ ⟨j, hj⟩).interval := by rw [hlo]; exact ⟨le_rfl, by norm_num⟩
  set y := U.val j hj.le x
  set a := U.fib j hj x (-1)
  have ha := U.fib_mem_Icc hZ j hj x hm
  refine le_antisymm (not_lt.1 fun hlt => ?_) ha.1
  have hO := U.isOpenMap_φ hZ (n - (j + 1)) (j + 1) (by omega) univ isOpen_univ
  obtain ⟨O', hO', hOe⟩ := isOpen_induced_iff.1 hO
  have hya : (Fin.snoc y a : Fin (j + 1) → ℝ) ∈ O' := by
    have : U.φ _ ⟨Fin.snoc x.1 (-1), snoc_mem_cornerCube hj x.2 hm⟩ ∈
        Subtype.val ⁻¹' O' := hOe ▸ mem_image_of_mem _ (mem_univ _)
    change U.val (j + 1) hj _ ∈ O' at this
    rwa [U.val_snoc j hj x hm] at this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO' _ hya
  set a' := max (hZ.lo j y) (a - r / 2)
  have ha'a : a' < a := max_lt hlt (by linarith)
  have hZ' : (Fin.snoc y a' : Fin (j + 1) → ℝ) ∈ Z ⟨j + 1, by omega⟩ :=
    (hZ.mem_snoc j hj y (U.φ ⟨j, by omega⟩ x).2 a').2 ⟨le_max_left _ _, ha'a.le.trans ha.2⟩
  have hball' : (Fin.snoc y a' : Fin (j + 1) → ℝ) ∈ O' := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp only [Fin.snoc_last, Real.dist_eq]
      rw [abs_lt]
      have : a - r / 2 ≤ a' := le_max_right _ _
      constructor <;> linarith
    · simp only [Fin.snoc_castSucc, dist_self]
      exact hr
  have hin : (⟨_, hZ'⟩ : Z _) ∈ U.φ ⟨j + 1, Nat.succ_lt_succ hj⟩ '' univ := by
    rw [← hOe]; exact hball'
  obtain ⟨q, -, hq⟩ := hin
  have hq' : U.val (j + 1) hj q = Fin.snoc y a' := congrArg Subtype.val hq
  have hx : (⟨Fin.init q.1, init_mem_cornerCube hj q.2⟩ :
      cornerCube (Corner.restr σ ⟨j, by omega⟩)) = x := by
    apply U.injective_val j hj.le
    rw [U.val_init j hj q, hq', Fin.init_snoc]
  have hl := U.val_last_eq_fib j hj q
  rw [hq', hx, Fin.snoc_last] at hl
  have hql : q.1 (Fin.last j) ∈ (σ ⟨j, hj⟩).interval := q.2 (Fin.last j)
  have hge : -1 ≤ q.1 (Fin.last j) := by
    have := (σ ⟨j, hj⟩).interval_subset_Icc hql
    exact this.1
  rcases hge.lt_or_eq with hlt' | heq
  · have := hI j hj x hm hql hlt'
    rw [← hl] at this
    linarith
  · rw [← heq] at hl
    linarith

/-- **Increasing framed corner embeddings into closed supports send closed upper ends to upper
ends.** -/
lemma fib_one (hZ : ClosedSupp Z) (hI : U.IsIncr) (j : ℕ) (hj : j < n)
    (hhi : σ ⟨j, hj⟩ = .hi) (x : cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    U.fib j hj x 1 = hZ.hi j (U.val j hj.le x) := by
  have hm : (1 : ℝ) ∈ (σ ⟨j, hj⟩).interval := by rw [hhi]; exact ⟨by norm_num, le_rfl⟩
  set y := U.val j hj.le x
  set a := U.fib j hj x 1
  have ha := U.fib_mem_Icc hZ j hj x hm
  refine le_antisymm ha.2 (not_lt.1 fun hlt => ?_)
  have hO := U.isOpenMap_φ hZ (n - (j + 1)) (j + 1) (by omega) univ isOpen_univ
  obtain ⟨O', hO', hOe⟩ := isOpen_induced_iff.1 hO
  have hya : (Fin.snoc y a : Fin (j + 1) → ℝ) ∈ O' := by
    have : U.φ _ ⟨Fin.snoc x.1 1, snoc_mem_cornerCube hj x.2 hm⟩ ∈
        Subtype.val ⁻¹' O' := hOe ▸ mem_image_of_mem _ (mem_univ _)
    change U.val (j + 1) hj _ ∈ O' at this
    rwa [U.val_snoc j hj x hm] at this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO' _ hya
  set a' := min (hZ.hi j y) (a + r / 2)
  have ha'a : a < a' := lt_min hlt (by linarith)
  have hZ' : (Fin.snoc y a' : Fin (j + 1) → ℝ) ∈ Z ⟨j + 1, by omega⟩ :=
    (hZ.mem_snoc j hj y (U.φ ⟨j, by omega⟩ x).2 a').2 ⟨ha.1.trans ha'a.le, min_le_left _ _⟩
  have hball' : (Fin.snoc y a' : Fin (j + 1) → ℝ) ∈ O' := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp only [Fin.snoc_last, Real.dist_eq]
      rw [abs_lt]
      have : a' ≤ a + r / 2 := min_le_right _ _
      constructor <;> linarith
    · simp only [Fin.snoc_castSucc, dist_self]
      exact hr
  have hin : (⟨_, hZ'⟩ : Z _) ∈ U.φ ⟨j + 1, Nat.succ_lt_succ hj⟩ '' univ := by
    rw [← hOe]; exact hball'
  obtain ⟨q, -, hq⟩ := hin
  have hq' : U.val (j + 1) hj q = Fin.snoc y a' := congrArg Subtype.val hq
  have hx : (⟨Fin.init q.1, init_mem_cornerCube hj q.2⟩ :
      cornerCube (Corner.restr σ ⟨j, by omega⟩)) = x := by
    apply U.injective_val j hj.le
    rw [U.val_init j hj q, hq', Fin.init_snoc]
  have hl := U.val_last_eq_fib j hj q
  rw [hq', hx, Fin.snoc_last] at hl
  have hql : q.1 (Fin.last j) ∈ (σ ⟨j, hj⟩).interval := q.2 (Fin.last j)
  have hle : q.1 (Fin.last j) ≤ 1 := ((σ ⟨j, hj⟩).interval_subset_Icc hql).2
  rcases hle.lt_or_eq with hlt' | heq
  · have := hI j hj x hql hm hlt'
    rw [← hl] at this
    linarith
  · rw [heq] at hl
    linarith


/-- **The stage maps of a framed corner embedding into closed supports are embeddings.** -/
theorem isEmbedding_val (hZ : ClosedSupp Z) (j : ℕ) (hj : j ≤ n) : IsEmbedding (U.val j hj) :=
  IsEmbedding.subtypeVal.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (show Continuous (U.φ ⟨j, by omega⟩) from
      (U.continuous_val' j hj).subtype_mk fun q => (U.φ ⟨j, by omega⟩ q).2)
    (fun a b e => U.injective_val j hj (congrArg Subtype.val e))
    (U.isOpenMap_φ hZ (n - j) j (by omega))).isEmbedding

/-- Increasing framed corner embeddings preserve the order of the last coordinate along fibres. -/
theorem IsIncr.val_last_lt {U : FramedCornerEmb Z σ} (hI : U.IsIncr) (j : ℕ) (hj : j < n)
    (p p' : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩)) (hpp : Fin.init p.1 = Fin.init p'.1)
    (hlt : p.1 (Fin.last j) < p'.1 (Fin.last j)) :
    U.val (j + 1) hj p (Fin.last j) < U.val (j + 1) hj p' (Fin.last j) := by
  rw [U.val_last_eq_fib j hj p, U.val_last_eq_fib j hj p']
  have hx : (⟨Fin.init p'.1, init_mem_cornerCube hj p'.2⟩ :
      cornerCube (Corner.restr σ ⟨j, by omega⟩)) = ⟨Fin.init p.1, init_mem_cornerCube hj p.2⟩ :=
    Subtype.ext hpp.symm
  rw [hx]
  exact hI j hj _ (p.2 (Fin.last j)) (p'.2 (Fin.last j)) hlt

/-- The stagewise preimage of supports `W` under a framed corner embedding. -/
def pre (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) : ∀ k : Fin (n + 1), Set (Fin k → ℝ) :=
  fun k => {v | ∃ hv : v ∈ cornerCube (Corner.restr σ k), (U.φ k ⟨v, hv⟩).1 ∈ W k}

/-- **An increasing framed corner embedding into closed supports is a framed homeomorphism from
the preimage of supports inside its image.** -/
def preHomeo (hZ : ClosedSupp Z) (hI : U.IsIncr) (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ))
    (hW : ∀ k : Fin (n + 1), W k ⊆ range (U.val k (Nat.lt_succ_iff.1 k.2))) :
    FramedHomeo (U.pre W) W where
  e k :=
    let H := (U.isEmbedding_val hZ k (Nat.lt_succ_iff.1 k.2)).homeomorphOfSubsetRange (hW k)
    { toFun := fun v => H ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun w => ⟨(H.symm w).1.1, (H.symm w).1.2, (H.symm w).2⟩
      left_inv := fun v => by
        simp only [Homeomorph.symm_apply_apply]
      right_inv := fun w => by
        simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      continuous_toFun := H.continuous.comp
        (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _)
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtypeVal.comp continuous_subtypeVal).comp H.symm.continuous) _ }
  framed k hk v hv := (U.val_init k hk ⟨v.1, v.2.1⟩).symm
  mono k hk v v' hvv hlt := hI.val_last_lt k hk ⟨v.1, v.2.1⟩ ⟨v'.1, v'.2.1⟩ hvv hlt

lemma preHomeo_apply (hZ : ClosedSupp Z) (hI : U.IsIncr) (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ))
    (hW : ∀ k : Fin (n + 1), W k ⊆ range (U.val k (Nat.lt_succ_iff.1 k.2))) (k : Fin (n + 1))
    (v : U.pre W k) :
    ((U.preHomeo hZ hI W hW).e k v).1 = U.val k (Nat.lt_succ_iff.1 k.2) ⟨v.1, v.2.1⟩ := rfl

/-- Preimages of projection closed supports are projection closed. -/
theorem projClosed_pre {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hW : FramedHomeo.ProjClosed W) : FramedHomeo.ProjClosed (U.pre W) := by
  rintro k hk v ⟨hv, hvW⟩
  refine ⟨init_mem_cornerCube hk hv, ?_⟩
  change U.val k hk.le ⟨Fin.init v, init_mem_cornerCube hk hv⟩ ∈ _
  rw [U.val_init k hk ⟨v, hv⟩]
  exact hW k hk _ hvW


/-- **Preimages of supports with bounded fibres inside the image have bounded fibres with
continuous bounds** (the corner form of `FramedEmb.fibBdd_pre`): if the supports `W` have order
connected nonempty fibres with continuous bounds, and the ends of their fibres lie in the image of
an increasing framed corner embedding into closed supports, then the
fibre bounds of the preimage are the preimages of the ends of the fibres of `W`. -/
theorem fibBdd_pre (hZ : ClosedSupp Z) (hI : U.IsIncr) {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hWF : FibBdd W)
    (hconn : ∀ (j : ℕ) (hj : j < n) (v : Fin j → ℝ), v ∈ W ⟨j, by omega⟩ →
      (wfib W j hj v).OrdConnected ∧ (wfib W j hj v).Nonempty)
    (hend : ∀ (j : ℕ) (hj : j < n) (v : Fin j → ℝ), v ∈ W ⟨j, by omega⟩ →
      (Fin.snoc v (sInf (wfib W j hj v)) : Fin (j + 1) → ℝ) ∈ range (U.val (j + 1) hj) ∧
        (Fin.snoc v (sSup (wfib W j hj v)) : Fin (j + 1) → ℝ) ∈ range (U.val (j + 1) hj)) :
    FibBdd (U.pre W) := by
  intro j hj
  set R := U.pre W
  set T := (U.isEmbedding_val hZ (j + 1) hj).toHomeomorph
  let y : R ⟨j, by omega⟩ → Fin j → ℝ := fun v => U.val j hj.le ⟨v.1, v.2.1⟩
  have hyc : Continuous y :=
    (U.continuous_val' j hj.le).comp (Continuous.subtype_mk continuous_subtypeVal _)
  have hyW : ∀ v, y v ∈ W ⟨j, by omega⟩ := fun v => v.2.2
  have hTv : ∀ w, U.val (j + 1) hj (T.symm w) = w.1 := fun w => by
    have := congrArg Subtype.val (T.apply_symm_apply w)
    rwa [IsEmbedding.toHomeomorph_apply_coe] at this
  let Pm : R ⟨j, by omega⟩ → cornerCube (Corner.restr σ ⟨j + 1, by omega⟩) :=
    fun v => T.symm ⟨_, (hend j hj _ (hyW v)).1⟩
  let Pp : R ⟨j, by omega⟩ → cornerCube (Corner.restr σ ⟨j + 1, by omega⟩) :=
    fun v => T.symm ⟨_, (hend j hj _ (hyW v)).2⟩
  have hinit : ∀ (v : R ⟨j, by omega⟩) (P : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩)) (a : ℝ),
      U.val (j + 1) hj P = Fin.snoc (y v) a → Fin.init P.1 = v.1 := by
    intro v P a hP
    have h := U.injective_val j hj.le (a₁ := ⟨Fin.init P.1, init_mem_cornerCube hj P.2⟩)
      (a₂ := ⟨v.1, v.2.1⟩) (by rw [U.val_init j hj P, hP, Fin.init_snoc])
    exact congrArg Subtype.val h
  -- the fibre of the preimage, as a preimage under the fibre map
  have hfib : ∀ v : R ⟨j, by omega⟩, wfib R j hj v.1 =
      {t | t ∈ (σ ⟨j, hj⟩).interval ∧ U.fib j hj ⟨v.1, v.2.1⟩ t ∈ wfib W j hj (y v)} := by
    intro v
    ext t
    constructor
    · rintro ⟨ht, htW⟩
      have htI : t ∈ (σ ⟨j, hj⟩).interval := by
        have := ht (Fin.last j)
        simp only [Fin.snoc_last] at this
        exact this
      refine ⟨htI, ?_⟩
      change U.val (j + 1) hj ⟨_, ht⟩ ∈ _ at htW
      rw [show (⟨Fin.snoc v.1 t, ht⟩ : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩)) =
        ⟨Fin.snoc v.1 t, snoc_mem_cornerCube hj v.2.1 htI⟩ from rfl,
        U.val_snoc j hj ⟨v.1, v.2.1⟩ htI] at htW
      exact htW
    · rintro ⟨htI, htW⟩
      refine ⟨snoc_mem_cornerCube hj v.2.1 htI, ?_⟩
      change U.val (j + 1) hj ⟨_, snoc_mem_cornerCube hj v.2.1 htI⟩ ∈ _
      rw [U.val_snoc j hj ⟨v.1, v.2.1⟩ htI]
      exact htW
  have hlast : ∀ (v : R ⟨j, by omega⟩) (P : cornerCube (Corner.restr σ ⟨j + 1, by omega⟩)) (a : ℝ),
      U.val (j + 1) hj P = Fin.snoc (y v) a → U.fib j hj ⟨v.1, v.2.1⟩ (P.1 (Fin.last j)) = a := by
    intro v P a hP
    have hl := U.val_last_eq_fib j hj P
    have hx : (⟨Fin.init P.1, init_mem_cornerCube hj P.2⟩ :
        cornerCube (Corner.restr σ ⟨j, by omega⟩)) = ⟨v.1, v.2.1⟩ :=
      Subtype.ext (hinit v P a hP)
    rw [hx, hP, Fin.snoc_last] at hl
    exact hl.symm
  have key : ∀ v : R ⟨j, by omega⟩, wfib R j hj v.1 ⊆ Icc ((Pm v).1 (Fin.last j))
      ((Pp v).1 (Fin.last j)) ∧ (wfib R j hj v.1).Nonempty ∧
      sInf (wfib R j hj v.1) = (Pm v).1 (Fin.last j) ∧
      sSup (wfib R j hj v.1) = (Pp v).1 (Fin.last j) := by
    intro v
    rw [hfib v]
    obtain ⟨hc, hne⟩ := hconn j hj _ (hyW v)
    exact preimage_interval_bounds (σ ⟨j, hj⟩).ordConnected_interval (hI j hj _)
      (U.continuousOn_fib j hj _) hc hne ((hWF j hj).1 _ (hyW v)) ((Pm v).2 (Fin.last j))
      ((Pp v).2 (Fin.last j)) (hlast v _ _ (hTv _)) (hlast v _ _ (hTv _))
  have hcm : Continuous fun v : R ⟨j, by omega⟩ => (Pm v).1 (Fin.last j) := by
    refine (continuous_apply _).comp (continuous_subtypeVal.comp (T.symm.continuous.comp
      (Continuous.subtype_mk (Continuous.finSnoc (A := fun _ => ℝ) hyc ?_) _)))
    exact (hWF j hj).2.1.comp_continuous hyc hyW
  have hcp : Continuous fun v : R ⟨j, by omega⟩ => (Pp v).1 (Fin.last j) := by
    refine (continuous_apply _).comp (continuous_subtypeVal.comp (T.symm.continuous.comp
      (Continuous.subtype_mk (Continuous.finSnoc (A := fun _ => ℝ) hyc ?_) _)))
    exact (hWF j hj).2.2.comp_continuous hyc hyW
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · have := (key ⟨v, hv⟩).1
    exact ⟨⟨_, fun t ht => (this ht).1⟩, ⟨_, fun t ht => (this ht).2⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hcm.congr fun v => (key v).2.2.1.symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hcp.congr fun v => (key v).2.2.2.symm

/-! ### Shrinking a chart around its point to a corner point -/

section Shrink

variable {I : Type*} {f : Z (Fin.last n) → I}

/-- **Compact framed conicality at a corner point**: `CompactFramedConicalAt` with a chart point
whose half-open corner coordinates are at the closed ends. -/
def CornerFramedConicalAt (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) (z : Z (Fin.last n)) : Prop :=
  ∃ (k m : ℕ) (h : k + m = n) (σ : Fin n → Corner) (J : Type) (g : (Fin m → ℝ) → Option J)
    (U : FramedCornerEmb Z σ), (∀ j : Fin n, k ≤ j.val → σ j = .mid) ∧ IsConeStrat g ∧
    (∀ p q, cornerConeLabel k m h g p = cornerConeLabel k m h g q →
      f (U.φ _ p) = f (U.φ _ q)) ∧
    (∀ p q, p ∈ closure {r | cornerConeLabel k m h g r = cornerConeLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → cornerConeLabel k m h g p = cornerConeLabel k m h g q) ∧
    ∃ p : cornerCube (Corner.restr σ (Fin.last n)), (∀ j : Fin n, k ≤ j.val → p.1 j = 0) ∧
      (∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) ∧ U.φ _ p = z

/-- **Coordinatewise affine maps of corners fixing the cone coordinates carry charts to
charts**: constancy on strata and conservativity pass to `U.aff hA`, since the labels of the
corner model only read the cone coordinates, and the affine map is continuous. -/
theorem aff_chart {k m : ℕ} (h : k + m = n) {J : Type} {g : (Fin m → ℝ) → Option J}
    (hA : IsCornerAff σ' σ a b O) (hfix : ∀ j : Fin n, k ≤ j.val → a j = 0 ∧ b j = 1)
    (hs : ∀ p q, cornerConeLabel (σ := σ) k m h g p = cornerConeLabel k m h g q →
      f (U.φ _ p) = f (U.φ _ q))
    (hcons : ∀ p q, p ∈ closure {r | cornerConeLabel (σ := σ) k m h g r =
      cornerConeLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → cornerConeLabel k m h g p = cornerConeLabel k m h g q) :
    (∀ p q, cornerConeLabel (σ := σ') k m h g p = cornerConeLabel k m h g q →
      f ((U.aff hA).φ _ p) = f ((U.aff hA).φ _ q)) ∧
    (∀ p q, p ∈ closure {r | cornerConeLabel (σ := σ') k m h g r = cornerConeLabel k m h g q} →
      f ((U.aff hA).φ _ p) = f ((U.aff hA).φ _ q) →
        cornerConeLabel k m h g p = cornerConeLabel k m h g q) := by
  have hL : ∀ v, cornerConeLabel (σ := σ) k m h g (hA.top v) = cornerConeLabel k m h g v := by
    intro v
    unfold cornerConeLabel
    congr 1
    funext i
    obtain ⟨ha, hb⟩ := hfix ⟨k + i, by omega⟩ (by simp)
    change b _ * v.1 _ + a _ = _
    rw [show (Fin.castLE (le_refl n) ⟨k + i, _⟩ : Fin n) = ⟨k + i, by omega⟩ from rfl, ha, hb,
      one_mul, add_zero]
  refine ⟨fun p q e => hs (hA.top p) (hA.top q) (by rw [hL, hL]; exact e), fun p q hp e => ?_⟩
  change f (U.φ _ (hA.top p)) = f (U.φ _ (hA.top q)) at e
  refine (hL p).symm.trans ((hcons _ _ ?_ e).trans (hL q))
  have hc := hA.isOpenEmbedding_top.continuous
  refine map_mem_closure hc hp fun r hr => ?_
  change cornerConeLabel k m h g (hA.top r) = cornerConeLabel k m h g (hA.top q)
  rw [hL, hL]
  exact hr

open Classical in
/-- **Shrinking a compact framed chart to a corner point** (MD arXiv:2208.13758, Defn. 2.1.11):
a half-open corner coordinate of the chart point that is not at the closed end is made open, by
precomposing with an affine map of `(-1, 1)` onto a small interval around it.  The cone
coordinates are untouched, so the chart is again a substratification. -/
theorem _root_.FCT.Mesh.NMesh.CompactFramedConicalAt.cornerFramedConicalAt {z : Z (Fin.last n)}
    (hz : CompactFramedConicalAt Z f z) : CornerFramedConicalAt Z f z := by
  obtain ⟨k, m, h, σ, J, g, U, hσ, hg, hs, hcons, p, hp0, hpz⟩ := hz
  let C : Fin n → Prop := fun i => σ i ≠ .mid ∧ p.1 i ∈ Ioo (-1 : ℝ) 1
  let r : Fin n → ℝ := fun i => min (1 - p.1 i) (1 + p.1 i)
  have hr : ∀ i, C i → 0 < r i := fun i hi => lt_min (by linarith [hi.2.2])
    (by linarith [hi.2.1])
  let σ' : Fin n → Corner := fun i => if C i then .mid else σ i
  let a : Fin n → ℝ := fun i => if C i then p.1 i else 0
  let b : Fin n → ℝ := fun i => if C i then r i else 1
  let O : Fin n → Set ℝ := fun i => if C i then Ioo (p.1 i - r i) (p.1 i + r i) else univ
  have hA : IsCornerAff σ' σ a b O := by
    refine ⟨fun i => ?_, fun i => ?_, fun i t ht => ?_, fun i t ht => ?_, fun i t ht hO => ?_⟩
    · by_cases hi : C i
      · simp only [b, hi, ↓reduceIte]; exact (hr i hi).ne'
      · simp only [b, hi, ↓reduceIte]; exact one_ne_zero
    · by_cases hi : C i
      · simp only [O, hi, ↓reduceIte]; exact isOpen_Ioo
      · simp only [O, hi, ↓reduceIte]; exact isOpen_univ
    · by_cases hi : C i
      · simp only [σ', a, b, hi, ↓reduceIte] at ht ⊢
        refine (σ i).Ioo_subset_interval ⟨?_, ?_⟩
        · have h₁ : r i ≤ 1 + p.1 i := min_le_right _ _
          nlinarith [ht.1, ht.2, hr i hi]
        · have h₁ : r i ≤ 1 - p.1 i := min_le_left _ _
          nlinarith [ht.1, ht.2, hr i hi]
      · simp only [σ', a, b, hi, ↓reduceIte, one_mul, add_zero] at ht ⊢
        exact ht
    · by_cases hi : C i
      · simp only [σ', a, b, O, hi, ↓reduceIte] at ht ⊢
        exact ⟨by nlinarith [ht.1, ht.2, hr i hi], by nlinarith [ht.1, ht.2, hr i hi]⟩
      · simp only [O, hi, ↓reduceIte]; exact mem_univ _
    · by_cases hi : C i
      · simp only [σ', a, b, O, hi, ↓reduceIte] at hO ⊢
        have := hr i hi
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ this]; linarith [hO.1]
        · rw [div_lt_iff₀ this]; linarith [hO.2]
      · simp only [σ', a, b, hi, ↓reduceIte, sub_zero, div_one]
        exact ht
  have hfix : ∀ j : Fin n, k ≤ j.val → a j = 0 ∧ b j = 1 := fun j hj => by
    have hC : ¬ C j := fun hc => hc.1 (hσ j hj)
    simp only [a, b, hC, ↓reduceIte, and_self]
  obtain ⟨hs', hcons'⟩ := U.aff_chart h hA hfix hs hcons
  let p' : Fin n → ℝ := fun i => if C i then 0 else p.1 i
  have hp' : p' ∈ cornerCube (Corner.restr σ' (Fin.last n)) := fun i => by
    by_cases hi : C i
    · change p' i ∈ (σ' i).interval
      simp only [p', σ', hi, ↓reduceIte]
      exact Corner.zero_mem_interval _
    · change p' i ∈ (σ' i).interval
      simp only [p', σ', hi, ↓reduceIte]
      exact p.2 i
  have hAp : hA.top ⟨p', hp'⟩ = p := by
    apply Subtype.ext
    funext i
    change b i * p' i + a i = p.1 i
    by_cases hi : C i
    · simp only [p', a, b, hi, ↓reduceIte, mul_zero, zero_add]
    · simp only [p', a, b, hi, ↓reduceIte, one_mul, add_zero]
  refine ⟨k, m, h, σ', J, g, U.aff hA, fun j hj => ?_, hg, hs', hcons', ⟨p', hp'⟩, fun j hj => ?_,
    fun j hj => ?_, ?_⟩
  · have hC : ¬ C j := fun hc => hc.1 (hσ j hj)
    simp only [σ', hC, ↓reduceIte]
    exact hσ j hj
  · have hC : ¬ C j := fun hc => hc.1 (hσ j hj)
    change (if C j then 0 else p.1 j) = 0
    simp only [hC, ↓reduceIte]
    exact hp0 j hj
  · by_cases hC : C j
    · simp only [σ', hC, ↓reduceIte] at hj
      exact (hj rfl).elim
    · simp only [σ', hC, ↓reduceIte] at hj
      change (if C j then 0 else p.1 j) ∉ _
      simp only [hC, ↓reduceIte]
      exact fun hm => hC ⟨hj, hm⟩
  · rw [aff_φ_last, hAp, hpz]


/-- **Increasing radial corner charts at corner points** (MD arXiv:2208.13758, Rmk. 2.1.9,
compact case, first step): a compact framed conical point has an increasing radial corner chart
through it, at a corner point with vanishing cone coordinates.  Shrink to a corner point
(`CompactFramedConicalAt.cornerFramedConicalAt`), pass to the radial form
(`isCornerRadialChart_of_cone`) and reflect (`exists_isIncr_reflect`). -/
theorem _root_.FCT.Mesh.NMesh.CompactFramedConicalAt.exists_incrRadialChart {z : Z (Fin.last n)}
    (hz : CompactFramedConicalAt Z f z) :
    ∃ (k m : ℕ) (h : k + m = n) (σ : Fin n → Corner) (U : FramedCornerEmb Z σ),
      (∀ j : Fin n, k ≤ j.val → σ j = .mid) ∧ IsCornerRadialChart f h U ∧ U.IsIncr ∧
      ∃ p : cornerCube (Corner.restr σ (Fin.last n)), cc h p.1 = 0 ∧
        (∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) ∧ U.φ _ p = z := by
  obtain ⟨k, m, h, σ, J, g, U, hσ, hg, hs, hcons, p, hp0, hpc, hpz⟩ :=
    hz.cornerFramedConicalAt
  have hU := U.isCornerRadialChart_of_cone h hσ hg hs hcons
  obtain ⟨σ', s, hA, hsg, hσs, hI⟩ := U.exists_isIncr_reflect
  have hss : ∀ i, s i * s i = 1 := fun i => by rcases hsg i with e | e <;> rw [e] <;> norm_num
  have hp' : (fun i => s i * p.1 i) ∈ cornerCube (Corner.restr σ' (Fin.last n)) := fun i => by
    change s _ * p.1 i ∈ (σ' _).interval
    rw [hσs]
    have hpi : p.1 i ∈ (σ _).interval := p.2 i
    have e₀ : s ⟨i.1, by simp only [Fin.val_last] at i; omega⟩ = s i := rfl
    rcases hsg i with e | e
    · simp only [e₀, e, ↓reduceIte, one_mul]; exact hpi
    · simp only [e₀, e, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul]
      exact (Corner.mem_flip_interval _ _).2 (by rwa [neg_neg])
  have hAp : hA.top ⟨_, hp'⟩ = p := by
    apply Subtype.ext
    funext i
    change s i * (s i * p.1 i) + 0 = p.1 i
    rw [← mul_assoc, hss, one_mul, add_zero]
  refine ⟨k, m, h, σ', U.aff hA, fun j hj => ?_, IsCornerRadialChart.aff U hU hA (fun _ _ => rfl), hI, ⟨_, hp'⟩, ?_,
    fun j hj => ?_, ?_⟩
  · rw [hσs]
    split_ifs
    · exact hσ j hj
    · rw [hσ j hj]; rfl
  · funext i
    change s _ * p.1 _ = 0
    rw [hp0 _ (by simp), mul_zero]
  · have hj' : σ j ≠ .mid := fun e => hj (by rw [hσs, e]; split_ifs <;> rfl)
    have := hpc j hj'
    change s j * p.1 j ∉ _
    rcases hsg j with e | e
    · rwa [e, one_mul]
    · rw [e, neg_one_mul]
      exact fun hm => this ⟨by linarith [hm.2], by linarith [hm.1]⟩
  · rw [aff_φ_last, hAp, hpz]

end Shrink

end FramedCornerEmb

section LowerEmb

variable {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

open MeshTower in
/-- **Pushing a mesh along a framed homeomorphism keeps its entrance path truss**, for any meshes
with entrance path trusses (the version of `exists_lowerEmb_of_stageSetoid` without openness). -/
theorem exists_lowerEmb_of_stageSetoid' {M N : NMesh n} (hΦM : M.HasEntrBundles)
    (hΦN : N.HasEntrBundles) (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hN : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k)
    (E : FramedHomeo Z W)
    (hs : ∀ k : Fin (n + 1),
      N.stageSetoid k (W k) = Setoid.congrEquiv (E.e k).toEquiv (M.stageSetoid k (Z k))) :
    ∃ φ : (ETrsGen N hΦN).top →o
        (ETrsGen M hΦM).top,
      (ETrsGen N hΦN).toSnoc.IsLowerEmbOver
        (ETrsGen M hΦM).toSnoc OrderHom.id φ ∧
      ∀ w : W (Fin.last n), φ (cellOf N _ ((N.zHomeo hN).symm w)) =
        cellOf M _ ((M.zHomeo hM).symm ((E.e _).symm w)) := by
  have hZ := projClosed_of_mem hM
  have hrel := rel_of_stageSetoid_eq E hM hN hs
  let Φ := E.stageMap hM hN fun k z z' h ↦ by
    rw [hrel]; simpa only [Homeomorph.symm_apply_apply] using h
  let Φ' := (E.symm hZ).stageMap hN hM fun k w w' h ↦ (hrel k w w').1 h
  have he₁ := NMesh.isEPC_etrsGenMap hΦM hΦN _ (isCoarsening_homOfStage Φ)
  have he₂ := NMesh.isEPC_etrsGenMap hΦN hΦM _ (isCoarsening_homOfStage Φ')
  have hp : ∀ p, (homOfStage Φ).topMap.toFun p = (N.zHomeo hN).symm (E.e _ (M.zHomeo hM p)) :=
    fun p ↦ by
      apply (N.zHomeo hN).injective
      rw [Homeomorph.apply_symm_apply]
      change N.supHomeo hN (N.topFlat _) = _
      rw [topFlat_topMap_homOfStage]
      rfl
  have hq : ∀ q, (homOfStage Φ').topMap.toFun q =
      (M.zHomeo hM).symm ((E.e _).symm (N.zHomeo hN q)) := fun q ↦ by
    apply (M.zHomeo hM).injective
    rw [Homeomorph.apply_symm_apply]
    change M.supHomeo hM (M.topFlat _) = _
    rw [topFlat_topMap_homOfStage]
    rfl
  have hcell : ∀ {m : NMesh n} (hm : m.HasEntrBundles) (x : (ETrsGen m hm).top),
      ∃ p, x = cellOf m hm p := fun hm x ↦
    ⟨(topIso _ hm x).rep, by
      unfold cellOf
      rw [FPos.of_rep, OrderIso.symm_apply_apply]⟩
  set φ := (ETrsGen.map hΦN hΦM (homOfStage Φ')).top
  set ψ := (ETrsGen.map hΦM hΦN (homOfStage Φ)).top
  have hφ : ∀ q, φ (cellOf N hΦN q) = cellOf M hΦM ((M.zHomeo hM).symm ((E.e _).symm
      (N.zHomeo hN q))) := fun q ↦ by
    rw [← hq]
    exact map_top_cellOf hΦN hΦM _ q
  have hψ : ∀ p, ψ (cellOf M hΦM p) = cellOf N hΦN ((N.zHomeo hN).symm (E.e _
      (M.zHomeo hM p))) := fun p ↦ by
    rw [← hp]
    exact map_top_cellOf hΦM hΦN _ p
  refine ⟨φ, STower.IsCoarsening.isLowerEmbOver
    (Tower.Hom.isEPCoarsening_toSnoc _ he₂.1 he₂.2).isCoarsening
    (Tower.Hom.isEPCoarsening_toSnoc _ he₁.1 he₁.2).isCoarsening (fun x ↦ ?_) (fun y ↦ ?_),
    fun w ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := hcell hΦN x
    refine (congrArg ψ (hφ q)).trans ((hψ _).trans ?_)
    simp only [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · obtain ⟨p, rfl⟩ := hcell hΦM y
    refine (congrArg φ (hψ p)).trans ((hφ _).trans ?_)
    simp only [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · rw [hφ, Homeomorph.apply_symm_apply]

end LowerEmb


/-! ### The remaining step, as one hypothesis -/

section Reduction

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- **Increasing radial corner charts at corner points are tame**: the descent of such a chart to
refining meshes (MD arXiv:2208.13758, Rmk. 2.1.9, compact case, after the regularity, shrinking,
radial and reflection steps of `CompactFramedConicalAt.exists_incrRadialChart`). -/
def RadialCornerTame (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) : Prop :=
  ∀ (z : Z (Fin.last n)) (k m : ℕ) (h : k + m = n) (σ : Fin n → Corner)
    (U : FramedCornerEmb Z σ), (∀ j : Fin n, k ≤ j.val → σ j = .mid) →
    FramedCornerEmb.IsCornerRadialChart f h U → U.IsIncr →
    ∀ p : cornerCube (Corner.restr σ (Fin.last n)), cc h p.1 = 0 →
      (∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) → U.φ _ p = z →
      CompactTameFramedConicalAt Z f z

/-- **Compact framed conical points are compact tame framed conical**, given that increasing radial
corner charts at corner points are tame (`RadialCornerTame`). -/
theorem compactTameFramedConicalAt_of_radialCornerTame (hT : RadialCornerTame Z f)
    {z : Z (Fin.last n)} (hz : CompactFramedConicalAt Z f z) : CompactTameFramedConicalAt Z f z := by
  obtain ⟨k, m, h, σ, U, hσ, hU, hI, p, hp0, hpc, hpz⟩ := hz.exists_incrRadialChart
  exact hT z k m h σ U hσ hU hI p hp0 hpc hpz

variable [Fact (IsEntrAntisymm f)]

/-- **MD Thm. 2.3.8, given that increasing radial corner charts are tame** (MD arXiv:2208.13758,
Thm. 2.3.8): for a normalized stratified truss `N` of `f` with respect to closed meshes,
`N.IsCompactCombMDiag ↔ ∀ z, CompactFramedConicalAt Z f z`, assuming `RadialCornerTame Z f`. This
refines the hypothesis of `isCompactCombMDiag_iff_of_compactTame` to radial, increasing charts at
corner points. -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_iff_of_radialCornerTame
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (h : IsClosedNormalizedOf Z f N) (hT : RadialCornerTame Z f) :
    N.IsCompactCombMDiag ↔ ∀ z, CompactFramedConicalAt Z f z :=
  h.isCompactCombMDiag_iff_of_compactTame fun _ hz =>
    compactTameFramedConicalAt_of_radialCornerTame hT hz

end Reduction

end NMesh

end FCT.Mesh
