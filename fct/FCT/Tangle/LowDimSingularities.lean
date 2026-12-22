module

public import FCT.Tangle.TorusTangle
public import FCT.Tangle.Reconstruction
public import FCT.Tangle.Automatic

/-!
# Normal `1`-singularities of height two are the cup and the cap (Wei's thesis Ex 3.31)

A normal Boolean tower of height two over the point which is a `(1, 2)`-singularity is
isomorphic to the cup or to the cap (`LSTower.normal_singularity_classification`; W
`LowDimSingularities.normal_singularity_classification`, statement only).  W classifies the
two-sided braces over the one-cut interval by their side counts (A.20 `TwoBrace.classification`);
natively the classification goes through Prop 4.23 (`LSTower.reconstruction`) instead.

* A `1`-CMD is globular (Cor 4.18), so a normal `1`-singularity of height two is the double cone
  of a boundary condition `.step (.step .point b₀ b₁) s t` (Prop 4.23).
* The CMD condition makes the far regions and the regular heights of `s` and `t` unmarked
  (`Torus.b₀_eq_false`, `src_reg`); normality marks their singular heights
  (`Bundle.label_eq_true_of_isNormal`, `Torus.src_sing`).  So `s` and `t` are marked intervals
  `mi l`, `mi r` (`Torus.eq_mi_of_labels`) and the tower is the planar double cone `planarCone l r`.
* Flatness at the apex: the lower link pair of a marked cell of a tangle is standard
  (`LSTower.link_of_isTangle`).  At the apex its marked set is the antichain of the `l + r`
  marked points of the ends (`Torus.marked_inter_Iio_coneApex`), whose realisation has `l + r`
  points (`FCT.Geometry.ncard_spanned`), while the marked set of the standard `(2, 1)` pair has two
  (`StandardSpherePair.ncard_two_one`).  So `l + r = 2`.
* The straight strand `planarCone 1 1` collapses onto the stationary strand, so it is not a
  singularity (`Torus.not_isSingularity_planarCone_one`).
* Conversely the cup and the cap are normal `(1, 2)`-singularities (`Torus.isTangle_planar_cup`,
  `isTangle_planar_cap`, from their models and the reference links of `FCT.Tangle.TorusTangle`).
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry FCT.Truss.STower.Completion
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P]

/-- **The realisation of an antichain is its set of vertices.** -/
theorem spanned_eq_image_vertex {M : Set P} (hM : IsAntichain (· ≤ ·) M) :
    spanned M = vertex (orderComplex P) '' M := by
  ext x
  constructor
  · intro hx
    have hl := OrdReal.leastVertex_mem x
    refine ⟨OrdReal.leastVertex x, hx hl, ?_⟩
    refine (Realization.eq_vertex_of_support_eq _ x ?_).symm
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hl, fun q hq => ?_⟩
    by_contra hne
    exact hM (hx hl) (hx hq) (Ne.symm hne) (OrdReal.leastVertex_le x hq)
  · rintro ⟨p, hp, rfl⟩
    intro q hq
    rw [support_vertex, Finset.coe_singleton, mem_singleton_iff] at hq
    exact hq ▸ hp

theorem ncard_spanned {M : Set P} (hM : IsAntichain (· ≤ ·) M) :
    (spanned M).ncard = M.ncard := by
  rw [spanned_eq_image_vertex hM, ncard_image_of_injective _ (vertex_injective _)]

/-- The marked set of the standard `(2, 1)` sphere pair: two points. -/
theorem ncard_diskBoundary_inter_coordinatePlane :
    {z : Fin 2 → ℝ | z ∈ diskBoundary 2 ∧ z ∈ coordinatePlane 2 1}.ncard = 2 := by
  have : {z : Fin 2 → ℝ | z ∈ diskBoundary 2 ∧ z ∈ coordinatePlane 2 1} = {![1, 0], ![-1, 0]} := by
    ext z
    simp only [diskBoundary, coordinatePlane, mem_sphere_iff_norm, sub_zero, mem_ofPred_eq,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hn, hp⟩
      have h1 : z 1 = 0 := hp 1 (by decide)
      have hle : ‖z‖ ≤ |z 0| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
        fin_cases i
        · exact le_rfl
        · simp [h1]
      have h0 : |z 0| = 1 := le_antisymm (hn ▸ norm_le_pi_norm z 0) (hn ▸ hle)
      rcases abs_eq (zero_le_one' ℝ) |>.1 h0 with h | h
      · left; funext i; fin_cases i <;> simp [h, h1]
      · right; funext i; fin_cases i <;> simp [h, h1]
    · have hi : ∀ (w : ℝ), w = 1 ∨ w = -1 → ‖(![w, 0] : Fin 2 → ℝ)‖ = 1 ∧
          ∀ i : Fin 2, 1 ≤ i.val → (![w, 0] : Fin 2 → ℝ) i = 0 := by
        intro w hw
        have hw1 : |w| = 1 := by rcases hw with rfl | rfl <;> simp
        refine ⟨le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_, fun i hi => ?_⟩
        · fin_cases i <;> simp [hw1]
        · simpa [hw1] using norm_le_pi_norm (![w, 0] : Fin 2 → ℝ) 0
        · fin_cases i
          · simp at hi
          · rfl
      rintro (rfl | rfl)
      · exact hi 1 (Or.inl rfl)
      · exact hi (-1) (Or.inr rfl)
  rw [this, ncard_pair]
  intro h
  have := congrFun h 0
  norm_num at this

/-- In a standard `(2, 1)` sphere pair the marked set has two points. -/
theorem StandardSpherePair.ncard_two_one {X A : Set (OrdReal P)} (h : StandardSpherePair X A 2 1)
    (hA : A ⊆ X) : A.ncard = 2 := by
  obtain ⟨φ, -, hφ⟩ := h
  rw [← ncard_diskBoundary_inter_coordinatePlane]
  refine ncard_congr (fun a ha => (φ ⟨a, hA ha⟩ : Fin 2 → ℝ)) (fun a ha => ⟨(φ _).2, (hφ _).1 ha⟩)
    (fun a b ha hb h => ?_) (fun z ⟨hz, hp⟩ => ?_)
  · have := φ.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · refine ⟨φ.symm ⟨z, hz⟩, (hφ _).2 (by simpa using hp), ?_⟩
    simp

end FCT.Geometry

namespace FCT.Truss

namespace LSTower

variable {B : PartOrd.{0}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **The lower link pair at a marked cell of a tangle** read in the tower itself. -/
theorem link_of_isTangle (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (h : A.IsTangle m) {x : A.top} (hx : x ∈ marked A.label) :
    StandardSpherePair (spanned (Iio x)) (spanned (marked A.label ∩ Iio x))
      (n - totalDim (A.tower.dimSig x)) (m - totalDim (A.tower.dimSig x)) := by
  have hp0 := vertex_mem_dualCell (A.tower.completion.incl x)
  obtain ⟨-, hl⟩ := STower.link_of_locallyFlatAt_mem_stratumImage A.tower hA
    (isUpperSet_marked _) hx hp0 (h.2 _ ⟨x, hx, hp0.symm⟩)
  rw [STower.completion_dimSig_incl] at hl
  exact (A.tower.link_completion_iff hA _ x).1 hl

omit [Subsingleton B] in
/-- **Singularities are invariant under isomorphism.** -/
theorem IsSingularity.of_isom {A D : LSTower B n Bool} (hA : A.tower.IsFibOpen) (h : Isom A D)
    {m : ℕ} (hs : A.IsSingularity m) : D.IsSingularity m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(Coarsening.isTangle_iff c (c.isEP_of_isFibOpen hA) m).1 hs.1, ?_⟩
  obtain ⟨x, hx, hz, hd⟩ := hs.2
  refine ⟨c.toFun x, fun y => ?_, fun j => (hc.dimSig_eq x ▸ hz j), by rw [c.tdimSig_map]; exact hd⟩
  obtain ⟨z, rfl⟩ := c.surjective y
  exact c.toFun.monotone (hx z)

end LSTower

theorem Bundle.label_eq_true_of_isNormal {X F : Type} [PartialOrder X] [PartialOrder F]
    {p : Bundle X F} {L : F ⥤ Bool} (hp : p.IsNormal L) {x : X} (hx : ∀ y, y ≤ x → y = x)
    (s : {e : F // p.proj e = x}) (hs : (p.fibre x).dim s = 0) : L.obj s.1 = true := by
  have hm : s ∈ p.closure (p.nonTriv L) x := by
    rw [(Bundle.isNormal_iff p L).1 hp x]; exact hs
  obtain ⟨y, s₀, hd, hn, hle⟩ := hm
  have hy : y = x := hx y (by rw [← s₀.2, ← s.2]; exact p.proj.monotone hle)
  subst hy
  obtain rfl : s₀ = s := (p.fibre y).eq_of_le_of_dim_eq_zero (a := s₀) (b := s) hle hd
  by_contra hf
  refine hn.2 fun r hr => ?_
  have hrs : L.obj r.1 ≤ L.obj s₀.1 := leOfHom (L.map (homOfLE hr.le))
  have e : (p.fibreLabel L y).obj r = (p.fibreLabel L y).obj s₀ := by
    change L.obj r.1 = L.obj s₀.1
    revert hrs hf; cases L.obj r.1 <;> cases L.obj s₀.1 <;> simp
  exact ⟨e, Subsingleton.elim _ _⟩

noncomputable section

namespace Torus

open Coord Zig LSTower TotalModel

/-! ### The ends of a double cone of height two -/

variable {b₀ b₁ : Bool} (s t : Ends (C := Cat.of Bool) b₀ b₁)

/-- The double cone of a boundary condition of height two. -/
noncomputable abbrev cone2 : LSTower pointPoset.{0} 2 Bool :=
  Boundary.doubleCone (.step (.step .point b₀ b₁) s t)

variable {s t}

lemma b₀_eq_false (hc : (cone2 s t).IsCMDmn 1) : b₀ = false := by
  by_contra h
  have hl : (cone2 s t).label.obj
      ⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.reg (0 : Fin 2) : Open 1)⟩ = true := by
    change b₀ = true; simpa using h
  have := hc.dimSig_eq_zero hl 1 le_rfl
  change (Open.reg (0 : Fin 2) : Open 1).dim = 0 at this
  exact absurd this (by decide)

lemma b₁_eq_false (hc : (cone2 s t).IsCMDmn 1) : b₁ = false := by
  by_contra h
  have hl : (cone2 s t).label.obj
      ⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.reg (1 : Fin 2) : Open 1)⟩ = true := by
    change b₁ = true; simpa using h
  have := hc.dimSig_eq_zero hl 1 le_rfl
  change (Open.reg (1 : Fin 2) : Open 1).dim = 0 at this
  exact absurd this (by decide)

lemma src_reg (hc : (cone2 s t).IsCMDmn 1) (b : Open s.zig.len) (hb : b.dim = 1) :
    s.zig.label.obj b = false := by
  by_contra h
  have hl : (cone2 s t).label.obj
      ⟨⟨PUnit.unit, (Open.reg (0 : Fin 2) : Open 1)⟩, b⟩ = true := by
    change s.zig.label.obj b = true; simpa using h
  have := hc.dimSig_eq_zero hl 1 le_rfl
  change b.dim = 0 at this
  rw [hb] at this
  exact absurd this (by decide)

lemma tgt_reg (hc : (cone2 s t).IsCMDmn 1) (b : Open t.zig.len) (hb : b.dim = 1) :
    t.zig.label.obj b = false := by
  by_contra h
  have hl : (cone2 s t).label.obj
      ⟨⟨PUnit.unit, (Open.reg (1 : Fin 2) : Open 1)⟩, b⟩ = true := by
    change t.zig.label.obj b = true; simpa using h
  have := hc.dimSig_eq_zero hl 1 le_rfl
  change b.dim = 0 at this
  rw [hb] at this
  exact absurd this (by decide)

lemma src_sing (hn : (cone2 s t).IsNormal) (b : Open s.zig.len) (hb : b.dim = 0) :
    s.zig.label.obj b = true := by
  have hT := ((isNormal_iff_blocks _).1 hn).1
  refine Bundle.label_eq_true_of_isNormal hT (x := ⟨PUnit.unit, (Open.reg (0 : Fin 2) : Open 1)⟩)
    ?_ ⟨⟨⟨PUnit.unit, (Open.reg (0 : Fin 2) : Open 1)⟩, b⟩, rfl⟩ hb
  rintro ⟨u, a⟩ ⟨h1, h2⟩
  cases u
  have := (Bundle.map_rel_refl _ _ h1 a _).1 h2
  obtain rfl := Open.eq_of_le_reg this
  rfl

lemma tgt_sing (hn : (cone2 s t).IsNormal) (b : Open t.zig.len) (hb : b.dim = 0) :
    t.zig.label.obj b = true := by
  have hT := ((isNormal_iff_blocks _).1 hn).1
  refine Bundle.label_eq_true_of_isNormal hT (x := ⟨PUnit.unit, (Open.reg (1 : Fin 2) : Open 1)⟩)
    ?_ ⟨⟨⟨PUnit.unit, (Open.reg (1 : Fin 2) : Open 1)⟩, b⟩, rfl⟩ hb
  rintro ⟨u, a⟩ ⟨h1, h2⟩
  cases u
  have := (Bundle.map_rel_refl _ _ h1 a _).1 h2
  obtain rfl := Open.eq_of_le_reg this
  rfl

/-- A level-one object marked exactly at its singular heights is a marked interval. -/
lemma eq_mi_of_labels (X : Lvl1) (h : ∀ b, (X.zig.label.obj b = true ↔ b.dim = 0)) :
    X = mi X.zig.len := by
  obtain ⟨⟨k, L⟩, hb, ht⟩ := X
  obtain rfl : L = (markFun_mono k).functor := by
    refine CategoryTheory.Functor.ext (fun c => ?_) (fun _ _ _ => by
      apply ULift.ext; apply Subsingleton.elim)
    have hc := h c
    change L.obj c = true ↔ c.dim = 0 at hc
    change L.obj c = markFun k c
    rw [dim_eq_zero_iff] at hc
    simp only [markFun]
    have := c.idx.isLt
    cases hL : L.obj c <;> simp only [hL] at hc ⊢
    all_goals
      simp only [Fin.isValue, Fin.val_one] at hc
      by_cases hp : c.idx.val % 2 = 1 <;> simp [hp] at hc ⊢
      omega
  rfl

/-! ### The marked points of the link of the apex -/

variable (l r : ℕ)

/-- The marked cells of the end intervals of a planar double cone. -/
def coneEndCell : Fin l ⊕ Fin r → (planar (planarCone l r)).top
  | .inl j => ⟨⟨PUnit.unit, (Open.reg (0 : Fin 2) : Open 1)⟩, (Open.sing j : Open l)⟩
  | .inr j => ⟨⟨PUnit.unit, (Open.reg (1 : Fin 2) : Open 1)⟩, (Open.sing j : Open r)⟩

/-- The apex of a planar double cone. -/
abbrev coneApex : (planar (planarCone l r)).top :=
  ⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.sing (0 : Fin 1) : Open 1)⟩

variable {l r}

lemma coneEndCell_le {a b : Fin l ⊕ Fin r} (h : coneEndCell l r a ≤ coneEndCell l r b) : a = b := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hs : ∀ {k : ℕ} {j j' : Fin k}, (Open.sing j : Open k) ≤ Open.sing j' → j = j' := by
    intro k j j' h
    rw [Open.le_iff] at h
    simp only [Open.sing_val] at h
    exact Fin.ext (by omega)
  have h01 : ¬ (Open.reg (0 : Fin 2) : Open 1) ≤ Open.reg 1 := by decide
  have h10 : ¬ (Open.reg (1 : Fin 2) : Open 1) ≤ Open.reg 0 := by decide
  rcases a with j | j <;> rcases b with j' | j'
  · exact congrArg Sum.inl (hs ((Bundle.map_rel_refl _ _ _ _ _).1 h3))
  · exact (h01 ((Bundle.map_rel_refl _ _ h1 _ _).1 h2)).elim
  · exact (h10 ((Bundle.map_rel_refl _ _ h1 _ _).1 h2)).elim
  · exact congrArg Sum.inr (hs ((Bundle.map_rel_refl _ _ _ _ _).1 h3))

lemma coneEndCell_injective : Function.Injective (coneEndCell l r) :=
  fun _ _ h => coneEndCell_le h.le

lemma isAntichain_range_coneEndCell : IsAntichain (· ≤ ·) (range (coneEndCell l r)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne h
  exact hne (congrArg _ (coneEndCell_le h))

lemma marked_inter_Iio_coneApex :
    marked (planar (planarCone l r)).label ∩ Iio (coneApex l r) = range (coneEndCell l r) := by
  have ht := (apex_planarCone l r).1
  ext x
  constructor
  · rintro ⟨hm, hlt⟩
    obtain ⟨⟨u, ⟨⟨i, hi⟩⟩⟩, ⟨⟨k, hk⟩⟩⟩ := x
    cases u
    change i < 2 * 1 + 1 at hi
    change _ = true at hm
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · change markFun l ⟨⟨k, hk⟩⟩ = true at hm
      simp only [markFun, decide_eq_true_eq] at hm
      change k < 2 * l + 1 at hk
      refine ⟨.inl ⟨k / 2, by omega⟩, ?_⟩
      simp only [coneEndCell]
      congr 1
      exact Open.ext_iff'.2 (by simp only [Open.sing_val]; omega)
    · change coneObj false false true ⟨⟨k, hk⟩⟩ = true at hm
      obtain rfl : k = 1 := congrArg (fun c : Open 1 => c.idx.val) (coneObj_marked ⟨k, hk⟩ hm)
      exact ((lt_irrefl (coneApex l r)) hlt).elim
    · change markFun r ⟨⟨k, hk⟩⟩ = true at hm
      simp only [markFun, decide_eq_true_eq] at hm
      change k < 2 * r + 1 at hk
      refine ⟨.inr ⟨k / 2, by omega⟩, ?_⟩
      simp only [coneEndCell]
      congr 1
      exact Open.ext_iff'.2 (by simp only [Open.sing_val]; omega)
  · rintro ⟨a, rfl⟩
    refine ⟨?_, lt_of_le_of_ne (ht _) ?_⟩
    · rcases a with j | j
      · change markFun l (Open.sing j) = true
        simp [markFun]
      · change markFun r (Open.sing j) = true
        simp [markFun]
    · intro h
      have := congrArg (fun z : (planar (planarCone l r)).top => z.base.pt.idx.val) h
      rcases a with j | j
      · change 0 = 1 at this; omega
      · change 2 = 1 at this; omega

lemma ncard_marked_inter_Iio_coneApex :
    (marked (planar (planarCone l r)).label ∩ Iio (coneApex l r)).ncard = l + r := by
  rw [marked_inter_Iio_coneApex, ncard_range_of_injective coneEndCell_injective, Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

/-- **A planar double cone which is a `1`-tangle has two end points.** -/
theorem add_eq_two_of_isTangle (h : (planar (planarCone l r)).IsTangle 1) : l + r = 2 := by
  obtain ⟨ht, hz⟩ := apex_planarCone l r
  have hm : coneApex l r ∈ marked (planar (planarCone l r)).label := rfl
  have hl := link_of_isTangle _ (Boundary.isFibOpen_tower _ _) h hm
  have h0 : totalDim ((planar (planarCone l r)).tower.dimSig (coneApex l r)) = 0 := by
    rw [show (planar (planarCone l r)).tower.dimSig (coneApex l r) = fun _ => 0 from funext hz]
    simp [totalDim]
  rw [h0] at hl
  have := hl.ncard_two_one (spanned_mono inter_subset_right)
  rw [ncard_spanned (marked_inter_Iio_coneApex (l := l) (r := r) ▸
    isAntichain_range_coneEndCell), ncard_marked_inter_Iio_coneApex] at this
  exact this

/-! ### The straight strand -/

/-- **The straight strand through a singular height is not a singularity**: the planar double
cone from `mi 1` to itself collapses onto the stationary strand, which is regular in time. -/
theorem not_isSingularity_planarCone_one (m : ℕ) : ¬ (planar (planarCone 1 1)).IsSingularity m := by
  have key : ∀ W : Lvl1, W = (Boundary.terminal pointEnds).1 →
      ¬ (Boundary.doubleCone (pointEnds.step W W)).IsSingularity m := by
    rintro W rfl ⟨-, x, hx, -, h0⟩
    let c : Coarsening (Boundary.doubleCone (pointEnds.step (Boundary.terminal pointEnds).1 (Boundary.terminal pointEnds).1))
        (Boundary.tower (pointEnds.step (Boundary.terminal pointEnds).1 (Boundary.terminal pointEnds).1) (Ends.stationary (Boundary.terminal pointEnds).1)) :=
      Coarsening.unLast ((foldCoarsening (Boundary.terminal pointEnds).2).mapLabel (Ends.forget false false))
    have hcx : IsTop (c.toFun x) := fun y => by
      obtain ⟨z, rfl⟩ := c.surjective y
      exact c.toFun.monotone (hx z)
    have hN : (Boundary.tower (pointEnds.step (Boundary.terminal pointEnds).1 (Boundary.terminal pointEnds).1) (Ends.stationary (Boundary.terminal pointEnds).1)).IsNormal := by
      refine isNormal_of_lowerCuts _ (lowerCuts_unLast _ _ ?_ (lowerCuts_unLast _ _ ?_ trivial))
      · rintro ⟨_, a⟩ b hb
        have hcut : (Boundary.terminal pointEnds).1.zig.Cuts
            (Boundary.terminal pointEnds).1.zig.label.obj := by
          rw [apex_pointEnds]; exact cuts_markedInterval 1
        exact hcut b hb
      · rintro _ ⟨⟨i, hi⟩⟩ ha
        exfalso
        change i < 2 * 0 + 1 at hi
        obtain rfl : i = 0 := by omega
        rw [dim_eq_zero_iff] at ha
        simp at ha
    rw [← c.tdimSig_map x, tdimSig_eq_of_isNormal _ hN hcx] at h0
    have hy : ∀ y : (Boundary.tower (pointEnds.step (Boundary.terminal pointEnds).1
        (Boundary.terminal pointEnds).1) (Ends.stationary (Boundary.terminal pointEnds).1)).top,
        (Boundary.tower (pointEnds.step (Boundary.terminal pointEnds).1
        (Boundary.terminal pointEnds).1) (Ends.stationary (Boundary.terminal pointEnds).1)).tower.dimSig
          y 0 = 1 := by
      rintro ⟨⟨u, ⟨⟨i, hi⟩⟩⟩, b⟩
      change i < 2 * 0 + 1 at hi
      obtain rfl : i = 0 := by omega
      rfl
    have : 1 ≤ totalDim ((Boundary.tower (pointEnds.step (Boundary.terminal pointEnds).1
        (Boundary.terminal pointEnds).1) (Ends.stationary (Boundary.terminal pointEnds).1)).tower.dimSig
          (c.toFun x)) := by
      unfold totalDim
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
      rw [hy]
      rfl
    omega
  exact key _ apex_pointEnds.symm

/-! ### The cup and the cap -/

/-- The total dimensions of the cells of the cup, on its table. -/
def cupDims : List ℕ := [2, 1, 0, 1, 2, 1, 2, 1, 2]

lemma cup_hD : ∀ a, totalDim (cupTower.tower.dimSig a) = cupDims.getD (cupModel9.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

/-- **The cup is a `(1, 2)`-tangle.** -/
theorem isTangle_planar_cup : (planar cupPiece).IsTangle 1 := by
  refine isTangle_of_tabLinks cupTower (Boundary.isFibOpen_tower (intervals 0 2) cupPiece)
    isCMDmn_planar_cup cupModel9 cupMk cup_hMe (fun a => cupDims.getD a.val 0) cup_hD
    fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 2 ∨ p.val = 5 ∨ p.val = 7 := by revert p hp; decide
    rcases hp' with h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 9) h
    · exact tabLink_cup
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)

/-- The cap in the form of its planar tower. -/
abbrev capTower : LSTower pointPoset.{0} 2 Bool :=
  planarTower (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 2) (t := mi 0) capPiece

/-- The model of the cap on nine positions. -/
abbrev capModel9 : TotalModel capTower.top 9 (planarTab 1 (coneLen 2 1 0) coneSigma) :=
  capModel.castN (by decide)

instance capTab_isPoset : Tab.IsPoset 9 (planarTab 1 (coneLen 2 1 0) coneSigma) := capModel9.isPoset

/-- The marks of the cap: odd positions in the marked interval. -/
def capMk (a : Tab 9 (planarTab 1 (coneLen 2 1 0) coneSigma)) : Bool :=
  (Flat.dec (TotalModel.widths (coneLen 2 1 0)) 0 a.val 3).2 % 2 == 1

/-- The total dimensions of the cells of the cap, on its table. -/
def capDims : List ℕ := [2, 1, 2, 1, 2, 1, 0, 1, 2]

lemma cap_hMe : ∀ a, capTower.label.obj a = capMk (capModel9.orderIso a) := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

lemma cap_hD : ∀ a, totalDim (capTower.tower.dimSig a) = capDims.getD (capModel9.orderIso a).val 0 := by
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

/-- **The cap is a `(1, 2)`-tangle.** -/
theorem isTangle_planar_cap : (planar capPiece).IsTangle 1 := by
  refine isTangle_of_tabLinks capTower (Boundary.isFibOpen_tower (intervals 2 0) capPiece)
    isCMDmn_planar_cap capModel9 capMk cap_hMe (fun a => capDims.getD a.val 0) cap_hD
    fun p hp => ⟨?_, ?_⟩
  · revert p; decide
  · have hp' : p.val = 6 ∨ p.val = 1 ∨ p.val = 3 := by revert p hp; decide
    rcases hp' with h | h | h <;>
      obtain rfl : p = Tab.mk ⟨_, by decide⟩ := Fin.ext (n := 9) h
    · exact tabLink_of_iso tabLink_cup _ _ (tabMap [4, 5, 6, 7, 8, 1, 2, 3, 0])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)
    · exact tabLink_of_iso tabLink_mi_one _ _ (tabMap [0, 0, 0, 0, 2])
        (by decide) (by decide) (by decide) (by decide)

end Torus

end

namespace LSTower

open Torus

/-- **Wei's thesis Ex 3.31** (W `normal_singularity_classification`): a fibrewise open Boolean
tower of height two over the point is a normal `1`-singularity exactly when it is isomorphic to
the cap or to the cup. -/
theorem normal_singularity_classification (R : LSTower pointPoset.{0} 2 Bool)
    (hR : R.tower.IsFibOpen) :
    R.IsNormal ∧ R.IsSingularity 1 ↔ Isom R (planar capPiece) ∨ Isom R (planar cupPiece) := by
  constructor
  · rintro ⟨hn, hs⟩
    obtain ⟨D, B, s, t, -, -, hI⟩ := reconstruction (n := 1) R hR hs hn
      (boundaryGlobular_of_globular hR (globular_of_dim_le_one hs.1.1 le_rfl))
    cases B with
    | step B b₀ b₁ =>
    cases B
    have hQs : (cone2 s t).IsSingularity 1 := hs.of_isom hR hI
    have hQn : (cone2 s t).IsNormal := hn.of_isIso hI.choose_spec
    have hc := hQs.1.1
    obtain rfl := b₀_eq_false hc
    obtain rfl := b₁_eq_false hc
    have key : ∀ (X : Lvl1), (∀ b : Coord.Open X.zig.len, b.dim = 1 → X.zig.label.obj b = false) →
        (∀ b : Coord.Open X.zig.len, b.dim = 0 → X.zig.label.obj b = true) → X = mi X.zig.len :=
      fun X h1 h0 => eq_mi_of_labels X fun b => ⟨fun h => by
        by_contra hb
        have : b.dim = 1 := by omega
        rw [h1 b this] at h
        exact Bool.false_ne_true h, h0 b⟩
    obtain ⟨l, rfl⟩ : ∃ l, s = mi l := ⟨_, key s (src_reg hc) (src_sing hQn)⟩
    obtain ⟨r, rfl⟩ : ∃ r, t = mi r := ⟨_, key t (tgt_reg hc) (tgt_sing hQn)⟩
    have hlr : l + r = 2 := add_eq_two_of_isTangle hQs.1
    rcases (by omega : (l = 0 ∧ r = 2) ∨ (l = 1 ∧ r = 1) ∨ (l = 2 ∧ r = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr hI
    · exact (not_isSingularity_planarCone_one 1 hQs).elim
    · exact Or.inl hI
  · have hP : ∀ {j k : ℕ}, j % 2 = 0 → k % 2 = 0 → (planar (planarCone j k)).IsTangle 1 →
        Isom R (planar (planarCone j k)) → R.IsNormal ∧ R.IsSingularity 1 := by
      intro j k hj hk hT hI
      obtain ⟨ht, hz⟩ := apex_planarCone j k
      have hN := isNormal_planarCone hj hk
      obtain ⟨c, hc⟩ := hI.symm
      exact ⟨hN.of_isIso hc, IsSingularity.of_isom (Zig.Boundary.isFibOpen_tower _ _) ⟨c, hc⟩
        ((isSingularity_iff_of_isNormal hN ht hz 1).2 hT)⟩
    rintro (h | h)
    · exact hP rfl rfl isTangle_planar_cap h
    · exact hP rfl rfl isTangle_planar_cup h

end LSTower

end FCT.Truss
