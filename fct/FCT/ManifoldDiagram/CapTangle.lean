module

public import FCT.ManifoldDiagram.TangleTruss
public import FCT.ManifoldDiagram.ApexSplit
public import FCT.Tangle.LowDimSingularities
public import FCT.Geometry.CommonSubdivision

/-!
# The planar cap and cup as tangle trusses (MD arXiv:2208.13758, §3.1)

A positive example of MD Defn. 3.1.22 with a *nonempty* link sphere: at the apex of the planar
cap, the marked cells other than the cone point are the two arcs, an antichain, and their order
complex realises the `0`-sphere `S⁰` (MD Term. 3.1.17).

* `IsPosetSphere.congr` (invariance under order isomorphisms), **`isPosetSphere_zero`** (the empty
  poset is the empty sphere), **`isPosetSphere_one_of_pair`** (two incomparable points form `S⁰`;
  the order complex is discrete).
* **`LSTower.isCombTransvAt_of_isTop`**: at a marked cell `x` of a fibrewise-open Boolean tower
  whose transverse signature is transversal of total dimension `k < n`, `k ≤ m`, the cell is
  combinatorially `m`-dim `k`-transversal (MD Defn. 3.1.18) once the marked cells other than the
  apex in some terminal coarsening of the local brace form an `(m - k - 1)`-sphere.  The splitting
  `O𝕋ᵏ × C` comes from `exists_isIso_shift`.
* **`LSTower.isTangleTruss_one_of_apex`**: a fibrewise-open normal `(1, 2)`-CMD over a point whose
  marked cells are a greatest cell `t`, singular at both levels, and two incomparable cells, with
  no marked cell strictly below a marked cell other than `t`, is a `1`-tangle `2`-truss.
* **`Torus.isTangleTruss_planar_cap`**, **`Torus.isTangleTruss_planar_cup`**: the planar cap and
  cup are `1`-tangle `2`-trusses, read off their tables by `decide`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

/-! ### Poset spheres -/

open TauCeti.AbstractSimplicialComplex in
/-- **Poset spheres are invariant under order isomorphisms.** -/
theorem IsPosetSphere.congr {P Q : Type*} [PartialOrder P] [PartialOrder Q] {r : ℕ} (e : P ≃o Q)
    (h : IsPosetSphere P r) : IsPosetSphere Q r := by
  classical
  obtain ⟨φ⟩ := h
  have H : FCT.Geometry.OrdReal P ≃ₜ FCT.Geometry.OrdReal Q :=
    (orderComplexMap (⟨e, e.monotone⟩ : P →o Q)).realizationHomeomorph
      (orderComplexMap (⟨e.symm, e.symm.monotone⟩ : Q →o P))
      (by
        apply DFunLike.coe_injective
        funext x
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
          PreAbstractSimplicialComplex.SimplicialMap.coe_id, coe_orderComplexMap,
          coe_orderComplexMap]
        exact e.symm_apply_apply x)
      (by
        apply DFunLike.coe_injective
        funext x
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
          PreAbstractSimplicialComplex.SimplicialMap.coe_id, coe_orderComplexMap,
          coe_orderComplexMap]
        exact e.apply_symm_apply x)
  exact ⟨H.symm.trans φ⟩

/-- **The empty poset is the empty sphere.** -/
theorem isPosetSphere_zero (P : Type*) [PartialOrder P] [IsEmpty P] : IsPosetSphere P 0 := by
  have : IsEmpty (FCT.Geometry.OrdReal P) := ⟨fun x => by
    obtain ⟨v, -⟩ := AbstractSimplicialComplex.support_nonempty _ x
    exact isEmptyElim v⟩
  have : IsEmpty (FCT.Geometry.diskBoundary 0) := ⟨fun v => by
    have h := v.2
    simp only [FCT.Geometry.diskBoundary, Metric.mem_sphere, dist_zero_right] at h
    rw [Subsingleton.elim (v.1 : Fin 0 → ℝ) 0, norm_zero] at h
    exact zero_ne_one h⟩
  exact ⟨Homeomorph.empty⟩

/-- **Two incomparable points form the `0`-sphere.** -/
theorem isPosetSphere_one_of_pair {P : Type*} [PartialOrder P] (a b : P) (hab : a ≠ b)
    (hP : ∀ x, x = a ∨ x = b) (hinc : ∀ x y : P, x ≤ y → x = y) : IsPosetSphere P 1 := by
  classical
  have hbot : TauCeti.AbstractSimplicialComplex.orderComplex P = ⊥ := by
    ext σ
    show σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex P ↔
      σ ∈ (⊥ : AbstractSimplicialComplex P)
    rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff,
      TauCeti.AbstractSimplicialComplex.mem_bot]
    constructor
    · rintro ⟨⟨v, hv⟩, hc⟩
      refine ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩⟩
      by_contra hne
      rcases hc hw hv hne with h | h
      · exact hne (hinc _ _ h)
      · exact hne (hinc _ _ h).symm
    · rintro ⟨v, rfl⟩
      exact ⟨Finset.singleton_nonempty v, by simp⟩
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have : Finite P := by
    refine Finite.of_surjective (fun i : Bool => if i then b else a) fun x => ?_
    rcases hP x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hnorm : ∀ c : ℝ, ‖(fun _ : Fin 1 => c)‖ = |c| := fun c => by
    rw [pi_norm_const, Real.norm_eq_abs]
  let f : P → FCT.Geometry.diskBoundary 1 := fun x =>
    if x = a then ⟨fun _ => -1, by simp [FCT.Geometry.diskBoundary, hnorm]⟩
    else ⟨fun _ => 1, by simp [FCT.Geometry.diskBoundary, hnorm]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · rcases hP x with rfl | rfl <;> rcases hP y with rfl | rfl
      · rfl
      · have := congrFun (congrArg Subtype.val hxy) 0
        simp [f, hab.symm] at this
        norm_num at this
      · have := congrFun (congrArg Subtype.val hxy) 0
        simp [f, hab.symm] at this
        norm_num at this
      · rfl
    · have hv := v.2
      simp only [FCT.Geometry.diskBoundary, Metric.mem_sphere, dist_zero_right] at hv
      have hc : (v.1 : Fin 1 → ℝ) = fun _ => v.1 0 := funext fun i => by
        rw [Subsingleton.elim i 0]
      rw [hc, hnorm] at hv
      rcases (abs_eq (zero_le_one' ℝ)).1 hv with h | h
      · refine ⟨b, Subtype.ext ?_⟩
        simp only [f, hab.symm, ↓reduceIte]
        rw [hc, h]
      · refine ⟨a, Subtype.ext ?_⟩
        simp only [f, ↓reduceIte]
        rw [hc, h]
  have φ : FCT.Geometry.OrdReal P ≃ₜ FCT.Geometry.diskBoundary 1 := by
    unfold FCT.Geometry.OrdReal
    rw [hbot]
    exact AbstractSimplicialComplex.realizationBotHomeomorph.trans
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
        continuous_of_discreteTopology)
  exact ⟨φ⟩

/-! ### Transversality from the transverse signature -/

/-- Pointwise `s ≤ t` with `totalDim t ≤ totalDim s` forces `s = t`. -/
theorem eq_of_le_of_totalDim_le {n : ℕ} {s t : Fin n → Fin 2} (h : s ≤ t)
    (ht : totalDim t ≤ totalDim s) : s = t := by
  have hle : ∀ i ∈ Finset.univ, (s i : ℕ) ≤ t i := fun i _ => h i
  have heq : totalDim s = totalDim t := le_antisymm (totalDim_mono h) ht
  have := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  funext i
  exact Fin.ext (this i (Finset.mem_univ i))

namespace LSTower

variable {B : PartOrd.{u}}

/-- **Combinatorial `k`-transversality from the transverse signature and the link.**  At a marked
cell `x` of a fibrewise-open Boolean tower whose transverse signature is transversal of total
dimension `k < n`, `x` is combinatorially `m`-dim `k`-transversal as soon as the marked cells other
than the apex in some terminal coarsening of its local brace form an `(m - k - 1)`-sphere. -/
theorem isCombTransvAt_of_isTop {n m k : ℕ} (A : LSTower B n Bool) (hO : A.tower.IsFibOpen)
    (x : A.top) (hx : A.label.obj x = true) {R : Out (A.localBraceOver x _ rfl)} (hR : IsTop R)
    (hkm : k ≤ m) (hkn : k < n) (hT : IsTransversal (A.tdimSig x)) (hk : totalDim (A.tdimSig x) = k)
    (hS : IsPosetSphere {y : R.tgt.top // R.tgt.label.obj y = true ∧ y ≠ R.map.toFun (A.apex x)}
      (m - k)) :
    A.IsCombTransvAt m x k := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k + 1 := ⟨n - k - 1, by omega⟩
  rw [A.isCombTransvAt_iff_of_isTop x hR]
  set t := R.map.toFun (A.apex x)
  have ht : IsTop t := R.map.isTop_map (t := A.apex x) fun e => e.2
  have hsig : R.tgt.tower.dimSig t = A.tdimSig x := (A.tdimSig_eq_of_isTop x rfl hR).symm
  obtain ⟨U, c, hc⟩ := exists_isIso_shift k R.tgt ht fun i hi => by
    rw [hsig, hT.apply_eq hk i]; simp [hi]
  have hRO : R.tgt.tower.IsFibOpen :=
    R.map.isCoarsening.isFibOpen (STower.isFibOpen_localBraceOver _ hO _ _ _)
  refine ⟨hkm, j, rfl, U, ⟨STower.IsFibOpen.of_shift k (c.isCoarsening.isFibOpen hRO),
    c.toFun t, c.isTop_map ht, fun i => ?_, ?_, ?_⟩, c, hc⟩
  · have := STower.dimSig_shift_add U.tower k (c.toFun t) i
    change (U.shift k).tower.dimSig (c.toFun t) _ = _ at this
    rw [← this, hc.dimSig_eq t, hsig, hT.apply_eq hk]
    simp
  · change (U.shift k).label.obj (c.toFun t) = true
    rw [label_obj_eq c t, label_obj_eq R.map (A.apex x)]
    exact hx
  · let e : {y : R.tgt.top // R.tgt.label.obj y = true ∧ y ≠ t} ≃o
        {y : U.top // U.label.obj y = true ∧ y ≠ c.toFun t} :=
      { toFun := fun y => ⟨hc.orderIso y.1, by
          refine ⟨?_, fun h => y.2.2 (hc.orderIso.injective h)⟩
          change (U.shift k).label.obj (c.toFun y.1) = true
          rw [label_obj_eq c y.1]; exact y.2.1⟩
        invFun := fun y => ⟨hc.orderIso.symm y.1, by
          have h1 : c.toFun (hc.orderIso.symm y.1) = y.1 := hc.orderIso.apply_symm_apply y.1
          refine ⟨?_, fun h => y.2.2 (h1.symm.trans (congrArg c.toFun h))⟩
          rw [← label_obj_eq c (hc.orderIso.symm y.1), h1]
          exact y.2.1⟩
        left_inv := fun y => Subtype.ext (hc.orderIso.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (hc.orderIso.apply_symm_apply y.1)
        map_rel_iff' := hc.orderIso.le_iff_le }
    exact hS.congr e

end LSTower

/-! ### Two arcs through a singular apex -/

namespace LSTower

variable {B : PartOrd.{u}} [Subsingleton B]

/-- **A planar tangle with a singular apex and two arcs is a `1`-tangle `2`-truss.**  `A` is a
fibrewise-open normal `(1, 2)`-CMD over a point with a greatest cell `t`, singular at both levels;
its marked cells are `t` and two incomparable cells `a`, `b`; and the only marked cell with another
marked cell strictly below it is `t`.  Then the arcs are `1`-transversal with empty link sphere and
the apex is `0`-transversal with link sphere `{a, b} = S⁰`. -/
theorem isTangleTruss_one_of_apex {A : LSTower B 2 Bool} (hO : A.tower.IsFibOpen)
    (hN : A.IsNormal) (hC : A.IsCMDmn 1) {t : A.top} (ht : IsTop t)
    (hs : ∀ i, A.tower.dimSig t i = 0) (a b : A.top) (ha : A.label.obj a = true)
    (hb : A.label.obj b = true) (hat : a ≠ t) (hbt : b ≠ t) (hab : a ≠ b) (hab' : ¬ a ≤ b)
    (hba : ¬ b ≤ a) (hcases : ∀ y, A.label.obj y = true → y = a ∨ y = b ∨ y = t)
    (hbelow : ∀ x z, A.label.obj x = true → A.label.obj z = true → z ≤ x → z ≠ x → x = t) :
    A.IsTangleTruss 1 := by
  refine ⟨by norm_num, hO, hN, fun x hx => ?_⟩
  by_cases hxt : x = t
  · -- the apex: `0`-transversal, with the two arcs as its link sphere
    subst hxt
    refine ⟨0, ?_⟩
    have hbt' : IsTop (A.tower.proj x) := fun y => by
      obtain ⟨s, rfl⟩ := A.tower.proj_surjective y
      exact A.tower.proj.monotone (ht s)
    set L := A.localBraceOver x _ rfl
    let c : Coarsening (L.rebase (OrderIso.iicOfIsTop hbt')) A :=
      ⟨OrderHom.iicVal x, STower.isCoarsening_rebase_localBraceOver _ x ht _ rfl hbt', rfl⟩
    let R : Out L := ⟨A.rebase (OrderIso.iicOfIsTop hbt').symm,
      Coarsening.unrebase (A := L) (D := A) (OrderIso.iicOfIsTop hbt') c⟩
    have hR : IsTop R := (isTop_iff_isNormal_tgt R).2 (hN.rebase _)
    have htd : A.tdimSig x = fun _ => 0 := by
      rw [A.tdimSig_eq_of_isNormal hN ht]; funext i; exact hs i
    have htot : totalDim (A.tdimSig x) = 0 := by rw [htd]; simp [totalDim]
    refine A.isCombTransvAt_of_isTop hO x hx hR (Nat.zero_le 1) (by norm_num) (fun i => ?_) htot ?_
    · rw [htot, htd]; simp
    · change IsPosetSphere {y : A.top // A.label.obj y = true ∧ y ≠ x} 1
      let a' : {y : A.top // A.label.obj y = true ∧ y ≠ x} := ⟨a, ha, hat⟩
      let b' : {y : A.top // A.label.obj y = true ∧ y ≠ x} := ⟨b, hb, hbt⟩
      have hc : ∀ y : {y : A.top // A.label.obj y = true ∧ y ≠ x}, y = a' ∨ y = b' := fun y => by
        rcases hcases y.1 y.2.1 with h | h | h
        · exact .inl (Subtype.ext h)
        · exact .inr (Subtype.ext h)
        · exact absurd h y.2.2
      refine isPosetSphere_one_of_pair a' b' (fun h => hab (congrArg Subtype.val h)) hc
        fun y z hyz => ?_
      rcases hc y with rfl | rfl <;> rcases hc z with rfl | rfl
      · rfl
      · exact absurd hyz hab'
      · exact absurd hyz hba
      · rfl
  · -- an arc: `1`-transversal, with empty link sphere
    refine ⟨1, ?_⟩
    have hdim : 1 ≤ totalDim (A.tower.dimSig x) := by
      by_contra h
      exact hxt (STower.eq_of_le_of_dimSig_eq_zero A.tower (ht x)
        (eq_zero_of_totalDim_eq_zero (by omega)) hs)
    have hk : totalDim (A.tdimSig x) = 1 :=
      le_antisymm (hC.2.2 x hx) (hdim.trans (totalDim_mono (A.dimSig_le_tdimSig x)))
    set L := A.localBraceOver x _ rfl
    refine A.isCombTransvAt_of_isTop hO x hx (isTop_nf L) le_rfl (by norm_num) (hC.2.1 x) hk ?_
    have : IsEmpty {y : L.nf.tgt.top //
        L.nf.tgt.label.obj y = true ∧ y ≠ L.nf.map.toFun (A.apex x)} := ⟨fun y => by
      obtain ⟨z, hz⟩ := L.nf.map.surjective y.1
      have hzl : A.label.obj z.1 = true := by
        have := label_obj_eq L.nf.map z
        rw [hz] at this
        exact this.symm.trans y.2.1
      have hzx : z.1 = x := by
        by_contra hne
        exact hxt (hbelow x z.1 hx hzl z.2 hne)
      have hza : z = A.apex x := Subtype.ext hzx
      exact y.2.2 (hz.symm.trans (congrArg L.nf.map.toFun hza))⟩
    exact isPosetSphere_zero _

end LSTower

namespace Torus

open Coord Zig LSTower

/-- The table of the cap. -/
abbrev CapTab := Tab 9 (planarTab 1 (coneLen 2 1 0) coneSigma)

private lemma capTab_facts :
    (∀ a : CapTab, a ≤ Tab.mk 6) ∧ capMk (Tab.mk 1) = true ∧ capMk (Tab.mk 3) = true ∧
    (∀ a : CapTab, capMk a = true → a = Tab.mk 1 ∨ a = Tab.mk 3 ∨ a = Tab.mk 6) ∧
    ¬ (Tab.mk 1 : CapTab) ≤ Tab.mk 3 ∧ ¬ (Tab.mk 3 : CapTab) ≤ Tab.mk 1 ∧
    (Tab.mk 1 : CapTab) ≠ Tab.mk 3 ∧ (Tab.mk 1 : CapTab) ≠ Tab.mk 6 ∧
    (Tab.mk 3 : CapTab) ≠ Tab.mk 6 ∧
    (∀ a b : CapTab, capMk a = true → capMk b = true → b ≤ a → b ≠ a → a = Tab.mk 6) := by
  decide

/-- The table of the cup. -/
abbrev CupTab := Tab 9 (planarTab 1 (coneLen 0 1 2) coneSigma)

private lemma cupTab_facts :
    (∀ a : CupTab, a ≤ Tab.mk 2) ∧ cupMk (Tab.mk 5) = true ∧ cupMk (Tab.mk 7) = true ∧
    (∀ a : CupTab, cupMk a = true → a = Tab.mk 5 ∨ a = Tab.mk 7 ∨ a = Tab.mk 2) ∧
    ¬ (Tab.mk 5 : CupTab) ≤ Tab.mk 7 ∧ ¬ (Tab.mk 7 : CupTab) ≤ Tab.mk 5 ∧
    (Tab.mk 5 : CupTab) ≠ Tab.mk 7 ∧ (Tab.mk 5 : CupTab) ≠ Tab.mk 2 ∧
    (Tab.mk 7 : CupTab) ≠ Tab.mk 2 ∧
    (∀ a b : CupTab, cupMk a = true → cupMk b = true → b ≤ a → b ≠ a → a = Tab.mk 2) := by
  decide

/-- Transfer the table facts of a planar double cone along its model. -/
private theorem isTangleTruss_of_tab {j k N : ℕ} {T : ℕ → ℕ → Bool} [Tab.IsPoset N T]
    (hj : j % 2 = 0) (hk : k % 2 = 0) (hC : (planar (planarCone j k)).IsCMDmn 1)
    (ι : (planar (planarCone j k)).top ≃o Tab N T) (mk : Tab N T → Bool)
    (hlab : ∀ a, (planar (planarCone j k)).label.obj a = mk (ι a)) (p q r : Tab N T)
    (hF : (∀ a : Tab N T, a ≤ r) ∧ mk p = true ∧ mk q = true ∧
      (∀ a, mk a = true → a = p ∨ a = q ∨ a = r) ∧ ¬ p ≤ q ∧ ¬ q ≤ p ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      (∀ a b, mk a = true → mk b = true → b ≤ a → b ≠ a → a = r)) :
    (planar (planarCone j k)).IsTangleTruss 1 := by
  obtain ⟨hr, hp, hq, hc, hpq, hqp, hpq', hpr, hqr, hbl⟩ := hF
  have ht := (apex_planarCone j k).1
  have hιt : ι (planarApex j k) = r :=
    le_antisymm (hr _) (by rw [← ι.apply_symm_apply r]; exact ι.monotone (ht _))
  have hne : ∀ {y}, ι y ≠ r → y ≠ planarApex j k := fun h e => h (e ▸ hιt)
  refine isTangleTruss_one_of_apex (Boundary.isFibOpen_tower (intervals j k) _)
    (isNormal_planarCone hj hk) hC ht (apex_planarCone j k).2 (ι.symm p) (ι.symm q)
    (by rw [hlab, ι.apply_symm_apply]; exact hp) (by rw [hlab, ι.apply_symm_apply]; exact hq)
    (hne (by rw [ι.apply_symm_apply]; exact hpr)) (hne (by rw [ι.apply_symm_apply]; exact hqr))
    (fun h => hpq' (by simpa using congrArg ι h))
    (fun h => hpq (by simpa using ι.monotone h)) (fun h => hqp (by simpa using ι.monotone h))
    (fun y hy => ?_) (fun x z hx hz hzx hne' => ?_)
  · rw [hlab] at hy
    rcases hc _ hy with h | h | h
    · exact .inl (by rw [← h, ι.symm_apply_apply])
    · exact .inr (.inl (by rw [← h, ι.symm_apply_apply]))
    · exact .inr (.inr (ι.injective (h.trans hιt.symm)))
  · rw [hlab] at hx hz
    exact ι.injective ((hbl _ _ hx hz (ι.monotone hzx) fun h => hne' (ι.injective h)).trans
      hιt.symm)

/-- **The planar cap is a `1`-tangle `2`-truss** (MD Defn. 3.1.22): normalised, fibrewise open,
and combinatorially `1`-dim transversal at every marked cell.  The two arcs are `1`-transversal
with empty link sphere; the apex is `0`-transversal, and the two arcs below it form the
`0`-sphere `S⁰` (MD Term. 3.1.17, Defn. 3.1.18 with `D \ ⊤` a nonempty sphere). -/
theorem isTangleTruss_planar_cap : (planar capPiece).IsTangleTruss 1 :=
  isTangleTruss_of_tab rfl rfl isTangle_planar_cap.1 capModel9.orderIso capMk cap_hMe _ _ _
    capTab_facts

/-- **The planar cup is a `1`-tangle `2`-truss** (MD Defn. 3.1.22), with the same link sphere
`S⁰` at the apex. -/
theorem isTangleTruss_planar_cup : (planar cupPiece).IsTangleTruss 1 :=
  isTangleTruss_of_tab rfl rfl isTangle_planar_cup.1 cupModel9.orderIso cupMk cup_hMe _ _ _
    cupTab_facts

end Torus

end FCT.Truss
