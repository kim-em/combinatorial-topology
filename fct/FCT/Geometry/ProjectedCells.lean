module

public import FCT.Geometry.FibreConvex
public import FCT.Geometry.FramedCellMaps
public import FCT.Geometry.CellTransport

/-!
# The cellular structure on the projected complex

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Lemma 3.18.  Let `p : K → L` be
a linear step out of the order complex of a finite poset `X`, whose comparable pairs in a common
fibre are covering relations (for the top step of a framed regular cell complex this is
`FrCellComplex.covBy_of_fibre`).  Then the base `L` carries a unique partial order making `p` a
cellular map, and its faces are the chains of that order.

* `IsLinearStep.le_of_secLE_pair`: a section `{u, v}` below a section `{x, y}` with `x ≤ y`, over
  the same image, has `u ≤ v`.
* **`IsLinearStep.fibreMin_le_fibreMin`**: the fibre minima over the images of `x ≤ y` are
  comparable the same way.
* `IsLinearStep.minSec`: the fibre minimum over a vertex of `L` (the lower section, DD
  Term 3.15).
* **`IsLinearStep.exists_cellular_order`** (DD Lemma 3.18): there is a partial order on the
  vertices of `L`, pulled back along `minSec`, such that `p` is a cellular map and the faces of
  `L` are its nonempty chains; it is the only partial order making `p` cellular, and `w ≤ w'`
  holds exactly when `w` and `w'` are images of comparable elements `x ≤ y`.
* **`FrCellComplex.exists_projectedCell`**: for a combinatorially flat framed regular cell, the base of the
  top step is a PL cellular poset with bottom onto which `p` is cellular, and the lower section is an order
  isomorphism onto `C.X` (a section cell) or onto the closed cell `Ici x₀⁻` of the lower central bound (a
  spacer cell).

DD's lemma also asserts that the projected poset is a regular cell: it is PL cellular with a
bottom, through the order isomorphism with `C.X` or with `Ici x₀⁻` (`IsPLCellular.of_orderIso`,
`IsPLCellular.Ici`).

Monotonicity of the fibre minima is the heart of the matter.  The lowest section over the image
of `{x, y}` is reached from `{x, y}` by lowering one vertex at a time (the step axiom of the
linear step, read downwards).  Lowering a vertex keeps it on the same side of the other one:
otherwise the other vertex would lie strictly between two consecutive elements of a fibre,
against the covering hypothesis.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

namespace IsLinearStep

variable {X W : Type u} [PartialOrder X] {K : OrdComplex X} {L : OrdComplex W} {p : X → W}
  {h : X → ℕ} (hK : ∀ σ, K.IsFace σ ↔ σ.Nonempty ∧ IsChain (· ≤ ·) σ)
  (hcov : ∀ ⦃u v : X⦄, u < v → p u = p v → u ⋖ v) (hL : IsLinearStep K L p h)

include hK hcov hL

omit [PartialOrder X] hK hcov hL in
lemma pair_sdiff_left' {u v : X} (hne : u ≠ v) : ({u, v} : Set X) \ {u} = {v} := by
  ext z
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · rintro rfl
    exact ⟨Or.inr rfl, fun h => hne h.symm⟩

omit [PartialOrder X] hK hcov hL in
lemma pair_sdiff_right' {u v : X} (hne : u ≠ v) : ({u, v} : Set X) \ {v} = {u} := by
  rw [pair_comm]; exact pair_sdiff_left' hne.symm

/-- **Lowering a section keeps the order of its vertices**: if `{u, v}` lies below `{x, y}` over
the same two vertices of `L`, with `x ≤ y`, then `u ≤ v`. -/
theorem le_of_secLE_pair {x y u v : X} (hxy : x ≤ y) (hp : p x ≠ p y) (hu : p u = p x)
    (hv : p v = p y) (hf : K.IsFace {u, v}) (hle : SecLE p h {u, v} {x, y}) : u ≤ v := by
  have hface : ∀ {a b : X}, a ≤ b → K.IsFace {a, b} := fun hab =>
    (hK _).2 ⟨insert_nonempty _ _, IsChain.pair hab⟩
  have hsec : ∀ {a b : X}, K.IsFace {a, b} → p a ≠ p b → IsSec K p {a, b} := fun hf hne =>
    ⟨hf, fun a ha b hb e => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd e hne
      · exact absurd e.symm hne
      · rfl⟩
  have key : ∀ N (u v : X), h x - h u + (h y - h v) = N → p u = p x → p v = p y →
      K.IsFace {u, v} → SecLE p h {u, v} {x, y} → u ≤ v := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro u v hN hu hv hf hle
    have huv : p u ≠ p v := by rw [hu, hv]; exact hp
    have hne : u ≠ v := fun e => huv (by rw [e])
    have hux : h u ≤ h x := hle u (mem_insert _ _) x (mem_insert _ _) hu
    have hvy : h v ≤ h y := hle v (mem_insert_of_mem _ rfl) y (mem_insert_of_mem _ rfl) hv
    by_cases hσ : ({u, v} : Set X) = {x, y}
    · have hux' : u = x := by
        have : u ∈ ({x, y} : Set X) := hσ ▸ mem_insert _ _
        rcases this with h' | h'
        · exact h'
        · exact absurd (hu.symm.trans (congrArg p (show u = y from h'))) hp
      have hvy' : v = y := by
        have : v ∈ ({x, y} : Set X) := hσ ▸ mem_insert_of_mem _ rfl
        rcases this with h' | h'
        · exact absurd ((congrArg p h').symm.trans hv) hp
        · exact h'
      rw [hux', hvy']; exact hxy
    have himg : p '' {u, v} = p '' {x, y} := by rw [image_pair, image_pair, hu, hv]
    obtain ⟨a, ha, b, hb, hhb, hfb, hleb⟩ :=
      hL.step (hsec hf huv) (hsec (hface hxy) hp) himg hle hσ
    have hch := ((hK _).1 hfb).2
    rcases ha with ha | ha
    · -- `u` is raised to `b`
      subst ha
      rw [pair_sdiff_left' hne] at hleb
      have hbx : h b ≤ h x := hleb b (mem_insert _ _) x (mem_insert _ _) (hb.trans hu)
      have hbv : b ≤ v := ih _ (by omega) b v rfl (hb.trans hu) hv
        (K.isFace_of_subset hfb (insert_subset (mem_insert _ _)
          (singleton_subset_iff.2 (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))))
          (insert_nonempty _ _)) hleb
      rcases hch.total (mem_insert_of_mem _ (mem_insert _ _))
          (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)) with h' | h'
      · exact h'
      · exfalso
        have hvu : v < a := lt_of_le_of_ne h' hne.symm
        have hbv' : b < v := lt_of_le_of_ne hbv fun e => huv (by rw [← hb, e])
        exact (hcov (hbv'.trans hvu) hb).2 hbv' hvu
    · -- `v` is raised to `b`
      have ha : a = v := ha
      subst ha
      rw [pair_sdiff_right' hne] at hleb
      have hby : h b ≤ h y := hleb b (mem_insert _ _) y (mem_insert_of_mem _ rfl) (hb.trans hv)
      have hub : u ≤ b := by
        have hle' : SecLE p h {u, b} {x, y} := by
          rw [pair_comm]; exact hleb
        exact ih _ (by omega) u b rfl hu (hb.trans hv)
          (K.isFace_of_subset hfb (insert_subset (mem_insert_of_mem _ (mem_insert _ _))
            (singleton_subset_iff.2 (mem_insert _ _))) (insert_nonempty _ _)) hle'
      rcases hch.total (mem_insert_of_mem _ (mem_insert _ _))
          (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)) with h' | h'
      · exact h'
      · exfalso
        have hau : a < u := lt_of_le_of_ne h' hne.symm
        have hub' : u < b := lt_of_le_of_ne hub fun e => huv (by rw [e, hb])
        exact (hcov (hau.trans hub') hb.symm).2 hau hub'
  exact key _ u v rfl hu hv hf hle

variable [Finite X]

/-- **Fibre minima are monotone**: the fibre minima over the images of `x ≤ y` satisfy
`mx ≤ my`. -/
theorem fibreMin_le_fibreMin {x y mx my : X} (hxy : x ≤ y) (hmx : p mx = p x)
    (hmy : p my = p y) (hx : ∀ c, p c = p mx → h mx ≤ h c) (hy : ∀ c, p c = p my → h my ≤ h c) :
    mx ≤ my := by
  by_cases hp : p x = p y
  · rw [hL.inj (hmx.trans (hp.trans hmy.symm)) (le_antisymm (hx my (hmy.trans (hp.symm.trans
      hmx.symm))) (hy mx (hmx.trans (hp.trans hmy.symm))))]
  have hf : K.IsFace {x, y} := (hK _).2 ⟨insert_nonempty _ _, IsChain.pair hxy⟩
  have hsec : IsSec K p {x, y} := ⟨hf, fun a ha b hb e => by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd e hp
    · exact absurd e.symm hp
    · rfl⟩
  obtain ⟨⟨γ, hγ, hγi, hγl, hγm⟩, -⟩ := hL.exists_extreme (hL.isMap.isFace_image hf)
  obtain ⟨u, hu, hpu⟩ : p x ∈ p '' γ := by rw [hγi]; exact mem_image_of_mem _ (mem_insert _ _)
  obtain ⟨v, hv, hpv⟩ : p y ∈ p '' γ := by
    rw [hγi]; exact mem_image_of_mem _ (mem_insert_of_mem _ rfl)
  have hum : u = mx := hL.inj (hpu.trans hmx.symm) (le_antisymm (hγm u hu mx (hmx.trans hpu.symm))
    (hx u (hpu.trans hmx.symm)))
  have hvm : v = my := hL.inj (hpv.trans hmy.symm) (le_antisymm (hγm v hv my (hmy.trans hpv.symm))
    (hy v (hpv.trans hmy.symm)))
  subst hum hvm
  have hsub : ({u, v} : Set X) ⊆ γ := insert_subset hu (singleton_subset_iff.2 hv)
  exact le_of_secLE_pair hK hcov hL hxy hp hpu hpv
    (K.isFace_of_subset hγ.1 hsub (insert_nonempty _ _))
    (fun a ha b hb e => hγl _ hsec rfl a (hsub ha) b hb e)

omit [PartialOrder X] hK hcov in
lemma exists_fibreMin (w : W) : ∃ m, p m = w ∧ ∀ c, p c = p m → h m ≤ h c := by
  obtain ⟨n, y, hy, hr⟩ := L.isFace_singleton w
  obtain ⟨x, -, hx⟩ := hL.lift hy
  have hw : p (x 0) = w := by
    have : y 0 ∈ ({w} : Set W) := hr ▸ mem_range_self 0
    rw [← this]; exact congrFun hx 0
  obtain ⟨m, hm, hmin⟩ := exists_min_image {c | p c = w} h (toFinite _) ⟨x 0, hw⟩
  exact ⟨m, hm, fun c hc => hmin c (hc.trans hm)⟩

omit [PartialOrder X] hK hcov in
/-- The **lower section** (DD Term 3.15): the fibre minimum over a vertex of `L`. -/
def minSec (w : W) : X := (hL.exists_fibreMin w).choose

omit [PartialOrder X] hK hcov in
lemma p_minSec (w : W) : p (hL.minSec w) = w := (hL.exists_fibreMin w).choose_spec.1

omit [PartialOrder X] hK hcov in
lemma minSec_le (w : W) {c : X} (hc : p c = w) : h (hL.minSec w) ≤ h c :=
  (hL.exists_fibreMin w).choose_spec.2 c (hc.trans (hL.p_minSec w).symm)

omit [PartialOrder X] hK hcov in
lemma minSec_injective : Function.Injective hL.minSec := fun w w' e => by
  rw [← hL.p_minSec w, ← hL.p_minSec w', e]

omit [PartialOrder X] hK hcov in
/-- The fibre minima are the values of `minSec`. -/
lemma minSec_eq {m : X} (hm : ∀ c, p c = p m → h m ≤ h c) : hL.minSec (p m) = m :=
  hL.inj (hL.p_minSec _) (le_antisymm (hL.minSec_le _ rfl) (hm _ (hL.p_minSec _)))

lemma minSec_mono {x y : X} (hxy : x ≤ y) : hL.minSec (p x) ≤ hL.minSec (p y) :=
  hL.fibreMin_le_fibreMin hK hcov hxy (hL.p_minSec _) (hL.p_minSec _)
    (fun _ hc => hL.minSec_le _ (hc.trans (hL.p_minSec _)))
    (fun _ hc => hL.minSec_le _ (hc.trans (hL.p_minSec _)))

/-- **The cellular structure on the projected complex** (DD Lemma 3.18).  There is a partial
order on the vertices of `L` (pulled back from `X` along the lower section `minSec`) for which
`w ≤ w'` holds exactly when `w = p x` and `w' = p y` for some `x ≤ y`, the projection `p` is a
cellular map, and the faces of `L` are the nonempty chains; it is the only partial order making
`p` cellular. -/
theorem exists_cellular_order :
    ∃ o : PartialOrder W, (∀ w w', o.le w w' ↔ hL.minSec w ≤ hL.minSec w') ∧
      (∀ w w', o.le w w' ↔ ∃ x y, x ≤ y ∧ p x = w ∧ p y = w') ∧
      (letI := o; IsCellularMap p) ∧
      (∀ τ, L.IsFace τ ↔ τ.Nonempty ∧ IsChain o.le τ) ∧
      ∀ o' : PartialOrder W, (letI := o'; IsCellularMap p) → o' = o := by
  let o : PartialOrder W := PartialOrder.lift hL.minSec hL.minSec_injective
  have hle : ∀ w w', o.le w w' ↔ hL.minSec w ≤ hL.minSec w' := fun _ _ => Iff.rfl
  have hproj : ∀ w w', o.le w w' ↔ ∃ x y, x ≤ y ∧ p x = w ∧ p y = w' := by
    intro w w'
    rw [hle]
    constructor
    · exact fun h' => ⟨_, _, h', hL.p_minSec w, hL.p_minSec w'⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact hL.minSec_mono hK hcov hxy
  have hcell : letI := o; IsCellularMap p := by
    let _ := o
    refine ⟨fun x y hxy => hL.minSec_mono hK hcov hxy, fun x => ?_⟩
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hL.minSec_mono hK hcov hy
    · have hw' : hL.minSec (p x) ≤ hL.minSec w := hw
      by_cases hwx : w = p x
      · exact ⟨x, le_rfl, hwx.symm⟩
      have hf : K.IsFace {hL.minSec (p x), hL.minSec w} :=
        (hK _).2 ⟨insert_nonempty _ _, IsChain.pair hw'⟩
      have hτ := hL.isMap.isFace_image hf
      rw [image_pair, hL.p_minSec, hL.p_minSec] at hτ
      obtain ⟨σ, hxσ, hσ, hσi⟩ := hL.ext (σ := {x})
        ⟨K.isFace_singleton x, injOn_singleton _ _⟩ hτ
        (by rw [image_singleton, singleton_subset_iff]; exact mem_insert _ _)
      obtain ⟨y, hy, hyw⟩ : w ∈ p '' σ := by rw [hσi]; exact mem_insert_of_mem _ rfl
      have hxσ' : x ∈ σ := hxσ rfl
      have hne : x ≠ y := fun e => hwx (by rw [← hyw, ← e])
      rcases ((hK σ).1 hσ.1).2.total hxσ' hy with h' | h'
      · exact ⟨y, h', hyw⟩
      · exfalso
        have := hL.minSec_mono hK hcov h'
        rw [hyw] at this
        exact hwx (hL.minSec_injective (le_antisymm this hw'))
  refine ⟨o, hle, hproj, hcell, fun τ => ⟨fun hτ => ?_, fun ⟨hne, hch⟩ => ?_⟩, fun o' ho' => ?_⟩
  · obtain ⟨⟨γ, hγ, hγi, -, hγm⟩, -⟩ := hL.exists_extreme hτ
    have hγne : γ.Nonempty := by
      obtain ⟨w, hw⟩ : τ.Nonempty := by
        obtain ⟨n, y, -, rfl⟩ := hτ; exact ⟨y 0, mem_range_self 0⟩
      rw [← hγi] at hw
      obtain ⟨g, hg, -⟩ := hw
      exact ⟨g, hg⟩
    refine ⟨hγi ▸ hγne.image p, ?_⟩
    rw [← hγi]
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hne
    have e : ∀ {g}, g ∈ γ → hL.minSec (p g) = g := fun hg => hL.minSec_eq (hγm _ hg)
    show o.le _ _ ∨ o.le _ _
    rw [hle, hle, e hg, e hg']
    exact ((hK γ).1 hγ.1).2.total hg hg'
  · have hc : IsChain (· ≤ ·) (hL.minSec '' τ) := by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
      exact hch hw hw' fun e => hne (by rw [e])
    have := hL.isMap.isFace_image ((hK _).2 ⟨hne.image _, hc⟩)
    rwa [image_image, show (fun w => p (hL.minSec w)) = _root_.id from funext hL.p_minSec,
      image_id] at this
  · apply PartialOrder.ext
    intro w w'
    rw [hproj]
    let _ := o'
    constructor
    · intro h'
      have : w' ∈ p '' Ici (hL.minSec w) := by
        rw [ho'.2, hL.p_minSec]; exact h'
      obtain ⟨y, hy, hyw⟩ := this
      exact ⟨_, y, hy, hL.p_minSec w, hyw⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact ho'.1 hxy

end IsLinearStep

/-! ### Framed regular cells -/

/-- An order embedding with a left inverse is an order isomorphism onto its range. -/
def orderIsoOfSection {W Y : Type*} [PartialOrder W] [PartialOrder Y] (γ : W → Y) (p : Y → W)
    (hp : ∀ w, p (γ w) = w) (hle : ∀ w w', w ≤ w' ↔ γ w ≤ γ w') {S : Set Y} (hS : range γ = S) :
    W ≃o S where
  toFun w := ⟨γ w, hS ▸ mem_range_self w⟩
  invFun z := p z
  left_inv w := hp w
  right_inv z := by
    obtain ⟨w, hw⟩ : z.1 ∈ range γ := hS ▸ z.2
    apply Subtype.ext
    change γ (p z.1) = z.1
    rw [← hw, hp]
  map_rel_iff' := (hle _ _).symm

namespace FrCellComplex

/-- **The projected cell of a top step** (DD Lemma 3.18, with Lemma 3.16) for a framed
regular cell `C` with bottom `x₀` and a linear step `p` collapsing exactly the vectors of top
label.  The base carries a partial order, pulled back along the lower section `minSec`, such that
`p` is a cellular map onto a PL cellular poset with bottom `p x₀`, the faces of the base are its
nonempty chains, and this is the only partial order making `p` cellular.  The image of the lower
section is all of `C.X` for a section cell, and the closed cell `Ici x₀⁻` of the lower central bound for a
spacer cell. -/
theorem projectedCell_of_step {n : ℕ} (C : FrCellComplex.{u} (n + 1)) {x₀ : C.X}
    (hx₀ : ∀ y, x₀ ≤ y) {W : Type u} {L : OrdComplex W} {p : C.X → W} {h : C.X → ℕ}
    (hL : IsLinearStep C.K L p h)
    (hlab : ∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b) :
    ∃ o : PartialOrder W, (letI := o; IsCellularMap p ∧ (∀ w, p x₀ ≤ w) ∧
        (∀ τ, L.IsFace τ ↔ τ.Nonempty ∧ IsChain (· ≤ ·) τ) ∧ IsPLCellular W) ∧
      (∀ o' : PartialOrder W, (letI := o'; IsCellularMap p) → o' = o) ∧
      (∀ w w', o.le w w' ↔ hL.minSec w ≤ hL.minSec w') ∧
      ((Function.Injective p ∧ range hL.minSec = univ) ∨
        ∃ a, p a = p x₀ ∧ h x₀ = h a + 1 ∧ x₀ ⋖ a ∧ range hL.minSec = Ici a) := by
  have hK := fun σ => C.isFace_iff σ
  have hcov := C.covBy_of_fibre hlab
  obtain ⟨r, hr⟩ := C.plCellular.chainPseudomanifold x₀
  obtain ⟨o, hle, -, hcell, hface, huniq⟩ := hL.exists_cellular_order hK hcov
  have hrange : ∀ m, m ∈ range hL.minSec ↔ ∀ c, p c = p m → h m ≤ h c := fun m =>
    ⟨by rintro ⟨w, rfl⟩ c hc; exact hL.minSec_le _ (hc.trans (hL.p_minSec w)),
      fun hm => ⟨p m, hL.minSec_eq hm⟩⟩
  have hR : (Function.Injective p ∧ range hL.minSec = univ) ∨
      ∃ a, p a = p x₀ ∧ h x₀ = h a + 1 ∧ x₀ ⋖ a ∧ range hL.minSec = Ici a := by
    rcases hL.injective_or_spacer hK hx₀ hr with hinj | ⟨a, -, ha, -, hha, -⟩
    · refine Or.inl ⟨hinj, eq_univ_of_forall fun m => (hrange m).2 fun c hc => ?_⟩
      rw [hinj hc]
    · have hax : a ≠ x₀ := fun e => by rw [e] at hha; omega
      have hca : x₀ ⋖ a := hcov (lt_of_le_of_ne (hx₀ a) (Ne.symm hax)) ha.symm
      refine Or.inr ⟨a, ha, hha, hca, ?_⟩
      ext m
      rw [hrange]
      exact ⟨fun hm => hL.le_of_fibreMin hK hx₀ hr ha hha hca hm,
        fun hm c hc => hL.fibreMin_of_le hK hx₀ hr ha hha hm hc⟩
  have hpl : letI := o; IsPLCellular W := by
    let _ := o
    rcases hR with ⟨-, hu⟩ | ⟨a, -, -, -, ha⟩
    · exact C.plCellular.of_orderIso
        ((orderIsoOfSection hL.minSec p hL.p_minSec hle hu).trans (OrderIso.Set.univ)).symm
    · exact (C.plCellular.Ici a).of_orderIso (orderIsoOfSection hL.minSec p hL.p_minSec hle ha).symm
  refine ⟨o, ⟨hcell, fun w => ?_, hface, hpl⟩, huniq, hle, hR⟩
  let _ := o
  obtain ⟨x, rfl⟩ : ∃ x, p x = w := ⟨_, hL.p_minSec w⟩
  exact hcell.1 (hx₀ x)

/-- **The projected cell** (DD Lemma 3.18, with Lemma 3.16) for a combinatorially flat framed regular
cell `C` with bottom `x₀`: `FrCellComplex.projectedCell_of_step` for the top step of an integral
proframing, which collapses exactly the vectors of top label.  The lower section `γ` is an order
embedding with `p ∘ γ = id`. -/
theorem exists_projectedCell {n : ℕ} (C : FrCellComplex.{u} (n + 1)) (hC : C.IsCombFlat)
    {x₀ : C.X} (hx₀ : ∀ y, x₀ ≤ y) :
    ∃ (W : Type u) (L : OrdComplex W) (p : C.X → W) (h : C.X → ℕ), IsLinearStep C.K L p h ∧
      (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b) ∧
      ∃ o : PartialOrder W, (letI := o; IsCellularMap p ∧ (∀ w, p x₀ ≤ w) ∧
        (∀ τ, L.IsFace τ ↔ τ.Nonempty ∧ IsChain (· ≤ ·) τ) ∧ IsPLCellular W) ∧
      (∀ o' : PartialOrder W, (letI := o'; IsCellularMap p) → o' = o) ∧
      ∃ γ : W → C.X, (∀ w, p (γ w) = w) ∧ (∀ w w', o.le w w' ↔ γ w ≤ γ w') ∧
        ((Function.Injective p ∧ range γ = univ) ∨
          ∃ a, p a = p x₀ ∧ h x₀ = h a + 1 ∧ x₀ ⋖ a ∧ range γ = Ici a) := by
  obtain ⟨W, L, p, h, hL, hlab, -⟩ := C.injective_or_spacer hC hx₀
  obtain ⟨o, h₁, h₂, h₃, h₄⟩ := C.projectedCell_of_step hx₀ hL hlab
  exact ⟨W, L, p, h, hL, hlab, o, h₁, h₂, hL.minSec, hL.p_minSec, h₃, h₄⟩

end FrCellComplex

end FCT.Geometry
