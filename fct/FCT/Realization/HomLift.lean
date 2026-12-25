module

public import FCT.Realization.InterpFamily
public import FCT.Realization.BundleIso
public import FCT.Realization.HomFibre

/-!
# Transport of maps of mesh towers along families of base maps

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Constr 4.92 with Obs 4.93 and
Obs 4.97 (the bundle isomorphism, on identical bundles, and in families), and Prop 4.102 (lifting
fillers in closed 1-mesh bundles).

Let `F'` be a closed 1-mesh bundle over `(X', σ')`, and `β`, `η : W × X → X'` two continuous
families of maps over the same map of strata `g`, where `X` has a cellular model.  Pulling `F'`
back along `β` and along `η` gives two families of cut systems over the cellular model, with the
same landing indices (`IsBundle.extendCut_eq_of_eq`): a family of cut pairs
(`MeshFamily.transportFam`).  Its fibre maps (`MeshFamily.transport`) carry the fibre of `F'`
over `β (w, x)` to the fibre over `η (w, x)`, strictly monotonically and keeping heights, jointly
continuously in `(w, x, y)`, and they are the identity where `β (w, -) = η (w, -)`.

* **`MeshFamily.Hom.transport`**: a continuous family of maps of 1-mesh families into `F'` over
  the base maps `β (w, -)` is carried to a continuous family over the base maps `η (w, -)`, with
  the same strata of images, and unchanged where `β (w, -) = η (w, -)`.
* **`MeshTower.exists_lift_rel`**, **`MeshTower.exists_lift`**: lifting homotopies of base maps
  through closed mesh towers, in a based form that keeps the lift constant wherever the family and
  the homotopy already are. Out of closed towers, lifts of families of maps bijective on fibres
  (`MeshTower.Hom.IsFibBij`) are bijective on fibres (the transports are onto the target fibres,
  `MeshFamily.exists_transport_eq`, and so are their fibrewise mixes). Lifts of families of maps
  strictly increasing on the interval strata they do not collapse (`MeshTower.Hom.IsIntvStrict`)
  are again such maps.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

namespace MeshFamily

universe u v u' v' w w'

section Transport

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u'} [TopologicalSpace X'] {I' : Type v'} {σ' : X' → I'}
  {F' : MeshFamily σ'} (hF' : F'.IsClosedBundle)
  {P : Type w} [PartialOrder P] (M : CellModel τ P)
  {W : Type w'} [TopologicalSpace W]
  {β η : W × X → X'} (hβ : Continuous β) (hη : Continuous η) {g : I → I'}
  (hβg : ∀ p, σ' (β p) = g (τ p.2)) (hηg : ∀ p, σ' (η p) = g (τ p.2))

/-- A family of base maps over `g` maps the closure of a stratum into the closure of its image. -/
lemma mem_closure_of_family {β : W × X → X'} (hβ : Continuous β)
    (hβg : ∀ p, σ' (β p) = g (τ p.2)) (w : W) {r : I} {x : X} (hx : x ∈ closure (τ ⁻¹' {r})) :
    β (w, x) ∈ closure (σ' ⁻¹' {g r}) :=
  map_mem_closure (f := fun x ↦ β (w, x)) (hβ.comp (Continuous.prodMk_right w)) hx
    fun y hy ↦ by
      simp only [mem_preimage, mem_singleton_iff] at hy ⊢
      rw [hβg]
      exact congrArg g hy

omit [TopologicalSpace X] [TopologicalSpace W] in
lemma ncut_pos_of_family (hF' : F'.IsClosedBundle) (hβg : ∀ p, σ' (β p) = g (τ p.2)) (w : W)
    (x : X) : 0 < F'.ncut (g (τ x)) := by
  have := (F'.lo_cut (β (w, x)) (hF'.2 _).1).1
  rwa [hβg] at this

include hF' hβ hβg in
/-- The cuts of the pullback along a family, read on the cellular model. -/
lemma continuousOn_cut_family (z : P) {j : ℕ} (hj : j < F'.ncut (g (M.ι z))) :
    ContinuousOn (fun p : W × OrdReal P ↦ F'.extendCut (g (M.ι z)) j (β (p.1, M.φ.symm p.2)))
      (Prod.snd ⁻¹' spanned (Ici z)) :=
  (hF'.hasSingularLimits.continuousOn_extendCut hj).comp
    (hβ.comp (continuous_fst.prodMk (M.φ.symm.continuous.comp continuous_snd))).continuousOn
    fun p hp ↦ mem_closure_of_family hβ hβg p.1 (mem_closure_symm M hp)

omit [TopologicalSpace W] in
include hβg in
lemma lt_cut_family (w : W) {z : P} {i j : ℕ} (hij : i < j) (hj : j < F'.ncut (g (M.ι z)))
    {v : OrdReal P} (hv : v ∈ dualCell z) :
    F'.extendCut (g (M.ι z)) i (β (w, M.φ.symm v)) <
      F'.extendCut (g (M.ι z)) j (β (w, M.φ.symm v)) := by
  have hτ : σ' (β (w, M.φ.symm v)) = g (M.ι z) := by
    rw [hβg, label_symm M v]; exact congrArg _ (congrArg _ hv)
  rw [extendCut_eq_cut_of_continuousOn (hij.trans hj) hτ, extendCut_eq_cut_of_continuousOn hj hτ]
  have := F'.cut_lt (β (w, M.φ.symm v)) hij (by rw [hτ]; exact hj)
  rwa [hτ] at this

include hF' hβ hβg in
/-- The landing index of a cut of the pullback along a family, at a point of the closure. -/
lemma land_family (w : W) {z : P} {j : ℕ} (hj : j < F'.ncut (g (M.ι z)))
    {v : OrdReal P} (hv : v ∈ spanned (Ici z)) :
    ∃ m < F'.ncut (g (M.ι (OrdReal.leastVertex v))),
      F'.extendCut (g (M.ι z)) j (β (w, M.φ.symm v)) =
        F'.extendCut (g (M.ι (OrdReal.leastVertex v))) m (β (w, M.φ.symm v)) ∧
      ∀ (η : W × X → X'), Continuous η → (∀ p, σ' (η p) = g (τ p.2)) →
        F'.extendCut (g (M.ι z)) j (η (w, M.φ.symm v)) =
          F'.extendCut (g (M.ι (OrdReal.leastVertex v))) m (η (w, M.φ.symm v)) := by
  set x := M.φ.symm v
  set c := OrdReal.leastVertex v
  have hxc : τ x = M.ι c := label_symm M v
  have hb := mem_closure_of_family hβ hβg w (mem_closure_symm M hv)
  have hbs : σ' (β (w, x)) = g (M.ι c) := by rw [hβg, hxc]
  obtain ⟨m, hm, he, -⟩ := hF'.hasSingularLimits.extendCut_eq hj hb
  rw [hbs] at hm he
  refine ⟨m, hm, by rw [he, extendCut_eq_cut_of_continuousOn hm hbs], fun η hη hηg ↦ ?_⟩
  have hb' := mem_closure_of_family hη hηg w (mem_closure_symm M hv)
  have hbs' : σ' (η (w, x)) = g (M.ι c) := by rw [hηg, hxc]
  rw [hF'.1.extendCut_eq_of_eq hF'.hasSingularLimits hj hb hb' hbs hbs' hm he,
    extendCut_eq_cut_of_continuousOn hm hbs']

include hF' hβ hβg in
lemma land_zero_family (w : W) {z : P} {v : OrdReal P} (hv : v ∈ spanned (Ici z)) :
    F'.extendCut (g (M.ι z)) 0 (β (w, M.φ.symm v)) =
      F'.extendCut (g (M.ι (OrdReal.leastVertex v))) 0 (β (w, M.φ.symm v)) := by
  have hb := mem_closure_of_family hβ hβg w (mem_closure_symm M hv)
  have hbs := mem_closure_of_family hβ hβg w
    (subset_closure (show M.φ.symm v ∈ τ ⁻¹' {M.ι (OrdReal.leastVertex v)} from label_symm M v))
  rw [extendCut_zero_eq_lo hF' hb (by
      have := ncut_pos_of_family hF' hβg w (M.pt z); rwa [M.label_pt] at this),
    extendCut_zero_eq_lo hF' hbs (by
      have := ncut_pos_of_family hF' hβg w (M.φ.symm v); rwa [label_symm M v] at this)]

include hF' hβ hβg in
lemma land_last_family (w : W) {z : P} {v : OrdReal P} (hv : v ∈ spanned (Ici z)) :
    F'.extendCut (g (M.ι z)) (F'.ncut (g (M.ι z)) - 1) (β (w, M.φ.symm v)) =
      F'.extendCut (g (M.ι (OrdReal.leastVertex v)))
        (F'.ncut (g (M.ι (OrdReal.leastVertex v))) - 1) (β (w, M.φ.symm v)) := by
  have hb := mem_closure_of_family hβ hβg w (mem_closure_symm M hv)
  have hbs := mem_closure_of_family hβ hβg w
    (subset_closure (show M.φ.symm v ∈ τ ⁻¹' {M.ι (OrdReal.leastVertex v)} from label_symm M v))
  rw [extendCut_last_eq_hi hF' hb (by
      have := ncut_pos_of_family hF' hβg w (M.pt z); rwa [M.label_pt] at this),
    extendCut_last_eq_hi hF' hbs (by
      have := ncut_pos_of_family hF' hβg w (M.φ.symm v); rwa [label_symm M v] at this)]

variable [Nonempty W] [Finite P]

/-- **The family of cut pairs of two families of pullbacks** of a closed 1-mesh bundle, over the
cellular model of the source base. -/
def transportFam : Interp.CutFam W P where
  A := univ
  isLowerSet_A := isLowerSet_univ
  n z := F'.ncut (g (M.ι z))
  f w z j v := F'.extendCut (g (M.ι z)) j (β (w, M.φ.symm v))
  g w z j v := F'.extendCut (g (M.ι z)) j (η (w, M.φ.symm v))
  n_pos z _ := by
    have := ncut_pos_of_family hF' hβg (Classical.arbitrary W) (M.pt z)
    rwa [M.label_pt] at this
  continuousOn_f z _ j hj := (continuousOn_cut_family hF' M hβ hβg z hj).mono fun _ h ↦ h.1
  continuousOn_g z _ j hj := (continuousOn_cut_family hF' M hη hηg z hj).mono fun _ h ↦ h.1
  bdd_g z _ j hj ζ₀ := by
    obtain ⟨B, hB⟩ := Interp.exists_bound_of_continuousOn (isCompact_spanned (Ici z))
      (continuousOn_cut_family hF' M hη hηg z hj) ζ₀
    exact ⟨B, hB.mono fun _ h x hx ↦ h x hx.1⟩
  f_lt w z _ _ _ hij hj v hv := lt_cut_family M hβg w hij hj hv
  g_lt w z _ _ _ hij hj v hv := lt_cut_family M hηg w hij hj hv
  land w z _ j hj v hv := by
    obtain ⟨m, hm, h₁, h₂⟩ := land_family hF' M hβ hβg w hj hv.1
    exact ⟨m, hm, h₁, h₂ η hη hηg⟩
  land_zero w z _ v hv :=
    ⟨land_zero_family hF' M hβ hβg w hv.1, land_zero_family hF' M hη hηg w hv.1⟩
  land_last w z _ v hv :=
    ⟨land_last_family hF' M hβ hβg w hv.1, land_last_family hF' M hη hηg w hv.1⟩

variable [Fintype P] [DecidableEq P]

/-- **The transport of fibres** of `F'` from `β (w, x)` to `η (w, x)`. -/
def transport (p : W × X) (y : ℝ) : ℝ :=
  ((transportFam hF' M hβ hη hβg hηg).slice p.1).G (M.φ p.2) y

lemma continuous_transport :
    Continuous fun q : (W × X) × ℝ ↦ transport hF' M hβ hη hβg hηg q.1 q.2 :=
  ((transportFam hF' M hβ hη hβg hηg).continuous_Gp rfl).comp
    (((continuous_fst.comp continuous_fst).prodMk
      (M.φ.continuous.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)

omit [Fintype P] [DecidableEq P] in
lemma transportFam_f (p : W × X) {i : ℕ} (hi : i < F'.ncut (σ' (β p))) :
    ((transportFam hF' M hβ hη hβg hηg).slice p.1).f (OrdReal.leastVertex (M.φ p.2)) i
      (M.φ p.2) = F'.cut (σ' (β p)) i (β p) := by
  change F'.extendCut _ i (β (p.1, M.φ.symm (M.φ p.2))) = _
  rw [Homeomorph.symm_apply_apply, ← M.label p.2, ← hβg p]
  exact extendCut_eq_cut_of_continuousOn hi rfl

omit [Fintype P] [DecidableEq P] in
lemma transportFam_g (p : W × X) {i : ℕ} (hi : i < F'.ncut (σ' (η p))) :
    ((transportFam hF' M hβ hη hβg hηg).slice p.1).g (OrdReal.leastVertex (M.φ p.2)) i
      (M.φ p.2) = F'.cut (σ' (η p)) i (η p) := by
  change F'.extendCut _ i (η (p.1, M.φ.symm (M.φ p.2))) = _
  rw [Homeomorph.symm_apply_apply, ← M.label p.2, ← hηg p]
  exact extendCut_eq_cut_of_continuousOn hi rfl

omit [Fintype P] [DecidableEq P] in
lemma transportFam_n (p : W × X) :
    ((transportFam hF' M hβ hη hβg hηg).slice p.1).n (OrdReal.leastVertex (M.φ p.2)) =
      F'.ncut (σ' (β p)) := by
  change F'.ncut (g _) = _
  rw [← M.label p.2, hβg p]

include hβg hηg in
omit [TopologicalSpace X] [TopologicalSpace W] [Nonempty W] [Fintype P] [DecidableEq P] in
lemma ncut_eq_of_family (p : W × X) : F'.ncut (σ' (η p)) = F'.ncut (σ' (β p)) := by
  rw [hβg, hηg]

omit [Fintype P] [DecidableEq P] in
lemma supp_eq_transportFam (p : W × X) : F'.supp (β p) =
    Icc (((transportFam hF' M hβ hη hβg hηg).slice p.1).f (OrdReal.leastVertex (M.φ p.2)) 0
      (M.φ p.2))
      (((transportFam hF' M hβ hη hβg hηg).slice p.1).f (OrdReal.leastVertex (M.φ p.2))
        (((transportFam hF' M hβ hη hβg hηg).slice p.1).n (OrdReal.leastVertex (M.φ p.2)) - 1)
        (M.φ p.2)) := by
  have hpos := (F'.lo_cut (β p) (hF'.2 _).1).1
  rw [transportFam_n, transportFam_f hF' M hβ hη hβg hηg p hpos,
    transportFam_f hF' M hβ hη hβg hηg p (by omega), closedSupp hF',
    (F'.lo_cut _ (hF'.2 _).1).2, (F'.hi_cut _ (hF'.2 _).2).2]

omit [Fintype P] [DecidableEq P] in
lemma supp_eq_transportFam' (p : W × X) : F'.supp (η p) =
    Icc (((transportFam hF' M hβ hη hβg hηg).slice p.1).g (OrdReal.leastVertex (M.φ p.2)) 0
      (M.φ p.2))
      (((transportFam hF' M hβ hη hβg hηg).slice p.1).g (OrdReal.leastVertex (M.φ p.2))
        (((transportFam hF' M hβ hη hβg hηg).slice p.1).n (OrdReal.leastVertex (M.φ p.2)) - 1)
        (M.φ p.2)) := by
  have hpos := (F'.lo_cut (η p) (hF'.2 _).1).1
  have hk := ncut_eq_of_family (F' := F') hβg hηg p
  rw [transportFam_n, transportFam_g hF' M hβ hη hβg hηg p hpos,
    transportFam_g hF' M hβ hη hβg hηg p (by omega), ← hk, closedSupp hF',
    (F'.lo_cut _ (hF'.2 _).1).2, (F'.hi_cut _ (hF'.2 _).2).2]

/-- The transport maps fibres to fibres. -/
lemma transport_mem (p : W × X) {y : ℝ} (hy : y ∈ F'.supp (β p)) :
    transport hF' M hβ hη hβg hηg p y ∈ F'.supp (η p) := by
  rw [supp_eq_transportFam hF' M hβ hη hβg hηg] at hy
  rw [supp_eq_transportFam' hF' M hβ hη hβg hηg]
  exact Interp.CutPair.G_mem_Icc _ trivial rfl hy

/-- **The transport keeps heights.** -/
lemma height_transport (p : W × X) {y : ℝ} (hy : y ∈ F'.supp (β p)) :
    F'.height (η p) (transport hF' M hβ hη hβg hηg p y) = F'.height (β p) y := by
  set D := (transportFam hF' M hβ hη hβg hηg).slice p.1
  have hy' := hy
  rw [supp_eq_transportFam hF' M hβ hη hβg hηg] at hy'
  have hk := ncut_eq_of_family (F' := F') hβg hηg p
  refine (height_eq_of_cmp' hk.symm (fun i hi ↦ ?_) (fun i hi ↦ ?_)).symm
  · rw [← transportFam_f hF' M hβ hη hβg hηg p hi,
      ← transportFam_g hF' M hβ hη hβg hηg p (by rw [hk]; exact hi)]
    exact D.lt_iff_lt_G (Interp.CutFam.slice_gStrict _ _) trivial rfl hy'
      (by rw [transportFam_n]; exact hi)
  · rw [← transportFam_f hF' M hβ hη hβg hηg p hi,
      ← transportFam_g hF' M hβ hη hβg hηg p (by rw [hk]; exact hi)]
    exact D.eq_iff_eq_G (Interp.CutFam.slice_gStrict _ _) trivial rfl hy'
      (by rw [transportFam_n]; exact hi)

/-- **The transport is strictly monotone on fibres.** -/
lemma transport_strictMono (p : W × X) {y y' : ℝ} (hy : y ∈ F'.supp (β p))
    (hy' : y' ∈ F'.supp (β p)) (hlt : y < y') :
    transport hF' M hβ hη hβg hηg p y < transport hF' M hβ hη hβg hηg p y' := by
  rw [supp_eq_transportFam hF' M hβ hη hβg hηg] at hy hy'
  exact Interp.CutPair.strictMonoOn_G _ ((transportFam hF' M hβ hη hβg hηg).slice_gStrict p.1)
    trivial rfl hy hy' hlt

/-- **The transport is the identity where the two families agree** (DD Obs 4.93). -/
lemma transport_eq_self {w : W} (hw : ∀ x, β (w, x) = η (w, x)) (x : X) {y : ℝ}
    (hy : y ∈ F'.supp (β (w, x))) : transport hF' M hβ hη hβg hηg (w, x) y = y := by
  have hfg : ((transportFam hF' M hβ hη hβg hηg).slice w).f =
      ((transportFam hF' M hβ hη hβg hηg).slice w).g := by
    funext z j v
    change F'.extendCut _ j (β (w, M.φ.symm v)) = F'.extendCut _ j (η (w, M.φ.symm v))
    rw [hw]
  rw [supp_eq_transportFam hF' M hβ hη hβg hηg] at hy
  exact Interp.CutPair.G_eq_id _ hfg trivial hy

/-- **The transport is onto the target fibre.** -/
lemma exists_transport_eq (p : W × X) {y' : ℝ} (hy' : y' ∈ F'.supp (η p)) :
    ∃ y ∈ F'.supp (β p), transport hF' M hβ hη hβg hηg p y = y' := by
  rw [supp_eq_transportFam' hF' M hβ hη hβg hηg] at hy'
  obtain ⟨y, hy, he⟩ := ((transportFam hF' M hβ hη hβg hηg).slice p.1).exists_G_eq trivial
    (show M.φ p.2 ∈ dualCell (OrdReal.leastVertex (M.φ p.2)) from rfl) hy'
  exact ⟨y, by rw [supp_eq_transportFam hF' M hβ hη hβg hηg]; exact hy, he⟩

end Transport

section TransportHom

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} {F' : MeshFamily σ'}
  (hF' : F'.IsClosedBundle) {P : Type w} [PartialOrder P] [Fintype P] [DecidableEq P]
  (M : CellModel σ P) {W : Type w'} [TopologicalSpace W] [Nonempty W]
  {β η : W × B → B'} (hβ : Continuous β) (hη : Continuous η) {g : S → S'}
  (hβg : ∀ p, σ' (β p) = g (σ p.2)) (hηg : ∀ p, σ' (η p) = g (σ p.2))
  {f f' : W → StratMap σ σ'} (hf : ∀ w b, (f w).toFun b = β (w, b))
  (hf' : ∀ w b, (f' w).toFun b = η (w, b)) (d : ∀ w, Hom F F' (f w))

omit [TopologicalSpace W] [Nonempty W] in
include hf in
lemma mem_supp_of_family (w : W) (q : F.total) :
    ((d w).toFun q).1.2 ∈ F'.supp (β (w, q.1.1)) := by
  have h : ((d w).toFun q).1.2 ∈ F'.supp ((d w).toFun q).1.1 := ((d w).toFun q).2
  rw [(d w).fst, hf] at h
  exact h

/-- **The transport of a family of maps of 1-mesh families** into a closed bundle `F'`, from the
base maps `β (w, -)` to the base maps `η (w, -)` over the same map of strata. -/
def Hom.transport (w : W) : Hom F F' (f' w) where
  toFun q := ⟨(η (w, q.1.1),
      MeshFamily.transport hF' M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2),
    MeshFamily.transport_mem hF' M hβ hη hβg hηg (w, q.1.1) (mem_supp_of_family hf d w q)⟩
  continuous := by
    refine Continuous.subtype_mk ?_ _
    have hq : Continuous fun q : F.total ↦ q.1.1 := continuous_fst.comp continuous_subtypeVal
    exact (hη.comp (Continuous.prodMk_right w |>.comp hq)).prodMk
      ((MeshFamily.continuous_transport hF' M hβ hη hβg hηg).comp
        (((Continuous.prodMk_right w).comp hq).prodMk
          (continuous_snd.comp (continuous_subtypeVal.comp (d w).continuous))))
  lab := (d w).lab
  comm q := by
    rw [← (d w).comm]
    refine Prod.ext ?_ ?_
    · change σ' (η (w, q.1.1)) = σ' ((d w).toFun q).1.1
      rw [(d w).fst, hf, hβg, hηg]
    · change F'.height (η (w, q.1.1)) _ = F'.height ((d w).toFun q).1.1 ((d w).toFun q).1.2
      rw [MeshFamily.height_transport hF' M hβ hη hβg hηg (w, q.1.1) (mem_supp_of_family hf d w q),
        (d w).fst, hf]
  fst q := (hf' w q.1.1).symm
  mono p q hpq h := by
    change MeshFamily.transport hF' M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 ≤
      MeshFamily.transport hF' M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2
    rw [← hpq]
    have hp := mem_supp_of_family hf d w p
    have hq := mem_supp_of_family hf d w q
    rw [← hpq] at hq
    rcases ((d w).mono p q hpq h).lt_or_eq with hlt | heq
    · exact (MeshFamily.transport_strictMono hF' M hβ hη hβg hηg _ hp hq hlt).le
    · rw [heq]

lemma Hom.transport_apply (w : W) (q : F.total) :
    ((Hom.transport hF' M hβ hη hβg hηg hf hf' d w).toFun q).1 =
      (η (w, q.1.1), MeshFamily.transport hF' M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2) := rfl

/-- The transport keeps the strata of images. -/
lemma Hom.tot_transport (w : W) (q : F.total) :
    F'.tot ((Hom.transport hF' M hβ hη hβg hηg hf hf' d w).toFun q) = F'.tot ((d w).toFun q) := by
  rw [(Hom.transport hF' M hβ hη hβg hηg hf hf' d w).comm, (d w).comm]
  rfl

/-- **The transport is continuous in the parameter**, jointly. -/
lemma Hom.continuous_transport (hd : Continuous fun p : W × F.total ↦ (d p.1).toFun p.2) :
    Continuous fun p : W × F.total ↦
      (Hom.transport hF' M hβ hη hβg hηg hf hf' d p.1).toFun p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hq : Continuous fun p : W × F.total ↦ (p.1, p.2.1.1) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))
  exact (hη.comp hq).prodMk ((MeshFamily.continuous_transport hF' M hβ hη hβg hηg).comp
    (hq.prodMk (continuous_snd.comp (continuous_subtypeVal.comp hd))))

/-- **The transport changes nothing where the two families of base maps agree.** -/
lemma Hom.transport_eq {w : W} (hw : ∀ b, β (w, b) = η (w, b)) (q : F.total) :
    (Hom.transport hF' M hβ hη hβg hηg hf hf' d w).toFun q = (d w).toFun q := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change η (w, q.1.1) = ((d w).toFun q).1.1
    rw [(d w).fst, hf, hw]
  · exact MeshFamily.transport_eq_self hF' M hβ hη hβg hηg hw q.1.1 (mem_supp_of_family hf d w q)

/-- The transport of maps strictly increasing on fibres is strictly increasing on fibres. -/
lemma Hom.fibStrictMono_transport (hd : ∀ w, (d w).FibStrictMono) (w : W) :
    (Hom.transport hF' M hβ hη hβg hηg hf hf' d w).FibStrictMono := fun p q hpq h ↦ by
  change MeshFamily.transport hF' M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 <
    MeshFamily.transport hF' M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2
  rw [← hpq]
  have hp := mem_supp_of_family hf d w p
  have hq := mem_supp_of_family hf d w q
  rw [← hpq] at hq
  exact MeshFamily.transport_strictMono hF' M hβ hη hβg hηg _ hp hq (hd w p q hpq h)

/-- The transport of maps strictly increasing on the interval strata they do not collapse is
such a map. -/
lemma Hom.intvStrict_transport (hd : ∀ w, (d w).IntvStrict) (w : W) :
    (Hom.transport hF' M hβ hη hβg hηg hf hf' d w).IntvStrict := fun p q hpq ht hs h ↦ by
  rw [Hom.tot_transport] at hs
  change MeshFamily.transport hF' M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 <
    MeshFamily.transport hF' M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2
  rw [← hpq]
  have hp := mem_supp_of_family hf d w p
  have hq := mem_supp_of_family hf d w q
  rw [← hpq] at hq
  exact MeshFamily.transport_strictMono hF' M hβ hη hβg hηg _ hp hq (hd w p q hpq ht hs h)

/-- The transport of maps surjective on fibres is surjective on fibres. -/
lemma Hom.fibSurj_transport (hd : ∀ w, (d w).FibSurj) (w : W) :
    (Hom.transport hF' M hβ hη hβg hηg hf hf' d w).FibSurj := by
  intro b q hq
  rw [hf'] at hq
  have hy : q.1.2 ∈ F'.supp (η (w, b)) := by rw [← hq]; exact q.2
  obtain ⟨y, hy, he⟩ := MeshFamily.exists_transport_eq hF' M hβ hη hβg hηg (w, b) hy
  obtain ⟨p, hpb, hpq⟩ := hd w b ⟨(β (w, b), y), hy⟩ (hf w b).symm
  refine ⟨p, hpb, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change η (w, p.1.1) = q.1.1
    rw [hpb, hq]
  · change MeshFamily.transport hF' M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 = q.1.2
    rw [hpq, hpb]
    exact he

end TransportHom

end MeshFamily

/-! ### Lifting homotopies of base maps through mesh towers -/

namespace MeshTower

universe u v w w'

/-- The source tower has **cellular models of its bases**: of the base of the bottom stage, and of
the total space of every stage below the top. -/
def HasCells : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, σ, ⟨_, T⟩ => (∃ (P : Type w) (_ : PartialOrder P) (_ : Fintype P)
      (_ : DecidableEq P), Nonempty (CellModel σ P)) ∧ HasCells T

/-- A family of maps of mesh towers is **continuous** if at every stage the map of total spaces is
jointly continuous in the parameter and the point. -/
def Hom.IsContFam : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {X : Type w} → [TopologicalSpace X] →
    {f : X → StratMap σ σ'} → (∀ x, T.Hom T' (f x)) → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, _⟩, ⟨_, _⟩, X, _, _, h =>
    (Continuous fun p : X × F.total ↦ (Sigma.fst (h p.1)).toFun p.2) ∧
      Hom.IsContFam (fun x ↦ Sigma.snd (h x))

/-- Two maps of mesh towers **agree**, stage by stage (as `Hom.Eqv`, by projections). -/
def Hom.Agree : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → T.Hom T' f →
    T.Hom T' g → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, h, k =>
    (∀ z, (Sigma.fst h).toFun z = (Sigma.fst k).toFun z) ∧ Hom.Agree (Sigma.snd h) (Sigma.snd k)

/-- Every map of mesh towers agrees with itself. -/
theorem Hom.agree_refl : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → (h : T.Hom T' f) →
    h.Agree h
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨_, h⟩ => ⟨fun _ ↦ rfl, Hom.agree_refl h⟩

/-- Two maps of mesh towers send every point to the same stratum, stage by stage (as
`Hom.LabEq`, by projections). -/
def Hom.SameLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → T.Hom T' f →
    T.Hom T' g → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨F', _⟩, _, _, h, k =>
    (∀ z, F'.tot ((Sigma.fst h).toFun z) = F'.tot ((Sigma.fst k).toFun z)) ∧
      Hom.SameLab (Sigma.snd h) (Sigma.snd k)

/-- A map of mesh towers is **bijective on fibres** if at every stage its map of 1-mesh families
is strictly increasing and surjective on fibres. -/
def Hom.IsFibBij : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ =>
    c.FibStrictMono ∧ c.FibSurj ∧ Hom.IsFibBij h

/-- A map of mesh towers is **surjective on fibres** if at every stage its map of 1-mesh families
is. -/
def Hom.IsFibSurj : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ => c.FibSurj ∧ Hom.IsFibSurj h

/-- A map of mesh towers is **strictly increasing on the interval strata it does not collapse**
if at every stage its map of 1-mesh families is (`MeshFamily.Hom.IntvStrict`). -/
def Hom.IsIntvStrict : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨c, h⟩ => c.IntvStrict ∧ Hom.IsIntvStrict h

/-- **Lifting homotopies of base maps through closed mesh towers** (DD Prop 4.102, in families).
Let `h x` be a continuous family of maps of mesh towers over base maps `β (x, -)`, all sending
every point to the same stratum, and `Φ` a homotopy of families of base maps over the same map of
strata, from `β` to the constant family at `β (x₀, -)`. Then `h` lifts to a continuous family of
maps over `Φ`, from `h` to the constant family at `h x₀`, sending every point to the same stratum.

At each stage the map is transported along `Φ` from both ends (`MeshFamily.Hom.transport`), and
the two transports are combined fibrewise with the time as weight (`MeshFamily.Hom.mix`); the
upper stages are lifted along the resulting homotopy of their base maps.
**Based form**: on the points `x` of a set `Q` where `h x` agrees with `h x₀` and `Φ` is
constantly `β (x₀, -)`, the lift is constantly `h x₀` (both transports are the identity there, and
mixing equal maps changes nothing). **Bijectivity, surjectivity, interval strata**: if every
`h x` is bijective (surjective) on fibres, or strictly increasing on the interval strata it does not
collapse, so is every lift (the transports are, and mixing keeps these properties). -/
theorem exists_lift_rel : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.HasCells.{u, v, w} → T'.IsClosedTower →
    {X : Type w'} → [TopologicalSpace X] → (x₀ : X) → {f : X → StratMap σ σ'} →
    (β : X × B → B') → Continuous β → (∀ x b, (f x).toFun b = β (x, b)) → {g : S → S'} →
    (∀ p, σ' (β p) = g (σ p.2)) → (h : ∀ x, T.Hom T' (f x)) → Hom.IsContFam h →
    (∀ x, (h x).SameLab (h x₀)) → {f' : X × unitInterval → StratMap σ σ'} →
    (Φ : (X × unitInterval) × B → B') → Continuous Φ → (∀ p b, (f' p).toFun b = Φ (p, b)) →
    (∀ p, σ' (Φ p) = g (σ p.2)) → (∀ x b, Φ ((x, 0), b) = β (x, b)) →
    (∀ x b, Φ ((x, 1), b) = β (x₀, b)) →
    (Q : X → Prop) → (∀ x, Q x → (h x).Agree (h x₀)) →
    (∀ x, Q x → ∀ t b, Φ ((x, t), b) = β (x₀, b)) →
    ∃ H : ∀ p, T.Hom T' (f' p), Hom.IsContFam H ∧ (∀ p, (H p).SameLab (h x₀)) ∧
      (∀ x, (H (x, 0)).Agree (h x)) ∧ (∀ x, (H (x, 1)).Agree (h x₀)) ∧
      (∀ x, Q x → ∀ t, (H (x, t)).Agree (h x₀)) ∧
      ((∀ x, (h x).IsFibBij) → ∀ p, (H p).IsFibBij) ∧
      ((∀ x, (h x).IsFibSurj) → ∀ p, (H p).IsFibSurj) ∧
      ((∀ x, (h x).IsIntvStrict) → ∀ p, (H p).IsIntvStrict)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _ =>
    ⟨fun _ ↦ PUnit.unit, trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial,
      fun _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | _ + 1, B, _, _, _, B', _, _, _, ⟨F, T⟩, ⟨F', T'⟩, ⟨⟨P, _, _, _, ⟨M⟩⟩, hT⟩, ⟨hF', hT'⟩, X, _,
    x₀, f, β, hβ, hfβ, g, hβg, h, ⟨hc, hk⟩, hl, f', Φ, hΦ, hfΦ, hΦg, h0, h1, Q, hQh, hQΦ => by
    have : Nonempty (X × unitInterval) := ⟨(x₀, 0)⟩
    have hl1 : ∀ x q, F'.tot ((Sigma.fst (h x)).toFun q) = F'.tot ((Sigma.fst (h x₀)).toFun q) :=
      fun x ↦ (hl x).1
    -- the transports from both ends
    have hβ' : Continuous fun p : (X × unitInterval) × B ↦ β (p.1.1, p.2) :=
      hβ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hβ'' : Continuous fun p : (X × unitInterval) × B ↦ β (x₀, p.2) :=
      hβ.comp (continuous_const.prodMk continuous_snd)
    set c' := MeshFamily.Hom.transport hF' M hβ' hΦ (fun p ↦ hβg (p.1.1, p.2)) hΦg
      (f := fun w ↦ f w.1) (fun w b ↦ hfβ w.1 b) hfΦ (fun w ↦ Sigma.fst (h w.1))
    set c'' := MeshFamily.Hom.transport hF' M hβ'' hΦ (fun p ↦ hβg (x₀, p.2)) hΦg
      (f := fun _ ↦ f x₀) (fun _ b ↦ hfβ x₀ b) hfΦ (fun _ ↦ Sigma.fst (h x₀))
    have hlab : ∀ w q, F'.tot ((c' w).toFun q) = F'.tot ((c'' w).toFun q) := by
      intro w q
      rw [MeshFamily.Hom.tot_transport, MeshFamily.Hom.tot_transport]
      exact hl1 w.1 q
    -- their fibrewise combination
    set c : ∀ w, MeshFamily.Hom F F' (f' w) := fun w ↦ (c' w).mix (c'' w) (hlab w) w.2
    have hc' : Continuous fun p : (X × unitInterval) × F.total ↦ (c' p.1).toFun p.2 :=
      MeshFamily.Hom.continuous_transport _ _ _ _ _ _ _ _ _
        (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    have hc'' : Continuous fun p : (X × unitInterval) × F.total ↦ (c'' p.1).toFun p.2 :=
      MeshFamily.Hom.continuous_transport _ _ _ _ _ _ _ _ _
        ((Sigma.fst (h x₀)).continuous.comp continuous_snd)
    have hcc : Continuous fun p : (X × unitInterval) × F.total ↦ (c p.1).toFun p.2 := by
      refine Continuous.subtype_mk ?_ _
      have e₁ : Continuous fun p : (X × unitInterval) × F.total ↦
          (((c' p.1).toFun p.2 : F'.total) : B' × ℝ) := continuous_subtypeVal.comp hc'
      have e₂ : Continuous fun p : (X × unitInterval) × F.total ↦
          (((c'' p.1).toFun p.2 : F'.total) : B' × ℝ) := continuous_subtypeVal.comp hc''
      have ht : Continuous fun p : (X × unitInterval) × F.total ↦ ((p.1.2 : unitInterval) : ℝ) :=
        continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
      exact (continuous_fst.comp e₁).prodMk (((continuous_const.sub ht).mul
        (continuous_snd.comp e₁)).add (ht.mul (continuous_snd.comp e₂)))
    have hc0 : ∀ x q, (c (x, 0)).toFun q = (Sigma.fst (h x)).toFun q := by
      intro x q
      change ((c' (x, 0)).mix (c'' (x, 0)) (hlab (x, 0)) 0).toFun q = _
      rw [MeshFamily.Hom.mix_zero]
      exact MeshFamily.Hom.transport_eq _ _ _ _ _ _ _ _ _ (fun b ↦ (h0 x b).symm) q
    have hc1 : ∀ x q, (c (x, 1)).toFun q = (Sigma.fst (h x₀)).toFun q := by
      intro x q
      change ((c' (x, 1)).mix (c'' (x, 1)) (hlab (x, 1)) 1).toFun q = _
      rw [MeshFamily.Hom.mix_one]
      exact MeshFamily.Hom.transport_eq _ _ _ _ _ _ _ _ _ (fun b ↦ (h1 x b).symm) q
    have htot : ∀ w q, F'.tot ((c w).toFun q) = F'.tot ((Sigma.fst (h x₀)).toFun q) := by
      intro w q
      change F'.tot (((c' w).mix (c'' w) (hlab w) w.2).toFun q) = _
      rw [MeshFamily.Hom.tot_mix, MeshFamily.Hom.tot_transport]
      exact hl1 w.1 q
    have hQc : ∀ x, Q x → ∀ t q, (c (x, t)).toFun q = (Sigma.fst (h x₀)).toFun q := by
      intro x hx t q
      have e₂ : (c'' (x, t)).toFun q = (Sigma.fst (h x₀)).toFun q :=
        MeshFamily.Hom.transport_eq _ _ _ _ _ _ _ _ _ (fun b ↦ (hQΦ x hx t b).symm) q
      have e₁' : (c' (x, t)).toFun q = (Sigma.fst (h x)).toFun q :=
        MeshFamily.Hom.transport_eq (w := (x, t)) _ _ _ _ _ _ _ _ _
          (fun b ↦ ((h0 x b).symm.trans (hQΦ x hx 0 b)).trans (hQΦ x hx t b).symm) q
      have e₁ : (c' (x, t)).toFun q = (c'' (x, t)).toFun q :=
        (e₁'.trans ((hQh x hx).1 q)).trans e₂.symm
      change ((c' (x, t)).mix (c'' (x, t)) (hlab (x, t)) t).toFun q = _
      rw [MeshFamily.Hom.mix_of_eq _ _ _ _ e₁, e₂]
    -- the upper stages, over the homotopy `c` of their base maps
    obtain ⟨K, hK, hKl, hK0, hK1, hKQ, hKB, hKS, hKI⟩ := exists_lift_rel hT hT' x₀
      (f := fun x ↦ (Sigma.fst (h x)).toStratMap) (fun p ↦ (Sigma.fst (h p.1)).toFun p.2) hc
      (fun _ _ ↦ rfl) (g := (Sigma.fst (h x₀)).lab)
      (fun p ↦ by rw [hl1]; exact (Sigma.fst (h x₀)).comm p.2) (fun x ↦ Sigma.snd (h x)) hk
      (fun x ↦ (hl x).2) (f' := fun p ↦ (c p).toStratMap) (fun p ↦ (c p.1).toFun p.2) hcc
      (fun _ _ ↦ rfl) (fun p ↦ by rw [htot]; exact (Sigma.fst (h x₀)).comm p.2)
      hc0 hc1 Q (fun x hx ↦ (hQh x hx).2) hQc
    -- surjectivity and bijectivity on fibres are kept
    have hcs : (∀ x, (Sigma.fst (h x)).FibSurj) → ∀ w, (c w).FibSurj := fun hb w ↦
      MeshFamily.Hom.FibSurj.mix
        (MeshFamily.Hom.fibSurj_transport _ _ _ _ _ _ _ _ _ (fun w ↦ hb w.1) w)
        (MeshFamily.Hom.fibSurj_transport _ _ _ _ _ _ _ _ _ (fun _ ↦ hb x₀) w) (hlab w) w.2
    have hcm : (∀ x, (Sigma.fst (h x)).FibStrictMono) → ∀ w, (c w).FibStrictMono := fun hb w ↦
      (MeshFamily.Hom.fibStrictMono_transport _ _ _ _ _ _ _ _ _ (fun w ↦ hb w.1) w).mix
        (MeshFamily.Hom.fibStrictMono_transport _ _ _ _ _ _ _ _ _ (fun _ ↦ hb x₀) w) (hlab w) w.2
    have hci : (∀ x, (Sigma.fst (h x)).IntvStrict) → ∀ w, (c w).IntvStrict := fun hb w ↦
      (MeshFamily.Hom.intvStrict_transport _ _ _ _ _ _ _ _ _ (fun w ↦ hb w.1) w).mix
        (MeshFamily.Hom.intvStrict_transport _ _ _ _ _ _ _ _ _ (fun _ ↦ hb x₀) w) (hlab w) w.2
    exact ⟨fun p ↦ ⟨c p, K p⟩, ⟨hcc, hK⟩, fun p ↦ ⟨htot p, hKl p⟩, fun x ↦ ⟨hc0 x, hK0 x⟩,
      fun x ↦ ⟨hc1 x, hK1 x⟩, fun x hx t ↦ ⟨hQc x hx t, hKQ x hx t⟩,
      fun hb p ↦ ⟨hcm (fun x ↦ (hb x).1) p, hcs (fun x ↦ (hb x).2.1) p,
        hKB (fun x ↦ (hb x).2.2) p⟩,
      fun hb p ↦ ⟨hcs (fun x ↦ (hb x).1) p, hKS (fun x ↦ (hb x).2) p⟩,
      fun hb p ↦ ⟨hci (fun x ↦ (hb x).1) p, hKI (fun x ↦ (hb x).2) p⟩⟩

/-- `exists_lift_rel` without the based part. -/
theorem exists_lift {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} {T : MeshTower n σ}
    {T' : MeshTower n σ'} (hC : T.HasCells.{u, v, w}) (hT' : T'.IsClosedTower)
    {X : Type w'} [TopologicalSpace X] (x₀ : X) {f : X → StratMap σ σ'} (β : X × B → B')
    (hβ : Continuous β) (hfβ : ∀ x b, (f x).toFun b = β (x, b)) {g : S → S'}
    (hβg : ∀ p, σ' (β p) = g (σ p.2)) (h : ∀ x, T.Hom T' (f x)) (hh : Hom.IsContFam h)
    (hl : ∀ x, (h x).SameLab (h x₀)) {f' : X × unitInterval → StratMap σ σ'}
    (Φ : (X × unitInterval) × B → B') (hΦ : Continuous Φ) (hfΦ : ∀ p b, (f' p).toFun b = Φ (p, b))
    (hΦg : ∀ p, σ' (Φ p) = g (σ p.2)) (h0 : ∀ x b, Φ ((x, 0), b) = β (x, b))
    (h1 : ∀ x b, Φ ((x, 1), b) = β (x₀, b)) :
    ∃ H : ∀ p, T.Hom T' (f' p), Hom.IsContFam H ∧ (∀ p, (H p).SameLab (h x₀)) ∧
      (∀ x, (H (x, 0)).Agree (h x)) ∧ ∀ x, (H (x, 1)).Agree (h x₀) := by
  obtain ⟨H, a, b, c, d, -⟩ := exists_lift_rel hC hT' x₀ β hβ hfβ hβg h hh hl Φ hΦ hfΦ hΦg h0 h1
    (fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
  exact ⟨H, a, b, c, d⟩

end MeshTower

end FCT.Mesh
