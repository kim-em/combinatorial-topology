module

public import FCT.ManifoldDiagram.CompletionLift
public import FCT.ManifoldDiagram.ConeInvariance
public import FCT.ManifoldDiagram.CornerRebase
public import FCT.ManifoldDiagram.RealExamples
public import FCT.ManifoldDiagram.TorusTangleTruss

/-!
# Completions of open combinatorial manifold diagrams are compact

MD Obs. 2.2.24 (2) (arXiv:2208.13758): the cubical compactification of an open combinatorial
manifold diagram is a compact combinatorial manifold diagram, over any base.  More precisely, the
completion `Ā` of a fibrewise-open tower `A` is compact combinatorially conical at every cell `z`
at whose retraction `x = retr z` the tower `A` is combinatorially conical; so the closed normal
form `LSTower.closedNF A` of an open combinatorial manifold diagram is a compact combinatorial
manifold diagram (MD Defn. 2.2.16).

* `STower.eq_completion_incl_of_retr_eq`: a cell of the completion of a fibrewise-open tower that
  retracts to a cell singular at every level is that old cell (new ends retract to regular cells).
* `STower.eq_of_proj_eq_of_pullMap_eq`, `STower.proj_shift`, `STower.isFibOpen_unit`.
* `LSTower.exists_isIso_cons_pull_pullMap`: the exchange of bottom bundles of
  `exists_isIso_cons_pull`, with its effect on the pulled-back cells.
* `LSTower.isCompactCombConicalAt_cplCons_unit`: the completed open level `𝕋̄ ⊳ r^* Ā` (the form
  in which `exists_isIso_completion_cons` returns the completion of `𝕋 × A`) is compact
  combinatorially conical over every cell of `Ā` where `Ā` is.
* `LSTower.isCompactCombConicalAt_completion_cons_unit_of_retr`,
  **`LSTower.isCompactCombConicalAt_completion_shift_of_retr`**: in the completion of `𝕋 × A`
  (of `𝕋ᵏ × U`), compact conicality at the cells retracting to a given cell `t` follows from
  compact conicality of `Ā` (of `Ū`) at the cells retracting to `t`.
* **`LSTower.isCompactCombConicalAt_completion_of_ownBelow`**: if `t` is singular at every level
  and alone in its stratum among the cells below it, the only cell retracting to `t` is the old
  cell `t`, where the cone criterion holds.
* Open cubes: `isCompactCombConicalAt_completion_unitL_of_retr` (at the cells over a base point
  alone in its stratum below), and **`isCompactCombConicalAt_completion_unitL_iff`**: the
  completion of `𝕋ᵏ` labelled by `K` is compact combinatorially conical everywhere iff
  `IsLocallyOwnLabel K` (no base point shares its label with a point below it), automatic over a
  point; `not_forall_isCompactCombConicalAt_completion_unitL_const` is a counterexample over the
  chain `false < true`.
* **`LSTower.IsCubeCone.isCompactCombConicalAt_completion_of_retr`**: the completion of a cube
  cone is compact combinatorially conical at the cells over its top cell.  No conicality of the
  completed cone `Ū` elsewhere is needed (compare `IsCubeCone.isCompactCombConicalAt_completion`).
  **`IsCubeCone.isCompactCombConicalAt_completion_pull`**: the same for the pullback along a map
  `G : B → B'` that is injective below `b₀` on the fibre of `G b₀`, at the cells over `b₀`.
* **`LSTower.IsCombConicalAt.isCompactCombConicalAt_completion`**: if `A` is combinatorially
  conical at `retr z`, then `Ā` is compact combinatorially conical at `z`.  The normal form of the
  stratified neighbourhood of `x = retr z` is a cube cone over `Iic b`, `b = proj x`; it is pulled
  back to `B` along the retraction `B → Iic b` sending every point outside `Iic b` to `b`, and the
  local brace coarsening is lifted to the completions
  (`LSTower.exists_isCompactCombConicalAt_completion_of_lift`).
* **`LSTower.IsCombMDiag.isCompactCombMDiag_closedNF`** (MD Obs. 2.2.24 (2)),
  `isCompactCombMDiag_closedNF_iff`, and the realization
  `IsCombMDiag.compactFramedConicalAt_real_closedNF` (MD Thm. 2.3.8, over a point).
* Examples (in `FCT.Truss.Torus`): the closed normal forms of the planar cap and cup with the apex
  as its own stratum, and of the torus movie refined by its transversal strata, are compact
  combinatorial manifold diagrams, and their realizations are compact framed conical everywhere.
  Compare the Boolean versions in `CompactExamples`, which are not.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

universe u u₁ v₁

namespace STower

variable {B : PartOrd.{u}}

/-- **Cells retracting to a cell singular at every level are old**: in the completion of a
fibrewise-open tower, a new end retracts to a frame-first or frame-last element of an open fibre,
which is regular. -/
theorem eq_completion_incl_of_retr_eq : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F),
    T.IsFibOpen → ∀ (t : F), (∀ i, T.dimSig t i = 0) →
      ∀ z, T.completion.retr z = t → z = T.completion.incl t
  | 0, _, base, _, _, _, _, hz => hz
  | _ + 1, _, snoc T p, hT, t, h0, z, hz => by
    obtain ⟨hT, hO⟩ := hT
    have hd : p.dim t = 0 := by simpa using h0 (Fin.last _)
    have hl : ∀ i, T.dimSig (p.proj t) i = 0 := fun i => by simpa using h0 i.castSucc
    obtain ⟨⟨c, pt⟩, hv⟩ := z
    cases pt with
    | lft =>
      have h1 := Bundle.dim_of_isFirst hO (Bundle.stageRetr_isFirst T.completion.retr
        (z := ⟨(c, .lft), hv⟩) rfl)
      change p.stageRetr T.completion.retr ⟨(c, .lft), hv⟩ = t at hz
      rw [hz, hd] at h1
      exact absurd h1 (by decide)
    | old g =>
      change g.1.1 = c at hv
      subst hv
      obtain ⟨⟨c, e⟩, hg⟩ := g
      change e = t at hz
      subst hz
      have := eq_completion_incl_of_retr_eq T hT _ hl c hg
      subst this
      rfl
    | rgt =>
      have h1 := Bundle.dim_of_isLast hO (Bundle.stageRetr_isLast T.completion.retr
        (z := ⟨(c, .rgt), hv⟩) rfl)
      change p.stageRetr T.completion.retr ⟨(c, .rgt), hv⟩ = t at hz
      rw [hz, hd] at h1
      exact absurd h1 (by decide)

/-- **Cells of a pullback are determined by their base point and their image.** -/
theorem eq_of_proj_eq_of_pullMap_eq : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F)
    {E' : PartOrd.{u}} (G : E' →o E) (z w : pullTop U G),
    (U.pull G).proj z = (U.pull G).proj w → pullMap U G z = pullMap U G w → z = w
  | 0, _, _, base, _, _, _, _, h, _ => h
  | _ + 1, _, _, snoc U q, _, G, z, w, h, h' => by
    change z.1.2 = w.1.2 at h'
    have h1 : z.1.1 = w.1.1 := eq_of_proj_eq_of_pullMap_eq U G _ _ h (by
      rw [z.2, w.2, h'])
    exact Subtype.ext (Prod.ext h1 h')

/-- Shifting does not change the projection to the base. -/
theorem proj_shift {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) :
    (k : ℕ) → (T.shift k).proj = T.proj
  | 0 => rfl
  | k + 1 => by
    change (STower.cons (Bundle.unit B) (T.shift k)).proj = _
    rw [proj_cons, proj_shift T k]
    rfl

end STower

namespace LSTower

section Exchange

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {n : ℕ}

/-- **Exchanging coarsenable bottom bundles under a pulled-back tower**, keeping track of the
cells: the isomorphism `(A.pull p.proj).cons p ≅ (A.pull p'.proj).cons p'` of
`exists_isIso_cons_pull` does not change the image of a cell in `A`. -/
theorem exists_isIso_cons_pull_pullMap {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'}
    (c : Bundle.Hom p p') (hc : c.IsCoarsening) (c' : Bundle.Hom p' p) (hc' : c'.IsCoarsening)
    (A : LSTower B n C) :
    ∃ g : Coarsening ((A.pull p.proj).cons p) ((A.pull p'.proj).cons p'), g.IsIso ∧
      ∀ y, STower.pullMap A.tower p'.proj (g.toFun y) = STower.pullMap A.tower p.proj y := by
  have hm : p'.proj.comp c.toFun = p.proj.comp OrderHom.id :=
    OrderHom.ext _ _ (funext c.proj_toFun)
  obtain ⟨f, hf, he⟩ := ((STower.isCoarseningOver_id_iff.2
    (Coarsening.id (A.pull p.proj)).isCoarsening).comp
    (STower.isCoarseningOver_pullMap A.tower p.proj)).lift p'.proj c.toFun hm
  let g : Coarsening ((A.pull p.proj).cons p) ((A.pull p'.proj).cons p') :=
    ⟨f, STower.isCoarsening_cons_iff.2 ⟨c, hc, hf⟩, (comp_label_eq
      (F₁ := f.monotone.functor ⋙ (STower.pullMap A.tower p'.proj).monotone.functor)
      (F₂ := (Coarsening.id (A.pull p.proj)).toFun.monotone.functor ⋙
        (STower.pullMap A.tower p.proj).monotone.functor)
      (fun x => DFunLike.congr_fun he x) A.label).trans (Coarsening.id (A.pull p.proj)).label⟩
  obtain ⟨d⟩ := nonempty_coarsening_pull_cons c' hc' (Coarsening.id (A.pull p.proj))
  exact ⟨g, Coarsening.isIso_of_comp_eq_id (d := d) (Coarsening.eq_id _),
    fun y => DFunLike.congr_fun he y⟩

end Exchange

variable {B : PartOrd.{0}} {m n : ℕ} {P : Type u₁} [PartialOrder P]

/-- **The completed open level, pointwise**: `𝕋̄ ⊳ r^* Ā` (with `r` the retraction of the
completed unit bundle) is compact combinatorially conical at a cell over a cell of `Ā` where `Ā`
is.  It is `𝕋̄ × Ā` (`isCompactCombConicalAt_closedCons`), by an isomorphism over `Ā`. -/
theorem isCompactCombConicalAt_cplCons_unit (A : LSTower B m P)
    (y : (A.cplCons (Bundle.unit B)).top)
    (h : A.completion.IsCompactCombConicalAt (STower.pullMap A.tower.completion.tower
      (E' := PartOrd.of (Bundle.unit B).CplTot) (Bundle.unit B).cplRetr y)) :
    (A.cplCons (Bundle.unit B)).IsCompactCombConicalAt y := by
  have hr : ((Bundle.unit B).cplRetr : PartOrd.of (Bundle.unit B).CplTot →o B) =
      (Bundle.unit B).cpl.proj := OrderHom.ext _ _ (funext (Bundle.unit B).proj_cplRetr)
  suffices H : ∀ G : PartOrd.of (Bundle.unit B).CplTot →o B, G = (Bundle.unit B).cpl.proj →
      ∀ y : ((A.completion.pull G).cons (E := PartOrd.of (Bundle.unit B).CplTot)
        (Bundle.unit B).cpl).top,
      A.completion.IsCompactCombConicalAt (STower.pullMap A.completion.tower G y) →
        ((A.completion.pull G).cons (E := PartOrd.of (Bundle.unit B).CplTot)
          (Bundle.unit B).cpl).IsCompactCombConicalAt y from H _ hr y h
  rintro G rfl y hy
  obtain ⟨g, hg, hgp⟩ := exists_isIso_cons_pull_pullMap (E := PartOrd.of (Bundle.unit B).CplTot)
    (E' := closedTot B) Bundle.unitCplHom
    Bundle.isCoarsening_unitCplHom Bundle.closedToUnitHom Bundle.isCoarsening_closedToUnitHom
    A.completion
  refine (hg.isEP.isCompactCombConicalAt_iff y).1 ?_
  refine isCompactCombConicalAt_closedCons A.completion (g.toFun y) ?_
  have e : STower.pullMap A.completion.tower (closedProj B) (g.toFun y) =
      STower.pullMap A.completion.tower (E' := PartOrd.of (Bundle.unit B).CplTot)
        (Bundle.unit B).cpl.proj y := hgp y
  rw [e]
  exact hy

/-- **Completed open unit levels, over a cell**: if the completion of `A` is compact
combinatorially conical at every cell retracting to `t`, so is the completion of `𝕋 × A`.  The
completion of `𝕋 × A` is `𝕋̄ ⊳ r^* Ā` compatibly with the retractions
(`exists_isIso_completion_cons`). -/
theorem isCompactCombConicalAt_completion_cons_unit_of_retr (A : LSTower B m P) (t : A.top)
    (hA : ∀ w, A.tower.completion.retr w = t → A.completion.IsCompactCombConicalAt w)
    (w : (A.cons (Bundle.unit B)).completion.top)
    (hw : (A.cons (Bundle.unit B)).tower.completion.retr w = t) :
    (A.cons (Bundle.unit B)).completion.IsCompactCombConicalAt w := by
  obtain ⟨c, hc, -, hr⟩ := exists_isIso_completion_cons (Bundle.unit B) A
  refine (hc.isCompactCombConicalAt_iff w).1 ?_
  exact isCompactCombConicalAt_cplCons_unit _ _ (hA _ ((hr w).trans hw))

/-- **Completed shifts, over a cell**: if the completion of `U` is compact combinatorially conical
at every cell retracting to `t`, so is the completion of `𝕋ᵏ × U`. -/
theorem isCompactCombConicalAt_completion_shift_of_retr (U : LSTower B (m + 1) P) (t : U.top)
    (hU : ∀ w, U.tower.completion.retr w = t → U.completion.IsCompactCombConicalAt w) :
    (k : ℕ) → ∀ w, (U.shift k).tower.completion.retr w = t →
      (U.shift k).completion.IsCompactCombConicalAt w
  | 0, w, hw => hU w hw
  | k + 1, w, hw => isCompactCombConicalAt_completion_cons_unit_of_retr (U.shift k) t
      (isCompactCombConicalAt_completion_shift_of_retr U t hU k) w hw

/-- **The completion is compact combinatorially conical at a cone cell**: if `t` is singular at
every level and alone in its stratum among the cells below it, the only cell of the completion
retracting to `t` is the old cell `t`, where the cone criterion holds.  This covers the cone
point of a stratified open cone and, at height `0`, a base point alone in its stratum below. -/
theorem isCompactCombConicalAt_completion_of_ownBelow (U : LSTower B n P)
    (hO : U.tower.IsFibOpen) {t : U.top} (h0 : ∀ i, U.tower.dimSig t i = 0)
    (ho : ∀ y, y ≤ t → U.label.obj y = U.label.obj t → y = t) (w : U.completion.top)
    (hw : U.tower.completion.retr w = t) :
    U.completion.IsCompactCombConicalAt w := by
  have e := STower.eq_completion_incl_of_retr_eq U.tower hO t h0 w hw
  subst e
  refine (isCompactCombConicalAt_completion_iff hO t).2 ((U.isCombConicalAt_iff hO t).2 ?_)
  refine (U.coneCrit_iff_of_isOwnStratum hO t ho).2 ?_
  rw [show U.tower.dimSig t = fun _ => 0 from funext h0]
  exact Torus.isTransversal_zero

/-- The unit tower lies over the base by the identity. -/
lemma unitL_proj_apply {C : Type*} [Category C] (K : B ⥤ C) (k : ℕ) (w : (unitL B k K).top) :
    (unitL B k K).tower.proj w = w := by
  change (STower.unit B k).proj w = w
  rw [STower.proj_unit]
  rfl

/-- `𝕋ᵏ⁺¹ = 𝕋 × 𝕋ᵏ` as labelled towers. -/
lemma unitL_succ {C : Type*} [Category C] (K : B ⥤ C) (k : ℕ) :
    unitL B (k + 1) K = (unitL B k K).cons (Bundle.unit B) := by
  change (⟨B, STower.unit B (k + 1), K⟩ : LSTower B (k + 1) C) =
    ⟨B, STower.cons (Bundle.unit B) (STower.unit B k), K⟩
  rw [STower.cons_unit_unit_univ]

private theorem isCompactCombConicalAt_completion_unitL_aux (K : B ⥤ P) (b : B)
    (hK : ∀ a, a ≤ b → K.obj a = K.obj b → a = b) :
    (k : ℕ) → ∀ X : LSTower B k P, X = unitL B k K → ∀ t : X.top, X.tower.proj t = b →
      ∀ w, X.tower.completion.retr w = t → X.completion.IsCompactCombConicalAt w
  | 0, X, hX, t, ht, w, hw => by
    subst hX
    change t = b at ht
    subst ht
    exact isCompactCombConicalAt_completion_of_ownBelow (unitL B 0 K) trivial (fun i => i.elim0)
      (fun a ha hKa => hK a ha hKa) w hw
  | k + 1, X, hX, t, ht, w, hw => by
    obtain rfl : X = (unitL B k K).cons (Bundle.unit B) := hX.trans (unitL_succ K k)
    have ht' : (unitL B k K).tower.proj t = b := by
      change (STower.cons (Bundle.unit B) (unitL B k K).tower).proj t = b at ht
      rw [STower.proj_cons] at ht
      exact ht
    exact isCompactCombConicalAt_completion_cons_unit_of_retr (unitL B k K) t
      (isCompactCombConicalAt_completion_unitL_aux K b hK k _ rfl t ht') w hw

/-- **Completed open cubes over a cell**: the completion of `𝕋ᵏ` labelled by `K` is compact
combinatorially conical at every cell retracting to a base point `b` that is alone in its
stratum among the points below it. -/
theorem isCompactCombConicalAt_completion_unitL_of_retr (K : B ⥤ P) {b : B}
    (hK : ∀ a, a ≤ b → K.obj a = K.obj b → a = b) (k : ℕ) (w : (unitL B k K).completion.top)
    (hw : (unitL B k K).tower.completion.retr w = b) :
    (unitL B k K).completion.IsCompactCombConicalAt w :=
  isCompactCombConicalAt_completion_unitL_aux K b hK k _ rfl b (unitL_proj_apply K k b) w hw

/-- **Labels separating each base point from the points below it**: no point shares its label
with a point strictly below it.  Over a point this always holds
(`isLocallyOwnLabel_of_subsingleton`). -/
def IsLocallyOwnLabel {C : Type*} [Category C] (K : B ⥤ C) : Prop :=
  ∀ b a, a ≤ b → K.obj a = K.obj b → a = b

lemma isLocallyOwnLabel_of_subsingleton {C : Type*} [Category C] [Subsingleton B] (K : B ⥤ C) :
    IsLocallyOwnLabel K :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- **Completed open cubes over any base** (the cube-cone side of MD arXiv:2208.13758,
Obs. 2.2.24 (2), over a general base): the completion of `𝕋ᵏ` labelled by `K` is compact
combinatorially conical everywhere if `K` separates each base point from the points below it.
Over a point this is `isCompactCombConicalAt_completion_unitL`; conversely the hypothesis is
needed (`isLocallyOwnLabel_of_isCompactCombConicalAt_completion_unitL`). -/
theorem isCompactCombConicalAt_completion_unitL_of_isLocallyOwnLabel {K : B ⥤ P}
    (hK : IsLocallyOwnLabel K) (k : ℕ) (w : (unitL B k K).completion.top) :
    (unitL B k K).completion.IsCompactCombConicalAt w :=
  isCompactCombConicalAt_completion_unitL_of_retr K (hK _) k w rfl

/-- Unit towers are fibrewise open. -/
theorem _root_.FCT.Truss.STower.isFibOpen_unit : (k : ℕ) → (STower.unit B k).IsFibOpen
  | 0 => trivial
  | k + 1 => ⟨STower.isFibOpen_unit k, fun x a ha =>
      absurd ((Bundle.unitFibre_dim B x a).symm.trans ha) (by decide)⟩

/-- **The hypothesis on the labels is needed**: if the completion of `𝕋ᵏ` labelled by `K` is
compact combinatorially conical at the old cell over `b`, then no point below `b` shares its label.
Otherwise the stratified neighbourhood of `b` has a regular top cell sharing its component with a
lower one, which is neither a point cone (`k = n`) nor a cube times a cone with singular top. -/
theorem eq_of_isCompactCombConicalAt_completion_unitL {K : B ⥤ P} {k : ℕ} {b : B}
    (h : (unitL B k K).completion.IsCompactCombConicalAt
      ((unitL B k K).tower.completion.incl b)) {a : B} (hab : a ≤ b) (hK : K.obj a = K.obj b) :
    a = b := by
  have hc : (unitL B k K).IsCombConicalAt b :=
    (isCompactCombConicalAt_completion_iff (A := unitL B k K) (STower.isFibOpen_unit k) b).1 h
  let L := (unitL B k K).localBraceOver b _ rfl
  let R := L.ccs.nf
  let ea : PartOrd.of (Set.Iic b) := ⟨a, hab⟩
  let eb : PartOrd.of (Set.Iic b) := ⟨b, le_rfl⟩
  have hlab : R.tgt.label.obj (R.map.toFun ea) = R.tgt.label.obj (R.map.toFun eb) :=
    (label_obj_eq R.map ea).trans ((Comp.mk_eq_mk_of_le (g := L.labelHom)
      (show ea ≤ eb from hab) hK).trans (label_obj_eq R.map eb).symm)
  have htop : IsTop (R.map.toFun eb) := R.map.isTop_map (t := eb) fun e => e.2
  have hproj : ∀ e : PartOrd.of (Set.Iic b), (R.tgt.tower.proj (R.map.toFun e)).1 = e.1 :=
    fun e => by
      rw [R.map.isCoarsening.proj_eq e]
      exact (STower.localBraceOver_proj_val _ b _ rfl e).trans (unitL_proj_apply K k e.1)
  rcases hc with ⟨K', ⟨t', ht', hK'⟩, c, -⟩ | ⟨m, j, hmj, U, ⟨-, t, ht, h0, -⟩, c, -⟩
  · have hpc : ∀ e, (c.toFun (R.map.toFun e)).1 = e.1 := fun e =>
      (congrArg Subtype.val ((unitL_proj_apply K' k _).symm.trans
        (c.isCoarsening.proj_eq _))).trans (hproj e)
    have hb : c.toFun (R.map.toFun eb) = t' := le_antisymm (ht' _) (c.isTop_map htop t')
    have ha : c.toFun (R.map.toFun ea) = t' := hK' _
      ((label_obj_eq c (R.map.toFun ea)).trans (hlab.trans
        ((label_obj_eq c (R.map.toFun eb)).symm.trans (congrArg K'.obj hb))))
    exact (hpc ea).symm.trans ((congrArg Subtype.val (ha.trans hb.symm)).trans (hpc eb))
  · subst hmj
    have hb : c.toFun (R.map.toFun eb) = t := le_antisymm (ht _) (c.isTop_map htop t)
    have hL : L.ccs.tower.dimSig eb = fun _ => 1 :=
      (STower.dimSig_localBraceOver (unitL B _ K).tower b _ rfl eb).trans
        (STower.dimSig_unit _ b)
    have h2 := (R.map.dimSig_le eb).trans (c.dimSig_le (R.map.toFun eb))
    have h3 : (1 : Fin 2) ≤ (U.tower.shift j).dimSig t ⟨j + (0 : Fin (m + 1)), by omega⟩ := by
      have := h2 ⟨j + (0 : Fin (m + 1)), by omega⟩
      rw [hL, hb] at this
      exact this
    rw [STower.dimSig_shift_add U.tower j t 0, h0 0] at h3
    exact absurd h3 (by decide)

/-- **The hypothesis on the labels is needed** for completed open cubes to be compact
combinatorially conical everywhere. -/
theorem isLocallyOwnLabel_of_isCompactCombConicalAt_completion_unitL {K : B ⥤ P} {k : ℕ}
    (h : ∀ w, (unitL B k K).completion.IsCompactCombConicalAt w) : IsLocallyOwnLabel K :=
  fun _ _ hab hK => eq_of_isCompactCombConicalAt_completion_unitL (h _) hab hK

/-- **Completed open cubes over any base** (the cube-cone side of MD arXiv:2208.13758,
Obs. 2.2.24 (2)): the completion of `𝕋ᵏ` labelled by `K` is compact combinatorially conical
everywhere iff no base point shares its label with a point below it. -/
theorem isCompactCombConicalAt_completion_unitL_iff {K : B ⥤ P} {k : ℕ} :
    (∀ w, (unitL B k K).completion.IsCompactCombConicalAt w) ↔ IsLocallyOwnLabel K :=
  ⟨isLocallyOwnLabel_of_isCompactCombConicalAt_completion_unitL,
    isCompactCombConicalAt_completion_unitL_of_isLocallyOwnLabel (k := k)⟩

/-- **Counterexample over a non-point base**: over the chain `false < true`, the completion of the
open cube with constant labels is not compact combinatorially conical everywhere (at the old cell
over `true`, the stratum of the top cell also contains the cell over `false`).  So the
`[Subsingleton B]` of `isCompactCombConicalAt_completion_unitL` cannot simply be dropped. -/
theorem not_forall_isCompactCombConicalAt_completion_unitL_const (p : P) (k : ℕ) :
    ¬ ∀ w, (unitL (PartOrd.of Bool) k ((Functor.const _).obj p)).completion.IsCompactCombConicalAt
      w := fun h =>
  absurd (isLocallyOwnLabel_of_isCompactCombConicalAt_completion_unitL h true false
    (by decide) rfl) (by decide)

/-- **The closed normal form of the open cube over any base** is a compact combinatorial manifold
diagram if no base point shares its label with a point below it. -/
theorem isCompactCombMDiag_closedNF_unitL_of_isLocallyOwnLabel {K : B ⥤ P}
    (hK : IsLocallyOwnLabel K) (k : ℕ) : (unitL B k K).closedNF.IsCompactCombMDiag :=
  _root_.FCT.Truss.LSTower.isCompactCombMDiag_closedNF
    (isCompactCombConicalAt_completion_unitL_of_isLocallyOwnLabel hK k)

/-- **Completions of cube cones at the cells over the top cell** (MD arXiv:2208.13758,
Obs. 2.2.24 (2), the local step): if a fibrewise-open tower `N` is a cube times a cone, its
completion is compact combinatorially conical at every cell retracting to the top cell of `N`. -/
theorem IsCubeCone.isCompactCombConicalAt_completion_of_retr
    {N : LSTower B n P} (hN : N.IsCubeCone) (hO : N.tower.IsFibOpen) {y : N.top} (hy : IsTop y)
    (z : N.completion.top) (hz : N.tower.completion.retr z = y) :
    N.completion.IsCompactCombConicalAt z := by
  rcases hN with ⟨K, ⟨b', hb', hK⟩, c, -⟩ | ⟨m, k, h, U, hU, c, -⟩
  · obtain ⟨c', hc', -, hr⟩ := c.exists_completion (c.isEP_of_isFibOpen hO)
    refine (hc'.isCompactCombConicalAt_iff z).1 ?_
    refine isCompactCombConicalAt_completion_unitL_of_retr K (fun a _ ha => hK a ha) n _ ?_
    rw [hr, hz]
    exact le_antisymm (hb' _) (c.isTop_map hy b')
  · subst h
    obtain ⟨c', hc', -, hr⟩ := c.exists_completion (c.isEP_of_isFibOpen hO)
    obtain ⟨hUO, t, ht, h0, ho⟩ := hU
    refine (hc'.isCompactCombConicalAt_iff z).1 ?_
    refine isCompactCombConicalAt_completion_shift_of_retr U t
      (isCompactCombConicalAt_completion_of_ownBelow U hUO h0 fun y _ hy => ho y hy) k _ ?_
    rw [hr, hz]
    exact le_antisymm (ht _) (c.isTop_map hy t)

/-- **Completions of pulled-back cube cones at the cells over the top cell**: let `N` be a
fibrewise-open cube cone over `B'` with top cell `y`, and `G : B → B'` monotone and injective
below `b₀` on the fibre of `G b₀`.  Then the completion of `N.pull G` is compact combinatorially
conical at every cell retracting to the cell `y₀` over `b₀` and `y`.  The pullback need not be a
cube cone (`G` need not be surjective or reflect the order); only the cells below `y₀` matter. -/
theorem IsCubeCone.isCompactCombConicalAt_completion_pull {B' : PartOrd.{0}} {N : LSTower B' n P}
    (hN : N.IsCubeCone) (hO : N.tower.IsFibOpen) {y : N.top} (hy : IsTop y) (G : B →o B')
    {b₀ : B} (hG : ∀ a, a ≤ b₀ → G a = G b₀ → a = b₀) {y₀ : (N.pull G).top}
    (hy₀ : STower.pullMap N.tower G y₀ = y) (hb₀ : (N.pull G).tower.proj y₀ = b₀)
    (z : (N.pull G).completion.top) (hz : (N.pull G).tower.completion.retr z = y₀) :
    (N.pull G).completion.IsCompactCombConicalAt z := by
  have hO' : (N.pull G).tower.IsFibOpen := STower.isFibOpen_pull _ G hO
  have hGb : N.tower.proj y = G b₀ := by
    rw [← hy₀]
    exact (STower.proj_pullMap N.tower G y₀).trans (congrArg G hb₀)
  rcases hN with ⟨K, ⟨b', hb', hK⟩, c, -⟩ | ⟨m, k, h, U, ⟨hUO, t, ht, h0, ho⟩, c, -⟩
  · obtain ⟨c₁, -⟩ := c.exists_pull G
    obtain ⟨c₂, -⟩ : ∃ c : Coarsening ((unitL B' n K).pull G)
        (unitL B n (G.monotone.functor ⋙ K)), c.IsIso := by
      rw [← cornerUnit_mid K n, ← cornerUnit_mid]
      exact exists_isIso_cornerUnit_pull K G n _
    let d := c₁.comp c₂
    obtain ⟨d', hd', -, hr⟩ := d.exists_completion (d.isEP_of_isFibOpen hO')
    refine (hd'.isCompactCombConicalAt_iff z).1 ?_
    have hcy : c.toFun y = b' := le_antisymm (hb' _) (c.isTop_map hy b')
    have hdy : d.toFun y₀ = b₀ :=
      ((unitL_proj_apply _ n _).symm.trans (d.isCoarsening.proj_eq y₀)).trans hb₀
    have hGb' : G b₀ = b' := hGb.symm.trans
      (((c.isCoarsening.proj_eq y).symm.trans (unitL_proj_apply K n _)).trans hcy)
    refine isCompactCombConicalAt_completion_unitL_of_retr _
      (fun a ha hKa => hG a ha ((hK _ (hKa.trans (by
        change K.obj (G b₀) = K.obj b'
        rw [hGb']))).trans hGb'.symm)) n _ ?_
    rw [hr, hz]
    exact hdy
  · subst h
    obtain ⟨c₁, -⟩ := c.exists_pull G
    obtain ⟨c₂, -⟩ : ∃ c : Coarsening ((U.shift k).pull G) ((U.pull G).shift k), c.IsIso := by
      rw [← cornerShift_mid U k, ← cornerShift_mid (U.pull G) k]
      exact exists_isIso_cornerShift_pull U G k _
    let d := c₁.comp c₂
    obtain ⟨d', hd', -, hr⟩ := d.exists_completion (d.isEP_of_isFibOpen hO')
    refine (hd'.isCompactCombConicalAt_iff z).1 ?_
    have hcy : c.toFun y = t := le_antisymm (ht _) (c.isTop_map hy t)
    obtain ⟨w₀, hw₀⟩ : ∃ w : STower.pullTop U.tower G, w = d.toFun y₀ := ⟨_, rfl⟩
    have hlab : U.label.obj (STower.pullMap U.tower G w₀) = U.label.obj t := by
      have h1 := label_obj_eq d y₀
      have h2 := label_obj_eq c y
      rw [← hw₀] at h1
      refine h1.trans ?_
      change N.label.obj (STower.pullMap N.tower G y₀) = _
      rw [hy₀, ← h2, hcy]
      rfl
    have hpw : STower.pullMap U.tower G w₀ = t := ho _ hlab
    have hpj : (U.tower.pull G).proj w₀ = b₀ := by
      have e := d.isCoarsening.proj_eq y₀
      rw [← hw₀] at e
      exact ((congrArg (fun f => f w₀) (STower.proj_shift (U.tower.pull G) k)).symm.trans
        e).trans hb₀
    refine isCompactCombConicalAt_completion_shift_of_retr (U.pull G) w₀ ?_ k _
      (by rw [hr, hz, hw₀])
    refine isCompactCombConicalAt_completion_of_ownBelow (U.pull G)
      (STower.isFibOpen_pull _ G hUO) (fun i => ?_) (fun v hv hl => ?_)
    · exact (congrFun (STower.dimSig_pull U.tower G w₀) i).trans (by rw [hpw]; exact h0 i)
    · obtain ⟨v', rfl⟩ : ∃ v' : STower.pullTop U.tower G, v' = v := ⟨_, rfl⟩
      have hv' : STower.pullMap U.tower G v' = t := ho _ (hl.trans hlab)
      have hpv : (U.tower.pull G).proj v' ≤ b₀ := hpj ▸ (U.tower.pull G).proj.monotone hv
      refine STower.eq_of_proj_eq_of_pullMap_eq U.tower G v' w₀ ?_ (hv'.trans hpw.symm)
      refine (hG _ hpv ?_).trans hpj.symm
      rw [← STower.proj_pullMap, ← hpj, ← STower.proj_pullMap, hv', hpw]

/-- **The completion is compact combinatorially conical over conical cells** (MD
arXiv:2208.13758, Obs. 2.2.24 (2), pointwise, over any base): if a fibrewise-open tower `A` is
combinatorially conical at `x = retr z`, its completion is compact combinatorially conical at `z`.
The normal form `N` of the stratified neighbourhood of `x` is a cube cone over `Iic b`,
`b = proj x`; it is pulled back to `B` along the retraction `B → Iic b` that sends every point
outside `Iic b` to `b`, the coarsening of the local brace of `x` onto `N` lifts to the pullback,
and `exists_isCompactCombConicalAt_completion_of_lift` reduces the claim to the completion of the
pullback at a cell over the top cell of `N`
(`IsCubeCone.isCompactCombConicalAt_completion_pull`). -/
theorem IsCombConicalAt.isCompactCombConicalAt_completion {A : LSTower B n P}
    (hO : A.tower.IsFibOpen) (z : A.completion.top)
    (h : A.IsCombConicalAt (A.tower.completion.retr z)) :
    A.completion.IsCompactCombConicalAt z := by
  classical
  let x := A.tower.completion.retr z
  let b := A.tower.proj x
  let L := A.localBraceOver x b rfl
  let S := L.ccs
  let N := S.nf.tgt
  have hN : N.IsCubeCone := h
  have hLO : L.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hO x b rfl
  have hNO : N.tower.IsFibOpen := S.nf.map.isCoarsening.isFibOpen hLO
  let G : B →o PartOrd.of (Set.Iic b) :=
    ⟨fun y => if hy : y ≤ b then ⟨y, hy⟩ else ⟨b, le_rfl⟩, fun y y' hyy => by
      dsimp only
      split_ifs with h1 h2 h2
      · exact hyy
      · exact h1
      · exact absurd (hyy.trans h2) h1
      · exact le_rfl⟩
  have hGv : ∀ w : Set.Iic b, G w.1 = w := fun w => by
    change (if hy : w.1 ≤ b then (⟨w.1, hy⟩ : Set.Iic b) else ⟨b, le_rfl⟩) = w
    split_ifs with hw
    · rfl
    · exact absurd w.2 hw
  have hm : G.comp (OrderHom.iicVal b) = OrderHom.id := OrderHom.ext _ _ (funext hGv)
  obtain ⟨f, hf, hfe⟩ := (STower.isCoarseningOver_id_iff.2 S.nf.map.isCoarsening).lift G
    (OrderHom.iicVal b) hm
  have hfe' : ∀ w, STower.pullMap N.tower G (f w) = S.nf.map.toFun w :=
    fun w => DFunLike.congr_fun hfe w
  let A' : LSTower B n (Comp L.labelHom) := N.pull G
  have hO' : A'.tower.IsFibOpen := STower.isFibOpen_pull _ G hNO
  have hl : ∀ w, A'.labelHom (f w) = Comp.mk _ w := fun w => by
    change N.label.obj (STower.pullMap N.tower G (f w)) = _
    rw [hfe' w]
    exact label_obj_eq S.nf.map w
  obtain ⟨z', hz', himp⟩ := A.exists_isCompactCombConicalAt_completion_of_lift hO z A' hO' f hf hl
  refine himp ?_
  have htop : IsTop (S.nf.map.toFun (A.apex x)) :=
    S.nf.map.isTop_map (t := A.apex x) (fun e => e.2)
  have hb₀ : A'.tower.proj (f (A.apex x)) = b :=
    (STower.IsCoarseningOver.proj_apply hf (A.apex x)).trans
      (STower.localBraceOver_proj_val A.tower x b rfl (A.apex x))
  refine hN.isCompactCombConicalAt_completion_pull hNO htop G (b₀ := b) (fun a ha hGa => ?_)
    (hfe' _) hb₀ z' hz'
  have e := (hGv ⟨a, ha⟩).symm.trans (hGa.trans (hGv ⟨b, le_rfl⟩))
  exact congrArg Subtype.val e

/-- **The completion of an open combinatorial manifold diagram is compact combinatorially
conical everywhere** (MD arXiv:2208.13758, Obs. 2.2.24 (2)). -/
theorem IsCombMDiag.isCompactCombConicalAt_completion {A : LSTower B n P}
    (h : A.IsCombMDiag) (z : A.completion.top) : A.completion.IsCompactCombConicalAt z :=
  IsCombConicalAt.isCompactCombConicalAt_completion h.2.1 z (h.2.2.2 _)

/-- **The cubical compactification of an open combinatorial manifold diagram is a compact
combinatorial manifold diagram** (MD arXiv:2208.13758, Obs. 2.2.24 (2)): over any base, the
closed normal form (the endpoint-preserving normal form of the component splitting of the completion) of
an open combinatorial manifold diagram is a compact combinatorial manifold diagram
(MD Defn. 2.2.16). -/
theorem IsCombMDiag.isCompactCombMDiag_closedNF {A : LSTower B n P}
    (h : A.IsCombMDiag) : A.closedNF.IsCompactCombMDiag :=
  _root_.FCT.Truss.LSTower.isCompactCombMDiag_closedNF h.isCompactCombConicalAt_completion

/-- **Closed normal forms detect combinatorial manifold diagrams** (over any base, for normal
stratified fibrewise-open towers): the closed normal form is a compact combinatorial manifold
diagram iff the open tower is a combinatorial manifold diagram. -/
theorem isCompactCombMDiag_closedNF_iff {A : LSTower B n P} (hS : A.IsStrat)
    (hO : A.tower.IsFibOpen) (hN : A.IsNormal) :
    A.closedNF.IsCompactCombMDiag ↔ A.IsCombMDiag := by
  refine ⟨fun h => ⟨hS, hO, hN, fun x => ?_⟩, fun h => h.isCompactCombMDiag_closedNF⟩
  by_contra hx
  exact not_isCompactCombMDiag_closedNF hO hx h

end LSTower

end FCT.Truss

namespace FCT.Mesh.NMesh

open FCT.Truss

variable {n : ℕ} {P : Type} [PartialOrder P]

/-- **The realized cubical compactification of an open combinatorial manifold diagram is compact
framed conical everywhere** (MD arXiv:2208.13758, Obs. 2.2.24 (2) with Thm. 2.3.8). -/
theorem _root_.FCT.Truss.LSTower.IsCombMDiag.compactFramedConicalAt_real_closedNF
    {A : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P} (h : A.IsCombMDiag) (z) :
    CompactFramedConicalAt (realSupp A.closedNF) (realStrat A.closedNF) z :=
  _root_.FCT.Mesh.NMesh.compactFramedConicalAt_real_closedNF h.isCompactCombConicalAt_completion z

/-- **The same over `pointPoset`** (the towers of `FCT.Tangle`), read over `FPos pointStrat` by
`LSTower.rebase NMesh.pointFPosIso`. -/
theorem _root_.FCT.Truss.LSTower.IsCombMDiag.compactFramedConicalAt_realPt_closedNF
    {A : LSTower pointPoset.{0} (n + 1) P} (h : A.IsCombMDiag) (z) :
    CompactFramedConicalAt (realSupp (A.rebase pointFPosIso).closedNF)
      (realStrat (A.rebase pointFPosIso).closedNF) z :=
  ((LSTower.isCombMDiag_rebase_iff pointFPosIso h.2.1).2 h).compactFramedConicalAt_real_closedNF z

end FCT.Mesh.NMesh

namespace FCT.Truss.Torus

open FCT.Mesh NMesh Coord Zig LSTower

/-- **The closed planar cap with its apex as its own stratum is a compact combinatorial manifold
diagram** (MD Obs. 2.2.24 (2)); compare the Boolean closed cap,
`exists_not_compactFramedConicalAt_real_closed_planar_cap`. -/
theorem isCompactCombMDiag_closedNF_planar_cap_split :
    ((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.closedNF.IsCompactCombMDiag :=
  isCombMDiag_ccs_splitAt_planar_cap.isCompactCombMDiag_closedNF

/-- **The closed planar cup with its apex as its own stratum is a compact combinatorial manifold
diagram** (MD Obs. 2.2.24 (2)). -/
theorem isCompactCombMDiag_closedNF_planar_cup_split :
    ((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.closedNF.IsCompactCombMDiag :=
  isCombMDiag_ccs_splitAt_planar_cup.isCompactCombMDiag_closedNF

/-- **The closed torus movie, refined by its transversal strata, is a compact combinatorial
manifold diagram** (MD Obs. 2.2.24 (2), with MD Thm. 3.1.32 for `movie.tstr`). -/
theorem isCompactCombMDiag_closedNF_movie_tstr : movie.tstr.closedNF.IsCompactCombMDiag :=
  isCombMDiag_tstr_movie.isCompactCombMDiag_closedNF

/-- **The same for the normal form of the torus movie.** -/
theorem isCompactCombMDiag_closedNF_nf_movie_tstr :
    movie.nf.tgt.tstr.closedNF.IsCompactCombMDiag :=
  isCombMDiag_tstr_nf_movie.isCompactCombMDiag_closedNF

/-- **The realized closed planar cap, with its apex as its own stratum, is compact framed conical
at every point** (MD Defn. 2.1.11, Thm. 2.3.8). -/
theorem compactFramedConicalAt_real_closed_planar_cap_split (z) :
    CompactFramedConicalAt
      (realSupp (((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.rebase
        pointFPosIso).closedNF)
      (realStrat (((planar capPiece).splitAt (apex_planarCone 2 0).1).ccs.rebase
        pointFPosIso).closedNF) z :=
  isCombMDiag_ccs_splitAt_planar_cap.compactFramedConicalAt_realPt_closedNF z

/-- **The realized closed planar cup, with its apex as its own stratum, is compact framed conical
at every point.** -/
theorem compactFramedConicalAt_real_closed_planar_cup_split (z) :
    CompactFramedConicalAt
      (realSupp (((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.rebase
        pointFPosIso).closedNF)
      (realStrat (((planar cupPiece).splitAt (apex_planarCone 0 2).1).ccs.rebase
        pointFPosIso).closedNF) z :=
  isCombMDiag_ccs_splitAt_planar_cup.compactFramedConicalAt_realPt_closedNF z

/-- **The realized closed torus, refined by its transversal strata, is compact framed conical at
every point** of the closed 3-cube (MD Thm. 2.3.8). -/
theorem compactFramedConicalAt_real_closed_movie_tstr (z) :
    CompactFramedConicalAt (realSupp (movie.tstr.rebase pointFPosIso).closedNF)
      (realStrat (movie.tstr.rebase pointFPosIso).closedNF) z :=
  isCombMDiag_tstr_movie.compactFramedConicalAt_realPt_closedNF z

end FCT.Truss.Torus
