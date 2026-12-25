module

public import FCT.ManifoldDiagram.CompletionLift
public import FCT.ManifoldDiagram.ConeInvariance
public import FCT.ManifoldDiagram.CornerRebase
public import FCT.ManifoldDiagram.RealExamples
public import FCT.ManifoldDiagram.TorusTangleTruss

/-!
# Completions of open combinatorial manifold diagrams are compact

MD Obs. 2.2.24 (2) (arXiv:2208.13758): the cubical compactification of an open combinatorial
manifold diagram (over a point) is a compact combinatorial manifold diagram.  More precisely, the
completion `Ā` of a fibrewise-open tower `A` over a point is compact combinatorially conical at
every cell `z` at whose retraction `x = retr z` the tower `A` is combinatorially conical; so the
closed normal form `LSTower.closedNF A` of an open combinatorial manifold diagram is a compact
combinatorial manifold diagram (MD Defn. 2.2.16).

* `STower.eq_completion_incl_of_retr_eq`: a cell of the completion of a fibrewise-open tower that
  retracts to a cell singular at every level is that old cell (new ends retract to regular cells).
* `LSTower.exists_isIso_cons_pull_pullMap`: the exchange of bottom bundles of
  `exists_isIso_cons_pull`, with its effect on the pulled-back cells.
* `LSTower.isCompactCombConicalAt_cplCons_unit`: the completed open level `𝕋̄ ⊳ r^* Ā` (the form
  in which `exists_isIso_completion_cons` returns the completion of `𝕋 × A`) is compact
  combinatorially conical over every cell of `Ā` where `Ā` is.
* **`LSTower.isCompactCombConicalAt_completion_shift_of_retr`**: in the completion of
  `𝕋ᵏ × U`, compact conicality at the cells retracting to a given cell `t` of `U` follows from
  compact conicality of `Ū` at the cells retracting to `t`.  For the cone point of a stratified
  open cone these are just the old cone point (`isCompactCombConicalAt_completion_of_isStratOpenCone`),
  where `Ū` is conical by the cone criterion.
* **`LSTower.IsCubeCone.isCompactCombConicalAt_completion_of_retr`**: the completion of a cube
  cone is compact combinatorially conical at the cells over its top cell.  No conicality of the
  completed cone `Ū` elsewhere is needed (compare `IsCubeCone.isCompactCombConicalAt_completion`).
* **`LSTower.IsCombConicalAt.isCompactCombConicalAt_completion`**: if `A` is combinatorially
  conical at `retr z`, then `Ā` is compact combinatorially conical at `z`.  The normal form of the
  stratified neighbourhood of `retr z` is a cube cone over `Iic (proj (retr z))`; it is pulled
  back to the point base and the local brace coarsening is lifted to the completions
  (`LSTower.exists_isCompactCombConicalAt_completion_of_lift`).
* **`LSTower.IsCombMDiag.isCompactCombMDiag_closedNF`** (MD Obs. 2.2.24 (2)), and its
  realization `IsCombMDiag.compactFramedConicalAt_real_closedNF` (MD Thm. 2.3.8).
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

/-- **Completed shifts, over a cell**: if the completion of `U` is compact combinatorially conical
at every cell retracting to `t`, so is the completion of `𝕋ᵏ × U`.  The completion of
`𝕋 × A` is `𝕋̄ ⊳ r^* Ā` compatibly with the retractions (`exists_isIso_completion_cons`). -/
theorem isCompactCombConicalAt_completion_shift_of_retr (U : LSTower B (m + 1) P) (t : U.top)
    (hU : ∀ w, U.tower.completion.retr w = t → U.completion.IsCompactCombConicalAt w) :
    (k : ℕ) → ∀ w, (U.shift k).tower.completion.retr w = t →
      (U.shift k).completion.IsCompactCombConicalAt w
  | 0, w, hw => hU w hw
  | k + 1, w, hw => by
    obtain ⟨c, hc, -, hr⟩ := exists_isIso_completion_cons (Bundle.unit B) (U.shift k)
    refine (hc.isCompactCombConicalAt_iff w).1 ?_
    exact isCompactCombConicalAt_cplCons_unit _ _
      (isCompactCombConicalAt_completion_shift_of_retr U t hU k _ ((hr w).trans hw))

/-- **The completion of a stratified open cone is compact combinatorially conical at the cone
point**: the only cell retracting to the cone point is the old cone point, where the cone
criterion holds (the cone point is its own stratum and singular at every level). -/
theorem isCompactCombConicalAt_completion_of_isStratOpenCone (U : LSTower B n P)
    (hO : U.tower.IsFibOpen) {t : U.top} (h0 : ∀ i, U.tower.dimSig t i = 0)
    (ho : U.IsOwnStratum t) (w : U.completion.top) (hw : U.tower.completion.retr w = t) :
    U.completion.IsCompactCombConicalAt w := by
  have e := STower.eq_completion_incl_of_retr_eq U.tower hO t h0 w hw
  subst e
  refine (isCompactCombConicalAt_completion_iff hO t).2 ((U.isCombConicalAt_iff hO t).2 ?_)
  refine (U.coneCrit_iff_of_isOwnStratum hO t fun y _ hy => ho y hy).2 ?_
  rw [show U.tower.dimSig t = fun _ => 0 from funext h0]
  exact Torus.isTransversal_zero

/-- **Completions of cube cones at the cells over the top cell** (MD arXiv:2208.13758,
Obs. 2.2.24 (2), the local step): if a fibrewise-open tower `N` over a point is a cube times a
cone, its completion is compact combinatorially conical at every cell retracting to the top cell
of `N`. -/
theorem IsCubeCone.isCompactCombConicalAt_completion_of_retr [Subsingleton B]
    {N : LSTower B n P} (hN : N.IsCubeCone) (hO : N.tower.IsFibOpen) {y : N.top} (hy : IsTop y)
    (z : N.completion.top) (hz : N.tower.completion.retr z = y) :
    N.completion.IsCompactCombConicalAt z := by
  rcases hN with ⟨K, -, c, -⟩ | ⟨m, k, h, U, hU, c, -⟩
  · exact c.isCompactCombConicalAt_completion hO (isCompactCombConicalAt_completion_unitL K n) z
  · subst h
    obtain ⟨c', hc', -, hr⟩ := c.exists_completion (c.isEP_of_isFibOpen hO)
    obtain ⟨hUO, t, ht, h0, ho⟩ := hU
    refine (hc'.isCompactCombConicalAt_iff z).1 ?_
    refine isCompactCombConicalAt_completion_shift_of_retr U t
      (isCompactCombConicalAt_completion_of_isStratOpenCone U hUO h0 ho) k _ ?_
    rw [hr, hz]
    exact le_antisymm (ht _) (c.isTop_map hy t)

/-- **The completion is compact combinatorially conical over conical cells** (MD
arXiv:2208.13758, Obs. 2.2.24 (2), pointwise): if a fibrewise-open tower `A` over a point is
combinatorially conical at `retr z`, its completion is compact combinatorially conical at `z`.
The normal form `N` of the stratified neighbourhood of `x = retr z` is a cube cone over
`Iic (proj x)`; pulled back to the point base it stays a cube cone, the coarsening of the local
brace of `x` onto `N` lifts to the pullback, and `exists_isCompactCombConicalAt_completion_of_lift`
reduces the claim to the completion of the pullback at a cell over its top cell
(`IsCubeCone.isCompactCombConicalAt_completion_of_retr`). -/
theorem IsCombConicalAt.isCompactCombConicalAt_completion [Subsingleton B] {A : LSTower B n P}
    (hO : A.tower.IsFibOpen) (z : A.completion.top)
    (h : A.IsCombConicalAt (A.tower.completion.retr z)) :
    A.completion.IsCompactCombConicalAt z := by
  let x := A.tower.completion.retr z
  let b := A.tower.proj x
  let L := A.localBraceOver x b rfl
  let S := L.ccs
  let N := S.nf.tgt
  have hN : N.IsCubeCone := h
  have hLO : L.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hO x b rfl
  have hNO : N.tower.IsFibOpen := S.nf.map.isCoarsening.isFibOpen hLO
  let G : B →o PartOrd.of (Set.Iic b) :=
    ⟨fun y => ⟨y, (Subsingleton.elim y b).le⟩, fun _ _ h => h⟩
  have hGr : ∀ a a', G a ≤ G a' ↔ a ≤ a' := fun _ _ => Iff.rfl
  have hGs : Function.Surjective G := fun y => ⟨y.1, rfl⟩
  have hm : G.comp (OrderHom.iicVal b) = OrderHom.id := OrderHom.ext _ _ (funext fun _ => rfl)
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
  have htop : IsTop (f (A.apex x)) := fun w =>
    (STower.pullMap_le_pullMap_iff N.tower G hGr _ _).1
      ((S.nf.map.isTop_map (t := A.apex x) (fun e => e.2) _).trans_eq (hfe' _).symm)
  have hA' : A'.IsCubeCone :=
    ((hN.isCornerCone).pull hGr hGs).isCubeCone_of_isFibOpen b hO'
  exact hA'.isCompactCombConicalAt_completion_of_retr hO' htop z' hz'

/-- **The completion of an open combinatorial manifold diagram over a point is compact
combinatorially conical everywhere** (MD arXiv:2208.13758, Obs. 2.2.24 (2)). -/
theorem IsCombMDiag.isCompactCombConicalAt_completion [Subsingleton B] {A : LSTower B n P}
    (h : A.IsCombMDiag) (z : A.completion.top) : A.completion.IsCompactCombConicalAt z :=
  IsCombConicalAt.isCompactCombConicalAt_completion h.2.1 z (h.2.2.2 _)

/-- **The cubical compactification of an open combinatorial manifold diagram is a compact
combinatorial manifold diagram** (MD arXiv:2208.13758, Obs. 2.2.24 (2)): over a point, the closed
normal form (the endpoint-preserving normal form of the component splitting of the completion) of
an open combinatorial manifold diagram is a compact combinatorial manifold diagram
(MD Defn. 2.2.16). -/
theorem IsCombMDiag.isCompactCombMDiag_closedNF [Subsingleton B] {A : LSTower B n P}
    (h : A.IsCombMDiag) : A.closedNF.IsCompactCombMDiag :=
  _root_.FCT.Truss.LSTower.isCompactCombMDiag_closedNF h.isCompactCombConicalAt_completion

/-- **Closed normal forms detect combinatorial manifold diagrams** (over a point, for normal
stratified fibrewise-open towers): the closed normal form is a compact combinatorial manifold
diagram iff the open tower is a combinatorial manifold diagram. -/
theorem isCompactCombMDiag_closedNF_iff [Subsingleton B] {A : LSTower B n P} (hS : A.IsStrat)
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
