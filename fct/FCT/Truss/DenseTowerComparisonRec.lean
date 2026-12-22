module

public import FCT.Truss.DenseTowerComparisonDescend

/-!
# Tower coarsenings of outgoing coarsenings at every height (B4, PR 6 of
`wt/briefs/N-fct-tower.md`)

For a labelled tower `A` presented by a dense tower `Z` (`TPres`), every outgoing coarsening
`R` of `A` has a diagram tower coarsening `r : TC n Z hZ` with the same retained families, and
the target of `r` presents the target of `R`.  The recursion follows `TC`:

* at height one, `r` is `LSTower.Out.toTC`, and the target is presented by
  `LSTower.Out.targetPres`;
* at height `n + 2`, split `R` (`LSTower.Out.Split`) into a first-level coarsening `c` and an
  upper part `s.up`; recursively `s.up` gives `r₁` with a presentation of its target, the upper
  tower of `R`'s target pulled back along `c`.  Over the legs of a singular that `c` deletes
  this pullback is strictly trivial (`TrivOver.pull`), so the presented legs are identities
  (`TPres.map_eq_id`, `fold_X_triv`): the nontrivially labelled singulars of
  `fold (Z.toO) (TC.target r₁)` are retained by `c`.  So `c`'s family is a diagram coarsening
  `r₂` of it, and `r = ⟨r₁, r₂⟩`.  Its target unfolds to `coarseU r₂`, whose pullback along
  `coarseQ r₂` is `TC.target r₁` (`eq_pull_coarseQ`), and the presentation descends
  (`TPres.descend`, with `Bundle.Shape.descData_coarseQ`).

## Main declarations

* `Bundle.Hom.toFun_eq_of_le_of_notMem`: a coarsening identifies a deleted singular with the
  regulars below it.
* `fold_X_triv`: strictly trivial presented legs give trivial labels of the fold.
* `Bundle.Shape.descData_coarseQ`: descent data along `coarseQ`.
* `Corr n P R r`: `r` has the retained families of `R`, level by level along a split.
* **`Corr.exists`**: every outgoing coarsening has a corresponding tower coarsening, whose target
  presents the target of the outgoing coarsening.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Coord

universe u

/-! ### Deleted singulars are identified with the regulars below them -/

lemma Bundle.Hom.toFun_eq_of_le_of_notMem {B E E' : Type u} [PartialOrder B] [PartialOrder E]
    [PartialOrder E'] {p : Bundle B E} {p' : Bundle B E'} {c : Bundle.Hom p p'}
    (hc : c.IsCoarsening) {x : B} {r s : {e : E // p.proj e = x}} (hrs : r ≤ s)
    (hs : s ∉ c.retFam x) : c.toFun r.1 = c.toFun s.1 :=
  congrArg Subtype.val ((p'.fibre x).eq_of_le_of_dim_eq_one ((c.fib x).face_mono hrs)
    ((OneTrussStr.Hom.dim_map_eq_one_iff (hc x).1).2 hs))

/-! ### Trivial labels of folds -/

variable {C : Type} [Category.{0} C]

/-- Over strictly trivial presented legs, the labels of the fold are trivial. -/
lemma fold_X_triv {n : ℕ} {E F : PartOrd.{u}} {T : STower E (n + 1) F} {L : F ⥤ C}
    {O : OBundle} {pt : Fin O.nV ≃ E} {W : ZBundle O.total ((catLevel C).iter n)} {hW : W.OK}
    (P : TPres n T L pt W hW) (b : Fin O.n) (j : Fin (O.len b))
    (h₁ : TrivOver n T L (pt (O.vtx b (rPos j.castSucc))) (pt (O.vtx b (sPos j))))
    (h₂ : TrivOver n T L (pt (O.vtx b (rPos j.succ))) (pt (O.vtx b (sPos j)))) :
    ((fold O W).X (fold_typed O W) b).Triv j := by
  have s₁ : O.total.src (O.enc (.fwd b j)) = O.vtx b (rPos j.castSucc) := OBundle.total_src _ _
  have u₁ : O.total.tgt (O.enc (.fwd b j)) = O.vtx b (sPos j) := OBundle.total_tgt _ _
  have s₂ : O.total.src (O.enc (.bwd b j)) = O.vtx b (rPos j.succ) := OBundle.total_src _ _
  have u₂ : O.total.tgt (O.enc (.bwd b j)) = O.vtx b (sPos j) := OBundle.total_tgt _ _
  have t₁ : TrivOver n T L (pt (O.total.src (O.enc (.fwd b j))))
      (pt (O.total.tgt (O.enc (.fwd b j)))) := by rw [s₁, u₁]; exact h₁
  have t₂ : TrivOver n T L (pt (O.total.src (O.enc (.bwd b j))))
      (pt (O.total.tgt (O.enc (.bwd b j)))) := by rw [s₂, u₂]; exact h₂
  have e₁ := (TPres.map_eq_id n T L pt W hW P _ t₁).trans (congrArg (fun v => ZMap.id (W.fib v)) s₁)
  have e₂ := (TPres.map_eq_id n T L pt W hW P _ t₂).trans (congrArg (fun v => ZMap.id (W.fib v)) s₂)
  have f₁ := (congrArg W.fib u₁).symm.trans ((TPres.fib_eq n P _ t₁).trans (congrArg W.fib s₁))
  have f₂ := (congrArg W.fib u₂).symm.trans ((TPres.fib_eq n P _ t₂).trans (congrArg W.fib s₂))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ofZigzag_obj_rPos _ _).trans (f₁.symm.trans (ofZigzag_obj_sPos ((fold O W).fib b) j).symm)
  · exact (ofZigzag_obj_rPos _ _).trans (f₂.symm.trans (ofZigzag_obj_sPos ((fold O W).fib b) j).symm)
  · exact e₁.trans (congrArg ZMap.id (f₁.symm.trans (ofZigzag_obj_sPos ((fold O W).fib b) j).symm))
  · exact e₂.trans (congrArg ZMap.id (f₂.symm.trans (ofZigzag_obj_sPos ((fold O W).fib b) j).symm))

/-! ### Descent data along `coarseQ` -/

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {E E' : Type u} [PartialOrder E] [PartialOrder E']
  {p : Bundle B E} {p' : Bundle B E'} {M : Level} {O : OBundle} {pt : Fin O.n ≃ B}
  {F : ZBundle O.total M} (S : p.Shape ((fold O F).toO (fold_typed O F)) pt)
  (r : (fold O F).Coarsening (fold_typed O F)) (c : Bundle.Hom p p') (hc : c.IsCoarsening)
  (hr : ∀ b j, ret (r.fib b).map j = true ↔ (S.sg b j).1 ∈ c.retFam (pt b))
  (hL : Relative.Lawful M) (hF : (fold O F).OK)

/-- **Descent data along `coarseQ`**: it lies over `c`, is surjective and hits every coarse arrow,
and the coarse arrows generate the order of the coarse total poset. -/
theorem descData_coarseQ :
    DescData (coarseQ r hL hF) c.toFun S.totEquiv (S.coarse r c hc hr).totEquiv where
  v w := by
    rw [← OBundle.vtx_vdec _ w]
    generalize O.vdec w = t
    obtain ⟨b, k⟩ := t
    rw [coarseQ_v_vtx]
    exact ((S.coarse r c hc hr).tot_vtx b _).trans ((S.coarse_elt r c hc hr b ⟨k⟩ _ rfl).trans
      (congrArg c.toFun (S.tot_vtx b k).symm))
  surj w' := by
    rw [← OBundle.vtx_vdec _ w']
    generalize (coarseO r).vdec w' = t
    obtain ⟨b, k'⟩ := t
    obtain ⟨k, rfl⟩ := (r.fib b).isCoarsening.surj k'
    exact ⟨O.vtx b k, coarseQ_v_vtx r hL hF b k⟩
  arr e' := by
    rw [← OBundle.enc_dec _ e']
    generalize (coarseO r).dec e' = t
    cases t with
    | fwd b j' =>
      obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' := ⟨_, r.ret_back _ j', r.rIdx_back _ j'⟩
      exact ⟨O.enc (.fwd b j), coarseQ_path_fwd r hL hF b j hj⟩
    | bwd b j' =>
      obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' := ⟨_, r.ret_back _ j', r.rIdx_back _ j'⟩
      exact ⟨O.enc (.bwd b j), coarseQ_path_bwd r hL hF b j hj⟩
    | sc a j' =>
      obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' := ⟨_, r.ret_back _ j', r.rIdx_back _ j'⟩
      exact ⟨O.enc (.sc a j), coarseQ_path_sc r hL hF a j hj⟩
    | rc a i' =>
      exact ⟨O.enc (.rc a ((r.fib (O.tgt a)).rep i')),
        coarseQ_path_rc r hL hF a _ i' ((r.fib (O.tgt a)).map_rep i')⟩
  gen v w h := ((S.coarse r c hc hr).tot_le_iff v w).1 h

end Bundle.Shape

/-! ### Corresponding tower coarsenings -/

open scoped IterDec

variable [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]

/-- **`r` corresponds to `R`**: at height one `r` retains the singulars that `R` retains; at
height `n + 2` there is a split of `R` whose upper part corresponds to `r.1` and whose first-level
coarsening has the retained family of `r.2`. -/
def Corr : ∀ (n : ℕ) {B : PartOrd.{u}} (A : LSTower B (n + 1) C) {G : Graph} (pt : Fin G.n ≃ B)
    (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK), TPres n A.tower A.label pt Z hZ → LSTower.Out A →
    TC n Z hZ → Prop
  | 0, _, ⟨_, .snoc .base _, _⟩, _, _, _, _, P, R, r =>
    ∀ b j, BCoarsening.ret r b j = true ↔ R.map.topRet (P.S.sg b j).1.1
  | n + 1, _, A, _, pt, Z, hZ, P, R, r =>
    ∃ s : LSTower.Out.Split R, Corr n A.upper P.shape.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ)
      P.upper s.up r.1 ∧ ∀ b j, BCoarsening.ret r.2 b j = true ↔ (P.shape.sg b j).1 ∈ s.c.retFam (pt b)

section HeightOne

variable {B : PartOrd.{u}} {E : Type u} [PartialOrder E] {p : Bundle B E} {L : E ⥤ C}
  {G : Graph} {pt : Fin G.n ≃ B} {Z : ZBundle G ((catLevel C).iter 0)}

lemma Out.nonempty_targetPres (hZ : Z.OK) (D : p.DensePres L pt Z hZ.typed)
    (R : LSTower.Out (LSTower.one p L)) (h : (nfOf (LSTower.Out.toTC (D.toZPres hZ) R)).OK) :
    Nonempty (TPres 0 R.tgt.tower R.tgt.label pt (nfOf (LSTower.Out.toTC (D.toZPres hZ) R)) h) := by
  induction R using LSTower.Out.ind_one with | h p' L' c hc =>
  exact ⟨LSTower.Out.targetPres hZ D c hc⟩

end HeightOne

/-- **Every outgoing coarsening has a corresponding tower coarsening**, whose target presents the
target of the outgoing coarsening. -/
theorem Corr.exists : ∀ (n : ℕ) {B : PartOrd.{u}} (A : LSTower B (n + 1) C) {G : Graph}
    (pt : Fin G.n ≃ B) (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK)
    (P : TPres n A.tower A.label pt Z hZ) (R : LSTower.Out A),
    ∃ r : TC n Z hZ, Corr n A pt Z hZ P R r ∧
      Nonempty (TPres n R.tgt.tower R.tgt.label pt (TC.target r)
        (TC.target_ok' (catLevel_lawful C) hZ r))
  | 0, _, ⟨F, .snoc .base p, L⟩, _, pt, Z, hZ, P, R => by
    refine ⟨LSTower.Out.toTC (Bundle.DensePres.toZPres hZ P) R, fun b j => ?_,
      Out.nonempty_targetPres hZ P R _⟩
    rw [show BCoarsening.ret (LSTower.Out.toTC (Bundle.DensePres.toZPres hZ P) R) =
      LSTower.Out.fam (Bundle.DensePres.toZPres hZ P).toPres R from LSTower.Out.ret_toB _ R]
    exact @decide_eq_true_iff _ (Classical.dec _)
  | n + 1, _, A, _, pt, Z, hZ, P, R => by
    obtain ⟨s⟩ := LSTower.Out.nonempty_split R
    obtain ⟨r₁, hr₁, ⟨W⟩⟩ := Corr.exists n A.upper P.shape.totEquiv (Z.unfold hZ.typed)
      (unfold_ok hZ) P.upper s.up
    have hW : (TC.target r₁).OK := TC.target_ok' (catLevel_lawful C) (unfold_ok hZ) r₁
    let S := P.shape
    let fam : ∀ b, Fin ((Z.toO hZ.typed).len b) → Bool := fun b j =>
      @decide ((S.sg b j).1 ∈ s.c.retFam (pt b)) (Classical.dec _)
    have hfam : ∀ b j, fam b j = true ↔ (S.sg b j).1 ∈ s.c.retFam (pt b) := fun b j =>
      @decide_eq_true_iff _ (Classical.dec _)
    have hnt : ∀ b j, nonTriv ((fold (Z.toO hZ.typed) (TC.target r₁)).X (fold_typed _ _) b) j =
        true → fam b j = true := by
      intro b j h
      by_contra hf
      have hj : (S.sg b j).1 ∉ s.c.retFam (pt b) := fun h' => hf ((hfam b j).2 h')
      refine nonTriv_eq_true.1 h (fold_X_triv W b j ?_ ?_)
      · rw [Bundle.Shape.totEquiv_apply, Bundle.Shape.totEquiv_apply, Bundle.Shape.tot_vtx,
          Bundle.Shape.tot_vtx]
        exact TrivOver.pull n _ _ s.c.toFun (S.fwd_le b j)
          (Bundle.Hom.toFun_eq_of_le_of_notMem s.hc (S.fwd_le b j) hj)
      · rw [Bundle.Shape.totEquiv_apply, Bundle.Shape.totEquiv_apply, Bundle.Shape.tot_vtx,
          Bundle.Shape.tot_vtx]
        exact TrivOver.pull n _ _ s.c.toFun (S.bwd_le b j)
          (Bundle.Hom.toFun_eq_of_le_of_notMem s.hc (S.bwd_le b j) hj)
    let r₂ : (fold (Z.toO hZ.typed) (TC.target r₁)).Coarsening (fold_typed _ _) :=
      { fib := fun b => LCoarsening.ofFamily _ (fam b) (hnt b)
        closed := fun a j h => by
          have h' : fam _ j = true := (congrFun (ret_ofBits (fam _)) j).symm.trans h
          refine (congrFun (ret_ofBits (fam _)) _).trans ((hfam _ _).2 ?_)
          exact (congrArg (fun x => x.1 ∈ s.c.retFam (pt ((Z.toO hZ.typed).tgt a)))
            (S.sg_sing a j)).mpr (s.c.isForwardStable_retFam (S.arr_le a) _ ((hfam _ _).1 h')) }
    have hr₂ : ∀ b j, ret (r₂.fib b).map j = true ↔ (S.sg b j).1 ∈ s.c.retFam (pt b) := by
      intro b j
      show ret (ofBits (fam b)) j = true ↔ _
      rw [ret_ofBits]
      exact hfam b j
    refine ⟨⟨r₁, r₂⟩, ⟨s, hr₁, hr₂⟩, ?_⟩
    have hL := (catLevel_lawful C).iter n
    have hF : (fold (Z.toO hZ.typed) (TC.target r₁)).OK := TC.fold_ok (catLevel_lawful C) hZ r₁
    let S' := Bundle.Shape.coarse (Z := fold (Z.toO hZ.typed) (TC.target r₁)) (hZ := fold_typed _ _)
      S r₂ s.c s.hc hr₂
    obtain ⟨W'⟩ := TPres.descend n R.tgt.tower.uncons.2.2 R.tgt.label s.c.toFun (coarseQ r₂ hL hF)
      S.totEquiv S'.totEquiv (coarseU r₂) (coarseU_ok r₂ hL hF)
      (Bundle.Shape.descData_coarseQ (O := Z.toO hZ.typed) (F := TC.target r₁) S r₂ s.c s.hc hr₂ hL hF)
      (TPres.nonempty_of_eqZ (eq_pull_coarseQ r₂ hL hF) ⟨W⟩)
    exact ⟨⟨S', W'⟩⟩

end FCT.Truss
