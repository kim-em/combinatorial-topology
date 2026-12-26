module

public import FCT.ManifoldDiagram.CompactExamples
public import FCT.Geometry.Invariance

/-!
# Completion commutes with splitting off the bottom bundle

The cubical completion `STower.completion` (Wei, Constr. 3.4; MD arXiv:2208.13758, Defn. 2.2.19)
is built by `snoc`: the top bundle is pulled back along the retraction of the completed lower
tower.  The corner machinery of `CornerNormal` and `ClosedCube` works on the bottom (`cons`)
level.  This file compares the two, as a first step towards MD Obs. 2.2.24 (2) (the completion
of an open combinatorial manifold diagram is a compact one).

* **`STower.exists_completion_cons`**, **`LSTower.exists_isIso_completion_cons`**: the completion
  of `p ⊳ T` (the bundle `p` underneath the tower `T`) is isomorphic, by an endpoint-preserving
  labelled isomorphism commuting with the retractions, to `p̄ ⊳ r^* T̄ = cplCons p T`: the
  completed bottom bundle `p.cpl` with the completion of `T` pulled back along the retraction
  `r = p.cplRetr`.  Level by level: the completion of a pulled-back fibrewise isomorphism
  (`HomOver.pull`, `HomOver.cpl`) lifted through the pullback (`HomOver.liftPullback`).
* `Bundle.unitCplHom`, `Bundle.closedToUnitHom`: the completed unit bundle and the closed bundle
  `s r s` coarsen to each other (`OneTrussStr.Cpl.singMap_cpl_rel_iff`: completed bordisms
  between everywhere regular 1-trusses).  Hence **`LSTower.exists_isIso_completion_cons_unit`**:
  the completion of `𝕋 × A` is `𝕋̄ × Ā` (`closedCons A.completion`).
* **`LSTower.exists_isIso_completion_cons_unit_conical`**,
  `isCompactCombConicalAt_completion_cons_unit`, **`isCompactCombConicalAt_completion_shift`**:
  by `isCompactCombConicalAt_closedCons`, completed open unit levels keep compact combinatorial
  conicality (MD Lemma 2.3.1 (1), compact case): `(𝕋ᵏ × U)‾` is compact combinatorially conical
  everywhere if `Ū` is.  `isCompactCombConicalAt_completion_unitL`: the completed open cube.
* **`LSTower.Coarsening.exists_completion`**: endpoint-preserving labelled coarsenings extend to
  the completions (`STower.Completion.exists_coarseningExtends`), so
  **`Coarsening.isCompactCombConicalAt_completion`**: for a fibrewise-open source, compact
  combinatorial conicality of the target's completion everywhere passes to the source's.
* **`LSTower.IsCubeCone.isCompactCombConicalAt_completion`** (over a point): the completion of a
  fibrewise-open cube cone `O𝕋ⁿ` or `O𝕋ᵏ × U` is compact combinatorially conical everywhere if,
  in the second case, the completion of its cone `U` is.
* **`LSTower.isCompactCombMDiag_closedNF`**: if the completion of `A` is compact combinatorially
  conical everywhere, its closed normal form is a compact combinatorial manifold diagram (MD
  Defn. 2.2.16; the positive counterpart of `not_isCompactCombMDiag_closedNF`);
  `NMesh.compactFramedConicalAt_real_closedNF` (MD Thm. 2.3.8 on realizations);
  `isCompactCombMDiag_closedNF_unitL`, `Torus.compactFramedConicalAt_real_closedNF_unitL`.

Not here: compact conicality of the completion at the new cells of a general open combinatorial
manifold diagram (in particular a positive closed cap or torus), which needs the local brace of the
completion at a new cell compared with the completed local brace at its retraction.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

universe u u₁ v₁

namespace OneTrussStr.Hom

variable {T : Type u} [PartialOrder T] {S : Type u} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S}

/-- The identity is an endpoint-preserving coarsening. -/
lemma isEPC_id (X : OneTrussStr T) : (Hom.id X).IsEPC := ⟨isCoarsening_id X, fun _ ha => ha.2⟩

/-- The completed map of an injective surjection keeping end types is injective. -/
lemma cplMap_injective {G : Hom X Y} (hG : G.IsEndSurj) (hi : Function.Injective G.toFun) :
    Function.Injective (cplMap hG) := by
  rintro (_ | a | _) (_ | b | _) h <;> simp only [cplMap, reduceCtorEq, Cpl.old.injEq] at h ⊢
  exact hi h

end OneTrussStr.Hom

namespace OneTrussStr.Cpl

variable {T : Type u} [PartialOrder T] {S : Type u} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S}

/-- The position of a point of a completion: new left end, old element, new right end. -/
def idx : X.Cpl → Fin 3
  | lft _ => 0
  | old _ => 1
  | rgt _ => 2

/-- **Completed bordisms between everywhere regular 1-trusses**: a new end is related to the same
end only, an old element to everything. -/
theorem singMap_cpl_rel_iff (f : SingMap X Y) (hX : ∀ a, X.dim a = 1) (hY : ∀ b, Y.dim b = 1)
    (c : X.Cpl) (d : Y.Cpl) : f.cpl.rel c d ↔ c.idx = d.idx ∨ c.idx = 1 := by
  have hYL : Y.LOpen := fun b hb => absurd ((hY b).symm.trans hb) (by decide)
  have hYR : Y.ROpen := fun b hb => absurd ((hY b).symm.trans hb) (by decide)
  rcases c with hc | a | hc
  · rw [f.cpl_rel_sing (z := lft hc) cpl_dim_lft]
    change d = bot Y ↔ _
    rw [bot_eq_lft hYL]
    rcases d with _ | b | _ <;> simp [idx]
  · refine iff_of_true (Or.inr ⟨hX a, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩) (Or.inr rfl)
    · obtain ⟨_ | b | _, hb⟩ := s
      · exact bot_fLE d
      · exact absurd ((hX b).symm.trans hb) (by decide)
      · exact absurd (X.cpl.fLE_of_fLT hs) not_fLE_rgt_old
    · obtain ⟨_ | b | _, hb⟩ := s
      · exact absurd (X.cpl.fLE_of_fLT hs) not_fLE_old_lft
      · exact absurd ((hX b).symm.trans hb) (by decide)
      · exact fLE_top d
  · rw [f.cpl_rel_sing (z := rgt hc) cpl_dim_rgt]
    change d = top Y ↔ _
    rw [top_eq_rgt hYR]
    rcases d with _ | b | _ <;> simp [idx]

/-- **The frame order of the completion of a one-element 1-truss** is the order of positions. -/
lemma cpl_fLE_iff_idx [Subsingleton T] (c d : X.Cpl) : X.cpl.FLE c d ↔ c.idx ≤ d.idx := by
  rcases c with _ | a | _ <;> rcases d with _ | b | _ <;>
    simp only [fLE_lft, fLE_rgt, not_fLE_old_lft, not_fLE_rgt_old, not_fLE_rgt_lft, idx,
      true_iff, false_iff, fLE_old_old] <;> try decide
  · obtain rfl := Subsingleton.elim a b
    exact iff_of_true (X.fLE_refl a) le_rfl

end OneTrussStr.Cpl

namespace Bundle

variable {X₁ Y₁ X₂ Y₂ X' : Type u} [PartialOrder X₁] [PartialOrder Y₁] [PartialOrder X₂]
  [PartialOrder Y₂] [PartialOrder X'] {p₁ : Bundle X₁ Y₁} {p₂ : Bundle X₂ Y₂} {a : X₁ →o X₂}

namespace HomOver

/-- **The universal property of the pullback for maps of bundles**: a map over `G ∘ m` lifts to
the pullback along `G`, over `m`. -/
def liftPullback (c : HomOver p₁ p₂ a) (G : X' →o X₂) (m : X₁ →o X') (hm : ∀ x, G (m x) = a x) :
    HomOver p₁ (p₂.pullback G) m where
  toFun := ⟨fun e => ⟨(m (p₁.proj e), c.toFun e), (hm _).trans (c.proj_toFun e).symm⟩,
    fun _ _ h => ⟨m.monotone (p₁.proj.monotone h), c.toFun.monotone h⟩⟩
  proj_toFun _ := rfl
  frame_mono x _ _ hst := p₂.fLE_transport (hm x).symm (c.frame_mono x hst)

variable (c : HomOver p₁ p₂ a) (G : X' →o X₂) (m : X₁ →o X') (hm : ∀ x, G (m x) = a x)

lemma liftPullback_toFun (e : Y₁) :
    (c.liftPullback G m hm).toFun e = ⟨(m (p₁.proj e), c.toFun e),
      (hm _).trans (c.proj_toFun e).symm⟩ := rfl

theorem isCoarsening_liftPullback (hc : c.IsCoarsening) : (c.liftPullback G m hm).IsCoarsening := by
  rw [isCoarsening_iff']
  refine ⟨fun e he => (pullback_dim p₂ G _).trans (dim_map_eq_one hc he), fun x y hy => ?_⟩
  obtain ⟨⟨x', y₂⟩, hy₂⟩ := y
  change x' = m x at hy
  subst hy
  obtain ⟨e, he, rfl⟩ := exists_preimage hc (y := y₂) (hy₂.symm.trans (hm x))
  subst he
  exact ⟨e, rfl, rfl⟩

theorem isEndPres_liftPullback (hc : c.IsEndPres) : (c.liftPullback G m hm).IsEndPres := by
  rw [isEndPres_iff] at hc ⊢
  exact fun e he => (pullback_dim p₂ G _).trans (hc e he)

end HomOver

variable {E E' F : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F] {p : Bundle E F}
  {F' : Type u} [PartialOrder F'] {p' : Bundle E' F'} {a : E →o E'}

lemma toCpl_congr {u v : p.CplTot} (h : u = v) {x : E} (hu : u.1.1 = x) (hv : v.1.1 = x) :
    toCpl u x hu = toCpl v x hv := by
  subst h; rfl

namespace HomOver

/-- **The completed map is injective on each fibre** if the fibre maps are injective. -/
theorem cplFun_eq_of_fst (c : HomOver p p' a) (hc : ∀ x, (c.fib x).IsEndSurj)
    (hi : ∀ x, Function.Injective (c.fib x).toFun) {z w : p.CplTot} (hzw : z.1.1 = w.1.1)
    (h : c.cplFun hc z = c.cplFun hc w) : z = w := by
  have h₁ := c.toCpl_cplFun hc z rfl (c.cplFun_fst hc z)
  have h₂ := c.toCpl_cplFun hc w hzw.symm ((c.cplFun_fst hc w).trans (congrArg a hzw.symm))
  have h₃ := toCpl_congr h (c.cplFun_fst hc z)
    ((c.cplFun_fst hc w).trans (congrArg a hzw.symm))
  rw [h₁, h₂] at h₃
  exact toCpl_injective rfl hzw.symm (OneTrussStr.Hom.cplMap_injective (hc _) (hi _) h₃)

end HomOver

/-- The projection of a pullback is fibrewise an endpoint-preserving coarsening. -/
theorem pullbackFst_fib_isEPC (G : E →o E') (x : E) : ((pullbackFst p' G).fib x).IsEPC :=
  ⟨isCoarsening_pullbackFst p' G x, fun _ hs => hs.2⟩

lemma pullbackFst_fib_injective (G : E →o E') (x : E) :
    Function.Injective ((pullbackFst p' G).fib x).toFun :=
  (pullFibreIso G p' x).injective

/-- The pullback of the identity along a square is fibrewise injective. -/
lemma pull_id_fib_injective {C C' : Type u} [PartialOrder C] [PartialOrder C'] (r : C →o E')
    (r' : C' →o E') (b : C →o C') (hsq : ∀ z, r' (b z) = OrderHom.id (r z)) (x : C) :
    Function.Injective (((HomOver.id p').pull r r' b hsq).fib x).toFun := by
  intro s t h
  have h₂ := congrArg (fun w => w.1.1.2) h
  exact Subtype.ext (Subtype.ext (Prod.ext (s.2.trans t.2.symm) h₂))

theorem pull_id_fib_isEPC {C C' : Type u} [PartialOrder C] [PartialOrder C'] (r : C →o E')
    (r' : C' →o E') (b : C →o C') (hsq : ∀ z, r' (b z) = OrderHom.id (r z)) (x : C) :
    (((HomOver.id p').pull r r' b hsq).fib x).IsEPC :=
  (HomOver.id p').pull_fib_isEPC (fun y => by
    have : (HomOver.id p').fib y = OneTrussStr.Hom.id (p'.fibre y) :=
      OneTrussStr.Hom.ext fun _ => rfl
    rw [this]; exact OneTrussStr.Hom.isEPC_id _) r r' b hsq x

end Bundle

/-! ### The completed unit bundle is the closed bundle -/

namespace Bundle

open LSTower

variable {B : PartOrd.{u}}

/-- The position of a point of a fibrewise completion. -/
def cplIdx {F : Type u} : CplPt F → Fin 3
  | .lft => 0
  | .old _ => 1
  | .rgt => 2

/-- The point of the completed unit bundle over `x` at a position. -/
def cplPtOf (x : B) : Fin 3 → CplPt B
  | 0 => .lft
  | 1 => .old x
  | 2 => .rgt

lemma cplIdx_cplPtOf (x : B) (i : Fin 3) : cplIdx (cplPtOf x i) = i := by
  fin_cases i <;> rfl

lemma unit_fibre_lOpen (x : B) : ((unit B).fibre x).LOpen := fun a ha =>
  absurd ((unitFibre_dim B x a).symm.trans ha) (by decide)

lemma unit_fibre_rOpen (x : B) : ((unit B).fibre x).ROpen := fun a ha =>
  absurd ((unitFibre_dim B x a).symm.trans ha) (by decide)

lemma cplValid_cplPtOf (x : B) (i : Fin 3) : (unit B).CplValid x (cplPtOf x i) := by
  fin_cases i
  · exact unit_fibre_lOpen x
  · rfl
  · exact unit_fibre_rOpen x

lemma idx_toCpl_unit (z : (unit B).CplTot) {x : B} (hz : z.1.1 = x) :
    (toCpl z x hz).idx = cplIdx z.1.2 := by
  obtain ⟨⟨y, c⟩, h⟩ := z
  subst hz
  cases c <;> rfl

/-- **The order of the completed unit bundle**: over `x ≤ y`, a new end lies below the same end,
the old point below everything. -/
lemma unit_cpl_le_iff {z w : (unit B).CplTot} :
    z ≤ w ↔ z.1.1 ≤ w.1.1 ∧ (cplIdx z.1.2 = cplIdx w.1.2 ∨ cplIdx z.1.2 = 1) := by
  constructor
  · rintro ⟨h, r⟩
    refine ⟨h, ?_⟩
    have := (OneTrussStr.Cpl.singMap_cpl_rel_iff ((unit B).arrow h).singMap (fun _ => rfl)
      (fun _ => rfl) _ _).1 r
    rwa [idx_toCpl_unit, idx_toCpl_unit] at this
  · rintro ⟨h, hi⟩
    refine ⟨h, (OneTrussStr.Cpl.singMap_cpl_rel_iff ((unit B).arrow h).singMap (fun _ => rfl)
      (fun _ => rfl) _ _).2 ?_⟩
    rwa [idx_toCpl_unit, idx_toCpl_unit]

/-- The completed unit bundle to the closed bundle. -/
def unitCplToClosed : (unit B).CplTot →o closedTot B :=
  ⟨fun z => closedPt z.1.1 (cplIdx z.1.2), fun z w h => by
    obtain ⟨h₁, h₂⟩ := unit_cpl_le_iff.1 h
    refine closedTot_le.2 ⟨h₁, ClosedTruss.le_iff.2 ?_⟩
    rcases h₂ with h₂ | h₂
    · exact Or.inl (congrArg Fin.val h₂)
    · exact Or.inr (congrArg Fin.val h₂)⟩

/-- The closed bundle to the completed unit bundle. -/
def closedToUnitCpl : closedTot B →o (unit B).CplTot :=
  ⟨fun w => ⟨(w.1.1, cplPtOf w.1.1 w.1.2.down.idx), cplValid_cplPtOf _ _⟩, fun w v h => by
    obtain ⟨h₁, h₂⟩ := closedTot_le.1 h
    refine unit_cpl_le_iff.2 ⟨h₁, ?_⟩
    simp only [cplIdx_cplPtOf]
    rcases ClosedTruss.le_iff.1 h₂ with h₃ | h₃
    · exact Or.inl (Fin.ext h₃)
    · exact Or.inr (Fin.ext h₃)⟩

lemma unitCplToClosed_closedToUnitCpl (w : closedTot B) :
    unitCplToClosed (closedToUnitCpl w) = w :=
  closedTot_ext rfl (congrArg Fin.val (cplIdx_cplPtOf _ _))

lemma closedToUnitCpl_unitCplToClosed (z : (unit B).CplTot) :
    closedToUnitCpl (unitCplToClosed z) = z := by
  obtain ⟨⟨y, c⟩, h⟩ := z
  cases c with
  | lft => rfl
  | old f =>
    change f = y at h
    subst h
    rfl
  | rgt => rfl

lemma unit_cpl_dim (z : (unit B).CplTot) :
    (unit B).cpl.dim z = if cplIdx z.1.2 = 1 then 1 else 0 := by
  obtain ⟨⟨y, c⟩, h⟩ := z
  cases c <;> rfl

lemma closedBundle_dim_closedPt (x : B) (i : Fin 3) :
    (closedBundle B).dim (closedPt x i) = if i = 1 then 1 else 0 := by
  apply Fin.ext
  rw [closedBundle_dim_val]
  fin_cases i <;> simp [closedPt, ClosedTruss.pt]

lemma unit_cpl_fLE_iff {x : B} (s t : {z : (unit B).CplTot // (unit B).cpl.proj z = x}) :
    ((unit B).cpl.fibre x).FLE s t ↔ cplIdx s.1.1.2 ≤ cplIdx t.1.1.2 := by
  have : Subsingleton {e : B // (unit B).proj e = x} :=
    ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  change ((unit B).fibre x).cpl.FLE (toCpl s.1 x s.2) (toCpl t.1 x t.2) ↔ _
  rw [OneTrussStr.Cpl.cpl_fLE_iff_idx, idx_toCpl_unit s.1 (x := x) s.2,
    idx_toCpl_unit t.1 (x := x) t.2]

/-- **The completed unit bundle coarsens to the closed bundle.** -/
def unitCplHom : Hom (unit B).cpl (closedBundle B) where
  toFun := unitCplToClosed
  proj_toFun _ := rfl
  frame_mono _ s t h := (closedBundle_fLE _ _).2 ((unit_cpl_fLE_iff s t).1 h)

/-- **The closed bundle coarsens to the completed unit bundle.** -/
def closedToUnitHom : Hom (closedBundle B) (unit B).cpl where
  toFun := closedToUnitCpl
  proj_toFun _ := rfl
  frame_mono _ s t h := (unit_cpl_fLE_iff _ _).2 (by
    change cplIdx (cplPtOf _ _) ≤ cplIdx (cplPtOf _ _)
    rw [cplIdx_cplPtOf, cplIdx_cplPtOf]
    exact (closedBundle_fLE _ _).1 h)

theorem isCoarsening_unitCplHom : (unitCplHom (B := B)).IsCoarsening := by
  rw [← Hom.isCoarsening_toHomOver_iff, HomOver.isCoarsening_iff']
  refine ⟨fun e he => ?_, fun x y hy => ⟨closedToUnitCpl y, hy, unitCplToClosed_closedToUnitCpl y⟩⟩
  change (closedBundle B).dim (closedPt _ _) = 1
  rw [closedBundle_dim_closedPt]
  rw [unit_cpl_dim] at he
  split_ifs at he ⊢ with h
  · rfl
  · exact absurd he (by decide)

theorem isCoarsening_closedToUnitHom : (closedToUnitHom (B := B)).IsCoarsening := by
  rw [← Hom.isCoarsening_toHomOver_iff, HomOver.isCoarsening_iff']
  refine ⟨fun e he => ?_, fun x y hy => ⟨unitCplToClosed y, hy, closedToUnitCpl_unitCplToClosed y⟩⟩
  change (unit B).cpl.dim (closedToUnitCpl e) = 1
  rw [unit_cpl_dim]
  change (if cplIdx (cplPtOf _ _) = 1 then (1 : Fin 2) else 0) = 1
  rw [cplIdx_cplPtOf]
  have he' : (closedBundle B).dim (closedPt e.1.1 e.1.2.down.idx) = 1 := he
  rw [closedBundle_dim_closedPt] at he'
  split_ifs at he' ⊢ with h
  · rfl
  · exact absurd he' (by decide)

end Bundle

namespace STower

variable {B : PartOrd.{u}} {E : PartOrd.{u}} (p : Bundle B E)

/-- **The completed bottom bundle under the pulled-back completion**: `p̄ ⊳ r^* T̄`, with
`r = p.cplRetr` the retraction of the completed bundle. -/
abbrev cplCons {k : ℕ} {F : PartOrd.{u}} (T : STower E k F) :
    STower B (k + 1) (pullTop T.completion.tower (E' := PartOrd.of p.CplTot) p.cplRetr) :=
  cons (E := PartOrd.of p.CplTot) p.cpl (T.completion.tower.pull (E' := PartOrd.of p.CplTot)
    p.cplRetr)

/-- **The completion of `p ⊳ T` is `p̄ ⊳ r^* T̄`**, by an injective endpoint-preserving coarsening
commuting with the retractions to the old top total poset. -/
theorem exists_completion_cons : ∀ {k : ℕ} {F : PartOrd.{u}} (T : STower E k F),
    ∃ f : (cons p T).completion.top →o pullTop T.completion.tower (E' := PartOrd.of p.CplTot)
        p.cplRetr,
      (cons p T).completion.tower.IsEPCoarsening (cplCons p T) f ∧ Function.Injective f ∧
        ∀ z, T.completion.retr (pullMap T.completion.tower (E' := PartOrd.of p.CplTot)
          p.cplRetr (f z)) = (cons p T).completion.retr z
  | 0, _, base => by
    let c := Bundle.pullbackFst p (OrderHom.id : B →o B)
    have hc := Bundle.pullbackFst_fib_isEPC (p' := p) (OrderHom.id : B →o B)
    refine ⟨c.cplFun fun x => (hc x).isEndSurj, ⟨OrderHom.id, rfl, c.cpl _, rfl,
      c.cpl_isCoarsening hc, fun x => (c.cpl_fib_isEPC hc x).2⟩, fun z w h => ?_, fun z => ?_⟩
    · have h₁ := congrArg (fun v => v.1.1) h
      exact c.cplFun_eq_of_fst _ (Bundle.pullbackFst_fib_injective _)
        ((c.cplFun_fst _ z).symm.trans (h₁.trans (c.cplFun_fst _ w))) h
    · exact (c.cplRetr_cplFun _ z).trans rfl
  | _ + 1, _, snoc T q => by
    obtain ⟨f', hf', hi', hr'⟩ := exists_completion_cons T
    let pm := pullMap T.completion.tower (E' := PartOrd.of p.CplTot) p.cplRetr
    let c₁ := (Bundle.HomOver.id q).pull (cons p T).completion.retr T.completion.retr
      (pm.comp f') hr'
    have hc₁ := Bundle.pull_id_fib_isEPC (p' := q) (cons p T).completion.retr
      T.completion.retr (pm.comp f') hr'
    let c₂ := c₁.cpl fun x => (hc₁ x).isEndSurj
    let c₃ := c₂.liftPullback pm f' fun _ => rfl
    refine ⟨c₃.toFun, ⟨f', hf', c₃, rfl, c₂.isCoarsening_liftPullback pm f' (fun _ => rfl)
      (c₁.cpl_isCoarsening hc₁), c₂.isEndPres_liftPullback pm f' (fun _ => rfl)
        fun x => (c₁.cpl_fib_isEPC hc₁ x).2⟩, fun z w h => ?_, fun z => ?_⟩
    · have h₁ : f' z.1.1 = f' w.1.1 := congrArg (fun v => v.1.1) h
      have h₂ : c₁.cplFun (fun x => (hc₁ x).isEndSurj) z =
          c₁.cplFun (fun x => (hc₁ x).isEndSurj) w := congrArg (fun v => v.1.2) h
      exact c₁.cplFun_eq_of_fst _ (Bundle.pull_id_fib_injective _ _ _ hr') (hi' h₁) h₂
    · exact congrArg (fun v => v.1.2) (c₁.cplRetr_cplFun (fun x => (hc₁ x).isEndSurj) z)

end STower

namespace LSTower

variable {B : PartOrd.{u}} {E : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **The completed bottom bundle under the pulled-back completion** `p̄ ⊳ r^* Ā`, labelled. -/
abbrev cplCons (p : Bundle B E) (A : LSTower E n C) : LSTower B (n + 1) C :=
  (A.completion.pull (E' := PartOrd.of p.CplTot) p.cplRetr).cons (E := PartOrd.of p.CplTot) p.cpl

/-- **The completion commutes with splitting off the bottom bundle** (Wei, Constr. 3.4): the
completion of `p ⊳ A` is isomorphic to `p̄ ⊳ r^* Ā`, the completed bottom bundle with the
completion of `A` pulled back along the retraction `r` of `p̄`, by an endpoint-preserving
labelled isomorphism. -/
theorem exists_isIso_completion_cons (p : Bundle B E) (A : LSTower E n C) :
    ∃ c : Coarsening (A.cons p).completion (A.cplCons p), c.IsEP ∧ c.IsIso ∧
      ∀ z, A.tower.completion.retr (STower.pullMap A.tower.completion.tower
        (E' := PartOrd.of p.CplTot) p.cplRetr (c.toFun z)) =
          (STower.cons p A.tower).completion.retr z := by
  obtain ⟨f, hf, hi, hr⟩ := STower.exists_completion_cons p A.tower
  let c : Coarsening (A.cons p).completion (A.cplCons p) :=
    ⟨f, hf.isCoarsening, comp_label_eq
      (F₁ := f.monotone.functor ⋙
        (STower.pullMap A.tower.completion.tower (E' := PartOrd.of p.CplTot)
          p.cplRetr).monotone.functor ⋙ A.tower.completion.retr.monotone.functor)
      (F₂ := (STower.cons p A.tower).completion.retr.monotone.functor) hr A.label⟩
  exact ⟨c, hf, isIso_of_isEP_of_injective c hf hi, hr⟩

/-- **The completion of `𝕋 × A` is `𝕋̄ × Ā`**: completing a tower with an open unit level
underneath gives the closed level underneath the completion. -/
theorem exists_isIso_completion_cons_unit (A : LSTower B n C) :
    ∃ c : Coarsening (A.cons (Bundle.unit B)).completion (closedCons A.completion), c.IsIso := by
  obtain ⟨c, -, hc, -⟩ := exists_isIso_completion_cons (Bundle.unit B) A
  have hr : ((Bundle.unit B).cplRetr : PartOrd.of (Bundle.unit B).CplTot →o B) =
      (Bundle.unit B).cpl.proj := OrderHom.ext _ _ (funext (Bundle.unit B).proj_cplRetr)
  have hV : ∃ g : Coarsening (A.completion.pull (E' := PartOrd.of (Bundle.unit B).CplTot)
      (Bundle.unit B).cplRetr) (A.completion.pull (Bundle.unit B).cpl.proj), g.IsIso := by
    rw [hr]; exact ⟨Coarsening.id _, Coarsening.isIso_id _⟩
  obtain ⟨j, hj⟩ := exists_isIso_cons_pull Bundle.unitCplHom Bundle.isCoarsening_unitCplHom
    Bundle.closedToUnitHom Bundle.isCoarsening_closedToUnitHom hV
  exact ⟨c.comp j, hc.comp hj⟩

/-- **Endpoint-preserving coarsenings extend to the completions** as endpoint-preserving
labelled coarsenings, sending old cells to old cells and commuting with the retractions
(`STower.Completion.exists_coarseningExtends`, with the labels carried by the retractions). -/
theorem Coarsening.exists_completion {A D : LSTower B n C} (c : Coarsening A D) (hc : c.IsEP) :
    ∃ c' : Coarsening A.completion D.completion, c'.IsEP ∧
      (∀ x, c'.toFun (A.tower.completion.incl x) = D.tower.completion.incl (c.toFun x)) ∧
      ∀ z, D.tower.completion.retr (c'.toFun z) = c.toFun (A.tower.completion.retr z) := by
  obtain ⟨Fm, ⟨-, hi, hr, -⟩, hEP⟩ := STower.Completion.exists_coarseningExtends hc
  refine ⟨⟨Fm, hEP.isCoarsening, ?_⟩, hEP, hi, hr⟩
  change Fm.monotone.functor ⋙ D.tower.completion.retr.monotone.functor ⋙ D.label =
    A.tower.completion.retr.monotone.functor ⋙ A.label
  rw [← c.label]
  exact comp_label_eq (F₁ := Fm.monotone.functor ⋙ D.tower.completion.retr.monotone.functor)
    (F₂ := A.tower.completion.retr.monotone.functor ⋙ c.toFun.monotone.functor) hr D.label

end LSTower

namespace LSTower

variable {B : PartOrd.{0}} {m n : ℕ} {P : Type u₁} [PartialOrder P]

/-- **Completions of fibrewise-open towers reflect compact combinatorial conicality along
coarsenings**: a coarsening of a fibrewise-open tower is endpoint-preserving, so it extends to an
endpoint-preserving coarsening of the completions. -/
theorem Coarsening.isCompactCombConicalAt_completion {A D : LSTower B n P} (c : Coarsening A D)
    (hA : A.tower.IsFibOpen) (hD : ∀ y, D.completion.IsCompactCombConicalAt y)
    (z : A.completion.top) : A.completion.IsCompactCombConicalAt z := by
  obtain ⟨c', hc', -, -⟩ := c.exists_completion (c.isEP_of_isFibOpen hA)
  exact (hc'.isCompactCombConicalAt_iff z).1 (hD _)

/-- **Completed open unit levels, pointwise**: the completion of `𝕋 × A` is isomorphic to
`𝕋̄ × Ā`, and it is compact combinatorially conical at every cell over a cell of `Ā` where `Ā` is
(MD arXiv:2208.13758, Lemma 2.3.1 (1), compact case, via `isCompactCombConicalAt_closedCons`). -/
theorem exists_isIso_completion_cons_unit_conical (A : LSTower B m P) :
    ∃ c : Coarsening (A.cons (Bundle.unit B)).completion (closedCons A.completion), c.IsIso ∧
      ∀ z, A.completion.IsCompactCombConicalAt
        (STower.pullMap A.completion.tower (closedProj B) (c.toFun z)) →
          (A.cons (Bundle.unit B)).completion.IsCompactCombConicalAt z := by
  obtain ⟨c, hc⟩ := exists_isIso_completion_cons_unit A
  exact ⟨c, hc, fun z h => (hc.isEP.isCompactCombConicalAt_iff z).1
    (isCompactCombConicalAt_closedCons _ _ h)⟩

/-- **Completed open unit levels keep compact combinatorial conicality** (MD arXiv:2208.13758,
Lemma 2.3.1 (1), compact case): if the completion of `A` is compact combinatorially conical
everywhere, so is the completion of `𝕋 × A`. -/
theorem isCompactCombConicalAt_completion_cons_unit (A : LSTower B m P)
    (hA : ∀ y, A.completion.IsCompactCombConicalAt y) (z : (A.cons (Bundle.unit B)).completion.top) :
    (A.cons (Bundle.unit B)).completion.IsCompactCombConicalAt z := by
  obtain ⟨c, -, hc⟩ := exists_isIso_completion_cons_unit_conical A
  exact hc z (hA _)

/-- **Completed shifts**: if the completion of `U` is compact combinatorially conical everywhere,
so is the completion of `𝕋ᵏ × U`. -/
theorem isCompactCombConicalAt_completion_shift (U : LSTower B (m + 1) P)
    (hU : ∀ y, U.completion.IsCompactCombConicalAt y) :
    (k : ℕ) → ∀ z, (U.shift k).completion.IsCompactCombConicalAt z
  | 0, z => hU z
  | k + 1, z => isCompactCombConicalAt_completion_cons_unit (U.shift k)
      (isCompactCombConicalAt_completion_shift U hU k) z

/-- **The completed open cube is compact combinatorially conical everywhere** (over a point):
it is the closed cube. -/
theorem isCompactCombConicalAt_completion_unitL [Subsingleton B] (K : B ⥤ P) :
    (n : ℕ) → ∀ z, (unitL B n K).completion.IsCompactCombConicalAt z
  | 0, z => isCompactCombConicalAt_of_zero _ z
  | n + 1, z => by
    have e : unitL B (n + 1) K = (unitL B n K).cons (Bundle.unit B) := by
      change (⟨B, STower.unit B (n + 1), K⟩ : LSTower B (n + 1) P) =
        ⟨B, STower.cons (Bundle.unit B) (STower.unit B n), K⟩
      rw [STower.cons_unit_unit_univ]
    revert z
    rw [e]
    exact isCompactCombConicalAt_completion_cons_unit _
      (isCompactCombConicalAt_completion_unitL K n)

/-- **Completions of cube cones** (MD arXiv:2208.13758, Obs. 2.2.24 (2), the local step): if a
fibrewise-open tower `N` is a cube times a cone, `N ≅ O𝕋ⁿ` on a point cone or `N ≅ O𝕋ᵏ × U`, and
in the second case the completion of the cone `U` is compact combinatorially conical everywhere,
then so is the completion of `N`. -/
theorem IsCubeCone.isCompactCombConicalAt_completion [Subsingleton B] {N : LSTower B n P}
    (hN : N.IsCubeCone) (hO : N.tower.IsFibOpen)
    (hU : ∀ (m k : ℕ) (h : m + k + 1 = n) (U : LSTower B (m + 1) P), U.IsStratOpenCone →
      (∃ c : Coarsening N (h ▸ U.shift k), c.IsIso) → ∀ y, U.completion.IsCompactCombConicalAt y)
    (z : N.completion.top) : N.completion.IsCompactCombConicalAt z := by
  rcases hN with ⟨K, -, c, -⟩ | ⟨m, k, h, U, hUc, c, hc⟩
  · exact c.isCompactCombConicalAt_completion hO (isCompactCombConicalAt_completion_unitL K n) z
  · have hU' := hU m k h U hUc ⟨c, hc⟩
    subst h
    exact c.isCompactCombConicalAt_completion hO
      (isCompactCombConicalAt_completion_shift U hU' k) z

/-- **The closed normal form of a tower with compact combinatorially conical completion is a
compact combinatorial manifold diagram** (MD Defn. 2.2.16): compact combinatorial conicality
passes to the component splitting and along its endpoint-preserving normal form. -/
theorem isCompactCombMDiag_closedNF {A : LSTower B n P}
    (h : ∀ z, A.completion.IsCompactCombConicalAt z) : A.closedNF.IsCompactCombMDiag := by
  refine ⟨A.isStrat_closedNF, A.isFibClosed_closedNF, A.isEPNormal_closedNF, fun w => ?_⟩
  obtain ⟨z, rfl⟩ := A.completion.ccs.epnf.map.isCoarsening.surjective w
  exact ((isEPTop_epnf A.completion.ccs).1.isCompactCombConicalAt_iff z).2
    ((isCompactCombConicalAt_ccs_iff A.completion z).2 (h z))

/-- **The closed normal form of the open cube** is a compact combinatorial manifold diagram. -/
theorem isCompactCombMDiag_closedNF_unitL [Subsingleton B] (K : B ⥤ P) (n : ℕ) :
    (unitL B n K).closedNF.IsCompactCombMDiag :=
  isCompactCombMDiag_closedNF (isCompactCombConicalAt_completion_unitL K n)

end LSTower

end FCT.Truss

namespace FCT.Mesh.NMesh

open FCT.Truss

variable {n : ℕ} {P : Type} [PartialOrder P]

/-- **The realization of a closed normal form whose completion is compact combinatorially conical
is compact framed conical everywhere** (MD arXiv:2208.13758, Thm. 2.3.8, applied to
`LSTower.closedNF A`; the positive counterpart of `exists_not_compactFramedConicalAt_real_closedNF`). -/
theorem compactFramedConicalAt_real_closedNF
    {A : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P}
    (h : ∀ z, A.completion.IsCompactCombConicalAt z) (z) :
    CompactFramedConicalAt (realSupp A.closedNF) (realStrat A.closedNF) z :=
  (LSTower.isCompactCombMDiag_closedNF h).compactFramedConicalAt_realStrat z

end FCT.Mesh.NMesh

namespace FCT.Truss.Torus

open FCT.Mesh NMesh LSTower

/-- **The realized closed normal form of the completed open cube is compact framed conical at
every point**: the completion route (`exists_isIso_completion_cons_unit`) recovers the closed
cube of `compactFramedConicalAt_real_closedCube`. -/
theorem compactFramedConicalAt_real_closedNF_unitL {P : Type} [PartialOrder P]
    (K : PartOrd.of (FPos pointStrat.{0, 0}) ⥤ P) (n : ℕ) (z) :
    CompactFramedConicalAt (realSupp (unitL _ n K).closedNF)
      (realStrat (unitL _ n K).closedNF) z :=
  compactFramedConicalAt_real_closedNF (isCompactCombConicalAt_completion_unitL K n) z

end FCT.Truss.Torus
