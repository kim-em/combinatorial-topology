module

public import FCT.Truss.DenseTowerComparisonClass

/-!
# Every tower coarsening is realised (B4, `wt/briefs/N-fct-tower.md`)

The converse of `Corr.exists`: every diagram tower coarsening `r : TC n Z hZ` of a dense tower
presenting an FCT labelled tower `A` corresponds to an outgoing coarsening of `A`.

The recursion follows `TC`.  At height one this is `Corr.surj_zero`.  At height `n + 2`,
`r = ⟨r₁, r₂⟩`: by induction `r₁` corresponds to `R₁ : Out A.upper`, whose target is presented by
`TC.target r₁` (`Corr.exists`, `Corr.unique`).  `r₂` is a coarsening of the first bundle of
`fold (Z.toO) (TC.target r₁)`, realised by a first-level coarsening `c` with the same retained
family.  Over the legs of a singular that `c` deletes the presented maps are identities, so the
target of `R₁` is strictly trivial there (`TPres.trivOver_of_map_eq_id`, the converse of
`TPres.map_eq_id`), its classifier sends those legs to identities
(`TrivOver.isIdLabelled_clS`), and it descends along `c` (`LSTower.exists_descend`).  Putting
`p'` under the descended tower gives the target of the realising coarsening (`Out.join`).

## Main declarations

* `Bundle.Shape.exists_trivIso`: over an arrow with identity singular map the coordinates give a
  fibre isomorphism generating the arrow-fibre relation.
* **`TPres.trivOver_of_map_eq_id`**: a dense tower carrying an identity over an arrow presents a
  tower that is strictly trivial over it.
* `Bundle.Shape.exists_coarsening`: diagram coarsenings of a shape's labels are realised by
  bundle coarsenings with the same family.
* `LSTower.Out.exists_join`: joining along a cons tower.
* **`Corr.surj`**: every tower coarsening corresponds to an outgoing coarsening.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Coord

universe u

/-! ### Fibre isomorphisms over arrows with identity singular maps -/

/-- An open coordinate 1-truss along an equality of lengths. -/
def Coord.openCastIso {k k' : ℕ} (h : k = k') : (str (2 * k + 1) 1).Iso (str (2 * k' + 1) 1) :=
  h ▸ OneTrussStr.Iso.refl _

lemma Coord.openCastIso_apply {k k' : ℕ} (h : k = k') (c : Open k) :
    (Coord.openCastIso h).toOrderIso c = Open.cast h c := by
  subst h
  rfl

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}
  {O : OBundle} {pt : Fin O.n ≃ B} (S : p.Shape O pt)

/-- **Over an arrow with identity singular map the coordinates give a fibre isomorphism
generating the arrow-fibre relation.** -/
lemma exists_trivIso (a : Fin O.na) (hk : O.len (O.src a) = O.len (O.tgt a))
    (hs : ∀ j, (O.sing a j).val = j.val) :
    ∃ φ : (p.fibre (pt (O.src a))).Iso (p.fibre (pt (O.tgt a))),
      (∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e') ∧
        ∀ c, φ.toOrderIso (S.elt _ c) = S.elt _ (Open.cast hk c) := by
  let φ := (S.ps (O.src a)).trans ((Coord.openCastIso hk).trans (S.ps (O.tgt a)).symm)
  have he : ∀ c, φ.toOrderIso (S.elt _ c) = S.elt _ (Open.cast hk c) := fun c => by
    change (S.ps (O.tgt a)).toOrderIso.symm ((Coord.openCastIso hk).toOrderIso
      ((S.ps (O.src a)).toOrderIso ((S.ps (O.src a)).toOrderIso.symm c))) = _
    rw [OrderIso.apply_symm_apply, Coord.openCastIso_apply]
    rfl
  have hb : Bordism.ofIso (Coord.openCastIso hk) = openBordism (S.singHom a) :=
    eq_openBordism (S.singHom a) _ fun j => by
      change (Coord.openCastIso hk).toOrderIso (Open.sing j) ≤ Open.sing (O.sing a j)
      rw [Coord.openCastIso_apply, Open.cast_sing]
      exact le_of_eq (congrArg Open.sing (Fin.ext (hs j).symm))
  refine ⟨φ, fun e e' => ?_, he⟩
  obtain ⟨c, rfl⟩ : ∃ c, e = S.elt _ c := ⟨_, (OrderIso.symm_apply_apply _ _).symm⟩
  obtain ⟨c', rfl⟩ : ∃ c', e' = S.elt _ c' := ⟨_, (OrderIso.symm_apply_apply _ _).symm⟩
  rw [S.le_iff_openRel, he, ← Subtype.coe_le_coe, S.elt_le_elt_iff]
  have := congrFun (congrFun (congrArg Bordism.rel hb) c) c'
  change ((Coord.openCastIso hk).toOrderIso c ≤ c') = openRel (S.singHom a) c c' at this
  rw [← this, Coord.openCastIso_apply]

end Bundle.Shape

/-! ### Identity presented maps give strict triviality -/

variable {C : Type} [Category.{0} C]

lemma isIdLabelled_of_lmor_eq_id {E : Type u} [PartialOrder E] (L : E ⥤ C) {x y : E} (h : x ≤ y)
    {Y : C} (e : lmor L h = (catLevel C).id Y) : IsIdLabelled L h := by
  have hY : L.obj y = Y := congrArg (fun m : (Σ a b : C, a ⟶ b) => m.2.1) e
  subst hY
  exact (lmor_eq_id_iff L h).1 e

lemma TrivOver.congr {n : ℕ} {B F : PartOrd.{u}} {T : STower B (n + 1) F} {L : F ⥤ C}
    {x y x' y' : B} (h : TrivOver n T L x y) (hx : x = x') (hy : y = y') :
    TrivOver n T L x' y' := by
  subst hx hy
  exact h

lemma ZBundle.map_eq_id_fib {G : Graph} {M : Level} {W : ZBundle G M} (hW : W.Typed)
    {a : Fin G.na} {Y : Zigzag M} (h : W.map a = ZMap.id Y) :
    W.map a = ZMap.id (W.fib (G.src a)) :=
  h.trans (congrArg ZMap.id ((congrArg ZMap.dom h).symm.trans (hW.dom a)))

/-- **A presented identity is strictly trivial**: the converse of `TPres.map_eq_id`. -/
theorem TPres.trivOver_of_map_eq_id : ∀ (n : ℕ) {B F : PartOrd.{u}} (T : STower B (n + 1) F)
    (L : F ⥤ C) {G : Graph} (pt : Fin G.n ≃ B) (W : ZBundle G ((catLevel C).iter n)) (hW : W.OK),
    TPres n T L pt W hW → ∀ a, W.map a = ZMap.id (W.fib (G.src a)) →
      TrivOver n T L (pt (G.src a)) (pt (G.tgt a))
  | 0, _, _, T, L, G, pt, W, hW, P, a, hm => by
    cases T with | snoc T₀ p =>
    cases T₀
    obtain ⟨hcod, hs, -, hsc, hrc⟩ :=
      (ZMap.eq_id_iff (W.map a)).1 (hm.trans (congrArg ZMap.id (hW.dom a).symm))
    have hk : (W.toO hW.typed).len (G.src a) = (W.toO hW.typed).len (G.tgt a) :=
      congrArg Zigzag.len ((hW.dom a).symm.trans (hcod.symm.trans (hW.cod a)))
    have hs' : ∀ j, ((W.toO hW.typed).sing a j).val = j.val := fun j => by
      simp only [ZBundle.toO, Fin.val_cast]
      exact hs _
    have hrd : ∀ i : Fin ((W.toO hW.typed).len (G.tgt a) + 1),
        regDual ((W.toO hW.typed).sing a) i = Fin.cast (by rw [hk]) i := fun i =>
      Fin.ext ((regDual_val_congr _ (fun j : Fin _ => j) hk (fun j => hs' j) i i rfl).trans
        (by rw [regDual_id]; rfl))
    obtain ⟨φ, hφ, he⟩ := P.S.exists_trivIso a hk hs'
    refine ⟨φ, hφ, fun e h => ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, e = P.S.elt _ c := ⟨_, (OrderIso.symm_apply_apply _ _).symm⟩
    rcases Open.cases c with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · let i' : Fin ((W.toO hW.typed).len (G.tgt a) + 1) := Fin.cast (by rw [hk]) i
      have h₁ := isIdLabelled_of_lmor_eq_id L (P.S.rc_le a i') ((P.regC a i').symm.trans (hrc _))
      refine isIdLabelled_congr L _ h ?_ ?_ h₁
      · exact congrArg (fun c => (P.S.elt _ c).1) (congrArg Open.reg ((hrd i').trans (Fin.ext rfl)))
      · rw [he, Open.cast_reg]
    · have h₁ := isIdLabelled_of_lmor_eq_id L (P.S.sing_le a j) ((P.singC a j).symm.trans (hsc _))
      refine isIdLabelled_congr L _ h rfl ?_ h₁
      rw [he, Open.cast_sing]
      exact congrArg (fun c => (P.S.elt _ c).1) (congrArg Open.sing (Fin.ext (hs' j)))
  | n + 1, _, _, T, L, G, pt, W, hW, P, a, hm => by
    obtain ⟨hcod, hs, -, hsc, hrc⟩ :=
      (ZMap.eq_id_iff (W.map a)).1 (hm.trans (congrArg ZMap.id (hW.dom a).symm))
    have hk : (W.toO hW.typed).len (G.src a) = (W.toO hW.typed).len (G.tgt a) :=
      congrArg Zigzag.len ((hW.dom a).symm.trans (hcod.symm.trans (hW.cod a)))
    have hs' : ∀ j, ((W.toO hW.typed).sing a j).val = j.val := fun j => by
      simp only [ZBundle.toO, Fin.val_cast]
      exact hs _
    have hrd : ∀ i : Fin ((W.toO hW.typed).len (G.tgt a) + 1),
        regDual ((W.toO hW.typed).sing a) i = Fin.cast (by rw [hk]) i := fun i =>
      Fin.ext ((regDual_val_congr _ (fun j : Fin _ => j) hk (fun j => hs' j) i i rfl).trans
        (by rw [regDual_id]; rfl))
    have hUO := unfold_ok hW
    obtain ⟨φ, hφ, he⟩ := P.shape.exists_trivIso a hk hs'
    refine ⟨φ, hφ, fun e => ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, e = P.shape.elt _ c := ⟨_, (OrderIso.symm_apply_apply _ _).symm⟩
    rcases Open.cases c with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · let i' : Fin ((W.toO hW.typed).len (G.tgt a) + 1) := Fin.cast (by rw [hk]) i
      have hm' := ZBundle.map_eq_id_fib hUO.typed ((unfold_map_rc W hW.typed a i').trans (hrc _))
      refine (TPres.trivOver_of_map_eq_id n _ L _ _ hUO P.upper _ hm').congr ?_ ?_
      · rw [OBundle.total_src]
        simp only [OBundle.TArr.src, Bundle.Shape.totEquiv_apply, Bundle.Shape.tot_vtx]
        exact congrArg (fun c => (P.shape.elt _ c).1) (Coord.ext (Fin.ext (by
          simp only [rPos_val, Open.reg_val]; rw [hrd]; rfl)))
      · rw [OBundle.total_tgt]
        simp only [OBundle.TArr.tgt, Bundle.Shape.totEquiv_apply, Bundle.Shape.tot_vtx]
        rw [he]
        exact congrArg (fun c => (P.shape.elt _ c).1) (Coord.ext (Fin.ext (by
          simp only [rPos_val, Open.cast_idx, Open.reg_val]; rfl)))
    · have hm' := ZBundle.map_eq_id_fib hUO.typed ((unfold_map_sc W hW.typed a j).trans (hsc _))
      refine (TPres.trivOver_of_map_eq_id n _ L _ _ hUO P.upper _ hm').congr ?_ ?_
      · rw [OBundle.total_src]
        simp only [OBundle.TArr.src, Bundle.Shape.totEquiv_apply, Bundle.Shape.tot_vtx]
        exact congrArg (fun c => (P.shape.elt _ c).1) (Coord.ext (Fin.ext (by
          simp only [sPos_val, Open.sing_val])))
      · rw [OBundle.total_tgt]
        simp only [OBundle.TArr.tgt, Bundle.Shape.totEquiv_apply, Bundle.Shape.tot_vtx]
        rw [he]
        exact congrArg (fun c => (P.shape.elt _ c).1) (Coord.ext (Fin.ext (by
          simp only [sPos_val, Open.cast_idx, Open.sing_val]; rw [hs'])))


/-! ### Coordinate families of shapes -/

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}
  {O : OBundle} {pt : Fin O.n ≃ B} (S : p.Shape O pt)

/-- The family of fibre subsets of a coordinate family. -/
def famSet (R : ∀ b, Fin (O.len b) → Bool) (x : B) : Set {e : E // p.proj e = x} :=
  {a | ∃ b j, pt b = x ∧ (S.sg b j).1.1 = a.1 ∧ R b j = true}

lemma mem_famSet_iff (R : ∀ b, Fin (O.len b) → Bool) (b : Fin O.n) (j : Fin (O.len b)) :
    (S.sg b j).1 ∈ S.famSet R (pt b) ↔ R b j = true := by
  refine ⟨?_, fun h => ⟨b, j, rfl, rfl, h⟩⟩
  rintro ⟨b', j', hb, hj, h⟩
  obtain rfl := pt.injective hb
  obtain rfl : j' = j := (S.sg b').injective (Subtype.ext (Subtype.ext hj))
  exact h

lemma dim_of_mem_famSet {R : ∀ b, Fin (O.len b) → Bool} {x : B} {a : {e : E // p.proj e = x}}
    (h : a ∈ S.famSet R x) : (p.fibre x).dim a = 0 := by
  obtain ⟨b, j, rfl, hj, -⟩ := h
  rw [← p.dim_val, ← hj, p.dim_val]
  exact (S.sg b j).2

lemma forwardClosed_path {R : ∀ b, Fin (O.len b) → Bool} (hR : O.ForwardClosed R)
    {b b' : Fin O.n} (hp : Relation.ReflTransGen (fun c c' => ∃ a, O.src a = c ∧ O.tgt a = c') b b')
    (j : Fin (O.len b)) (hj : R b j = true) :
    R b' ((S.sg b').symm (p.sing (S.le_of_path hp) (S.sg b j))) = true := by
  induction hp with
  | refl => rw [sing_refl, Equiv.symm_apply_apply]; exact hj
  | tail hp hs ih =>
    obtain ⟨a, rfl, rfl⟩ := hs
    have h₂ := hR a _ ih
    have e : O.sing a ((S.sg (O.src a)).symm (p.sing (S.le_of_path hp) (S.sg b j))) =
        (S.sg (O.tgt a)).symm (p.sing (S.le_of_path (hp.tail ⟨a, rfl, rfl⟩)) (S.sg b j)) := by
      apply (S.sg _).injective
      rw [Equiv.apply_symm_apply, S.sg_sing, Equiv.apply_symm_apply, sing_trans]
    rwa [e] at h₂

lemma famSet_isForwardStable {R : ∀ b, Fin (O.len b) → Bool} (hR : O.ForwardClosed R) :
    p.IsForwardStable (S.famSet R) := by
  rintro x y hxy s ⟨b, j, rfl, hj, hR'⟩
  obtain ⟨b', rfl⟩ := pt.surjective y
  have hs : s = S.sg b j := Subtype.ext (Subtype.ext hj.symm)
  subst hs
  have := S.forwardClosed_path hR (S.gen b b' hxy) j hR'
  refine ⟨b', _, rfl, ?_, this⟩
  rw [Equiv.apply_symm_apply]

/-- **Forward-closed coordinate families are realised by bundle coarsenings.** -/
lemma exists_coarsening {R : ∀ b, Fin (O.len b) → Bool} (hR : O.ForwardClosed R) :
    ∃ (E' : Type u) (_ : PartialOrder E') (p' : Bundle B E') (c : Bundle.Hom p p'),
      c.IsCoarsening ∧ ∀ b j, (S.sg b j).1 ∈ c.retFam (pt b) ↔ R b j = true := by
  obtain ⟨E', _, p', c, hc, hret⟩ :=
    p.exists_retFam_eq (S.famSet R) (S.famSet_isForwardStable hR) fun _ _ h => S.dim_of_mem_famSet h
  exact ⟨E', _, p', c, hc, fun b j => by rw [hret]; exact S.mem_famSet_iff R b j⟩

end Bundle.Shape

/-! ### Joining along a cons tower -/

namespace LSTower

lemma Out.exists_join_aux {B : PartOrd.{u}} {n : ℕ} {A : LSTower B (n + 2) C} {F E' : PartOrd.{u}}
    (L : F ⥤ C) (p' : Bundle B E') (T' : STower E' (n + 1) F) (c : Bundle.Hom A.first p')
    (hc : c.IsCoarsening)
    (h : Coarsening A.upper
      ⟨_, T'.pull c.toFun, (STower.pullMap T' c.toFun).monotone.functor ⋙ L⟩)
    (Q : Out A.upper → Prop) (hQ : Q ⟨_, h⟩) :
    ∀ X : Σ E : PartOrd.{u}, Bundle B E × STower E (n + 1) F, X = ⟨E', p', T'⟩ →
      ∃ (c₀ : Bundle.Hom A.first X.2.1) (_ : c₀.IsCoarsening)
        (h₀ : Coarsening A.upper
          ⟨_, X.2.2.pull c₀.toFun, (STower.pullMap X.2.2 c₀.toFun).monotone.functor ⋙ L⟩),
        c₀.retFam = c.retFam ∧ Q ⟨_, h₀⟩ := by
  rintro X rfl
  exact ⟨c, hc, h, rfl, hQ⟩

/-- **Joining along a cons tower**: a first-level coarsening `c : A.first → p'` and a coarsening
of the upper tower into the pullback of `D'` along `c` give an outgoing coarsening of `A`, into
`p'` under `D'`, with a split whose first-level part has the retained family of `c` and whose
upper part is the given one. -/
lemma Out.exists_join_cons {B : PartOrd.{u}} {n : ℕ} {A : LSTower B (n + 2) C} {E' : PartOrd.{u}}
    (p' : Bundle B E') (D' : LSTower E' (n + 1) C) (c : Bundle.Hom A.first p')
    (hc : c.IsCoarsening) (h : Coarsening A.upper (D'.pull c.toFun)) (Q : Out A.upper → Prop)
    (hQ : Q ⟨_, h⟩) : ∃ (R : Out A) (s : Out.Split R), s.c.retFam = c.retFam ∧ Q s.up := by
  obtain ⟨c₀, hc₀, h₀, hret, hQ₀⟩ := Out.exists_join_aux D'.label p' D'.tower c hc h Q hQ
    (STower.cons p' D'.tower).uncons (STower.uncons_cons p' D'.tower)
  exact ⟨_, Out.joinSplit ⟨D'.top, STower.cons p' D'.tower, D'.label⟩ c₀ hc₀ h₀, hret, hQ₀⟩

end LSTower

/-! ### Realisation -/

open scoped IterDec

variable [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]

/-- **Every tower coarsening corresponds to an outgoing coarsening.** -/
theorem Corr.surj : ∀ (n : ℕ) {B : PartOrd.{0}} (A : LSTower B (n + 1) C) {G : Graph}
    (pt : Fin G.n ≃ B) (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK)
    (P : TPres n A.tower A.label pt Z hZ) (r : TC n Z hZ),
    ∃ R : LSTower.Out A, Corr n A pt Z hZ P R r
  | 0, _, ⟨_, .snoc .base _, _⟩, _, _, _, _, P, r => Corr.surj_zero P r
  | n + 1, _, A, _, pt, Z, hZ, P, ⟨r₁, r₂⟩ => by
    obtain ⟨R₁, h₁⟩ := Corr.surj n A.upper P.shape.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ)
      P.upper r₁
    obtain ⟨r₁', h₁', ⟨W⟩⟩ := Corr.exists n A.upper P.shape.totEquiv (Z.unfold hZ.typed)
      (unfold_ok hZ) P.upper R₁
    obtain rfl : r₁ = r₁' := Corr.unique h₁ h₁'
    have hW : (TC.target r₁).OK := TC.target_ok' (catLevel_lawful C) (unfold_ok hZ) r₁
    let S := P.shape
    obtain ⟨E', _, p', c, hc, hret⟩ := S.exists_coarsening (R := BCoarsening.ret r₂) r₂.closed
    have hU : R₁.tgt.tower.IsFibOpen := STower.IsFibOpen.of_isCoarsening R₁.map.isCoarsening
      (TPres.isFibOpen n _ _ _ _ _ P.upper)
    have hleg : ∀ (t : (Z.toO hZ.typed).TArr) {Y : Zigzag ((catLevel C).iter n)}
        (_ : (TC.target r₁).map ((Z.toO hZ.typed).enc t) = ZMap.id Y),
        IsIdLabelled (LSTower.clS (n + 1) R₁.tgt hU)
          (S.tot_le_of_tRel ⟨(Z.toO hZ.typed).enc t, rfl, rfl⟩) := fun t _ e =>
      TrivOver.isIdLabelled_clS n R₁.tgt hU _
        (TPres.trivOver_of_map_eq_id n _ _ _ _ _ W _ (ZBundle.map_eq_id_fib hW.typed e))
    have hN : ∀ x, A.first.nonTriv (LSTower.clS (n + 1) R₁.tgt hU) x ⊆ c.retFam x := by
      intro x s hs
      by_contra hns
      obtain ⟨b, rfl⟩ := pt.surjective x
      obtain ⟨j, rfl⟩ : ∃ j, s = (S.sg b j).1 :=
        ⟨(S.sg b).symm ⟨s, hs.1⟩, by rw [Equiv.apply_symm_apply]⟩
      have ht : ((fold (Z.toO hZ.typed) (TC.target r₁)).X (fold_typed _ _) b).Triv j := by
        by_contra hnt
        exact hns ((hret b j).2 ((retFamily_feasible r₂).2 b j (nonTriv_eq_true.2 hnt)))
      have e₁ : (TC.target r₁).map ((Z.toO hZ.typed).enc (.fwd b j)) = ZMap.id _ := ht.2.2.1
      have e₂ : (TC.target r₁).map ((Z.toO hZ.typed).enc (.bwd b j)) = ZMap.id _ := ht.2.2.2
      refine hs.2 fun r hr => ?_
      have hsj : (S.sg b j).1 = S.elt b (Open.sing j) := rfl
      rcases S.eq_of_lt_sing b j (hsj ▸ hr) with rfl | rfl
      · refine (isIdLabelled_congr (LSTower.clS (n + 1) R₁.tgt hU) _ (S.fwd_le b j) ?_ ?_
          (hleg _ e₁) : _)
        · rw [OBundle.total_src]
          simp only [OBundle.TArr.src, Bundle.Shape.tot_vtx]
          exact congrArg (fun c => (S.elt b c).1) (Coord.ext (Fin.ext (by
            simp only [rPos_val, Open.reg_val])))
        · rw [OBundle.total_tgt]
          simp only [OBundle.TArr.tgt, Bundle.Shape.tot_vtx]
          exact congrArg (fun c => (S.elt b c).1) (Coord.ext (Fin.ext (by
            simp only [sPos_val, Open.sing_val])))
      · refine (isIdLabelled_congr (LSTower.clS (n + 1) R₁.tgt hU) _ (S.bwd_le b j) ?_ ?_
          (hleg _ e₂) : _)
        · rw [OBundle.total_src]
          simp only [OBundle.TArr.src, Bundle.Shape.tot_vtx]
          exact congrArg (fun c => (S.elt b c).1) (Coord.ext (Fin.ext (by
            simp only [rPos_val, Open.reg_val])))
        · rw [OBundle.total_tgt]
          simp only [OBundle.TArr.tgt, Bundle.Shape.tot_vtx]
          exact congrArg (fun c => (S.elt b c).1) (Coord.ext (Fin.ext (by
            simp only [sPos_val, Open.sing_val])))
    obtain ⟨D', -, k, hk⟩ :=
      LSTower.exists_descend (E' := PartOrd.of E') (p' := p') hc R₁.tgt hU hN
    obtain ⟨k', hkk', -⟩ := hk
    have hQ₁ : Corr n A.upper P.shape.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ) P.upper
        ⟨_, R₁.map.comp k⟩ r₁ :=
      Corr.of_equiv h₁ ⟨k, rfl⟩ ⟨k', LSTower.Coarsening.ext fun e => by
        have := congrArg (fun m => m.toFun (R₁.map.toFun e)) hkk'
        simpa using this⟩
    have key := LSTower.Out.exists_join_cons (E' := PartOrd.of E') p' D' c hc (R₁.map.comp k)
      (fun R' : LSTower.Out A.upper =>
        Corr n A.upper P.shape.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ) P.upper R' r₁) hQ₁
    obtain ⟨R, s, hsr, hQ⟩ := key
    exact ⟨R, s, hQ, fun b j => by rw [hsr]; exact (hret b j).symm⟩

end FCT.Truss
