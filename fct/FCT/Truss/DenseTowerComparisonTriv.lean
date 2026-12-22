module

public import FCT.Truss.DenseTowerComparisonPres

/-!
# Presented identities (B4, towards PR 6 of `wt/briefs/N-fct-tower.md`)

Diagram's tower coarsenings at height `n + 2` coarsen the first bundle over the fixed base with
labels read off the coarsened upper tower, `fold (Z.toO) (TC.target R')`
(`Diagram.Theory.Normalize.ZTower`).  For an FCT coarsening, whose upper part lands in a pullback
along the first-level map `c`, to give such a diagram coarsening, the singulars that `c` deletes
must be trivially labelled there.  Over the fibre legs of a deleted singular the pulled-back upper
tower is strictly trivial, so this needs: *a presented arrow over which the tower is strictly
trivial carries an identity*.

`TrivOver n T L x y` says that the labelled tower `(T, L)` is **strictly trivial** from `x` to
`y`.  The first bundle has a 1-truss isomorphism `φ` of the fibres over `x` and `y` whose graph
generates the arrow-fibre relation (`e ≤ e'` iff `φ e ≤ e'`).  Over every `e ≤ φ e` the upper
tower is again strictly trivial, and at the top the labels are identities (`IsIdLabelled`).

## Main declarations

* `Relative.ZMap.eq_id_of_comps`: over a lawful level, a valid dense zigzag map with the
  identity singular map whose components are identities is an identity.  In particular its
  domain and codomain agree: the HRV squares `left` and `right` identify the legs.
* `Bundle.Shape.triv_coords`: an isomorphism `φ` of fibres over an arrow that generates the
  arrow-fibre relation is the identity in shape coordinates, and so is the singular map.
* **`TPres.map_eq_id`**: if `(T, L)` is strictly trivial over the arrow `a` of the base graph,
  then a dense tower presenting it carries the identity over `a`, by induction on the height
  through `unfold`.  `TPres.fib_eq`: the presented fibres over its ends agree.
* `STower.pullData_cons`, `STower.pull_cons`, `LSTower.pull_cons_eq`: the pullback of a cons
  tower is the cons tower of the pulled-back first bundle and the upper tower pulled back along
  its second projection.
* **`TrivOver.pull`**: a pullback along `g` is strictly trivial from `x` to `y` whenever
  `x ≤ y` and `g x = g y`.  So over the fibre legs of a singular deleted by a first-level
  coarsening `c`, the pullback of the upper target tower along `c` carries identities.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Coord

universe u

/-! ### Dense zigzag maps with identity components -/

namespace Relative

open Diagram.Theory.Normalize.Relative

variable {M : Level}

/-- **A valid dense zigzag map with identity singular map and identity components is an
identity**, over a lawful level. -/
theorem ZMap.eq_id_of_comps (hL : Lawful M) {f : ZMap M} (hf : f.OK) (hlen : f.dom.len = f.cod.len)
    (hs : ∀ j, (f.sing j).val = j.val) (hsc : ∀ j, ∃ X, f.singC j = M.id X)
    (hrc : ∀ i, ∃ X, f.regC i = M.id X) : f = ZMap.id f.dom := by
  have hr : ∀ i, (f.reg i).val = i.val := fun i => by
    rw [hf.reg_eq]
    have := regDual_val_congr f.sing (fun j : Fin f.cod.len => j) hlen (fun j => hs j) i i rfl
    rw [this, regDual_id]
  have hsc' : ∀ j, f.singC j = M.id (f.dom.sing j) := fun j => by
    obtain ⟨X, hX⟩ := hsc j
    have := hf.singC_src j
    rw [hX, hL.src_id] at this
    rw [hX, this]
  have hrc' : ∀ i, f.regC i = M.id (f.cod.reg i) := fun i => by
    obtain ⟨X, hX⟩ := hrc i
    have := hf.regC_tgt i
    rw [hX, hL.tgt_id] at this
    rw [hX, this]
  have hsing : ∀ j : Fin f.cod.len, f.sing (Fin.cast hlen.symm j) = j := fun j =>
    Fin.ext ((hs _).trans rfl)
  have hreg : ∀ i : Fin (f.cod.len + 1), f.reg i = Fin.cast (by omega) i := fun i =>
    Fin.ext ((hr i).trans rfl)
  have hcod : f.cod = f.dom := by
    refine Zigzag.ext' hlen.symm (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · have h1 := hf.regC_src i
      rw [hrc', hL.src_id, hreg] at h1
      exact h1
    · have h1 := hf.singC_tgt (Fin.cast hlen.symm j)
      rw [hsc', hL.tgt_id, hsing] at h1
      exact h1.symm
    · have h := hf.left j (Fin.cast hlen.symm j)
        (by rw [hreg]; exact Fin.ext rfl) (hsing j)
      rw [hsc', hrc', ← hf.dom_ok.fwd_tgt, ← hf.cod_ok.fwd_src,
        hL.comp_id _ (hf.dom_ok.fwd_ok _), hL.id_comp _ (hf.cod_ok.fwd_ok _)] at h
      exact h.symm
    · have h := hf.right j (Fin.cast hlen.symm j)
        (by rw [hreg]; exact Fin.ext rfl) (hsing j)
      rw [hsc', hrc', ← hf.dom_ok.bwd_tgt, ← hf.cod_ok.bwd_src,
        hL.comp_id _ (hf.dom_ok.bwd_ok _), hL.id_comp _ (hf.cod_ok.bwd_ok _)] at h
      exact h.symm
  exact (ZMap.eq_id_iff f).2 ⟨hcod, hs, hr, hsc', hrc'⟩

end Relative

/-! ### Isomorphisms of fibres in shape coordinates -/

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E} {O : OBundle}
  {pt : Fin O.n ≃ B} (S : p.Shape O pt)

/-- **A fibre isomorphism generating the arrow-fibre relation is the identity in coordinates**,
and the singular map over the arrow is the identity. -/
lemma triv_coords (a : Fin O.na) (φ : (p.fibre (pt (O.src a))).Iso (p.fibre (pt (O.tgt a))))
    (hφ : ∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e') :
    ∃ hk : O.len (O.src a) = O.len (O.tgt a),
      (∀ c, φ.toOrderIso (S.elt _ c) = S.elt _ (Open.cast hk c)) ∧
        ∀ j, (O.sing a j).val = j.val := by
  have hk : O.len (O.src a) = O.len (O.tgt a) := by
    have := (Coord.eq_of_iso ((S.ps (O.src a)).symm.trans (φ.trans (S.ps (O.tgt a))))).1
    omega
  have he : ∀ c, φ.toOrderIso (S.elt _ c) = S.elt _ (Open.cast hk c) := fun c =>
    iso_symm_cast hk (φ.symm.trans (S.ps (O.src a))) (S.ps (O.tgt a)) c
  refine ⟨hk, he, fun j => ?_⟩
  have h := (hφ _ _).1 (S.sing_le a j)
  rw [show φ.toOrderIso ((S.ps (O.src a)).toOrderIso.symm (Open.sing j)) =
    S.elt _ (Open.cast hk (Open.sing j)) from he _, Open.cast_sing] at h
  have h' := (S.elt_le_elt_iff _ _ _).1 h
  have := Open.sing_injective (Open.eq_of_sing_le h')
  exact (congrArg Fin.val this).trans rfl

end Bundle.Shape

/-! ### Strictly trivial towers over an inequality -/

variable {C : Type} [Category.{0} C]

/-- **`(T, L)` is strictly trivial from `x` to `y`**: a fibre isomorphism `φ` of the first
bundle generates the arrow-fibre relation, the upper tower is strictly trivial over every
`e ≤ φ e`, and at the top the labels are identities. -/
def TrivOver : (n : ℕ) → {B F : PartOrd.{u}} → STower B (n + 1) F → (F ⥤ C) → B → B → Prop
  | 0, _, _, .snoc .base p, L, x, y =>
    ∃ φ : (p.fibre x).Iso (p.fibre y), (∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e') ∧
      ∀ e (h : e.1 ≤ (φ.toOrderIso e).1), IsIdLabelled L h
  | n + 1, _, _, T, L, x, y =>
    ∃ φ : (T.uncons.2.1.fibre x).Iso (T.uncons.2.1.fibre y),
      (∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e') ∧
        ∀ e, TrivOver n T.uncons.2.2 L e.1 (φ.toOrderIso e).1

lemma isIdLabelled_congr {T : Type*} [PartialOrder T] (L : T ⥤ C) {x y x' y' : T} (h : x ≤ y)
    (h' : x' ≤ y') (hx : x = x') (hy : y = y') : IsIdLabelled L h → IsIdLabelled L h' := by
  subst hx hy
  exact id

/-- **A presented arrow over which the tower is strictly trivial carries an identity.** -/
theorem TPres.map_eq_id : ∀ (n : ℕ) {B F : PartOrd.{u}} (T : STower B (n + 1) F) (L : F ⥤ C)
    {G : Graph} (pt : Fin G.n ≃ B) (W : ZBundle G ((catLevel C).iter n)) (hW : W.OK),
    TPres n T L pt W hW → ∀ a, TrivOver n T L (pt (G.src a)) (pt (G.tgt a)) →
      W.map a = ZMap.id (W.fib (G.src a))
  | 0, _, _, T, L, G, pt, W, hW, P, a, hT => by
    cases T with | snoc T₀ p =>
    cases T₀
    obtain ⟨φ, hφ, hL⟩ := hT
    obtain ⟨hk, he, hs⟩ := P.S.triv_coords a φ hφ
    have hd := hW.dom a
    refine (Relative.ZMap.eq_id_of_comps (catLevel_lawful C) (hW.map_ok a)
      (by rw [hd, hW.cod a]; exact hk) (fun j => hs (Fin.cast (congrArg Zigzag.len hd) j))
      (fun j => ?_) (fun i => ?_)).trans (congrArg ZMap.id hd)
    · refine ⟨_, ((congrArg (W.map a).singC (Fin.ext rfl)).trans
        (P.singC a (Fin.cast (congrArg Zigzag.len hd) j))).trans
        ((lmor_eq_id_iff L _).2 (isIdLabelled_congr L _ _ rfl ?_ (hL _ ((hφ _ _).2 le_rfl))))⟩
      exact congrArg Subtype.val ((he _).trans (congrArg _ ((Open.cast_sing _ _).trans
        (congrArg Open.sing (Fin.ext (hs _).symm)))))
    · have hrd : ∀ i : Fin ((W.toO hW.typed).len (G.tgt a) + 1),
          regDual ((W.toO hW.typed).sing a) i = Fin.cast (by rw [hk]) i := fun i =>
        Fin.ext ((regDual_val_congr _ (fun j : Fin _ => j) hk (fun j => hs j) i i rfl).trans
          (by rw [regDual_id]; rfl))
      refine ⟨_, ((congrArg (W.map a).regC (Fin.ext rfl)).trans
        (P.regC a (Fin.cast (congrArg (fun Y => Y.len + 1) (hW.cod a)) i))).trans
        ((lmor_eq_id_iff L _).2 (isIdLabelled_congr L _ _ rfl ?_ (hL _ ((hφ _ _).2 le_rfl))))⟩
      exact congrArg Subtype.val ((he _).trans (congrArg _ ((Open.cast_reg _ _).trans
        (congrArg Open.reg (by rw [hrd]; exact Fin.ext rfl)))))
  | n + 1, _, _, T, L, G, pt, W, hW, P, a, hT => by
    obtain ⟨φ, hφ, hU⟩ := hT
    obtain ⟨hk, he, hs⟩ := P.shape.triv_coords a φ hφ
    have hd := hW.dom a
    have hUO := unfold_ok hW
    have hrd : ∀ i : Fin ((W.toO hW.typed).len (G.tgt a) + 1),
        regDual ((W.toO hW.typed).sing a) i = Fin.cast (by rw [hk]) i := fun i =>
      Fin.ext ((regDual_val_congr _ (fun j : Fin _ => j) hk (fun j => hs j) i i rfl).trans
        (by rw [regDual_id]; rfl))
    refine (Relative.ZMap.eq_id_of_comps (((catLevel_lawful C).iter n).zz) (hW.map_ok a)
      (by rw [hd, hW.cod a]; exact hk) (fun j => hs (Fin.cast (congrArg Zigzag.len hd) j))
      (fun j => ?_) (fun i => ?_)).trans (congrArg ZMap.id hd)
    · set k := Fin.cast (congrArg Zigzag.len hd) j
      have e1 : (W.map a).singC j = (W.unfold hW.typed).map ((W.toO hW.typed).enc (.sc a k)) :=
        ((congrArg (W.map a).singC (Fin.ext rfl))).trans (unfold_map_sc W hW.typed a k).symm
      refine ⟨_, e1.trans (TPres.map_eq_id n _ L _ _ hUO P.upper _ ?_)⟩
      rw [OBundle.total_src, OBundle.total_tgt]
      simp only [OBundle.TArr.src, OBundle.TArr.tgt, Bundle.Shape.totEquiv_apply,
        Bundle.Shape.tot_vtx]
      have h2 : (P.shape.elt (G.tgt a) ⟨sPos ((W.toO hW.typed).sing a k)⟩) =
          φ.toOrderIso (P.shape.elt (G.src a) ⟨sPos k⟩) := by
        rw [he]
        exact congrArg _ (Coord.ext (Fin.ext (by
          simp only [Open.cast_idx, sPos_val]; rw [hs])))
      rw [h2]
      exact hU _
    · set k := Fin.cast (congrArg (fun Y => Y.len + 1) (hW.cod a)) i
      have e1 : (W.map a).regC i = (W.unfold hW.typed).map ((W.toO hW.typed).enc (.rc a k)) :=
        ((congrArg (W.map a).regC (Fin.ext rfl))).trans (unfold_map_rc W hW.typed a k).symm
      refine ⟨_, e1.trans (TPres.map_eq_id n _ L _ _ hUO P.upper _ ?_)⟩
      rw [OBundle.total_src, OBundle.total_tgt]
      simp only [OBundle.TArr.src, OBundle.TArr.tgt, Bundle.Shape.totEquiv_apply,
        Bundle.Shape.tot_vtx]
      have h2 : (P.shape.elt (G.tgt a) ⟨rPos k⟩) =
          φ.toOrderIso (P.shape.elt (G.src a) ⟨rPos (regDual ((W.toO hW.typed).sing a) k)⟩) := by
        rw [he]
        exact congrArg _ (Coord.ext (Fin.ext (by
          simp only [Open.cast_idx, rPos_val]; rw [hrd]; rfl)))
      rw [h2]
      exact hU _

/-- Over a strictly trivial arrow the presented fibres agree. -/
theorem TPres.fib_eq (n : ℕ) {B F : PartOrd.{u}} {T : STower B (n + 1) F} {L : F ⥤ C}
    {G : Graph} {pt : Fin G.n ≃ B} {W : ZBundle G ((catLevel C).iter n)} {hW : W.OK}
    (P : TPres n T L pt W hW) (a : Fin G.na) (hT : TrivOver n T L (pt (G.src a)) (pt (G.tgt a))) :
    W.fib (G.tgt a) = W.fib (G.src a) :=
  (hW.cod a).symm.trans (congrArg ZMap.cod (TPres.map_eq_id n T L pt W hW P a hT))

/-! ### Pullbacks of cons towers -/

namespace STower

variable {B B' E : PartOrd.{u}} (p : Bundle B E) (g : B' →o B)

/-- The top of the pullback of a cons tower is the pullback of the upper tower along the second
projection of the pulled-back first bundle. -/
theorem pullData_cons : ∀ {n : ℕ} {F : PartOrd.{u}} (V : STower E n F),
    pullData (cons p V) g = pullData V (E' := PartOrd.of (Bundle.PullTotal p g)) (p.pullSnd g)
  | _, _, .base => rfl
  | _, _, .snoc V q =>
    congrArg (fun D : Σ F' : PartOrd.{u}, F' →o _ =>
      (⟨PartOrd.of (Bundle.PullTotal q D.2), q.pullSnd D.2⟩ : Σ F' : PartOrd.{u}, F' →o _))
      (pullData_cons V)

lemma heq_snoc_pullback {m : ℕ} {F F₂ : PartOrd.{u}} (q : Bundle F F₂) :
    ∀ (D D' : Σ F' : PartOrd.{u}, F' →o F) (_ : D = D') (T : STower B' m D.1) (T' : STower B' m D'.1),
      HEq T T' → HEq (snoc T (q.pullback D.2) (F := PartOrd.of _))
        (snoc T' (q.pullback D'.2) (F := PartOrd.of _)) := by
  rintro D _ rfl T T' h
  obtain rfl := eq_of_heq h
  rfl

/-- **The pullback of a cons tower is a cons tower.** -/
theorem pull_cons : ∀ {n : ℕ} {F : PartOrd.{u}} (V : STower E n F),
    HEq ((cons p V).pull g) (cons (p.pullback g) (V.pull (E' := PartOrd.of (Bundle.PullTotal p g)) (p.pullSnd g)) (E := PartOrd.of _))
  | _, _, .base => HEq.rfl
  | _, _, .snoc V q =>
    heq_snoc_pullback q _ _ (pullData_cons p g V) _ _ (pull_cons V)

end STower

namespace LSTower

variable {B B' E F : PartOrd.{u}}

lemma pull_cons_eq (p : Bundle B E) (g : B' →o B) {n : ℕ} (V : STower E n F) (L : F ⥤ C) :
    (⟨_, (STower.cons p V).pull g, (STower.pullMap (STower.cons p V) g).monotone.functor ⋙ L⟩ :
      LSTower B' (n + 1) C) =
      ⟨_, STower.cons (p.pullback g) (V.pull (E' := PartOrd.of (Bundle.PullTotal p g)) (p.pullSnd g))
        (E := PartOrd.of _),
        (STower.pullMap V (E' := PartOrd.of (Bundle.PullTotal p g)) (p.pullSnd g)).monotone.functor ⋙ L⟩ := by
  have key : ∀ (D D' : Σ F' : PartOrd.{u}, F' →o F) (_ : D = D') (T : STower B' (n + 1) D.1)
      (T' : STower B' (n + 1) D'.1), HEq T T' →
      (⟨D.1, T, D.2.monotone.functor ⋙ L⟩ : LSTower B' (n + 1) C) =
        ⟨D'.1, T', D'.2.monotone.functor ⋙ L⟩ := by
    rintro D _ rfl T T' h
    obtain rfl := eq_of_heq h
    rfl
  exact key _ _ (STower.pullData_cons p g V) _ _ (STower.pull_cons p g V)

end LSTower

lemma TrivOver.of_eq {n : ℕ} {B : PartOrd.{u}} {A A' : LSTower B (n + 1) C} (h : A = A') {x y : B}
    (hA : TrivOver n A.tower A.label x y) : TrivOver n A'.tower A'.label x y := by
  subst h
  exact hA

lemma TrivOver.cons_iff {n : ℕ} {B E F : PartOrd.{u}} (p : Bundle B E) (W : STower E (n + 1) F)
    (L : F ⥤ C) (x y : B) :
    TrivOver (n + 1) (STower.cons p W) L x y ↔
      ∃ φ : (p.fibre x).Iso (p.fibre y), (∀ e e', e.1 ≤ e'.1 ↔ φ.toOrderIso e ≤ e') ∧
        ∀ e, TrivOver n W L e.1 (φ.toOrderIso e).1 := by
  show (∃ φ : ((STower.cons p W).uncons.2.1.fibre x).Iso ((STower.cons p W).uncons.2.1.fibre y),
    _) ↔ _
  rw [STower.uncons_cons]

namespace Bundle

variable {B B' E : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E]

/-- Fibres over equal points are isomorphic. -/
def fibreTrussIsoOfEq (p : Bundle B E) {u v : B} (h : u = v) : (p.fibre u).Iso (p.fibre v) :=
  h ▸ OneTrussStr.Iso.refl _

lemma fibreTrussIsoOfEq_apply (p : Bundle B E) {u v : B} (h : u = v) (e : {e : E // p.proj e = u}) :
    ((p.fibreTrussIsoOfEq h).toOrderIso e).1 = e.1 := by
  subst h
  rfl

/-- The fibres of a pullback over two points with the same image are isomorphic. -/
noncomputable def pullTrivIso (p : Bundle B E) (g : B' →o B) {x y : B'} (hg : g x = g y) :
    ((p.pullback g).fibre x).Iso ((p.pullback g).fibre y) :=
  (p.pullFibreTrussIso g x).trans ((p.fibreTrussIsoOfEq hg).trans (p.pullFibreTrussIso g y).symm)

lemma pullTrivIso_apply (p : Bundle B E) (g : B' →o B) {x y : B'} (hg : g x = g y)
    (e : {z : PullTotal p g // z.1.1 = x}) :
    ((p.pullTrivIso g hg).toOrderIso e).1.1 = (y, e.1.1.2) :=
  Prod.ext rfl (p.fibreTrussIsoOfEq_apply hg _)

lemma pullTrivIso_rel (p : Bundle B E) (g : B' →o B) {x y : B'} (hg : g x = g y) (hxy : x ≤ y)
    (e : {z : PullTotal p g // z.1.1 = x}) (e' : {z : PullTotal p g // z.1.1 = y}) :
    e.1 ≤ e'.1 ↔ (p.pullTrivIso g hg).toOrderIso e ≤ e' := by
  change e.1.1 ≤ e'.1.1 ↔ ((p.pullTrivIso g hg).toOrderIso e).1.1 ≤ e'.1.1
  rw [pullTrivIso_apply, Prod.le_def, Prod.le_def, e.2, e'.2]
  exact ⟨fun h => ⟨le_rfl, h.2⟩, fun h => ⟨hxy, h.2⟩⟩

end Bundle

/-- **Pullbacks are strictly trivial between points with the same image.** -/
theorem TrivOver.pull : ∀ (n : ℕ) {B B' F : PartOrd.{u}} (V : STower B (n + 1) F) (L : F ⥤ C)
    (g : B' →o B) {x y : B'}, x ≤ y → g x = g y →
      TrivOver n (V.pull g) ((STower.pullMap V g).monotone.functor ⋙ L) x y
  | 0, _, _, _, V, L, g, x, y, hxy, hg => by
    cases V with | snoc V₀ p =>
    cases V₀
    refine ⟨p.pullTrivIso g hg, p.pullTrivIso_rel g hg hxy, fun e h => ?_⟩
    have hw : (p.pullSnd g) e.1 = (p.pullSnd g) ((p.pullTrivIso g hg).toOrderIso e).1 :=
      (congrArg Prod.snd (p.pullTrivIso_apply g hg e)).symm
    exact isIdLabelled_congr L (le_refl _) ((p.pullSnd g).monotone h) rfl hw
      (isIdLabelled_refl L _)
  | n + 1, _, _, _, V, L, g, x, y, hxy, hg => by
    obtain ⟨E, p, W, rfl⟩ : ∃ E p W, V = STower.cons (E := E) p W :=
      ⟨_, _, _, (STower.cons_uncons V).symm⟩
    refine TrivOver.of_eq (LSTower.pull_cons_eq p g W L).symm ?_
    refine (TrivOver.cons_iff _ _ _ x y).2 ⟨p.pullTrivIso g hg, p.pullTrivIso_rel g hg hxy,
      fun e => TrivOver.pull n W L (B' := PartOrd.of (Bundle.PullTotal p g)) (p.pullSnd g) ((p.pullTrivIso_rel g hg hxy _ _).2 le_rfl) ?_⟩
    exact (congrArg Prod.snd (p.pullTrivIso_apply g hg e)).symm

end FCT.Truss
