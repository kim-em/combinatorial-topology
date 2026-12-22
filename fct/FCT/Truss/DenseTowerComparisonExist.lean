module

public import FCT.Truss.DenseTowerComparisonMain

/-!
# Existence of tower presentations (B4, CN6; `wt/briefs/N-fct-tower.md`)

Every fibrewise-open labelled tower is presented (`TPres`) by a valid dense tower over any graph
presenting its base, that is, along any bijection of the vertices onto the base whose arrows lie
over `≤` and generate it.  Together with `TPres.eq` this makes the main theorems of
`FCT.Truss.DenseTowerComparisonMain` unconditional (`FCT.Truss.DenseTowerComparisonCanon`).

The dense tower is built by recursion on the height, following `TPres`.

* **Shapes over a presented base** (`Bundle.shapeO`, `Bundle.mkShape`): the fibres are open, so
  their coordinate isomorphisms `fibIso` give the fibre lengths, and the singular maps are FCT's
  singular maps read in coordinates.
* **Height one** (`Bundle.Shape.zb`): the dense bundle in `catLevel C` whose fibre zigzags and
  components are the labels of `L` on the corresponding inequalities.  It is valid because every
  HRV condition compares two composites of labels of inequalities with the same ends
  (`lmor_trans`).  It densely presents the bundle (`Shape.zbPres`).
* **Height `n + 2`**: the fold `fold O W` of a dense tower `W` over the total graph of the
  first bundle's shape `O`.  By `unfold_fold`, its unfolding is `W` again.

Validity of a fold needs the HRV squares of the total graph to commute in `W`.  The recursion
therefore carries a stronger invariant: composites along **parallel paths agree** (`parRel`).
At height one, composites along a path are the labels of the composite inequality
(`Shape.pathMap_zb`).  For a fold, the composite singular maps along parallel paths agree because
they are FCT's singular maps (`Shape.sg_psing`), and the components are composites of `W` along
parallel lifted paths (`ZBundle.fold_ok_par`).

## Main declarations

* `parRel`, `Bundle.shapeO`, `Bundle.mkShape`, `Shape.sg_psing`, `Shape.psing_eq`, `Shape.preg_eq`.
* `Shape.zb`, `Shape.zb_ok`, `Shape.zb_resp`, `Shape.zbPres`.
* `ZBundle.unfold_fold`, **`ZBundle.fold_ok_par`**.
* **`TPres.exists_par`**: a valid dense tower, functorial over parallel paths, presents the tower.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Diagram.Theory.Normalize.Relative Coord

universe u

/-- **Parallel paths** of a graph: pairs of paths with common ends. -/
def parRel (G : Graph) : Rel G := fun x P P' => ∃ y, IsPath G x P y ∧ IsPath G x P' y

/-! ### Shapes over a presented base -/

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)
  (hO : ∀ x, (p.fibre x).IsOpen) {G : Graph} (pt : Fin G.n ≃ B)
  (harr : ∀ a, pt (G.src a) ≤ pt (G.tgt a))

/-- The open bundle of `p` over a graph presenting its base: fibre lengths and singular maps
read in the coordinates `coordSing`. -/
noncomputable def shapeO : OBundle where
  n := G.n
  len b := p.fibLen (pt b)
  na := G.na
  src := G.src
  tgt := G.tgt
  sing a j := (p.coordSing hO _).symm (p.sing (harr a) (p.coordSing hO _ j))

/-- **The shape of `p` over a graph presenting its base.** -/
noncomputable def mkShape
    (hgen : ∀ b b', pt b ≤ pt b' →
      Relation.ReflTransGen (fun c c' => ∃ a, G.src a = c ∧ G.tgt a = c') b b') :
    p.Shape (p.shapeO hO pt harr) pt where
  ps b := p.fibIso hO (pt b)
  arr_le := harr
  sing_le a j := by
    have h := p.le_sing (harr a) (p.coordSing hO _ j)
    rw [← Equiv.apply_symm_apply (p.coordSing hO (pt (G.tgt a))) (p.sing (harr a) _)] at h
    exact h
  gen := hgen

end Bundle

/-! ### Composites along paths of a shape -/

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}
  {O : OBundle} {pt : Fin O.n ≃ B} (S : p.Shape O pt)

include S in
lemma le_of_isPath : ∀ {x y : Fin O.n} (P : List (Fin O.na)), IsPath O.graph x P y →
    pt x ≤ pt y
  | _, _, [], h => by subst h; exact le_rfl
  | _, _, a :: P, h => by
    obtain ⟨rfl, h⟩ := h
    exact (S.arr_le a).trans (le_of_isPath P h)

/-- The composite singular map along a path is FCT's singular map. -/
lemma sg_psing : ∀ {x y : Fin O.n} (P : List (Fin O.na)) (h : IsPath O.graph x P y)
    (j : Fin (O.len x)), S.sg y (O.psing P h j) = p.sing (S.le_of_isPath P h) (S.sg x j)
  | _, _, [], h, j => by
    subst h
    exact (sing_refl p _ _).symm
  | _, _, a :: P, h, j => by
    obtain ⟨rfl, h⟩ := h
    refine (sg_psing P h _).trans ?_
    change p.sing _ (S.sg (O.tgt a) (O.sing a j)) = _
    rw [S.sg_sing, sing_trans]

include S in
lemma psing_eq {x y : Fin O.n} {P P' : List (Fin O.na)} (h : IsPath O.graph x P y)
    (h' : IsPath O.graph x P' y) : O.psing P h = O.psing P' h' :=
  funext fun j => (S.sg y).injective ((S.sg_psing P h j).trans (S.sg_psing P' h' j).symm)

include S in
lemma preg_eq {x y : Fin O.n} {P P' : List (Fin O.na)} (h : IsPath O.graph x P y)
    (h' : IsPath O.graph x P' y) : O.preg P h = O.preg P' h' := by
  have hM : ∀ a, Monotone (O.sing a) := fun a => (S.singHom a).monotone
  rw [OBundle.preg_eq_regDual hM P h, OBundle.preg_eq_regDual hM P' h', S.psing_eq h h']

end Bundle.Shape

/-! ### Height one: the dense bundle of a shape -/

section HeightOne

variable {C : Type} [Category.{0} C] {E : Type u} [PartialOrder E]

lemma lmor_trans (L : E ⥤ C) {x y z : E} (h : x ≤ y) (h' : y ≤ z) :
    (catLevel C).comp (lmor L h) (lmor L h') = lmor L (h.trans h') := by
  unfold lmor
  rw [catLevel_comp, ← L.map_comp]
  rfl

lemma lmor_refl (L : E ⥤ C) {x : E} (h : x ≤ x) : lmor L h = (catLevel C).id (L.obj x) := by
  unfold lmor
  rw [show homOfLE h = 𝟙 x from rfl, L.map_id]
  rfl

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {p : Bundle B E} {O : OBundle} {pt : Fin O.n ≃ B}
  (S : p.Shape O pt) (L : E ⥤ C)

/-- The fibre zigzag of a shape, labelled by `L`. -/
def zfib (b : Fin O.n) : Zigzag (catLevel C) where
  len := O.len b
  reg i := L.obj (S.elt b (Open.reg i)).1
  sing j := L.obj (S.elt b (Open.sing j)).1
  fwd j := lmor L (S.fwd_le b j)
  bwd j := lmor L (S.bwd_le b j)

/-- The dense map of a shape over an arrow, labelled by `L`. -/
def zmap (a : Fin O.na) : ZMap (catLevel C) :=
  ⟨S.zfib L (O.src a), S.zfib L (O.tgt a), O.sing a, regDual (O.sing a),
    fun j => lmor L (S.sing_le a j), fun i => lmor L (S.rc_le a i)⟩

/-- **The dense bundle of a shape**, labelled by `L`. -/
def zb : ZBundle O.graph (catLevel C) := ⟨S.zfib L, S.zmap L⟩

lemma zfib_ok (b : Fin O.n) : (S.zfib L b).OK where
  reg_ok _ := trivial
  sing_ok _ := trivial
  fwd_ok _ := trivial
  bwd_ok _ := trivial
  fwd_src _ := rfl
  fwd_tgt _ := rfl
  bwd_src _ := rfl
  bwd_tgt _ := rfl

lemma zmap_ok (a : Fin O.na) : (S.zmap L a).OK where
  dom_ok := S.zfib_ok L _
  cod_ok := S.zfib_ok L _
  mono := (S.singHom a).monotone
  reg_eq := rfl
  singC_ok _ := trivial
  regC_ok _ := trivial
  singC_src _ := rfl
  singC_tgt _ := rfl
  regC_src _ := rfl
  regC_tgt _ := rfl
  left i j h₁ h₂ := by
    refine (lmor_trans L _ _).trans (Eq.trans (lmor_congr L _ _ ?_ ?_) (lmor_trans L _ _).symm)
    · exact congrArg (fun k => (S.elt (O.src a) (Open.reg k)).1) h₁.symm
    · exact congrArg (fun k => (S.elt (O.tgt a) (Open.sing k)).1) h₂
  right i j h₁ h₂ := by
    refine (lmor_trans L _ _).trans (Eq.trans (lmor_congr L _ _ ?_ ?_) (lmor_trans L _ _).symm)
    · exact congrArg (fun k => (S.elt (O.src a) (Open.reg k)).1) h₁.symm
    · exact congrArg (fun k => (S.elt (O.tgt a) (Open.sing k)).1) h₂
  inner j j' h₁ h₂ := by
    refine (lmor_trans L _ _).trans (Eq.trans (lmor_congr L _ _ ?_ ?_) (lmor_trans L _ _).symm)
    · exact congrArg (fun k : Fin (O.len (O.src a) + 1) => (S.elt (O.src a) (Open.reg k)).1)
        (Fin.ext (show j.val + 1 = j'.val from h₁.symm))
    · exact congrArg (fun k => (S.elt (O.tgt a) (Open.sing k)).1) h₂
  empty i h₁ := by
    refine (lmor_trans L _ _).trans (Eq.trans (lmor_congr L _ _ ?_ rfl) (lmor_trans L _ _).symm)
    exact congrArg (fun k => (S.elt (O.src a) (Open.reg k)).1) h₁

lemma zb_ok : (S.zb L).OK where
  fib_ok := S.zfib_ok L
  map_ok := S.zmap_ok L
  dom _ := rfl
  cod _ := rfl

/-- Composites along paths of the dense bundle of a shape are the labels of the composite
inequalities. -/
lemma pathMap_zb : ∀ {x y : Fin O.n} (P : List (Fin O.na)) (h : IsPath O.graph x P y),
    ∃ (hs : ∀ j, (S.elt x (Open.sing j)).1 ≤ (S.elt y (Open.sing (O.psing P h j))).1)
      (hr : ∀ i, (S.elt x (Open.reg (O.preg P h i))).1 ≤ (S.elt y (Open.reg i)).1),
      (S.zb L).pathMap x P = ⟨S.zfib L x, S.zfib L y, O.psing P h, O.preg P h,
        fun j => lmor L (hs j), fun i => lmor L (hr i)⟩
  | x, _, [], h => by
    subst h
    refine ⟨fun j => le_rfl, fun i => le_rfl, ?_⟩
    refine ZMap.ext' rfl rfl (fun j => rfl) (fun i => rfl) (fun j => ?_) (fun i => ?_)
    · exact (lmor_refl L _).symm
    · exact (lmor_refl L _).symm
  | _, y, a :: P, h => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hs, hr, e⟩ := pathMap_zb P h
    refine ⟨fun j => (S.sing_le a _).trans (hs _), fun i => (S.rc_le a _).trans (hr i), ?_⟩
    change ZMap.comp (S.zmap L a) ((S.zb L).pathMap (O.tgt a) P) = _
    rw [e]
    refine (ZMap.comp_mk (L := catLevel C) _ _ _ _ _ _ _ _ _ _ _).trans ?_
    congr 1 <;> funext k <;> exact lmor_trans L _ _

lemma zb_resp : (S.zb L).Resp (parRel O.graph) := by
  rintro x P P' ⟨y, h, h'⟩
  obtain ⟨hs, hr, e⟩ := S.pathMap_zb L P h
  obtain ⟨hs', hr', e'⟩ := S.pathMap_zb L P' h'
  have es := S.psing_eq h h'
  have er := S.preg_eq h h'
  rw [e, e']
  refine ZMap.ext' rfl rfl (fun j => congrArg Fin.val (congrFun es j))
    (fun i => congrArg Fin.val (congrFun er i)) (fun j => lmor_congr L _ _ rfl ?_) (fun i => lmor_congr L _ _ ?_ rfl)
  · exact congrArg (fun k => (S.elt y (Open.sing k)).1) (congrFun es j)
  · exact congrArg (fun k => (S.elt x (Open.reg k)).1) (congrFun er i)

/-- **The dense bundle of a shape presents the bundle.** -/
def zbPres : p.DensePres L pt (S.zb L) (S.zb_ok L).typed where
  S := S
  obj b k := by
    obtain ⟨k, hk⟩ := k
    change k < 2 * O.len b + 1 at hk
    change (if h : k % 2 = 0 then (S.zfib L b).reg ⟨k / 2, by change _ < O.len b + 1; omega⟩
      else (S.zfib L b).sing ⟨k / 2, by change _ < O.len b; omega⟩) = _
    split_ifs with hk
    · exact congrArg (fun c => L.obj (S.elt b c).1)
        (Coord.ext (Fin.ext (show 2 * (k / 2) = k by omega)))
    · exact congrArg (fun c => L.obj (S.elt b c).1)
        (Coord.ext (Fin.ext (show 2 * (k / 2) + 1 = k by omega)))
  fwd _ _ := rfl
  bwd _ _ := rfl
  singC _ _ := rfl
  regC _ _ := rfl

end Bundle.Shape

end HeightOne

/-! ### Folding along a shape -/

namespace ZBundle

variable {M : Level}

/-- **Unfolding inverts folding.** -/
theorem unfold_fold (O : OBundle) (W : ZBundle O.total M) :
    (fold O W).unfold (fold_typed O W) = W := by
  refine ZBundle.ext_of (funext fun v => ?_) (funext fun e => ?_)
  · change zpos (foldFib O W (O.vdec v).1) (O.vdec v).2 = W.fib v
    rw [zpos_foldFib]
    exact congrArg W.fib (O.vtx_vdec v)
  · rw [← O.enc_dec e]
    generalize O.dec e = t
    cases t with
    | fwd b j => exact unfold_map_fwd (fold O W) (fold_typed O W) b j
    | bwd b j => exact unfold_map_bwd (fold O W) (fold_typed O W) b j
    | sc a j => exact unfold_map_sc (fold O W) (fold_typed O W) a j
    | rc a i => exact unfold_map_rc (fold O W) (fold_typed O W) a i

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}
  {O : OBundle} {pt : Fin O.n ≃ B} (S : p.Shape O pt) (hL : Lawful M) {W : ZBundle O.total M}
  (hW : W.OK) (hWR : W.Resp (parRel O.total))
include S hL hW hWR

/-- **Folding along a shape** preserves validity and functoriality over parallel paths. -/
theorem fold_ok_par : (fold O W).OK ∧ (fold O W).Resp (parRel O.graph) := by
  have hM : ∀ a, Monotone (O.sing a) := fun a => (S.singHom a).monotone
  have fibOK : ∀ b, (foldFib O W b).OK := fun b =>
    { reg_ok := fun _ => hW.fib_ok _
      sing_ok := fun _ => hW.fib_ok _
      fwd_ok := fun _ => hW.map_ok _
      bwd_ok := fun _ => hW.map_ok _
      fwd_src := fun j => (hW.dom _).trans (congrArg W.fib (O.total_src (.fwd b j)))
      fwd_tgt := fun j => (hW.cod _).trans (congrArg W.fib (O.total_tgt (.fwd b j)))
      bwd_src := fun j => (hW.dom _).trans (congrArg W.fib (O.total_src (.bwd b j)))
      bwd_tgt := fun j => (hW.cod _).trans (congrArg W.fib (O.total_tgt (.bwd b j))) }
  have sq : ∀ {v P P'}, O.hrvRel v P P' → W.pathMap v P = W.pathMap v P' := fun h =>
    hWR _ _ _ (O.parallel_relU (parRel O.graph) _ _ _ (Or.inl h))
  refine ⟨⟨fibOK, fun a => ?_, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  · exact
      { dom_ok := fibOK _
        cod_ok := fibOK _
        mono := hM a
        reg_eq := rfl
        singC_ok := fun _ => hW.map_ok _
        regC_ok := fun _ => hW.map_ok _
        singC_src := fun j => (hW.dom _).trans (congrArg W.fib (O.total_src (.sc a j)))
        singC_tgt := fun j => (hW.cod _).trans (congrArg W.fib (O.total_tgt (.sc a j)))
        regC_src := fun i => (hW.dom _).trans (congrArg W.fib (O.total_src (.rc a i)))
        regC_tgt := fun i => (hW.cod _).trans (congrArg W.fib (O.total_tgt (.rc a i)))
        left := fun i j h₁ h₂ => (pathMap_pair hL O hW (.fwd _ j) (.sc a j) _ rfl).symm.trans
          ((sq (.left a i j (by exact h₁) (by exact h₂))).trans
            (pathMap_pair hL O hW (.rc a _) (.fwd _ i) _ rfl))
        right := fun i j h₁ h₂ => (pathMap_pair hL O hW (.bwd _ j) (.sc a j) _ rfl).symm.trans
          ((sq (.right a i j (by exact h₁) (by exact h₂))).trans
            (pathMap_pair hL O hW (.rc a _) (.bwd _ i) _ rfl))
        inner := fun j j' h₁ h₂ => (pathMap_pair hL O hW (.bwd _ j) (.sc a j) _ rfl).symm.trans
          ((sq (.inner a j j' h₁ (by exact h₂))).trans
            (pathMap_pair hL O hW (.fwd _ j') (.sc a j') _ rfl))
        empty := fun i h₁ => (pathMap_pair hL O hW (.rc a _) (.fwd _ i) _ rfl).symm.trans
          ((sq (.empty a i (by exact h₁))).trans
            (pathMap_pair hL O hW (.rc a _) (.bwd _ i) _ rfl)) }
  · rintro x P P' ⟨y, h, h'⟩
    have hs := S.psing_eq h h'
    have hr := S.preg_eq h h'
    rw [pathMap_fold O W (x := x) (y := y) P h, pathMap_fold O W (x := x) (y := y) P' h']
    refine ZMap.ext' rfl rfl (fun j => congrArg Fin.val (congrFun hs j))
      (fun i => congrArg Fin.val (congrFun hr i)) (fun j => ?_) (fun i => ?_)
    · refine hWR _ _ _ ⟨_, O.isPath_scPath P h j, ?_⟩
      rw [hs]
      exact O.isPath_scPath P' h' j
    · have := hWR _ _ _ ⟨_, O.isPath_rcPath P h i, (congrFun hr i).symm ▸ O.isPath_rcPath P' h' i⟩
      refine this.trans ?_
      change _ = W.pathMap (O.vtx x (rPos (O.preg P' h' i))) (O.rcPath P' h' i)
      rw [← hr]

end ZBundle

/-! ### Existence of presentations -/

variable {C : Type} [Category.{0} C]

/-- **Every fibrewise-open tower is presented** over any graph presenting its base: there is a
valid dense tower, functorial over parallel paths, presenting it. -/
theorem TPres.exists_par : ∀ (n : ℕ) {B F : PartOrd.{u}} (T : STower B (n + 1) F) (L : F ⥤ C),
    T.IsFibOpen → ∀ {G : Graph} (pt : Fin G.n ≃ B) (_ : ∀ a, pt (G.src a) ≤ pt (G.tgt a))
    (_ : ∀ b b', pt b ≤ pt b' →
      Relation.ReflTransGen (fun c c' => ∃ a, G.src a = c ∧ G.tgt a = c') b b'),
    ∃ (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK), Z.Resp (parRel G) ∧
      Nonempty (TPres n T L pt Z hZ)
  | 0, _, _, .snoc .base p, L, hT, _, pt, harr, hgen => by
    let S := p.mkShape hT.2 pt harr hgen
    exact ⟨S.zb L, S.zb_ok L, S.zb_resp L, ⟨S.zbPres L⟩⟩
  | n + 1, _, _, T, L, hT, _, pt, harr, hgen => by
    obtain ⟨E₁, p, V, rfl⟩ : ∃ E₁ p V, T = STower.cons (E := E₁) p V :=
      ⟨_, _, _, (STower.cons_uncons T).symm⟩
    obtain ⟨hp, hV⟩ := (STower.isFibOpen_cons p V).1 hT
    let S := p.mkShape hp pt harr hgen
    obtain ⟨U, hU, hUR, hQ⟩ := TPres.exists_par n V L hV S.totEquiv
      (fun e => S.tot_le_of_tRel ⟨e, rfl, rfl⟩) (fun v w h => (S.tot_le_iff v w).1 h)
    obtain ⟨hZ, hZR⟩ := ZBundle.fold_ok_par S ((catLevel_lawful C).iter n) hU hUR
    refine ⟨fold _ U, hZ, hZR, (TPres.nonempty_cons_iff _ _ _ _ _ _ _).2 ⟨S, ?_⟩⟩
    exact TPres.nonempty_of_eqZ (ZBundle.unfold_fold _ U).symm hQ

end FCT.Truss
