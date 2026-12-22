module

public import FCT.Truss.DenseComparison
public import FCT.Truss.NormalTower
public import FCT.Truss.DenseTowerComparisonCons
public import FCT.Truss.DenseTowerComparisonTotal
public import Diagram.Theory.Normalize.ZTower

/-!
# FCT towers against diagram's dense towers: height one (rows CN5, CN6)

The comparison of FCT's terminal tower coarsening (`LSTower.exists_isTop'`, Wei Constr. 2.48) with
diagram's dense normaliser `TC.N` (`Diagram.Theory.Normalize.ZTower`) starts here, at height one
over an arbitrary presented base.  The plan for every height is in `wt/briefs/N-fct-tower.md`.

A labelled tower of height one is a labelled bundle `(p, L)`, `LSTower.one p L`.  Its outgoing
coarsenings `Out (one p L)` are preordered by factorisation.  A dense tower of height one is a
valid dense bundle `Z : ZBundle T M`, and its tower coarsenings `TC 0 Z` are the bundle
coarsenings of its fibres over the fixed base, ordered by retained families.  A presentation of
`(p, L)` by `Z` (`ZPresentation`, the `Bundle.Presentation` of `FCT.Truss.DenseComparison` with
diagram bundle and labels read off `Z`) identifies the singular elements of the fibres of `p`
with the singular indices of `Z`.

## Main declarations

* `catLevel_lawful`: the level `catLevel C` of a small category satisfies the category laws
  (`Relative.Lawful`), so diagram's tower theorems (`TC.isTop_N`) apply to it.
* `LSTower.Out.fam P R`: the retained family of an outgoing coarsening, read in the coordinates
  of a presentation `P`.
* **`LSTower.Out.le_iff_fam`**: `R ≤ R'` (factorisation) iff `R'` retains less, coordinatewise.
* `LSTower.Out.toB P R : BCoarsening P.O P.X`, the diagram coarsening with the same retained
  family, and **`LSTower.Out.exists_toB_eq`**: every diagram coarsening arises.
* **`LSTower.Out.orderIso Q : Antisymmetrization (Out (one p L)) (· ≤ ·) ≃o TC (L := M) 0 Z hZ`**.
* **`LSTower.Out.isTop_iff_eq_N`**: an outgoing coarsening is terminal iff it corresponds to
  diagram's normaliser `TC.N 0 Z hZ`, over any lawful level, in particular `catLevel C`.

## Scope

Height one, over any finite base presented by a graph whose arrows generate the order.  The
recursion to all heights is in later files of this series.  `FCT.Truss.DenseTowerComparisonCons`
describes FCT's tower coarsenings in the cons form that diagram's `TC` recursion uses.
`FCT.Truss.DenseTowerComparisonTotal` shows that the total graph of a bundle shape presents its
total poset, the base of the next level.  `FCT.Truss.DenseTowerComparisonTarget` presents the
targets of height-one coarsenings densely, and `FCT.Truss.DenseTowerComparisonPres` defines
presentations of towers at every height, and `FCT.Truss.DenseTowerComparisonTriv` shows that they
carry identities over strictly trivial arrows.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize

universe u u₁ v₁

/-! ### `catLevel C` is lawful -/

section CatLevel

variable {C : Type} [Category.{0} C]

lemma catLevel_comp_of_eq (f g : (catLevel C).Mor) (h : f.2.1 = g.1) :
    (catLevel C).comp f g = ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩ := by
  unfold catLevel
  exact dite_eq_left_of_eq_true (eq_true h)

variable (C) in
/-- **The level of a small category is lawful.** -/
theorem catLevel_lawful : Relative.Lawful (catLevel C) where
  src_id _ := rfl
  tgt_id _ := rfl
  id_ok _ _ := trivial
  src_ok _ _ := trivial
  tgt_ok _ _ := trivial
  src_comp f g h := by rw [catLevel_comp_of_eq f g h]; rfl
  tgt_comp f g h := by rw [catLevel_comp_of_eq f g h]; rfl
  comp_ok _ _ _ _ _ := trivial
  id_comp f _ := by
    rw [catLevel_comp_of_eq _ f rfl]
    obtain ⟨a, b, f⟩ := f
    simp [catLevel]
  comp_id f _ := by
    rw [catLevel_comp_of_eq f _ rfl]
    obtain ⟨a, b, f⟩ := f
    simp [catLevel]
  assoc f g h _ _ _ hfg hgh := by
    obtain ⟨a, b, f⟩ := f
    obtain ⟨b', c, g⟩ := g
    obtain ⟨c', d, h⟩ := h
    change b = b' at hfg
    change c = c' at hgh
    subst hfg hgh
    exact ((congrArg (fun x => (catLevel C).comp x ⟨c, d, h⟩) (catLevel_comp f g)).trans
      ((catLevel_comp (f ≫ g) h).trans
        (congrArg (fun k => (⟨a, d, k⟩ : (catLevel C).Mor)) (Category.assoc f g h)))).trans
      ((congrArg (fun x => (catLevel C).comp ⟨a, b, f⟩ x) (catLevel_comp g h)).trans
        (catLevel_comp f (g ≫ h))).symm

end CatLevel

/-! ### Presentations read off a dense bundle -/

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {C : Type u₁}
  [Category.{v₁} C]

/-- A **presentation of `(p, L)` by a dense bundle** `Z`: a `Presentation` whose diagram bundle
and labels are those of `Z` (`ZBundle.toO`, `ZBundle.X`). -/
structure ZPresentation (p : Bundle B E) (L : E ⥤ C) {M : Level} [DecidableEq M.Obj]
    [DecidableEq M.Mor] {T : Graph} (Z : ZBundle T M) (hZ : Z.OK) where
  /-- Vertices are points of the base. -/
  pt : Fin T.n ≃ B
  /-- Singular indices are singular elements. -/
  sg : ∀ b, Fin ((Z.toO hZ.typed).len b) ≃ p.Sing (pt b)
  arr_le : ∀ a, pt (T.src a) ≤ pt (T.tgt a)
  sing_eq : ∀ a j, sg (T.tgt a) ((Z.toO hZ.typed).sing a j) = p.sing (arr_le a) (sg (T.src a) j)
  gen : ∀ b b', pt b ≤ pt b' →
    Relation.ReflTransGen (fun c c' => ∃ a, T.src a = c ∧ T.tgt a = c') b b'
  nonTriv_iff : ∀ b j,
    Diagram.Theory.Normalize.nonTriv (Z.X hZ.typed b) j = true ↔ (sg b j).1 ∈ p.nonTriv L (pt b)

/-- The underlying presentation. -/
def ZPresentation.toPres {p : Bundle B E} {L : E ⥤ C} {M : Level} [DecidableEq M.Obj]
    [DecidableEq M.Mor] {T : Graph} {Z : ZBundle T M} {hZ : Z.OK}
    (Q : ZPresentation p L Z hZ) : p.Presentation L M where
  O := Z.toO hZ.typed
  X := Z.X hZ.typed
  pt := Q.pt
  sg := Q.sg
  arr_le := Q.arr_le
  sing_eq := Q.sing_eq
  gen := Q.gen
  nonTriv_iff := Q.nonTriv_iff

namespace Presentation

variable {p : Bundle B E} {L : E ⥤ C} {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor]
  (P : Presentation p L M)

/-- Forward-closed families are closed along paths of the base graph. -/
lemma forwardClosed_path {R : ∀ b, Fin (P.O.len b) → Bool} (hR : P.O.ForwardClosed R)
    {b b' : Fin P.O.n}
    (hp : Relation.ReflTransGen (fun c c' => ∃ a, P.O.src a = c ∧ P.O.tgt a = c') b b')
    (j : Fin (P.O.len b)) (hj : R b j = true) :
    R b' ((P.sg b').symm (p.sing (P.le_of_path hp) (P.sg b j))) = true := by
  induction hp with
  | refl => rw [sing_refl, Equiv.symm_apply_apply]; exact hj
  | tail hp hs ih =>
    obtain ⟨a, rfl, rfl⟩ := hs
    have h₂ := hR a _ ih
    have e : P.O.sing a ((P.sg (P.O.src a)).symm (p.sing (P.le_of_path hp) (P.sg b j))) =
        (P.sg (P.O.tgt a)).symm (p.sing (P.le_of_path (hp.tail ⟨a, rfl, rfl⟩)) (P.sg b j)) := by
      apply (P.sg _).injective
      rw [Equiv.apply_symm_apply, P.sing_eq, Equiv.apply_symm_apply, sing_trans]
    rwa [e] at h₂

/-- The family of fibre subsets corresponding to a coordinate family. -/
def famSet (R : ∀ b, Fin (P.O.len b) → Bool) (x : B) : Set {e : E // p.proj e = x} :=
  {a | ∃ b j, P.pt b = x ∧ (P.sg b j).1.1 = a.1 ∧ R b j = true}

lemma mem_famSet_iff (R : ∀ b, Fin (P.O.len b) → Bool) (b : Fin P.O.n) (j : Fin (P.O.len b)) :
    (P.sg b j).1 ∈ P.famSet R (P.pt b) ↔ R b j = true := by
  refine ⟨?_, fun h => ⟨b, j, rfl, rfl, h⟩⟩
  rintro ⟨b', j', hb, hj, h⟩
  obtain rfl := P.pt.injective hb
  obtain rfl : j' = j := (P.sg b').injective (Subtype.ext (Subtype.ext hj))
  exact h

lemma dim_of_mem_famSet {R : ∀ b, Fin (P.O.len b) → Bool} {x : B} {a : {e : E // p.proj e = x}}
    (h : a ∈ P.famSet R x) : (p.fibre x).dim a = 0 := by
  obtain ⟨b, j, rfl, hj, -⟩ := h
  rw [← p.dim_val, ← hj, p.dim_val]
  exact (P.sg b j).2

/-- Every singular element of a fibre has coordinates. -/
lemma exists_sg {x : B} (a : {e : E // p.proj e = x}) (ha : (p.fibre x).dim a = 0) :
    ∃ b j, P.pt b = x ∧ (P.sg b j).1.1 = a.1 := by
  obtain ⟨b, rfl⟩ := P.pt.surjective x
  exact ⟨b, (P.sg b).symm ⟨a, ha⟩, rfl, by rw [Equiv.apply_symm_apply]⟩

lemma famSet_isForwardStable {R : ∀ b, Fin (P.O.len b) → Bool} (hR : P.O.ForwardClosed R) :
    p.IsForwardStable (P.famSet R) := by
  rintro x y hxy s ⟨b, j, rfl, hj, hR'⟩
  obtain ⟨b', rfl⟩ := P.pt.surjective y
  have hs : s = P.sg b j := Subtype.ext (Subtype.ext hj.symm)
  subst hs
  have := P.forwardClosed_path hR (P.gen b b' hxy) j hR'
  refine ⟨b', _, rfl, ?_, this⟩
  rw [Equiv.apply_symm_apply]

/-- A family of fibre subsets of singular elements equals the `famSet` of its coordinates. -/
lemma famSet_coords {S : ∀ x, Set {e : E // p.proj e = x}}
    (hS : ∀ x, ∀ a ∈ S x, (p.fibre x).dim a = 0) (x : B) :
    P.famSet (fun b j => by classical exact decide ((P.sg b j).1 ∈ S (P.pt b))) x = S x := by
  ext a
  constructor
  · rintro ⟨b, j, rfl, hj, h⟩
    have e : a = (P.sg b j).1 := Subtype.ext hj.symm
    subst e
    simpa using h
  · intro h
    obtain ⟨b, j, rfl, hj⟩ := P.exists_sg a (hS x a h)
    have e : a = (P.sg b j).1 := Subtype.ext hj.symm
    subst e
    exact ⟨b, j, rfl, rfl, by simpa using h⟩

end Presentation

end Bundle

/-! ### Towers of height one -/

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]

/-- **The labelled tower of height one** of a labelled bundle. -/
def one {E : Type u} [PartialOrder E] (p : Bundle B E) (L : E ⥤ C) : LSTower B 1 C :=
  ⟨PartOrd.of E, .snoc .base (F := PartOrd.of E) p, L⟩

variable {E E' E'' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder E'']
  {p : Bundle B E} {L : E ⥤ C} {p' : Bundle B E'} {L' : E' ⥤ C} {p'' : Bundle B E''}
  {L'' : E'' ⥤ C}

/-- A labelled bundle coarsening as a coarsening of towers of height one. -/
def Coarsening.ofHom (c : Bundle.Hom p p') (hc : c.IsLabelledCoarsening L L') :
    Coarsening (one p L) (one p' L') where
  toFun := c.toFun
  isCoarsening := ⟨OrderHom.id, rfl, c.toHomOver, rfl, hc.1⟩
  label := hc.2

/-- A coarsening of towers of height one is a labelled bundle coarsening. -/
lemma Coarsening.exists_hom (h : Coarsening (one p L) (one p' L')) :
    ∃ d : Bundle.Hom p p', d.IsLabelledCoarsening L L' ∧ ∀ e, d.toFun e = h.toFun e := by
  obtain ⟨f, ⟨a, ha, c, hcf, hc⟩, hL⟩ := h
  obtain rfl : a = OrderHom.id := ha
  subst hcf
  exact ⟨⟨c.toFun, c.proj_toFun, c.frame_mono⟩, ⟨hc, hL⟩, fun _ => rfl⟩

/-- A labelled bundle coarsening as an outgoing coarsening of height one. -/
def Out.ofHom (c : Bundle.Hom p p') (hc : c.IsLabelledCoarsening L L') : Out (one p L) :=
  ⟨one p' L', Coarsening.ofHom c hc⟩

/-- **Every outgoing coarsening of height one comes from a labelled bundle coarsening.** -/
theorem Out.ind_one {motive : Out (one p L) → Prop}
    (h : ∀ {E' : Type u} [PartialOrder E'] (p' : Bundle B E') (L' : E' ⥤ C) (c : Bundle.Hom p p')
      (hc : c.IsLabelledCoarsening L L'), motive (Out.ofHom c hc))
    (R : Out (one p L)) : motive R := by
  obtain ⟨⟨F', T', M'⟩, ⟨f, hf, hfL⟩⟩ := R
  cases T' with | snoc T₀ q =>
  cases T₀
  obtain ⟨a, ha, c, hcf, hc⟩ := hf
  obtain rfl : a = OrderHom.id := ha
  subst hcf
  exact h q M' ⟨c.toFun, c.proj_toFun, c.frame_mono⟩ ⟨hc, hfL⟩

lemma Out.ofHom_le_iff {c : Bundle.Hom p p'} {hc : c.IsLabelledCoarsening L L'}
    {c' : Bundle.Hom p p''} {hc' : c'.IsLabelledCoarsening L L''} :
    Out.ofHom c hc ≤ Out.ofHom c' hc' ↔ ∀ x, c'.retFam x ⊆ c.retFam x := by
  constructor
  · rintro ⟨h, eh⟩
    obtain ⟨d, hd, hde⟩ := h.exists_hom
    refine Bundle.Hom.retFam_subset_of_comp (fun x => (hd.1 x).1) fun a => ?_
    rw [hde]
    exact congrArg (fun k : Coarsening (one p L) (one p'' L'') => k.toFun a) eh
  · intro hsub
    obtain ⟨d, hd, hde⟩ := (Bundle.Hom.exists_factor_iff hc.1 hc'.1).2 hsub
    have hdl := Bundle.Hom.isLabelled_of_comp hc hc'.2 hde
    exact ⟨Coarsening.ofHom d ⟨hd, hdl⟩, Coarsening.ext hde⟩

/-! ### Coordinates of outgoing coarsenings -/

variable {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor] (P : p.Presentation L M)

/-- The top-level retained set of a coarsening: singular elements with singular images. -/
def Coarsening.topRet {n : ℕ} {A D : LSTower B (n + 1) C} (c : Coarsening A D) (e : A.top) :
    Prop :=
  A.tower.topBundle.dim e = 0 ∧ D.tower.topBundle.dim (c.toFun e) = 0

/-- **The retained family of an outgoing coarsening in coordinates.** -/
noncomputable def Out.fam (R : Out (one p L)) (b : Fin P.O.n) (j : Fin (P.O.len b)) : Bool :=
  @decide (R.map.topRet (P.sg b j).1.1) (Classical.dec _)

lemma Out.fam_ofHom (c : Bundle.Hom p p') (hc : c.IsLabelledCoarsening L L') (b : Fin P.O.n)
    (j : Fin (P.O.len b)) :
    Out.fam P (Out.ofHom c hc) b j = true ↔ (P.sg b j).1 ∈ c.retFam (P.pt b) := by
  unfold Out.fam
  rw [@decide_eq_true_iff _ (Classical.dec _)]
  change p.dim (P.sg b j).1.1 = 0 ∧ p'.dim (c.toFun (P.sg b j).1.1) = 0 ↔ _
  rw [p.dim_val, show p'.dim (c.toFun (P.sg b j).1.1) =
    (p'.fibre (P.pt b)).dim ((c.fib (P.pt b)).toFun (P.sg b j).1) from
      p'.dim_val ((c.fib (P.pt b)).toFun (P.sg b j).1)]
  rfl

lemma Out.famSet_fam_ofHom (c : Bundle.Hom p p') (hc : c.IsLabelledCoarsening L L') (x : B) :
    P.famSet (Out.fam P (Out.ofHom c hc)) x = c.retFam x := by
  have := P.famSet_coords (S := c.retFam) (fun _ _ h => Bundle.Hom.dim_eq_zero_of_mem_retFam h) x
  rw [← this]
  congr 1
  funext b j
  apply Bool.eq_iff_iff.2
  rw [Out.fam_ofHom]
  simp

/-- **The factorisation preorder is reverse inclusion of coordinate families.** -/
theorem Out.le_iff_fam (R R' : Out (one p L)) :
    R ≤ R' ↔ ∀ b j, Out.fam P R' b j = true → Out.fam P R b j = true := by
  induction R using Out.ind_one with | h q M c hc =>
  induction R' using Out.ind_one with | h q' M' c' hc' =>
  rw [Out.ofHom_le_iff]
  constructor
  · intro h b j
    rw [Out.fam_ofHom, Out.fam_ofHom]
    exact fun hj => h _ hj
  · intro h x
    rw [← Out.famSet_fam_ofHom P c hc, ← Out.famSet_fam_ofHom P c' hc']
    rintro a ⟨b, j, hb, hj, hR⟩
    exact ⟨b, j, hb, hj, h b j hR⟩

/-- Coordinate families of outgoing coarsenings are forward closed. -/
lemma Out.fam_closed (R : Out (one p L)) : P.O.ForwardClosed (Out.fam P R) := by
  induction R using Out.ind_one with | h q M c hc =>
  intro a j hj
  rw [Out.fam_ofHom] at hj ⊢
  rw [P.sing_eq]
  exact c.isForwardStable_retFam (P.arr_le a) _ hj

/-- Coordinate families of outgoing coarsenings contain the nontrivially labelled singulars. -/
lemma Out.nonTriv_le_fam (R : Out (one p L)) (b : Fin P.O.n) (j : Fin (P.O.len b))
    (h : Diagram.Theory.Normalize.nonTriv (P.X b) j = true) : Out.fam P R b j = true := by
  induction R using Out.ind_one with | h q M c hc =>
  rw [Out.fam_ofHom]
  exact Bundle.Hom.nonTriv_subset_retFam (fun x => (hc.1 x).1) hc.2 _ ((P.nonTriv_iff b j).1 h)

/-- **The diagram coarsening of an outgoing coarsening**: the one with the same retained family. -/
noncomputable def Out.toB (R : Out (one p L)) : BCoarsening P.O P.X where
  fib b := LCoarsening.ofFamily (P.X b) (Out.fam P R b) (Out.nonTriv_le_fam P R b)
  closed a j h := by
    simp only [LCoarsening.ofFamily, ret_ofBits] at h ⊢
    exact Out.fam_closed P R a j h

@[simp] lemma Out.ret_toB (R : Out (one p L)) : (Out.toB P R).ret = Out.fam P R := by
  funext b j
  simp [BCoarsening.ret, Out.toB, LCoarsening.ofFamily, ret_ofBits]

/-- **Every diagram coarsening comes from an outgoing coarsening.** -/
theorem Out.exists_toB_eq (r : BCoarsening P.O P.X) : ∃ R : Out (one p L), Out.toB P R = r := by
  have hsing := fun x a (h : a ∈ P.famSet r.ret x) => P.dim_of_mem_famSet h
  have hst := P.famSet_isForwardStable r.closed
  obtain ⟨E', _, p', c, hc, hret⟩ := p.exists_retFam_eq (P.famSet r.ret) hst hsing
  have hcl : ∀ y, p.closure (p.nonTriv L) y ⊆ c.retFam y := by
    rw [hret]
    refine (Bundle.closure_subset_iff (fun _ _ h => Bundle.dim_eq_zero_of_mem_nonTriv h) hst).2 ?_
    intro x a ha
    obtain ⟨b, j, rfl, hj⟩ := P.exists_sg a (Bundle.dim_eq_zero_of_mem_nonTriv ha)
    have e : a = (P.sg b j).1 := Subtype.ext hj.symm
    subst e
    exact (P.mem_famSet_iff _ b j).2 ((retFamily_feasible r).2 b j ((P.nonTriv_iff b j).2 ha))
  obtain ⟨L', hL'⟩ := (Bundle.Hom.exists_isLabelled_iff_closure hc).2 hcl
  have hcL : c.IsLabelledCoarsening L L' := ⟨hc, hL'⟩
  refine ⟨Out.ofHom c hcL, BCoarsening.eq_of_ret _ _ ?_⟩
  rw [Out.ret_toB]
  funext b j
  apply Bool.eq_iff_iff.2
  rw [Out.fam_ofHom, hret, P.mem_famSet_iff]

lemma Out.toB_le_iff (R R' : Out (one p L)) :
    (∀ b j, (Out.toB P R').ret b j = true → (Out.toB P R).ret b j = true) ↔ R ≤ R' := by
  rw [Out.ret_toB, Out.ret_toB, Out.le_iff_fam P]

/-- **Terminality in coordinates**: an outgoing coarsening is terminal iff its coordinate family
is diagram's closure of the nontrivially labelled singulars. -/
theorem Out.isTop_iff_fam (R : Out (one p L)) : IsTop R ↔ Out.fam P R = P.O.closureFam P.X := by
  constructor
  · intro h
    obtain ⟨R₀, hR₀⟩ := Out.exists_toB_eq P (normalizeB P.O P.X)
    have h₀ : Out.fam P R₀ = P.O.closureFam P.X := by rw [← Out.ret_toB, hR₀, ret_normalizeB]
    have hle := (Out.le_iff_fam P R₀ R).1 (h R₀)
    funext b j
    apply Bool.eq_iff_iff.2
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [← h₀]; exact hle b j hj
    · exact P.O.closureFam_least P.X _ (Out.fam_closed P R) (Out.nonTriv_le_fam P R) b j hj
  · intro h R'
    rw [Out.le_iff_fam P, h]
    exact fun b j hj => P.O.closureFam_least P.X _ (Out.fam_closed P R') (Out.nonTriv_le_fam P R')
      b j hj

/-! ### Against `TC 0` and `TC.N 0` -/

open scoped IterDec

variable {T : Graph} {Z : ZBundle T (M.iter 0)} {hZ : Z.OK} (Q : p.ZPresentation L Z hZ)

/-- The tower coarsening of height one of an outgoing coarsening. -/
noncomputable def Out.toTC (R : Out (one p L)) : TC (L := M) 0 Z hZ := Out.toB Q.toPres R

lemma Out.toTC_le_iff (R R' : Out (one p L)) : Out.toTC Q R ≤ Out.toTC Q R' ↔ R ≤ R' :=
  Out.toB_le_iff Q.toPres R R'

lemma Out.exists_toTC_eq (r : TC (L := M) 0 Z hZ) : ∃ R : Out (one p L), Out.toTC Q R = r :=
  Out.exists_toB_eq Q.toPres r

/-- **The order isomorphism at height one**: outgoing labelled coarsenings of `(p, L)` up to
factorisation equivalence are diagram's tower coarsenings of `Z`. -/
noncomputable def Out.orderIso :
    Antisymmetrization (Out (one p L)) (· ≤ ·) ≃o TC (L := M) 0 Z hZ where
  toFun := Quotient.lift (Out.toTC Q) fun R R' h =>
    le_antisymm ((Out.toTC_le_iff Q R R').2 h.1) ((Out.toTC_le_iff Q R' R).2 h.2)
  invFun r := toAntisymmetrization (· ≤ ·) (Out.exists_toTC_eq Q r).choose
  left_inv := by
    refine Quotient.ind fun R => ?_
    have h := (Out.exists_toTC_eq Q (Out.toTC Q R)).choose_spec
    refine Quotient.sound ⟨?_, ?_⟩
    · exact (Out.toTC_le_iff Q _ _).1 h.le
    · exact (Out.toTC_le_iff Q _ _).1 h.ge
  right_inv r := (Out.exists_toTC_eq Q r).choose_spec
  map_rel_iff' := by
    intro R R'
    induction R using Quotient.ind
    induction R' using Quotient.ind
    exact (Out.toTC_le_iff Q _ _).trans toAntisymmetrization_le_toAntisymmetrization_iff.symm

lemma Out.orderIso_mk (R : Out (one p L)) :
    Out.orderIso Q (toAntisymmetrization (· ≤ ·) R) = Out.toTC Q R := rfl

/-- **FCT's terminal coarsening is diagram's normaliser, at height one.**  Over a lawful level
an outgoing labelled coarsening of `(p, L)` is terminal iff its tower coarsening is
`TC.N 0 Z hZ`. -/
theorem Out.isTop_iff_eq_N (hL : Relative.Lawful M) (R : Out (one p L)) :
    IsTop R ↔ Out.toTC Q R = TC.N (L := M) 0 Z hZ := by
  rw [← TC.isTop_iff_eq_N (L := M) (n := 0) hL (Out.toTC Q R)]
  constructor
  · intro h r
    obtain ⟨R', rfl⟩ := Out.exists_toTC_eq Q r
    exact (Out.toTC_le_iff Q R' R).2 (h R')
  · intro h R'
    exact (Out.toTC_le_iff Q R' R).1 (h _)

end LSTower

/-! ### Checks -/

section Checks

open Coord

/-- The fibres of the regular-step tower have no singular elements. -/
instance isEmpty_sing_regularStep (x : Fin 2) :
    IsEmpty ((collageBundle (idBordism 1 1)).Sing x) := by
  constructor
  rintro ⟨⟨a | a, rfl⟩, h⟩ <;> revert h <;> revert a <;> decide

/-- The labels of `catLevel (Fin 2)` with classical decidable equality. -/
noncomputable instance : DecidableEq (catLevel (Fin 2)).Obj := Classical.decEq _
noncomputable instance : DecidableEq (catLevel (Fin 2)).Mor := Classical.decEq _

/-- An explicit presentation of the regular-step tower (`regularStepTower`): two vertices with
no singular indices and one arrow, labelled `0` and `1`. -/
noncomputable def regularStepPres : (collageBundle (idBordism 1 1)).Presentation
    (stepLabel (idBordism 1 1)) (catLevel (Fin 2)) where
  O := ⟨2, fun _ => 0, 1, fun _ => 0, fun _ => 1, fun _ j => j.elim0⟩
  X b := ⟨fun _ => (b : Fin 2), Fin.elim0, Fin.elim0⟩
  pt := Equiv.refl _
  sg _ := Equiv.equivOfIsEmpty _ _
  arr_le _ := show (0 : Fin 2) ≤ 1 by decide
  sing_eq _ j := j.elim0
  gen b b' h := by
    have hb : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hb b with rfl | rfl <;> rcases hb b' with rfl | rfl
    · exact .refl
    · exact .single ⟨0, rfl, rfl⟩
    · exact absurd h (by decide)
    · exact .refl
  nonTriv_iff _ j := j.elim0

lemma regularStepPres_len (b : Fin regularStepPres.O.n) : regularStepPres.O.len b = 0 := rfl

/-- **The regular-step tower is normal, through the comparison**: its identity is terminal,
because its coordinate family and diagram's closure are both empty. -/
example : IsTop (LSTower.Out.refl (LSTower.one (B := PartOrd.of (Fin 2))
    (collageBundle (idBordism 1 1)) (stepLabel (idBordism 1 1)))) :=
  (LSTower.Out.isTop_iff_fam regularStepPres _).2
    (funext fun b => funext fun j => Fin.elim0 (regularStepPres_len b ▸ j))

/-- **The forced level, through the comparison**: over any presentation, the terminal coarsening
of `(idCollage, forcedLabel)`, whose regular cross map `r₀ ↦ r₀` is labelled by the nonidentity
arrow `0 ⟶ 1`, retains the trivially labelled singular `s₀` of the target fibre, because
diagram's closure contains its coordinate. -/
example {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor]
    (P : idCollage.Presentation forcedLabel M)
    (R : LSTower.Out (LSTower.one (B := PartOrd.of (Fin 2)) idCollage forcedLabel))
    (hR : IsTop R) : tgtSing ∈ P.famSet (LSTower.Out.fam P R) 1 := by
  obtain ⟨b, j, hb, hj⟩ := P.exists_sg tgtSing rfl
  refine ⟨b, j, hb, hj, ?_⟩
  rw [(LSTower.Out.isTop_iff_fam P R).1 hR, P.closureFam_iff]
  obtain ⟨x, s, h₁, h₂, h₃⟩ := tgtSing_mem_closure
  exact ⟨x, s, h₁, h₂, hj ▸ h₃⟩

end Checks

end FCT.Truss
