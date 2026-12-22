module

public import FCT.Truss.DenseComparison
public import FCT.Truss.BundleFunctor
public import Diagram.Theory.Normalize.ZTotal

/-!
# Total posets in coordinates (B4, PR 3 of `wt/briefs/N-fct-tower.md`)

Diagram's dense towers recurse over the **total graph** `OBundle.total O` of the bundle below:
its vertices are the pairs `(b, k)` of a base vertex and a fibre position, and its arrows are the
fibre legs `fwd`/`bwd`, the singular-cross arrows `sc` and the regular-cross arrows `rc`
(`Diagram.Theory.Normalize.ZTotal`).  FCT's towers recurse over the total poset `E` of the
bundle below.  This file proves that the first presents the second.

A **shape** of an FCT bundle `p : Bundle B E` over a diagram bundle `O` (`Bundle.Shape p O pt`)
is a bijection `pt` from the vertices of `O` onto `B` whose arrows lie over `≤` and generate
it, together with, in every fibre, the coordinate isomorphism of 1-trusses onto `Open (len b)`,
such that the singular maps of `O` are FCT's.  A shape is unique when it exists
(`Subsingleton`), because isomorphisms of 1-trusses are unique (`OneTrussStr.Iso.ext'`).

## Main declarations

* `IsBordism.postcomp`: postcomposition with an isomorphism of 1-trusses preserves bordisms.
* `Bundle.Shape.le_iff_openRel`: over an arrow of the base, the arrow-fibre bordism read in
  coordinates is `openBordism` of the singular map (DD Lemma 2.1.53).
* `Bundle.Shape.totEquiv : Fin O.nV ≃ E`, the vertices of the total graph as elements of `E`.
* **`Bundle.Shape.tot_le_iff`**: `tot v ≤ tot w` iff `w` is reachable from `v` along arrows of
  the total graph.  So the total graph presents the total poset: its arrows lie over `≤`, and
  they generate `≤`.  Generation factors `e ≤ e''` through the fibres along a base path
  (`Bundle.arrow_comp`), and over a single arrow uses singular determination: singulars go
  forward along `sc`, regulars backward along `rc`.
* `Bundle.Shape.toPres`: a shape with labels is a `Presentation`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Coord

universe u v w

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w}
  [PartialOrder U] {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}
  {R : T → S → Prop}

/-- Postcomposition with an isomorphism of 1-trusses preserves bordisms. -/
theorem postcomp (h : IsBordism X Y R) (e : Z.Iso Y) :
    IsBordism X Z (fun a c => R a (e.toOrderIso c)) where
  nonempty := by
    obtain ⟨a, b, hab⟩ := h.nonempty
    exact ⟨a, e.toOrderIso.symm b, by simpa using hab⟩
  mono := fun _ _ _ _ ha hc hac => h.mono ha (e.toOrderIso.monotone hc) hac
  sing_exists := fun a ha => by
    obtain ⟨b, hb, hab⟩ := h.sing_exists a ha
    exact ⟨e.toOrderIso.symm b, by rw [← e.dim_eq]; simpa using hb, by simpa using hab⟩
  sing_unique := fun a _ _ hc hc' h1 h2 ha =>
    e.toOrderIso.injective (h.sing_unique a _ _ (by rw [e.dim_eq]; exact hc)
      (by rw [e.dim_eq]; exact hc') h1 h2 ha)
  reg_exists := fun c hc => h.reg_exists _ (by rw [e.dim_eq]; exact hc)
  reg_unique := fun a a' _ ha ha' h1 h2 hc =>
    h.reg_unique a a' _ ha ha' h1 h2 (by rw [e.dim_eq]; exact hc)
  bimono := fun _ _ _ _ haa hcc h1 h2 =>
    h.bimono haa (e.frameIso.lt_iff_lt.2 hcc) h1 h2

end IsBordism

namespace Coord

variable {k l : ℕ} (g : Fin k →o Fin l)

/-- The regular-cross pairs `r_(regDual g i) ~ r_i` are related by `openBordism g`. -/
lemma openRel_regDual (i : Fin (l + 1)) : openRel g (Open.reg (regDual g i)) (Open.reg i) := by
  have hb := (openBordism g).rel_reg ⟨Open.reg i, by rw [str_dim]; exact Open.reg_dim i⟩
  set a := ((openBordism g).reg ⟨Open.reg i, by rw [str_dim]; exact Open.reg_dim i⟩).1
  have ha : a.dim = 1 := ((openBordism g).reg _).2
  rcases Open.cases a with ⟨q, hq⟩ | ⟨j, hj⟩
  · have h : openRel g (Open.reg q) (Open.reg i) := hq ▸ hb
    rwa [regDual_of_openRel_reg g h]
  · rw [hj, Open.sing_dim] at ha
    exact absurd ha (by decide)

end Coord

/-- The arrow relation of the total graph of a diagram bundle. -/
abbrev totRel (O : OBundle) (v w : Fin O.nV) : Prop := ∃ e, O.total.src e = v ∧ O.total.tgt e = w

lemma totRel_of (O : OBundle) (t : O.TArr) :
    totRel O (OBundle.TArr.src O t) (OBundle.TArr.tgt O t) :=
  ⟨O.enc t, O.total_src t, O.total_tgt t⟩

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E]

/-- A **shape** of an FCT bundle `p` over a diagram bundle `O`, along a bijection `pt` of the
vertices of `O` onto `B`: arrows lie over `≤` and generate it, every fibre has its coordinate
isomorphism onto `Open (len b)`, and the singular maps of `O` are those of `p`. -/
structure Shape (p : Bundle B E) (O : OBundle) (pt : Fin O.n ≃ B) where
  /-- The coordinate isomorphisms of the fibres. -/
  ps : ∀ b, (p.fibre (pt b)).Iso (Coord.str (2 * O.len b + 1) 1)
  arr_le : ∀ a, pt (O.src a) ≤ pt (O.tgt a)
  sing_le : ∀ a (j : Fin (O.len (O.src a))),
    ((ps (O.src a)).toOrderIso.symm (Open.sing j)).1 ≤
      ((ps (O.tgt a)).toOrderIso.symm (Open.sing (O.sing a j))).1
  gen : ∀ b b', pt b ≤ pt b' →
    Relation.ReflTransGen (fun c c' => ∃ a, O.src a = c ∧ O.tgt a = c') b b'

namespace Shape

variable {p : Bundle B E} {O : OBundle} {pt : Fin O.n ≃ B}

instance : Subsingleton (p.Shape O pt) := ⟨fun S S' => by
  obtain ⟨ps, -, -, -⟩ := S
  obtain ⟨ps', -, -, -⟩ := S'
  obtain rfl : ps = ps' := funext fun _ => Subsingleton.elim _ _
  rfl⟩

variable (S : p.Shape O pt)

/-- The fibre element at a coordinate. -/
def elt (b : Fin O.n) (c : Open (O.len b)) : {e : E // p.proj e = pt b} :=
  (S.ps b).toOrderIso.symm c

lemma elt_le_elt_iff (b : Fin O.n) (c c' : Open (O.len b)) :
    (S.elt b c).1 ≤ (S.elt b c').1 ↔ c ≤ c' :=
  (Subtype.coe_le_coe).trans ((S.ps b).toOrderIso.symm.le_iff_le)

lemma dim_elt (b : Fin O.n) (c : Open (O.len b)) : (p.fibre (pt b)).dim (S.elt b c) = c.dim := by
  rw [elt, ← (S.ps b).dim_eq, OrderIso.apply_symm_apply, str_dim]

/-- The singular map over an arrow, monotone. -/
def singHom (a : Fin O.na) : Fin (O.len (O.src a)) →o Fin (O.len (O.tgt a)) where
  toFun := O.sing a
  monotone' j j' hjj := by
    have hB := ((p.arrow (S.arr_le a)).precomp (S.ps (O.src a)).symm).postcomp
      (S.ps (O.tgt a)).symm
    set Bd := Bordism.ofIsBordism hB
    have hs : ∀ j, (Bd.sing ⟨Open.sing j, Open.sing_dim j⟩).1 = Open.sing (O.sing a j) :=
      fun j => Bd.sing_eq _ (Open.sing_dim _) (S.sing_le a j)
    have := Bd.sing_mono ⟨Open.sing j, Open.sing_dim j⟩ ⟨Open.sing j', Open.sing_dim j'⟩
      (by rw [str_fLE]; simp only [Open.sing_val]; have := Fin.le_def.1 hjj; omega)
    rw [hs, hs, str_fLE] at this
    simp only [Open.sing_val] at this
    exact Fin.le_def.2 (by omega)

/-- **The arrow-fibre bordism in coordinates** is `openBordism` of the singular map. -/
theorem le_iff_openRel (a : Fin O.na) (c : Open (O.len (O.src a))) (c' : Open (O.len (O.tgt a))) :
    (S.elt (O.src a) c).1 ≤ (S.elt (O.tgt a) c').1 ↔ openRel (S.singHom a) c c' := by
  have hB := ((p.arrow (S.arr_le a)).precomp (S.ps (O.src a)).symm).postcomp
    (S.ps (O.tgt a)).symm
  have e := eq_openBordism (S.singHom a) (Bordism.ofIsBordism hB) (fun j => S.sing_le a j)
  exact Iff.of_eq (congrFun (congrFun (congrArg Bordism.rel e) c) c')

/-! ### The total graph -/

/-- The element of `E` at a vertex of the total graph. -/
def tot (v : Fin O.nV) : E := (S.elt (O.vdec v).1 ⟨(O.vdec v).2⟩).1

lemma tot_vtx (b : Fin O.n) (k : Pos (O.len b)) : S.tot (O.vtx b k) = (S.elt b ⟨k⟩).1 := by
  unfold tot
  rw [O.vdec_vtx]

lemma proj_tot (v : Fin O.nV) : p.proj (S.tot v) = pt (O.vdec v).1 := (S.elt _ _).2

/-- The vertex of the total graph at an element of `E`. -/
def coord (e : E) : Fin O.nV :=
  O.vtx (pt.symm (p.proj e)) ((S.ps _).toOrderIso ⟨e, (pt.apply_symm_apply _).symm⟩).idx

lemma coord_spec (b : Fin O.n) (e : {e : E // p.proj e = pt b}) :
    S.coord e.1 = O.vtx b ((S.ps b).toOrderIso e).idx := by
  have key : ∀ b₁ b₂ (_ : b₁ = b₂) (x₁ : {e : E // p.proj e = pt b₁})
      (x₂ : {e : E // p.proj e = pt b₂}), x₁.1 = x₂.1 →
      O.vtx b₁ ((S.ps b₁).toOrderIso x₁).idx = O.vtx b₂ ((S.ps b₂).toOrderIso x₂).idx := by
    rintro b₁ _ rfl x₁ x₂ h
    obtain rfl : x₁ = x₂ := Subtype.ext h
    rfl
  exact key _ _ (by rw [e.2, Equiv.symm_apply_apply]) _ _ rfl

/-- **The vertices of the total graph are the elements of the total poset.** -/
def totEquiv : Fin O.nV ≃ E where
  toFun := S.tot
  invFun := S.coord
  left_inv v := by
    rw [← O.vtx_vdec v]
    generalize O.vdec v = r
    obtain ⟨b, k⟩ := r
    rw [tot_vtx, coord_spec S b, elt, OrderIso.apply_symm_apply]
  right_inv e := by
    unfold coord
    rw [tot_vtx, elt]
    exact congrArg Subtype.val (OrderIso.symm_apply_apply _ _)

@[simp] lemma totEquiv_apply (v : Fin O.nV) : S.totEquiv v = S.tot v := rfl

/-- **Arrows of the total graph lie over `≤`.** -/
theorem tot_le_of_tRel {v w : Fin O.nV} (h : (totRel O) v w) : S.tot v ≤ S.tot w := by
  obtain ⟨e, rfl, rfl⟩ := h
  rw [← O.enc_dec e]
  generalize O.dec e = t
  rw [O.total_src, O.total_tgt]
  cases t with
  | fwd b j =>
    simp only [OBundle.TArr.src, OBundle.TArr.tgt, tot_vtx]
    exact (S.elt_le_elt_iff b _ _).2 (Open.reg_lt_sing j).1.le
  | bwd b j =>
    simp only [OBundle.TArr.src, OBundle.TArr.tgt, tot_vtx]
    exact (S.elt_le_elt_iff b _ _).2 (Open.reg_lt_sing j).2.le
  | sc a j =>
    simp only [OBundle.TArr.src, OBundle.TArr.tgt, tot_vtx]
    exact S.sing_le a j
  | rc a i =>
    simp only [OBundle.TArr.src, OBundle.TArr.tgt, tot_vtx]
    exact (S.le_iff_openRel a _ _).2 (openRel_regDual (S.singHom a) i)

/-- Paths within a fibre. -/
lemma path_fibre (b : Fin O.n) (c c' : Open (O.len b)) (h : c ≤ c') :
    Relation.ReflTransGen (totRel O) (O.vtx b c.idx) (O.vtx b c'.idx) := by
  rcases Open.cases c' with ⟨q, rfl⟩ | ⟨j, rfl⟩
  · obtain rfl := Open.eq_of_le_reg h
    exact .refl
  · rcases Open.le_sing_iff.1 h with rfl | rfl | rfl
    · exact .refl
    · exact .single (totRel_of O (.fwd b j))
    · exact .single (totRel_of O (.bwd b j))

/-- Paths over a single arrow of the base. -/
lemma path_arrow (a : Fin O.na) (c : Open (O.len (O.src a))) (c' : Open (O.len (O.tgt a)))
    (h : openRel (S.singHom a) c c') :
    Relation.ReflTransGen (totRel O) (O.vtx (O.src a) c.idx) (O.vtx (O.tgt a) c'.idx) := by
  rcases Open.cases c with ⟨q, rfl⟩ | ⟨j, rfl⟩
  · rcases Open.cases c' with ⟨i, rfl⟩ | ⟨m, rfl⟩
    · obtain rfl := regDual_of_openRel_reg (S.singHom a) h
      exact .single (totRel_of O (.rc a i))
    · rcases openRel_reg_sing (S.singHom a) h with ⟨j, rfl, rfl⟩ | e
      · exact (Relation.ReflTransGen.single (totRel_of O (.bwd _ j))).tail (totRel_of O (.sc a j))
      · subst e
        exact (Relation.ReflTransGen.single (totRel_of O (.rc a m.castSucc))).tail
          (totRel_of O (.fwd _ m))
  · obtain rfl := openRel_sing (S.singHom a) h
    exact .single (totRel_of O (.sc a j))

include S in
lemma le_of_path {b b' : Fin O.n}
    (h : Relation.ReflTransGen (fun c c' => ∃ a, O.src a = c ∧ O.tgt a = c') b b') :
    pt b ≤ pt b' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨a, rfl, rfl⟩ := hs
    exact ih.trans (S.arr_le a)

/-- **The total graph generates the order of the total poset.** -/
theorem path_of_le {b b' : Fin O.n} (c : Open (O.len b)) (c' : Open (O.len b'))
    (h : (S.elt b c).1 ≤ (S.elt b' c').1) :
    Relation.ReflTransGen (totRel O) (O.vtx b c.idx) (O.vtx b' c'.idx) := by
  have hpath := S.gen b b' (by rw [← (S.elt b c).2, ← (S.elt b' c').2]; exact p.proj.monotone h)
  induction hpath with
  | refl => exact path_fibre b c c' ((S.elt_le_elt_iff b c c').1 h)
  | tail hp hs ih =>
    obtain ⟨a, rfl, rfl⟩ := hs
    obtain ⟨m, h₁, h₂⟩ := (p.arrow_comp (S.le_of_path hp) (S.arr_le a) (S.elt b c)
      (S.elt (O.tgt a) c')).1 h
    have em : S.elt (O.src a) ((S.ps (O.src a)).toOrderIso m) = m :=
      OrderIso.symm_apply_apply _ _
    rw [← em] at h₁ h₂
    exact (ih _ h₁).trans (S.path_arrow a _ _ ((S.le_iff_openRel a _ _).1 h₂))

/-- **The total graph presents the total poset**: `tot v ≤ tot w` iff `w` is reachable from `v`
along arrows of the total graph. -/
theorem tot_le_iff (v w : Fin O.nV) : S.tot v ≤ S.tot w ↔ Relation.ReflTransGen (totRel O) v w := by
  constructor
  · rw [← O.vtx_vdec v, ← O.vtx_vdec w]
    generalize O.vdec v = r
    generalize O.vdec w = r'
    obtain ⟨b, k⟩ := r
    obtain ⟨b', k'⟩ := r'
    rw [tot_vtx, tot_vtx]
    exact S.path_of_le ⟨k⟩ ⟨k'⟩
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih => exact ih.trans (S.tot_le_of_tRel hs)

/-! ### Singular coordinates and presentations -/

/-- Singular coordinates of a fibre. -/
def sg (b : Fin O.n) : Fin (O.len b) ≃ p.Sing (pt b) where
  toFun j := ⟨S.elt b (Open.sing j), by rw [dim_elt]; exact Open.sing_dim j⟩
  invFun s := Open.singIdx ((S.ps b).toOrderIso s.1) (by
    rw [← str_dim, (S.ps b).dim_eq]; exact s.2)
  left_inv j := by simp only [elt, OrderIso.apply_symm_apply, Open.singIdx_sing]
  right_inv s := by
    apply Subtype.ext
    simp only [elt, Open.sing_singIdx, OrderIso.symm_apply_apply]

lemma sg_apply (b : Fin O.n) (j : Fin (O.len b)) : (S.sg b j).1 = S.elt b (Open.sing j) := rfl

lemma sg_sing (a : Fin O.na) (j : Fin (O.len (O.src a))) :
    S.sg (O.tgt a) (O.sing a j) = p.sing (S.arr_le a) (S.sg (O.src a) j) :=
  Subtype.ext (p.sing_eq_of_le (S.arr_le a) _ (S.sing_le a j)).symm

variable {C : Type*} [Category C] {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor]

/-- **A shape with labels is a presentation**, when nontriviality agrees. -/
def toPres (L : E ⥤ C) (X : O.Labels M)
    (hX : ∀ b j, Diagram.Theory.Normalize.nonTriv (X b) j = true ↔
      (S.sg b j).1 ∈ p.nonTriv L (pt b)) :
    p.Presentation L M where
  O := O
  X := X
  pt := pt
  sg := S.sg
  arr_le := S.arr_le
  sing_eq := S.sg_sing
  gen := S.gen
  nonTriv_iff := hX

end Shape

end Bundle

end FCT.Truss
