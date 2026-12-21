module

public import FCT.Truss.TopNormalisation
public import FCT.Truss.ZigzagHRV
public import Diagram.Theory.Normalize.Bundle
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The fixed-base normal form: FCT against diagram's dense stage 1 (row CN6)

Wei's Construction 2.48 normalises a labelled tower top first.  Each step starts with the
fixed-base normal form of the top bundle (Construction 2.41).  That step is FCT's
`LSTower.topNormalise`, with top map `Bundle.normalMap`, which retains `closure (nonTriv L)`.
On diagram's side it is stage 1 of `TC.N` (`Diagram.Theory.Normalize.ZTower`):
`ZBundle.stage1 E hE = normalizeB (E.toO hE) (E.X hE)`, which retains `OBundle.closureFam`.
This file proves that the two agree.

Diagram's bundle (`OBundle`) has fibres `Pos k` over the vertices of a presented base graph and
singular maps over generating arrows.  FCT's bundle (`Bundle B E`) has abstract 1-truss fibres
over a poset.  A **presentation** `Bundle.Presentation p L M` of an FCT labelled bundle
`(p, L)` is a diagram bundle with labels in a level `M` together with:

* a bijection from its vertices onto `B` (`pt`);
* in every fibre, a bijection from the singular indices onto the singular elements (`sg`);
* the requirement that its arrows lie over `≤`, generate `≤` (`gen`), and have FCT's singular
  maps (`sing_eq`);
* the requirement that its nontrivially labelled singulars are FCT's (`nonTriv_iff`).

The base graph need not be the full order: a Hasse diagram is enough.

## Main declarations

* `Presentation.closureFam_iff`: diagram's closure is FCT's closure, read in coordinates.
* **`Presentation.isNormalising_iff_isTerminal`**: take an FCT labelled coarsening `q` of
  `(p, L)` and a diagram bundle coarsening `r` of the presentation with the same retained
  family.  Then `q` is normalising (FCT, Wei Thm. 2.37) iff `r` is terminal (diagram's
  `BCoarsening.IsTerminal`).
* `Presentation.mem_retFam_normalMap_iff`, `LSTower.mem_retFam_topNormalise_iff`: FCT's normal
  form `normalMap` and the top normaliser `τ_A` of Construction 2.41 retain exactly what
  `normalizeB` retains.
* `Bundle.canonical`: every FCT labelled bundle over a finite poset with open fibres, labelled
  in a small category `C`, has a presentation with labels in `catLevel C`
  (`FCT.Truss.ZigzagHRV`).  Its base graph has one arrow for every pair `x ≤ y`.  Its fibre
  coordinates come from `OneTrussStr.IsOpen.iso`.  Its labels are the restrictions of `L`, and
  nontriviality agrees (`fibLInt_nonTriv_iff`).

## Scope

The comparison is of the first stage of the two tower normalisers, over an arbitrary finite
base.  Any presentation whose diagram bundle is `E.toO hE` with labels `E.X hE`, for a dense
bundle `E : ZBundle G M`, compares FCT with `ZBundle.stage1 E hE`.  This is all of `TC.N 0 E`,
because `TC 0 E` is `E.Coarsening`.  The full towers are not compared here: FCT's `Out A` order
and `LSTower.exists_isTop'` are not related to diagram's `TC` order and `TC.isTop_N`.  That
would need two more translations:

* from FCT open labelled towers to diagram's folded dense bundles over total posets, using
  diagram's `OBundle.total` numbering;
* from FCT tower coarsenings to diagram's `TC`, using `STower.IsCoarsening.factor`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize

universe u u₁ v₁

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {C : Type u₁}
  [Category.{v₁} C]

/-- The singular elements of the fibre over `x`. -/
abbrev Sing (p : Bundle B E) (x : B) : Type u :=
  {a : {e : E // p.proj e = x} // (p.fibre x).dim a = 0}

lemma sing_refl (p : Bundle B E) (x : B) (s : p.Sing x) : p.sing (le_refl x) s = s :=
  Subtype.ext (p.sing_eq_of_le (le_refl x) s.2 le_rfl)

lemma sing_trans (p : Bundle B E) {x y z : B} (hxy : x ≤ y) (hyz : y ≤ z) (s : p.Sing x) :
    p.sing hyz (p.sing hxy s) = p.sing (hxy.trans hyz) s :=
  Subtype.ext (p.sing_eq_of_le (hxy.trans hyz) s.2
    ((p.le_sing hxy s).trans (p.le_sing hyz _))).symm

/-- A **presentation** of an FCT labelled bundle `(p, L)` by a diagram bundle with labels in
`M`.  The vertices are in bijection with `B`, singular indices with singular elements.  Arrows
lie over `≤`, generate it, and have FCT's singular maps.  Nontriviality agrees. -/
structure Presentation (p : Bundle B E) (L : E ⥤ C) (M : Level) [DecidableEq M.Obj]
    [DecidableEq M.Mor] where
  /-- The diagram bundle. -/
  O : OBundle
  /-- Its fibre labels. -/
  X : O.Labels M
  /-- Vertices are points of the base. -/
  pt : Fin O.n ≃ B
  /-- Singular indices are singular elements. -/
  sg : ∀ b, Fin (O.len b) ≃ p.Sing (pt b)
  arr_le : ∀ a, pt (O.src a) ≤ pt (O.tgt a)
  sing_eq : ∀ a j, sg (O.tgt a) (O.sing a j) = p.sing (arr_le a) (sg (O.src a) j)
  gen : ∀ b b', pt b ≤ pt b' →
    Relation.ReflTransGen (fun c c' => ∃ a, O.src a = c ∧ O.tgt a = c') b b'
  nonTriv_iff : ∀ b j,
    Diagram.Theory.Normalize.nonTriv (X b) j = true ↔ (sg b j).1 ∈ p.nonTriv L (pt b)

namespace Presentation

variable {p : Bundle B E} {L : E ⥤ C} {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor]
  (P : Presentation p L M)

lemma le_of_path {b b' : Fin P.O.n}
    (h : Relation.ReflTransGen (fun c c' => ∃ a, P.O.src a = c ∧ P.O.tgt a = c') b b') :
    P.pt b ≤ P.pt b' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨a, rfl, rfl⟩ := hs
    exact ih.trans (P.arr_le a)

/-- **The closures agree**: a singular index is in diagram's closure `closureFam` iff its
singular element is in FCT's closure of the nontrivially labelled family. -/
theorem closureFam_iff (b : Fin P.O.n) (j : Fin (P.O.len b)) :
    P.O.closureFam P.X b j = true ↔ (P.sg b j).1 ∈ p.closure (p.nonTriv L) (P.pt b) := by
  classical
  constructor
  · intro h
    have := P.O.closureFam_least P.X
      (fun b j => decide ((P.sg b j).1 ∈ p.closure (p.nonTriv L) (P.pt b))) ?_ ?_ b j h
    · simpa using this
    · intro a j hj
      simp only [decide_eq_true_eq] at hj ⊢
      rw [P.sing_eq]
      exact closure_isForwardStable _ (P.arr_le a) _ hj
    · intro b j hj
      simp only [decide_eq_true_eq]
      exact subset_closure (fun _ _ h => dim_eq_zero_of_mem_nonTriv h) _
        ((P.nonTriv_iff b j).1 hj)
  · intro h
    obtain ⟨x, hxy, s, hs, hst⟩ := mem_closure_iff_sing.1 h
    obtain ⟨b₀, rfl⟩ := P.pt.surjective x
    obtain ⟨j₀, rfl⟩ := (P.sg b₀).surjective s
    have h₀ : P.O.closureFam P.X b₀ j₀ = true :=
      P.O.nonTriv_le_closureFam P.X b₀ j₀ ((P.nonTriv_iff _ _).2 hs)
    have key : ∀ b', Relation.ReflTransGen (fun c c' => ∃ a, P.O.src a = c ∧ P.O.tgt a = c')
        b₀ b' → ∀ h : P.pt b₀ ≤ P.pt b',
          P.O.closureFam P.X b' ((P.sg b').symm (p.sing h (P.sg b₀ j₀))) = true := by
      intro b' hpath
      induction hpath with
      | refl =>
        intro h
        rw [sing_refl, Equiv.symm_apply_apply]
        exact h₀
      | tail hp hs ih =>
        obtain ⟨a, rfl, rfl⟩ := hs
        intro h
        have h₂ := P.O.closureFam_closed P.X a _ (ih (P.le_of_path hp))
        have e : P.O.sing a ((P.sg (P.O.src a)).symm (p.sing (P.le_of_path hp) (P.sg b₀ j₀))) =
            (P.sg (P.O.tgt a)).symm (p.sing h (P.sg b₀ j₀)) := by
          apply (P.sg _).injective
          rw [Equiv.apply_symm_apply, P.sing_eq, Equiv.apply_symm_apply, sing_trans]
        rwa [e] at h₂
    have h₁ := key b (P.gen _ _ hxy) hxy
    have e : (P.sg b).symm (p.sing hxy (P.sg b₀ j₀)) = j := by
      apply (P.sg b).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hst
    rwa [e] at h₁

/-- A family of subsets of the fibres, each made of singular elements, is determined by its
singular coordinates. -/
lemma fam_eq_iff {R S : ∀ x, Set {e : E // p.proj e = x}}
    (hR : ∀ x, ∀ a ∈ R x, (p.fibre x).dim a = 0) (hS : ∀ x, ∀ a ∈ S x, (p.fibre x).dim a = 0) :
    (∀ x, R x = S x) ↔ ∀ b j, ((P.sg b j).1 ∈ R (P.pt b) ↔ (P.sg b j).1 ∈ S (P.pt b)) := by
  refine ⟨fun h b j => by rw [h], fun h x => ?_⟩
  obtain ⟨b, rfl⟩ := P.pt.surjective x
  ext a
  by_cases ha : (p.fibre (P.pt b)).dim a = 0
  · obtain ⟨j, hj⟩ := (P.sg b).surjective ⟨a, ha⟩
    have e : a = (P.sg b j).1 := by rw [hj]
    rw [e]
    exact h b j
  · exact iff_of_false (fun h' => ha (hR _ _ h')) (fun h' => ha (hS _ _ h'))

/-- **FCT's normal form is diagram's terminal coarsening.**  Take an FCT labelled coarsening `q`
of `(p, L)` and a diagram bundle coarsening `r` of a presentation with the same retained
family.  Then `q` is normalising iff `r` is terminal. -/
theorem isNormalising_iff_isTerminal {E' : Type u} [PartialOrder E'] {p' : Bundle B E'}
    {q : Hom p p'} {L' : E' ⥤ C} (hq : q.IsLabelledCoarsening L L') (r : BCoarsening P.O P.X)
    (hr : ∀ b j, (P.sg b j).1 ∈ q.retFam (P.pt b) ↔ r.ret b j = true) :
    q.IsNormalising L L' ↔ r.IsTerminal := by
  rw [Hom.isNormalising_iff_retFam_eq_closure hq, isTerminalB_iff,
    P.fam_eq_iff (fun _ _ h => Hom.dim_eq_zero_of_mem_retFam h)
      (fun _ _ h => dim_eq_zero_of_mem_closure h)]
  constructor
  · intro h
    funext b j
    apply Bool.eq_iff_iff.2
    rw [← hr, P.closureFam_iff]
    exact h b j
  · intro h b j
    rw [hr, h, P.closureFam_iff]

/-- FCT's fixed-base normal form `normalMap` retains exactly what diagram's `normalizeB`
retains. -/
theorem mem_retFam_normalMap_iff (b : Fin P.O.n) (j : Fin (P.O.len b)) :
    (P.sg b j).1 ∈ (p.normalMap L).retFam (P.pt b) ↔ (normalizeB P.O P.X).ret b j = true := by
  rw [retFam_normalMap, ret_normalizeB, P.closureFam_iff]

end Presentation

/-! ### The canonical presentation -/

section Canonical

variable {C : Type} [Category.{0} C] (p : Bundle B E) (L : E ⥤ C)
  (hO : ∀ x, (p.fibre x).IsOpen)

/-- The number of singular elements of an open fibre. -/
noncomputable def fibLen (x : B) : ℕ := (p.fibre x).card / 2

/-- The coordinate isomorphism of an open fibre with `Open (fibLen p x)`. -/
noncomputable def fibIso (x : B) : (p.fibre x).Iso (Coord.str (2 * p.fibLen x + 1) 1) :=
  (hO x).iso

/-- The fibre element at a coordinate. -/
noncomputable def coordElt (x : B) (c : Coord.Open (p.fibLen x)) : {e : E // p.proj e = x} :=
  (p.fibIso hO x).toOrderIso.symm c

lemma dim_coordElt (x : B) (c : Coord.Open (p.fibLen x)) :
    (p.fibre x).dim (p.coordElt hO x c) = c.dim := by
  rw [coordElt, ← (p.fibIso hO x).dim_eq, OrderIso.apply_symm_apply, Coord.str_dim]

lemma coordElt_lt_iff (x : B) (c c' : Coord.Open (p.fibLen x)) :
    p.coordElt hO x c < p.coordElt hO x c' ↔ c < c' :=
  (p.fibIso hO x).toOrderIso.symm.lt_iff_lt

/-- Singular coordinates of an open fibre. -/
noncomputable def coordSing (x : B) : Fin (p.fibLen x) ≃ p.Sing x where
  toFun j := ⟨p.coordElt hO x (Coord.Open.sing j), by
    rw [dim_coordElt]; exact Coord.Open.sing_dim j⟩
  invFun s := Coord.Open.singIdx ((p.fibIso hO x).toOrderIso s.1) (by
    rw [← Coord.str_dim, (p.fibIso hO x).dim_eq]; exact s.2)
  left_inv j := by
    simp only [coordElt, OrderIso.apply_symm_apply, Coord.Open.singIdx_sing]
  right_inv s := by
    apply Subtype.ext
    simp only [coordElt, Coord.Open.sing_singIdx, OrderIso.symm_apply_apply]

lemma reg_le_sing_castSucc (x : B) (j : Fin (p.fibLen x)) :
    (p.coordElt hO x (Coord.Open.reg j.castSucc)).1 ≤ (p.coordElt hO x (Coord.Open.sing j)).1 :=
  ((p.coordElt_lt_iff hO x _ _).2 (Coord.Open.reg_lt_sing j).1).le

lemma reg_le_sing_succ (x : B) (j : Fin (p.fibLen x)) :
    (p.coordElt hO x (Coord.Open.reg j.succ)).1 ≤ (p.coordElt hO x (Coord.Open.sing j)).1 :=
  ((p.coordElt_lt_iff hO x _ _).2 (Coord.Open.reg_lt_sing j).2).le

/-- The labelled interval of an open fibre, in `catLevel C`: the restriction of `L` read in
coordinates, with the legs `r_j → s_j ← r_(j+1)` labelled by `L`. -/
noncomputable def fibLInt (x : B) : LInt (catLevel C) (p.fibLen x) where
  obj c := L.obj (p.coordElt hO x ⟨c⟩).1
  fwd j := ⟨_, _, L.map (homOfLE (p.reg_le_sing_castSucc hO x j))⟩
  bwd j := ⟨_, _, L.map (homOfLE (p.reg_le_sing_succ hO x j))⟩

lemma catLevel_eq_id_iff {a b : C} (f : a ⟶ b) :
    (⟨a, b, f⟩ : (catLevel C).Mor) = (catLevel C).id b ↔ ∃ e : a = b, f = eqToHom e := by
  change (⟨a, b, f⟩ : Σ a b : C, a ⟶ b) = ⟨b, b, 𝟙 b⟩ ↔ _
  constructor
  · intro h
    obtain rfl : a = b := congrArg Sigma.fst h
    exact ⟨rfl, by simpa using h⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The face arrows into the singular element `s_j` of an open fibre come from `r_j` and
`r_(j+1)`. -/
lemma eq_of_lt_sing (x : B) (j : Fin (p.fibLen x)) {r : {e : E // p.proj e = x}}
    (hr : r < p.coordElt hO x (Coord.Open.sing j)) :
    r = p.coordElt hO x (Coord.Open.reg j.castSucc) ∨
      r = p.coordElt hO x (Coord.Open.reg j.succ) := by
  have e : r = p.coordElt hO x ((p.fibIso hO x).toOrderIso r) := by
    simp only [coordElt, OrderIso.symm_apply_apply]
  rw [e, coordElt_lt_iff, Coord.lt_iff] at hr
  obtain ⟨hreg, hadj⟩ := hr
  unfold Coord.IsReg at hreg
  unfold Coord.Adj at hadj
  simp only [Coord.Open.sing, Fin.val_one] at hreg hadj
  rw [e]
  rcases hadj with h | h
  · left
    congr 1
    ext
    simp only [Coord.Open.reg, Fin.val_castSucc]
    omega
  · right
    congr 1
    ext
    simp only [Coord.Open.reg, Fin.val_succ]
    omega

theorem fibLInt_triv_iff (x : B) (j : Fin (p.fibLen x)) :
    (p.fibLInt L hO x).Triv j ↔
      ∀ r (h : r < p.coordElt hO x (Coord.Open.sing j)), IsIdLabelled (p.fibreLabel L x) h.le := by
  constructor
  · rintro ⟨-, -, hf, hb⟩ r hr
    rcases p.eq_of_lt_sing hO x j hr with rfl | rfl
    · obtain ⟨e, he⟩ := (catLevel_eq_id_iff _).1 hf
      exact ⟨e, he⟩
    · obtain ⟨e, he⟩ := (catLevel_eq_id_iff _).1 hb
      exact ⟨e, he⟩
  · intro h
    obtain ⟨e₁, h₁⟩ := h _ ((p.coordElt_lt_iff hO x _ _).2 (Coord.Open.reg_lt_sing j).1)
    obtain ⟨e₂, h₂⟩ := h _ ((p.coordElt_lt_iff hO x _ _).2 (Coord.Open.reg_lt_sing j).2)
    exact ⟨e₁, e₂, (catLevel_eq_id_iff _).2 ⟨e₁, h₁⟩, (catLevel_eq_id_iff _).2 ⟨e₂, h₂⟩⟩

theorem fibLInt_nonTriv_iff [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]
    (x : B) (j : Fin (p.fibLen x)) :
    Diagram.Theory.Normalize.nonTriv (p.fibLInt L hO x) j = true ↔
      (p.coordSing hO x j).1 ∈ p.nonTriv L x := by
  rw [Diagram.Theory.Normalize.nonTriv_eq_true, fibLInt_triv_iff]
  exact ⟨fun h => ⟨(p.coordSing hO x j).2, h⟩, fun h => h.2⟩

variable [Finite B]

/-- The arrows of the canonical base graph: all pairs `x ≤ y`. -/
noncomputable def canonArr : Fin (Nat.card {q : B × B // q.1 ≤ q.2}) ≃ {q : B × B // q.1 ≤ q.2} :=
  (Finite.equivFin _).symm

lemma canonArr_le (a : Fin (Nat.card {q : B × B // q.1 ≤ q.2})) :
    (Finite.equivFin B).symm (Finite.equivFin B (canonArr a).1.1) ≤
      (Finite.equivFin B).symm (Finite.equivFin B (canonArr a).1.2) := by
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (canonArr a).2

/-- The canonical diagram bundle of `p`: vertices `B`, an arrow for every `x ≤ y`, fibre lengths
and singular maps read in the coordinates `coordSing`. -/
noncomputable def canonO : OBundle where
  n := Nat.card B
  len b := p.fibLen ((Finite.equivFin B).symm b)
  na := Nat.card {q : B × B // q.1 ≤ q.2}
  src a := Finite.equivFin B (canonArr a).1.1
  tgt a := Finite.equivFin B (canonArr a).1.2
  sing a j := (p.coordSing hO _).symm (p.sing (canonArr_le a) (p.coordSing hO _ j))

/-- **The canonical presentation** of a labelled bundle over a finite poset with open fibres,
with labels in `catLevel C`. -/
noncomputable def canonical [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor] :
    Presentation p L (catLevel C) where
  O := p.canonO hO
  X b := p.fibLInt L hO ((Finite.equivFin B).symm b)
  pt := (Finite.equivFin B).symm
  sg b := p.coordSing hO _
  arr_le a := canonArr_le a
  sing_eq a j := Equiv.apply_symm_apply _ _
  gen b b' h := by
    refine Relation.ReflTransGen.single ⟨canonArr.symm ⟨((Finite.equivFin B).symm b,
      (Finite.equivFin B).symm b'), h⟩, ?_, ?_⟩
    · change Finite.equivFin B (canonArr (canonArr.symm _)).1.1 = b
      rw [Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply (Finite.equivFin B) (b : Fin (Nat.card B))
    · change Finite.equivFin B (canonArr (canonArr.symm _)).1.2 = b'
      rw [Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply (Finite.equivFin B) (b' : Fin (Nat.card B))
  nonTriv_iff b j := p.fibLInt_nonTriv_iff L hO _ j

end Canonical

end Bundle

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C] {M : Level}
  [DecidableEq M.Obj] [DecidableEq M.Mor]

/-- **Construction 2.41 against diagram's stage 1**: for any presentation of the top bundle of
a labelled tower `A`, the top normaliser `τ_A` retains exactly what `normalizeB` retains. -/
theorem mem_retFam_topNormalise_iff (A : LSTower B (n + 1) C)
    (P : A.tower.topBundle.Presentation A.label M) (b : Fin P.O.n) (j : Fin (P.O.len b)) :
    (P.sg b j).1 ∈ (A.tower.topBundle.normalMap A.label).retFam (P.pt b) ↔
      (normalizeB P.O P.X).ret b j = true :=
  P.mem_retFam_normalMap_iff b j

end LSTower

end FCT.Truss
