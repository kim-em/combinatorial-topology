module

public import FCT.Geometry.IntervalCompletion
public import FCT.Truss.Determination
public import Mathlib.Order.Preorder.Finite

/-!
# Combinatorics of 1-truss bundles with closed fibres

A 1-truss bundle `p : Bundle B E` whose fibres are all closed has a rigid "sheet" structure,
which the realisation of a closed layer as a region `|Δ B| × [0, 1]` uses (the affine lift
through a closed layer, Wei `lift_affine`, statement only).

* Above a singular element everything is singular (`dim_eq_zero_of_le`): a regular element of a
  closed fibre lies below its two distinct singular frame neighbours, and a singular element has
  only one singular element above it in each fibre.
* So a singular `e` has a unique element above it over each `y ≥ proj e` (`existsUnique_up`), the
  **sheet** `p.up e y` through `e`.
* Sheets of frame ends are frame ends (`fmin_le_fmin`, `eq_fmax_of_fmax_le`).
* **Sections** over a finite chain `C` of the base (`IsSection`): a choice of an element over each
  level, monotone along `C`.  Every section other than the top one can be moved one frame step up
  at a single level (`IsSection.exists_step`).  This is the combinatorial core of surjectivity of
  the height map: consecutive sections span segments of the realisation over one base point.

The proofs use only the bordism axioms of the arrow fibres (`sing_unique`, `reg_exists`,
`bimono`).
-/

@[expose] public section

namespace FCT.Truss.Bundle

open OneTrussStr

universe u w

variable {B : Type w} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

/-- A regular element of a closed 1-truss has a frame predecessor and successor, both singular and
both above it. -/
lemma _root_.FCT.Truss.OneTrussStr.exists_neighbours {T : Type*} [PartialOrder T]
    {X : OneTrussStr T} (hX : X.IsClosed) {a : T} (ha : X.dim a = 1) :
    ∃ c c', X.FCov c a ∧ X.FCov a c' ∧ a < c ∧ a < c' ∧ X.dim c = 0 ∧ X.dim c' = 0 := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := hX a ha
  obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' hb
  obtain ⟨c', hc', -⟩ := X.exists_fCov_of_fLT hb'
  have h1 : a < c := lt_of_fAdj_of_dim_eq_one (Or.inr hc) ha
  have h2 : a < c' := lt_of_fAdj_of_dim_eq_one (Or.inl hc') ha
  exact ⟨c, c', hc, hc', h1, h2, (X.dim_of_lt h1).2, (X.dim_of_lt h2).2⟩

variable {p}

lemma dim_mk {y : B} (s : {e : E // p.proj e = y}) : p.dim s.1 = (p.fibre y).dim s := by
  obtain ⟨e, rfl⟩ := s
  rfl

/-- **Above a singular element everything is singular**, in a bundle with closed fibres. -/
theorem dim_eq_zero_of_le (hc : ∀ y, (p.fibre y).IsClosed) {e e' : E} (he : p.dim e = 0)
    (hle : e ≤ e') : p.dim e' = 0 := by
  by_contra h
  have h1 : p.dim e' = 1 := dim_eq_one_of_ne_zero h
  obtain ⟨c, c', hcov, hcov', hlt, hlt', hd, hd'⟩ := exists_neighbours (hc _) h1
  have := (p.arrow (p.proj.monotone hle)).sing_unique ⟨e, rfl⟩ c c' hd hd'
    (hle.trans hlt.le) (hle.trans hlt'.le) he
  subst this
  exact lt_irrefl (α := (p.fibre _).Fr) _
    ((p.fibre _).fLT_trans ((p.fibre _).fLT_of_fCov hcov) ((p.fibre _).fLT_of_fCov hcov'))

/-- An element below another lies over a smaller base point. -/
lemma proj_le {e e' : E} (h : e ≤ e') : p.proj e ≤ p.proj e' := p.proj.monotone h

/-- A singular element has a unique element above it over each larger base point. -/
theorem existsUnique_up (hc : ∀ y, (p.fibre y).IsClosed) {e : E} (he : p.dim e = 0) {y : B}
    (hy : p.proj e ≤ y) : ∃! e', p.proj e' = y ∧ e ≤ e' := by
  obtain ⟨b, -, hb⟩ := (p.arrow hy).sing_exists ⟨e, rfl⟩ he
  refine ⟨b.1, ⟨b.2, hb⟩, fun e' ⟨he', hle⟩ => ?_⟩
  have h1 : p.dim e' = 0 := dim_eq_zero_of_le hc he hle
  have h2 : p.dim b.1 = 0 := dim_eq_zero_of_le hc he hb
  rw [dim_mk (p := p) ⟨e', he'⟩] at h1
  rw [dim_mk b] at h2
  exact congrArg Subtype.val ((p.arrow hy).sing_unique ⟨e, rfl⟩ ⟨e', he'⟩ b h1 h2 hle hb he)

open Classical in
/-- The **sheet** through `e` over `y`: the element over `y` above `e`, when there is one. -/
noncomputable def up (p : Bundle B E) (e : E) (y : B) : E :=
  if h : ∃ e', p.proj e' = y ∧ e ≤ e' then h.choose else e

lemma up_spec (hc : ∀ y, (p.fibre y).IsClosed) {e : E} (he : p.dim e = 0) {y : B}
    (hy : p.proj e ≤ y) : p.proj (p.up e y) = y ∧ e ≤ p.up e y := by
  have h := (existsUnique_up hc he hy).exists
  unfold up
  split_ifs
  exact h.choose_spec

lemma eq_up (hc : ∀ y, (p.fibre y).IsClosed) {e e' : E} (he : p.dim e = 0) (hle : e ≤ e') :
    e' = p.up e (p.proj e') :=
  (existsUnique_up hc he (p.proj.monotone hle)).unique ⟨rfl, hle⟩
    (up_spec hc he (p.proj.monotone hle))

lemma up_self (hc : ∀ y, (p.fibre y).IsClosed) {e : E} (he : p.dim e = 0) : p.up e (p.proj e) = e :=
  (eq_up hc he le_rfl).symm

lemma dim_up (hc : ∀ y, (p.fibre y).IsClosed) {e : E} (he : p.dim e = 0) {y : B}
    (hy : p.proj e ≤ y) : p.dim (p.up e y) = 0 :=
  dim_eq_zero_of_le hc he (up_spec hc he hy).2

/-- Sheets compose. -/
lemma up_up (hc : ∀ y, (p.fibre y).IsClosed) {e : E} (he : p.dim e = 0) {y z : B}
    (hy : p.proj e ≤ y) (hz : y ≤ z) : p.up (p.up e y) z = p.up e z := by
  have h1 := up_spec hc he hy
  have h2 := up_spec hc (dim_up hc he hy) (h1.1.symm ▸ hz)
  have := eq_up hc he (h1.2.trans h2.2)
  rw [h2.1] at this
  exact this

/-! ### Frame ends -/

/-- Frame-first elements lie below frame-first elements. -/
theorem fmin_le_fmin (hc : ∀ y, (p.fibre y).IsClosed) {x y : B} (hxy : x ≤ y) :
    ((p.fibre x).fmin).1 ≤ ((p.fibre y).fmin).1 := by
  set X := p.fibre x
  set Y := p.fibre y
  have hX : X.dim X.fmin = 0 := ((isClosed_iff X).1 (hc x)).1
  have hY : Y.dim Y.fmin = 0 := ((isClosed_iff Y).1 (hc y)).1
  obtain ⟨s, hs, hRs⟩ := (p.arrow hxy).sing_exists X.fmin hX
  by_cases hsm : s = Y.fmin
  · exact hsm ▸ hRs
  exfalso
  have hlt : Y.FLT Y.fmin s := fLT_of_fLE_of_ne Y (Y.fmin_fLE s) (Ne.symm hsm)
  obtain ⟨b, hb, hbs⟩ := Y.exists_fCov_of_fLT hlt
  have hbd : Y.dim b = 1 := by
    rcases fin2_eq_zero_or_one (Y.dim b) with h | h
    · exact absurd (Y.dim_ne_of_fAdj (Or.inl hb)) (by rw [hY, h]; exact not_not.2 rfl)
    · exact h
  have hbs' : Y.FLT b s := fLT_of_fLE_of_ne Y hbs (ne_of_dim_eq_zero_of_dim_eq_one hs hbd).symm
  obtain ⟨a, ha, hRa⟩ := (p.arrow hxy).reg_exists b hbd
  have hla : X.FLT X.fmin a :=
    fLT_of_fLE_of_ne X (X.fmin_fLE a) (ne_of_dim_eq_zero_of_dim_eq_one hX ha)
  exact (p.arrow hxy).bimono hla hbs' hRs hRa

/-- Above a frame-last element there are only frame-last elements. -/
theorem eq_fmax_of_fmax_le (hc : ∀ y, (p.fibre y).IsClosed) {x : B} {e : E}
    (h : ((p.fibre x).fmax).1 ≤ e) : e = ((p.fibre (p.proj e)).fmax).1 := by
  set y := p.proj e
  have hxy : x ≤ y := by
    have := p.proj.monotone h
    rwa [((p.fibre x).fmax).2] at this
  set X := p.fibre x
  set Y := p.fibre y
  have hX : X.dim X.fmax = 0 := ((isClosed_iff X).1 (hc x)).2
  by_contra hne
  have hne' : (⟨e, rfl⟩ : {e' : E // p.proj e' = y}) ≠ Y.fmax := fun h' => hne (by rw [← h'])
  have hlt : Y.FLT ⟨e, rfl⟩ Y.fmax := fLT_of_fLE_of_ne Y (Y.fLE_fmax _) hne'
  obtain ⟨b, hb, hbs⟩ := Y.exists_fCov_of_fLT' hlt
  have hs : Y.dim ⟨e, rfl⟩ = 0 := by
    rw [← dim_mk]; exact dim_eq_zero_of_le hc (by rw [dim_mk]; exact hX) h
  have hY : Y.dim Y.fmax = 0 := ((isClosed_iff Y).1 (hc y)).2
  have hbd : Y.dim b = 1 := by
    rcases fin2_eq_zero_or_one (Y.dim b) with h' | h'
    · exact absurd (Y.dim_ne_of_fAdj (Or.inl hb)) (by rw [hY, h']; exact not_not.2 rfl)
    · exact h'
  have hbs' : Y.FLT ⟨e, rfl⟩ b :=
    fLT_of_fLE_of_ne Y hbs (ne_of_dim_eq_zero_of_dim_eq_one hs hbd)
  obtain ⟨a, ha, hRa⟩ := (p.arrow hxy).reg_exists b hbd
  have hla : X.FLT a X.fmax :=
    fLT_of_fLE_of_ne X (X.fLE_fmax a) (ne_of_dim_eq_zero_of_dim_eq_one hX ha).symm
  exact (p.arrow hxy).bimono hla hbs' hRa h

/-! ### Sections over a chain -/

/-- A **section** of `p` over a finite set `C` of base points: an element over each point of `C`,
monotone along `C`. -/
def IsSection (p : Bundle B E) (C : Finset B) (v : B → E) : Prop :=
  (∀ x ∈ C, p.proj (v x) = x) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≤ y → v x ≤ v y

/-- Changing a section at one level keeps it a section if the new element is above the lower
levels and below the higher ones. -/
lemma IsSection.update [DecidableEq B] {C : Finset B} {v : B → E} (hv : p.IsSection C v)
    {x : B} {w : E} (hw : p.proj w = x) (hlo : ∀ i ∈ C, i < x → v i ≤ w)
    (hhi : ∀ i ∈ C, x < i → w ≤ v i) : p.IsSection C (Function.update v x w) := by
  refine ⟨fun i hi => ?_, fun i hi i' hi' hii' => ?_⟩
  · by_cases h : i = x
    · subst h; rw [Function.update_self]; exact hw
    · rw [Function.update_of_ne h]; exact hv.1 i hi
  · by_cases h : i = x <;> by_cases h' : i' = x
    · subst h h'; exact le_rfl
    · subst h
      rw [Function.update_self, Function.update_of_ne h']
      exact hhi i' hi' (lt_of_le_of_ne hii' (Ne.symm h'))
    · subst h'
      rw [Function.update_self, Function.update_of_ne h]
      exact hlo i hi (lt_of_le_of_ne hii' h)
    · rw [Function.update_of_ne h, Function.update_of_ne h']
      exact hv.2 i hi i' hi' hii'

/-- Frame neighbours are face-comparable. -/
lemma le_or_le_of_fCov {y : B} {s t : {e : E // p.proj e = y}} (h : (p.fibre y).FCov s t) :
    s.1 ≤ t.1 ∨ t.1 ≤ s.1 :=
  (((p.fibre y).lt_or_gt_iff s t).2 (Or.inl h)).imp (fun h => h.le) (fun h => h.le)

/-- A nonempty finite subset of a chain has a greatest element. -/
lemma exists_greatest_of_isChain {C S : Finset B} (hC : IsChain (· ≤ ·) (C : Set B))
    (hSC : S ⊆ C) (hS : S.Nonempty) : ∃ j ∈ S, ∀ i ∈ S, i ≤ j := by
  obtain ⟨j, hj, hmax⟩ := S.exists_maximal hS
  refine ⟨j, hj, fun i hi => ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · exact le_rfl
  rcases hC (hSC hi) (hSC hj) hne with h | h
  · exact h
  · exact hmax hi h

/-- A nonempty finite subset of a chain has a least element. -/
lemma exists_least_of_isChain {C S : Finset B} (hC : IsChain (· ≤ ·) (C : Set B))
    (hSC : S ⊆ C) (hS : S.Nonempty) : ∃ j ∈ S, ∀ i ∈ S, j ≤ i := by
  obtain ⟨j, hj, hmin⟩ := S.exists_minimal hS
  refine ⟨j, hj, fun i hi => ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · exact le_rfl
  rcases hC (hSC hi) (hSC hj) hne with h | h
  · exact hmin hi h
  · exact h

/-- **One step up a section.**  Over a finite chain, a section that is not the top section can
be moved one frame step up at a single level. -/
theorem IsSection.exists_step [DecidableEq B] (hc : ∀ y, (p.fibre y).IsClosed) {C : Finset B}
    (hC : IsChain (· ≤ ·) (C : Set B)) {v : B → E} (hv : p.IsSection C v)
    (htop : ∃ x ∈ C, v x ≠ ((p.fibre x).fmax).1) :
    ∃ x ∈ C, ∃ (hx : p.proj (v x) = x) (w : E) (hw : p.proj w = x),
      (p.fibre x).FCov ⟨v x, hx⟩ ⟨w, hw⟩ ∧ p.IsSection C (Function.update v x w) := by
  classical
  have hCne : C.Nonempty := let ⟨x, hx, _⟩ := htop; ⟨x, hx⟩
  have hdim (x : B) (hx : x ∈ C) : (p.fibre x).dim ⟨v x, hv.1 x hx⟩ = p.dim (v x) :=
    (dim_mk ⟨v x, hv.1 x hx⟩).symm
  set S := C.filter fun x => p.dim (v x) = 0
  by_cases hS : S = ∅
  · -- All levels regular: move the top level.
    obtain ⟨j, hj, hjmax⟩ := exists_greatest_of_isChain hC subset_rfl hCne
    have hreg : (p.fibre j).dim ⟨v j, hv.1 j hj⟩ = 1 := by
      rw [hdim j hj]
      refine dim_eq_one_of_ne_zero fun h => ?_
      have : j ∈ S := Finset.mem_filter.2 ⟨hj, h⟩
      rw [hS] at this
      exact absurd this (Finset.notMem_empty _)
    obtain ⟨-, c', -, hcov', -, hlt', -, -⟩ := exists_neighbours (hc j) hreg
    refine ⟨j, hj, hv.1 j hj, c'.1, c'.2, hcov', hv.update c'.2 (fun i hi hij => ?_)
      (fun i hi hji => absurd (hjmax i hi) (fun h' => lt_irrefl _ (hji.trans_le h')))⟩
    exact (hv.2 i hi j hj hij.le).trans hlt'.le
  have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.1 hS
  obtain ⟨k, hkS, hkmin⟩ := exists_least_of_isChain hC (Finset.filter_subset _ _) hSne
  have hk : k ∈ C := (Finset.mem_filter.1 hkS).1
  have hks : p.dim (v k) = 0 := (Finset.mem_filter.1 hkS).2
  have hks' : (p.fibre k).dim ⟨v k, hv.1 k hk⟩ = 0 := by rw [hdim k hk]; exact hks
  have hcomp (i : B) (hi : i ∈ C) : i < k ∨ k ≤ i := by
    rcases eq_or_ne i k with h | h
    · exact Or.inr h.ge
    · rcases hC hi hk h with h' | h'
      · exact Or.inl (lt_of_le_of_ne h' h)
      · exact Or.inr h'
  set L := C.filter (· < k)
  by_cases hL : L = ∅
  · -- `k` is the bottom level: move it, from singular to regular.
    have hbot (i : B) (hi : i ∈ C) : k ≤ i := by
      rcases hcomp i hi with h | h
      · have : i ∈ L := Finset.mem_filter.2 ⟨hi, h⟩
        rw [hL] at this
        exact absurd this (Finset.notMem_empty _)
      · exact h
    have hnt : (⟨v k, hv.1 k hk⟩ : {e : E // p.proj e = k}) ≠ (p.fibre k).fmax := by
      intro h
      obtain ⟨x, hx, hne⟩ := htop
      have hle : ((p.fibre k).fmax).1 ≤ v x := by rw [← h]; exact hv.2 k hk x hx (hbot x hx)
      have := eq_fmax_of_fmax_le hc hle
      rw [hv.1 x hx] at this
      exact hne this
    obtain ⟨d, hd, -⟩ := (p.fibre k).exists_fCov_of_fLT
      (fLT_of_fLE_of_ne _ ((p.fibre k).fLE_fmax _) hnt)
    have hdlt : d < ⟨v k, hv.1 k hk⟩ := lt_of_fAdj_of_dim_eq_zero (Or.inr hd) hks'
    refine ⟨k, hk, hv.1 k hk, d.1, d.2, hd, hv.update d.2
      (fun i hi hik => absurd (hbot i hi) (fun h' => lt_irrefl _ (hik.trans_le h')))
      (fun i hi hki => ?_)⟩
    exact (show d.1 ≤ v k from hdlt.le).trans (hv.2 k hk i hi hki.le)
  -- The level `j` just below `k` is regular.
  have hLne : L.Nonempty := Finset.ne_empty_iff_nonempty.1 hL
  obtain ⟨j, hjL, hjmax⟩ := exists_greatest_of_isChain hC (Finset.filter_subset _ _) hLne
  have hj : j ∈ C := (Finset.mem_filter.1 hjL).1
  have hjk : j < k := (Finset.mem_filter.1 hjL).2
  have habove (i : B) (hi : i ∈ C) (hji : j < i) : k ≤ i := by
    rcases hcomp i hi with h | h
    · exact absurd (hjmax i (Finset.mem_filter.2 ⟨hi, h⟩)) (fun h' => lt_irrefl _ (hji.trans_le h'))
    · exact h
  have hbelow (i : B) (hi : i ∈ C) (hik : i < k) : i ≤ j :=
    hjmax i (Finset.mem_filter.2 ⟨hi, hik⟩)
  have hreg : (p.fibre j).dim ⟨v j, hv.1 j hj⟩ = 1 := by
    rw [hdim j hj]
    refine dim_eq_one_of_ne_zero fun h => ?_
    exact absurd (hkmin j (Finset.mem_filter.2 ⟨hj, h⟩)) (fun h' => lt_irrefl _ (hjk.trans_le h'))
  set a : {e : E // p.proj e = j} := ⟨v j, hv.1 j hj⟩
  set b : {e : E // p.proj e = k} := ⟨v k, hv.1 k hk⟩
  have hab : a.1 ≤ b.1 := hv.2 j hj k hk hjk.le
  obtain ⟨-, c', -, hcov', -, hlt', -, hc'd⟩ := exists_neighbours (hc j) hreg
  have hc's : p.dim c'.1 = 0 := by rw [dim_mk]; exact hc'd
  have hjk' : p.proj c'.1 ≤ k := c'.2.symm ▸ hjk.le
  obtain ⟨hsk, hc'sl⟩ := up_spec hc hc's hjk'
  set s : {e : E // p.proj e = k} := ⟨p.up c'.1 k, hsk⟩
  have hR := p.arrow hjk.le
  by_cases hsb : s = b
  · -- The successor of `a` lies below `b`: move `j`.
    refine ⟨j, hj, hv.1 j hj, c'.1, c'.2, hcov', hv.update c'.2 (fun i hi hij => ?_)
      (fun i hi hji => ?_)⟩
    · exact (hv.2 i hi j hj hij.le).trans hlt'.le
    · have : c'.1 ≤ b.1 := by rw [← hsb]; exact hc'sl
      exact this.trans (hv.2 k hk i hi (habove i hi hji))
  -- Otherwise `b` is frame-below the sheet `s`; move `k` to its frame successor.
  have hbs : (p.fibre k).FLT b s := by
    rcases (p.fibre k).fLT_or_fLT_of_ne (Ne.symm hsb) with h | h
    · exact h
    · exact (hR.bimono ((p.fibre j).fLT_of_fCov hcov') h hab hc'sl).elim
  obtain ⟨d, hd, hds⟩ := (p.fibre k).exists_fCov_of_fLT hbs
  have hdreg : (p.fibre k).dim d = 1 := by
    rcases fin2_eq_zero_or_one ((p.fibre k).dim d) with h | h
    · exact absurd ((p.fibre k).dim_ne_of_fAdj (Or.inl hd)) (by rw [hks', h]; exact not_not.2 rfl)
    · exact h
  have hsd : (p.fibre k).dim s = 0 := by
    rw [← dim_mk]; exact dim_up hc hc's hjk'
  have hds' : (p.fibre k).FLT d s :=
    fLT_of_fLE_of_ne _ hds (ne_of_dim_eq_zero_of_dim_eq_one hsd hdreg).symm
  have hdlt : d < b := lt_of_fAdj_of_dim_eq_zero (Or.inr hd) hks'
  obtain ⟨a'', ha'', hRa''⟩ := hR.reg_exists d hdreg
  have ha : a'' = a := by
    by_contra hne
    rcases (p.fibre j).fLT_or_fLT_of_ne hne with h | h
    · exact hR.bimono h ((p.fibre k).fLT_of_fCov hd) hRa'' hab
    · have hle : (p.fibre j).FLE c' a'' :=
        le_of_not_gt (α := (p.fibre j).Fr) fun h' => hcov'.2 h h'
      have hlt : (p.fibre j).FLT c' a'' :=
        fLT_of_fLE_of_ne _ hle (ne_of_dim_eq_zero_of_dim_eq_one hc'd ha'')
      exact hR.bimono hlt hds' hc'sl hRa''
  have had : a.1 ≤ d.1 := ha ▸ hRa''
  refine ⟨k, hk, hv.1 k hk, d.1, d.2, hd, hv.update d.2 (fun i hi hik => ?_)
    (fun i hi hki => (show d.1 ≤ v k from hdlt.le).trans (hv.2 k hk i hi hki.le))⟩
  exact (hv.2 i hi j hj (hbelow i hi hik)).trans had

/-! ### Order of sheets -/

/-- **Sheets do not cross**: frame order of singular elements is kept along sheets. -/
theorem fLE_up (hc : ∀ y, (p.fibre y).IsClosed) {x y : B} (hxy : x ≤ y)
    {s s' : {e : E // p.proj e = x}} (hs : (p.fibre x).dim s = 0) (hs' : (p.fibre x).dim s' = 0)
    (hss' : (p.fibre x).FLE s s') (h1 : p.proj (p.up s.1 y) = y) (h2 : p.proj (p.up s'.1 y) = y) :
    (p.fibre y).FLE ⟨p.up s.1 y, h1⟩ ⟨p.up s'.1 y, h2⟩ := by
  have hsd : p.dim s.1 = 0 := by rw [dim_mk]; exact hs
  have hsd' : p.dim s'.1 = 0 := by rw [dim_mk]; exact hs'
  have hx : p.proj s.1 ≤ y := s.2.symm ▸ hxy
  have hx' : p.proj s'.1 ≤ y := s'.2.symm ▸ hxy
  rcases eq_or_ne s s' with rfl | hne
  · exact le_rfl (α := (p.fibre y).Fr)
  refine le_of_not_gt (α := (p.fibre y).Fr) fun h => ?_
  exact (p.arrow hxy).bimono (fLT_of_fLE_of_ne _ hss' hne) h (up_spec hc hsd hx).2
    (up_spec hc hsd' hx').2

/-- **Elements above a regular element lie between the sheets of its frame neighbours.** -/
theorem fLE_up_of_le (hc : ∀ y, (p.fibre y).IsClosed) {x y : B} (hxy : x ≤ y)
    {c a c' : {e : E // p.proj e = x}} (hca : (p.fibre x).FCov c a) (hac : (p.fibre x).FCov a c')
    (hcd : (p.fibre x).dim c = 0) (hcd' : (p.fibre x).dim c' = 0)
    {e : {e : E // p.proj e = y}} (hae : a.1 ≤ e.1)
    (h1 : p.proj (p.up c.1 y) = y) (h2 : p.proj (p.up c'.1 y) = y) :
    (p.fibre y).FLE ⟨p.up c.1 y, h1⟩ e ∧ (p.fibre y).FLE e ⟨p.up c'.1 y, h2⟩ := by
  have hsd : p.dim c.1 = 0 := by rw [dim_mk]; exact hcd
  have hsd' : p.dim c'.1 = 0 := by rw [dim_mk]; exact hcd'
  have hx : p.proj c.1 ≤ y := c.2.symm ▸ hxy
  have hx' : p.proj c'.1 ≤ y := c'.2.symm ▸ hxy
  refine ⟨le_of_not_gt (α := (p.fibre y).Fr) fun h => ?_,
    le_of_not_gt (α := (p.fibre y).Fr) fun h => ?_⟩
  · exact (p.arrow hxy).bimono ((p.fibre x).fLT_of_fCov hca) h (up_spec hc hsd hx).2 hae
  · exact (p.arrow hxy).bimono ((p.fibre x).fLT_of_fCov hac) h hae (up_spec hc hsd' hx').2

/-- The bottom section: the frame-first element over each point. -/
lemma isSection_fmin (hc : ∀ y, (p.fibre y).IsClosed) (C : Finset B) :
    p.IsSection C fun x => ((p.fibre x).fmin).1 :=
  ⟨fun x _ => ((p.fibre x).fmin).2, fun _ _ _ _ hxy => fmin_le_fmin hc hxy⟩

end FCT.Truss.Bundle
