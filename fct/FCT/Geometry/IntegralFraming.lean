module

public import FCT.Geometry.CellBlocks
public import FCT.Geometry.FramedCellMaps

/-!
# The gradient framing of the truss translation

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Ch. 3 and §3.2.  The translated
truss block of a combinatorially flat framed regular cell (Constr 3.30, `FrCellComplex.exists_isBlock`)
recovers the framing: along the order isomorphism of total posets, the ordered nerve of the block
(chains ordered by the lexicographic frame order) is the ordered complex of the cell, and the
gradient framing of the block has the labels of the framing of the cell.  This is the framing half
of Thm 3.1 on objects.

The ordering is forced: in a tower of linear steps, a `1`-simplex inside a fibre goes up in height
(`IsLinearStep.edge`), and one across fibres has the orientation of its image (the step is an
ordered simplicial map), which is the lexicographic order of the truss translation.

* `FrCellComplex.cellBundle_fibLT_iff`: the fibre frame order of the bundle of a step is the
  height order.
* **`FrCellComplex.IsCellTower.exists_framedTruss`**: the truss translation of a tower of framed
  regular cells, with its edge orientations and labels.
* **`FrCellComplex.exists_framedTruss`**: for a nonempty combinatorially flat framed regular cell complex,
  a closed truss translation with the same ordered complex and labels (DD Thm 3.2 on objects, for combinatorially flat complexes).
* **`FrCellComplex.exists_framedBlock`**: for a combinatorially flat framed regular cell with bottom, an
  translated block and an order isomorphism `e` with `T.cplx.IsSimplex x ↔ C.K.IsSimplex (e ∘ x)`,
  under which the gradient framing of the block and the framing of the cell have the same labels.
* `FrCellComplex.isFinalVecMap_of_orderIso`: an order isomorphism identifying the ordered complexes
  and the labels is a final-vector map.
* `FrCellComplex.IsCell.isCombFlat`: a framed regular cell is combinatorially flat.
* **`FrCellComplex.exists_iso_gradCell`** (Thm 3.1, essential surjectivity): every framed
  regular cell is isomorphic, in the category of framed regular cell complexes and final-vector maps, to
  the proframed complex translation of a truss block.
* **`FrCellComplex.exists_iso_gradCell_of_isCombFlat`** (DD Thm 3.2 for combinatorially flat complexes, essential surjectivity):
  every combinatorially flat framed regular cell complex is isomorphic to the gradient complex of a closed
  truss.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set FCT.Truss

namespace FrCellComplex

variable {n : ℕ} {C : FrCellComplex.{u} (n + 1)} {B : FrCellComplex.{u} n} {p : C.X → B.X}
  {h : C.X → ℕ}

/-- **The fibre frame order of the bundle of a step is the height order.** -/
lemma cellBundle_fibLT_iff (hL : IsLinearStep C.K B.K p h) (hcell : IsCellularMap p)
    (hres : ∀ c : C.X, IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
      ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hcell.1 hx).restrict p _ _)
      (h ∘ Subtype.val)) {E : Type u} [PartialOrder E] (e : E ≃o B.X) {a b : C.X} :
    ((cellBundle hL hcell hres).comapIso e).FibLT a b ↔ p a = p b ∧ h a < h b := by
  constructor
  · rintro ⟨x, ha, hb, hlt⟩
    exact ⟨e.symm.injective (ha.trans hb.symm), hlt⟩
  · rintro ⟨hab, hlt⟩
    exact ⟨e.symm (p a), rfl, show e.symm (p b) = e.symm (p a) by rw [hab], hlt⟩

/-- The orientation of a `1`-simplex of a step across fibres is that of its image. -/
lemma isSimplex_pair_iff_of_ne (hL : IsLinearStep C.K B.K p h) {a b : C.X}
    (hab : a ≤ b ∨ b ≤ a) (hne : p a ≠ p b) :
    C.K.IsSimplex ![a, b] ↔ B.K.IsSimplex ![p a, p b] := by
  have hfwd : ∀ {a b : C.X}, p a ≠ p b → C.K.IsSimplex ![a, b] → B.K.IsSimplex ![p a, p b] := by
    intro a b hne hs
    obtain ⟨l, y, s, hy, hs', e⟩ := hL.isMap hs
    have hs0 : s 0 ≠ s 1 := fun h' => hne (by
      have h0 := congrFun e 0
      have h1 := congrFun e 1
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h0 h1
      rw [h0, h1, h'])
    have hl : l = 1 := by
      have hcard := Fintype.card_le_of_surjective _ hs'
      simp only [Fintype.card_fin] at hcard
      have : 1 ≤ l := by
        by_contra hl0
        exact hs0 (Fin.ext (by have := (s 0).2; have := (s 1).2; omega))
      omega
    subst hl
    have h01 : s 0 < s 1 := lt_of_le_of_ne (s.monotone (Fin.zero_le _)) hs0
    have hs0' : s 0 = 0 := Fin.ext (by
      rw [Fin.val_zero]; have := (s 1).2; have : (s 0 : ℕ) < s 1 := h01; omega)
    have hs1' : s 1 = 1 := Fin.ext (by
      rw [Fin.val_one]; have := (s 1).2; have : (s 0 : ℕ) < s 1 := h01; omega)
    have : ![p a, p b] = y := by
      funext i
      fin_cases i
      · have := congrFun e 0
        simp only [Function.comp_apply, Matrix.cons_val_zero, hs0'] at this
        simpa using this
      · have := congrFun e 1
        simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs1'] at this
        simpa using this
    rw [this]; exact hy
  refine ⟨hfwd hne, fun hs => by_contra fun hn => ?_⟩
  have hab' : a ≠ b := fun e => hne (congrArg p e)
  have hf : C.K.IsFace {a, b} := (C.isFace_iff _).2 ⟨insert_nonempty _ _, by
    rcases hab with h' | h'
    · exact IsChain.pair h'
    · rw [pair_comm]; exact IsChain.pair h'⟩
  rcases C.K.isSimplex_pair_of_isFace hf hab' with h' | h'
  · exact hn h'
  · have h₂ := hfwd (Ne.symm hne) h'
    have := B.K.ordered hs h₂ (by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons,
        Matrix.range_empty, union_empty, union_empty, singleton_union, singleton_union, pair_comm])
    exact hne (congrFun this 0)

/-- A simplex of the ordered nerve of a tower whose edges have the orientations of `C.K` is a
simplex of `C.K`. -/
lemma isSimplex_of_cplx {m : ℕ} {B₀ : PartOrd.{u}} [Subsingleton B₀] {F : PartOrd.{u}}
    {C : FrCellComplex.{u} m} {T : STower B₀ m F} (e : F ≃o C.X)
    (horient : ∀ u v : F, u ≠ v → (u ≤ v ∨ v ≤ u) → (T.LexLT u v ↔ C.K.IsSimplex ![e u, e v]))
    {k : ℕ} {x : Fin (k + 1) → F} (hx : T.cplx.IsSimplex x) : C.K.IsSimplex (e ∘ x) := by
  have hchain : IsChain (· ≤ ·) (range (e ∘ x)) := by
    rw [range_comp]
    exact e.monotone.isChain_image hx.1
  obtain ⟨k', z, hz, hzr⟩ := (C.isFace_iff _).2 ⟨range_nonempty _, hchain⟩
  have hz' : T.cplx.IsSimplex (e.symm ∘ z) := by
    refine ⟨?_, fun i j hij => ?_⟩
    · rw [range_comp, hzr, ← range_comp]
      have : e.symm ∘ e ∘ x = x := by funext; simp
      rw [this]; exact hx.1
    · have hp := C.K.isSimplex_pair hz hij
      refine (horient _ _ ?_ ?_).2 (by simpa using hp)
      · intro h'
        exact C.K.ne_of_isSimplex_pair hp (by simpa using congrArg e h')
      · have hc := ((C.isFace_iff _).1 ⟨_, _, hz, rfl⟩).2
        by_cases e' : z i = z j
        · exact Or.inl (show e.symm (z i) ≤ e.symm (z j) by rw [e'])
        · rcases hc.total (mem_range_self i) (mem_range_self j) with h' | h'
          · exact Or.inl (e.symm.monotone h')
          · exact Or.inr (e.symm.monotone h')
  have hr : range x = range (e.symm ∘ z) := by
    rw [range_comp, hzr, range_comp, ← image_comp]; simp
  obtain rfl := T.cplx.dim_eq hx hz' hr
  have := T.cplx.ordered hx hz' hr
  rw [this]
  have : e ∘ e.symm ∘ z = z := by funext; simp
  rw [this]; exact hz

/-- **The truss translation of a tower of framed regular cells, with its framing** (DD Constr 3.30
and Thm 3.1 on objects): a fibrewise closed truss over a point and an order isomorphism `e` of
its total poset with `C.X`, under which comparable distinct elements are oriented in the
lexicographic frame order exactly when they span a `1`-simplex of `C.K`, and the gradient framing
has the labels of `C.F`. -/
theorem IsCellTower.exists_framedTruss : ∀ (n : ℕ) (C : FrCellComplex.{u} n), C.IsCellTower n →
    ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F) (hT : T.IsFibClosed)
      (e : F ≃o C.X),
      (∀ u v : F, u ≠ v → (u ≤ v ∨ v ≤ u) → (T.LexLT u v ↔ C.K.IsSimplex ![e u, e v])) ∧
      ∀ ⦃a b : F⦄ (hab : T.cplx.IsSimplex ![a, b]) (hab' : C.K.IsSimplex ![e a, e b]),
        (STower.gradFraming T hT).lab hab = C.F.lab hab'
  | 0, C, ⟨hs, ⟨x₀⟩⟩ => by
    refine ⟨_, .base, trivial,
      { toFun := fun _ => x₀
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Subsingleton.elim _ _
        map_rel_iff' := by
          intro a b
          exact iff_of_true (le_of_eq (Subsingleton.elim _ _))
            (le_of_eq (Subsingleton.elim _ _)) }, fun u v huv _ => absurd (Subsingleton.elim u v) huv,
      fun _ _ _ _ => Subsingleton.elim _ _⟩
  | n + 1, C, ⟨B, p, h, hs, ⟨hmono, hres⟩, hB⟩ => by
    obtain ⟨F, T, hT, e, horient, hlab⟩ := exists_framedTruss n B hB
    have hcell : IsCellularMap p := hs.2.2.2
    have hL : IsLinearStep C.K B.K p h := hs.1
    let q : Bundle F (PartOrd.of C.X) :=
      Bundle.comapIso (cellBundle hL hcell fun c => (hres c).1) e
    have hfib : ∀ a b, q.FibLT a b ↔ p a = p b ∧ h a < h b := fun a b =>
      cellBundle_fibLT_iff hL hcell (fun c => (hres c).1) e
    have hT' : (STower.snoc (F := PartOrd.of C.X) T q).IsFibClosed :=
      ⟨hT, fun x => (Bundle.comapIso_fibre_isClosed _ e x).2 (cellBundle_fibre_isClosed _ _ _ _)⟩
    have hproj : ∀ a, q.proj a = e.symm (p a) := fun _ => rfl
    -- orientations
    have horient' : ∀ u v : C.X, u ≠ v → (u ≤ v ∨ v ≤ u) →
        ((STower.snoc (F := PartOrd.of C.X) T q).LexLT u v ↔ C.K.IsSimplex ![u, v]) := by
      intro u v huv hc
      change (q.proj u ≠ q.proj v ∧ T.LexLT (q.proj u) (q.proj v)) ∨ q.FibLT u v ↔ _
      rw [hfib, hproj, hproj]
      by_cases hp : p u = p v
      · have hlt := lt_or_gt_iff_of_fibre hL hp
        constructor
        · rintro (⟨hne, -⟩ | ⟨-, hlt'⟩)
          · exact absurd (congrArg e.symm hp) hne
          · have : u < v ∨ v < u := by
              rcases hc with h' | h'
              · exact Or.inl (lt_of_le_of_ne h' huv)
              · exact Or.inr (lt_of_le_of_ne h' (Ne.symm huv))
            have := hlt.1 this
            exact (hL.edge hp).2 (by omega)
        · intro hs'
          exact Or.inr ⟨hp, by have := (hL.edge hp).1 hs'; omega⟩
      · have hne : e.symm (p u) ≠ e.symm (p v) := fun h' => hp (e.symm.injective h')
        have hpc : e.symm (p u) ≤ e.symm (p v) ∨ e.symm (p v) ≤ e.symm (p u) := by
          rcases hc with h' | h'
          · exact Or.inl (e.symm.monotone (hmono h'))
          · exact Or.inr (e.symm.monotone (hmono h'))
        have ho := horient _ _ hne hpc
        rw [e.apply_symm_apply, e.apply_symm_apply] at ho
        rw [isSimplex_pair_iff_of_ne hL hc hp, ← ho]
        constructor
        · rintro (⟨-, h'⟩ | ⟨hp', -⟩)
          · exact h'
          · exact absurd hp' hp
        · exact fun h' => Or.inl ⟨hne, h'⟩
    refine ⟨PartOrd.of C.X, .snoc T q, hT', OrderIso.refl _, horient', fun a b hab hab' => ?_⟩
    by_cases hp : q.proj a = q.proj b
    · rw [STower.lab_gradFraming_snoc_eq T q hT' hab hp]
      exact ((hs.2.1 hab').2 (e.symm.injective hp)).symm
    · have hp' : p a ≠ p b := fun h' => hp (by rw [hproj, hproj, h'])
      have hcomp : a ≤ b ∨ b ≤ a := ((C.isFace_iff _).1 (C.K.isFace_pair hab')).2.total
        (mem_insert _ _) (mem_insert_of_mem _ rfl)
      have hsB : B.K.IsSimplex ![p a, p b] := (isSimplex_pair_iff_of_ne hL hcomp hp').1 hab'
      have hsT : T.cplx.IsSimplex ![q.proj a, q.proj b] := by
        refine ⟨?_, fun i j hij => ?_⟩
        · have hc := ((C.isFace_iff _).1 (C.K.isFace_pair hab')).2
          have hc' := (e.symm.monotone.comp hmono).isChain_image hc
          rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
            singleton_union]
          convert hc' using 1
          rw [image_pair]; rfl
        · have hi : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
          have hj : j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
          subst hi hj
          refine (horient _ _ hp ?_).2 ?_
          · rcases ((C.isFace_iff _).1 (C.K.isFace_pair hab')).2.total (mem_insert _ _)
              (mem_insert_of_mem _ rfl) with h' | h'
            · exact Or.inl (e.symm.monotone (hmono h'))
            · exact Or.inr (e.symm.monotone (hmono h'))
          · simpa [hproj] using hsB
      rw [STower.lab_gradFraming_snoc_ne T q hT' hab hp hsT,
        hlab hsT (by simpa [hproj] using hsB), hs.2.2.1 hab' hsB]
      exact congrArg Fin.castSucc (B.F.lab_congr _ (show e (q.proj a) = p a from
        e.apply_symm_apply _) (show e (q.proj b) = p b from e.apply_symm_apply _))

/-- **The truss translation recovers the framed complex** (DD Thm 3.2 on objects, for combinatorially flat complexes, with Constr
3.30): a nonempty combinatorially flat framed regular cell complex `C` has a closed truss translation `T`
over a point and an order isomorphism `e` of total posets that identifies the ordered nerve of `T`
with `C.K`, and under which the gradient framing of `T` has the labels of `C.F`. -/
theorem exists_framedTruss {n : ℕ} (C : FrCellComplex.{u} n) (hC : C.IsCombFlat)
    (hne : Nonempty C.X) :
    ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F) (hT : T.IsFibClosed)
      (e : F ≃o C.X),
      (∀ ⦃k : ℕ⦄ (x : Fin (k + 1) → F), T.cplx.IsSimplex x ↔ C.K.IsSimplex (e ∘ x)) ∧
      ∀ ⦃a b : F⦄ (hab : T.cplx.IsSimplex ![a, b]) (hab' : C.K.IsSimplex ![e a, e b]),
        (STower.gradFraming T hT).lab hab = C.F.lab hab' := by
  obtain ⟨F, T, hT, e, horient, hlab⟩ :=
    IsCellTower.exists_framedTruss n C (isCellTower n C hC hne)
  refine ⟨F, T, hT, e, fun k x => ⟨isSimplex_of_cplx e horient, fun hx => ⟨?_, fun i j hij => ?_⟩⟩,
    hlab⟩
  · have hc := ((C.isFace_iff _).1 ⟨_, _, hx, rfl⟩).2
    have := e.symm.monotone.isChain_image hc
    rw [range_comp, ← image_comp] at this
    simpa using this
  · have hp := C.K.isSimplex_pair hx hij
    refine (horient _ _ (fun h' => C.K.ne_of_isSimplex_pair hp (by simp [h'])) ?_).2 hp
    rcases ((C.isFace_iff _).1 ⟨_, _, hx, rfl⟩).2.total (mem_range_self i) (mem_range_self j)
      with h' | h'
    · exact Or.inl (by simpa using e.symm.monotone h')
    · exact Or.inr (by simpa using e.symm.monotone h')

/-- **The translated block recovers the framed regular cell** (DD Thm 3.1 on objects, with Constr 3.30):
a combinatorially flat framed regular cell `C` with bottom has a translated truss block `T` and an order
isomorphism `e` of total posets that identifies the ordered nerve of `T` with `C.K`, and under
which the gradient framing of `T` has the labels of `C.F`. -/
theorem exists_framedBlock {n : ℕ} (C : FrCellComplex.{u} n) (hC : C.IsCombFlat)
    (hx₀ : ∃ x₀ : C.X, ∀ y, x₀ ≤ y) :
    ∃ (F : PartOrd.{u}) (T : STower (PartOrd.of PUnit.{u + 1}) n F) (hT : T.IsBlock)
      (e : F ≃o C.X),
      (∀ ⦃k : ℕ⦄ (x : Fin (k + 1) → F), T.cplx.IsSimplex x ↔ C.K.IsSimplex (e ∘ x)) ∧
      ∀ ⦃a b : F⦄ (hab : T.cplx.IsSimplex ![a, b]) (hab' : C.K.IsSimplex ![e a, e b]),
        (STower.gradFraming T hT.1).lab hab = C.F.lab hab' := by
  obtain ⟨F, T, hT, e, hK, hlab⟩ := exists_framedTruss C hC ⟨hx₀.choose⟩
  obtain ⟨x₀, hx₀⟩ := hx₀
  exact ⟨F, T, ⟨hT, e.symm x₀, fun y => by rw [← e.le_iff_le, e.apply_symm_apply]; exact hx₀ _⟩,
    e, hK, hlab⟩

/-! ### Isomorphisms of framed regular cell complexes -/

/-- Order isomorphisms are cellular. -/
lemma isCellularMap_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y] (e : X ≃o Y) :
    IsCellularMap e := by
  refine ⟨e.monotone, fun x => ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact e.monotone hz
  · intro hy
    exact ⟨e.symm y, (e.le_symm_apply).2 hy, e.apply_symm_apply y⟩


section Iso

variable {m : ℕ} {C D : FrCellComplex.{u} m} (e : C.X ≃o D.X)
  (hK : ∀ ⦃k : ℕ⦄ (x : Fin (k + 1) → C.X), C.K.IsSimplex x ↔ D.K.IsSimplex (e ∘ x))
  (hlab : ∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]) (hab' : D.K.IsSimplex ![e a, e b]),
    D.F.lab hab' = C.F.lab hab)
include hK hlab

/-- **An order isomorphism identifying ordered complexes and labels is a final-vector map.** -/
theorem isFinalVecMap_of_orderIso : IsFinalVecMap (C := C) (D := D) e := by
  refine ⟨isCellularMap_orderIso e, fun x => Or.inr fun a b hab hx => ?_⟩
  have hab' : D.K.IsSimplex ![e a, e b] := by
    have := (hK _).1 hab
    rwa [show (e : C.X → D.X) ∘ ![a, b] = ![e a, e b] by funext i; fin_cases i <;> rfl] at this
  refine ⟨hab', ⟨hx.1.imp (congrArg e) (congrArg e), e.monotone hx.2.1, e.monotone hx.2.2.1,
    fun c d hcd hc hd => ?_⟩, hlab hab hab'⟩
  have hcd' : C.K.IsSimplex ![e.symm c, e.symm d] := (hK _).2 (by
    rw [show (e : C.X → D.X) ∘ ![e.symm c, e.symm d] = ![c, d] by
      funext i; fin_cases i <;> simp]
    exact hcd)
  have hcd'' : D.K.IsSimplex ![e (e.symm c), e (e.symm d)] := by simpa using hcd
  calc D.F.lab hcd = D.F.lab hcd'' :=
        D.F.lab_congr hcd (e.apply_symm_apply c).symm (e.apply_symm_apply d).symm
    _ = C.F.lab hcd' := hlab hcd' hcd''
    _ ≤ C.F.lab hab := hx.2.2.2 hcd' ((e.le_symm_apply).2 hc) ((e.le_symm_apply).2 hd)
    _ = D.F.lab hab' := (hlab hab hab').symm

/-- The inverse of an order isomorphism identifying ordered complexes and labels is a final-vector
map. -/
theorem isFinalVecMap_of_orderIso_symm : IsFinalVecMap (C := D) (D := C) e.symm := by
  refine isFinalVecMap_of_orderIso e.symm (fun k y => ?_) (fun a b hab hab' => ?_)
  · rw [hK]
    have : (e : C.X → D.X) ∘ (e.symm ∘ y) = y := by funext; simp
    rw [this]
  · have hab'' : D.K.IsSimplex ![e (e.symm a), e (e.symm b)] := by simpa using hab
    rw [← hlab hab' hab'']
    exact (D.F.lab_congr hab (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm).symm

end Iso

/-- **A framed regular cell is combinatorially flat**: its framing is the restriction to the closed cell
at the bottom. -/
theorem IsCell.isCombFlat {m : ℕ} {C : FrCellComplex.{u} m} (hC : C.IsCell) :
    C.IsCombFlat := by
  obtain ⟨x₀, hx₀⟩ := hC
  let e : C.X ≃ Ici x₀ :=
    { toFun := fun y => ⟨y, hx₀ y⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine IsCombFlat.of_equiv e (fun _ => Iff.rfl) (fun a b hab hab' => ?_) (C.cell x₀)
  rw [Framing.lab_induce _ _ hab' hab]

/-- **Framed regular cells are proframed complex translations of truss blocks** (DD Thm 3.1, essential
surjectivity of the proframed complex translation functor on blocks): every `n`-framed regular cell is
isomorphic, by final-vector maps, to the gradient framed regular cell of an `n`-truss block over a point. -/
theorem exists_iso_gradCell {m : ℕ} (C : FrCellComplex.{u} m) (hC : C.IsCell) :
    ∃ X : ClTruss.{u} m, (∃ x : X.F, ∀ y, x ≤ y) ∧ Nonempty ((ClTruss.gradCell m).obj X ≅ C) := by
  obtain ⟨F, T, hT, e, hK, hlab⟩ := exists_framedBlock C hC.isCombFlat hC
  refine ⟨⟨F, T, hT.1⟩, hT.2, ⟨
    { hom := ⟨e, isFinalVecMap_of_orderIso (C := T.toFrCellComplex hT.1) (D := C) e hK
        fun _ _ hab hab' => (hlab hab hab').symm⟩
      inv := ⟨e.symm, isFinalVecMap_of_orderIso_symm (C := T.toFrCellComplex hT.1) (D := C) e hK
        fun _ _ hab hab' => (hlab hab hab').symm⟩
      hom_inv_id := Subtype.ext (funext fun x => e.symm_apply_apply x)
      inv_hom_id := Subtype.ext (funext fun x => e.apply_symm_apply x) }⟩⟩

/-- A combinatorially flat framing has a vertex. -/
theorem _root_.FCT.Geometry.IsCombFlat.nonempty {m : ℕ} {V : Type u} {K : OrdComplex V}
    {F : Framing K m} (h : FCT.Geometry.IsCombFlat F) : Nonempty V := by
  cases h with
  | point _ _ h' => exact h'
  | step _ _ _ _ ht => obtain ⟨a, -⟩ := ht.2; exact ⟨a⟩

/-- **Combinatorially flat framed regular cell complexes are gradient complexes of closed trusses** (DD
Thm 3.2 for combinatorially flat complexes, essential surjectivity of the proframed complex translation functor onto combinatorially flat complexes): every
combinatorially flat `n`-framed regular cell complex is isomorphic, by final-vector maps, to the gradient framed
cell complex of a closed `n`-truss over a point. -/
theorem exists_iso_gradCell_of_isCombFlat {m : ℕ} (C : FrCellComplex.{u} m)
    (hC : C.IsCombFlat) : ∃ X : ClTruss.{u} m, Nonempty ((ClTruss.gradCell m).obj X ≅ C) := by
  obtain ⟨F, T, hT, e, hK, hlab⟩ := exists_framedTruss C hC (IsCombFlat.nonempty hC)
  refine ⟨⟨F, T, hT⟩, ⟨
    { hom := ⟨e, isFinalVecMap_of_orderIso (C := T.toFrCellComplex hT) (D := C) e hK
        fun _ _ hab hab' => (hlab hab hab').symm⟩
      inv := ⟨e.symm, isFinalVecMap_of_orderIso_symm (C := T.toFrCellComplex hT) (D := C) e hK
        fun _ _ hab hab' => (hlab hab hab').symm⟩
      hom_inv_id := Subtype.ext (funext fun x => e.symm_apply_apply x)
      inv_hom_id := Subtype.ext (funext fun x => e.apply_symm_apply x) }⟩⟩

end FrCellComplex

end FCT.Geometry
