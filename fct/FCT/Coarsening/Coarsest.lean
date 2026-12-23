module

public import FCT.Coarsening.JoinMesh
public import FCT.Realization.Interval

/-!
# Coarsest refinements

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering): Term 5.2.21, Def 5.2.22
(coarsest refining meshes), Thm 5.2.23 (existence, by mesh joins and finiteness) and the shape of
Prop 5.2.25 (transport along isomorphisms); `docs/ReferenceResults.md` row DD10.

## The argument

The order is "refines": `a ≤ b` means that `b` coarsens `a`, as for `Setoid`.  Let `C` be a class
closed under joins (any two members have a common coarsening in `C`) with a size, such as the total
number of strata, that strictly decreases along proper coarsenings.  Then a member of least size
coarsens every member (**`exists_isCoarsest`**): its join with any member is a coarsening of it
of no larger size, so it is equal to it.  So the coarsest member exists, is unique
(`IsCoarsest.unique`), is characterized by having the least size
(**`isCoarsest_iff_size_le`**), and every other member is strictly more redundant
(**`IsCoarsest.size_lt`**).  An order isomorphism carrying one class onto another carries the
coarsest member to the coarsest member (**`IsCoarsest.map`**), which is the proof of
Prop 5.2.25.

For stratifications, recorded as partitions (`Setoid X`), the join is the supremum
(**`joinSetoid_eq_sup`**) and the size is the number of strata
(**`Setoid.card_quotient_lt_of_lt`**).  For towers of stratifications, as for `n`-meshes, the order
is levelwise and the size is the total number of strata (**`exists_isCoarsest_pi`**).

## Narrowing

Thm 5.2.23 for `n`-meshes needs that the refining meshes of a tame stratification are closed
under mesh joins (Key Lemma 5.2.13).  Here that is a hypothesis.  The join of two 1-mesh bundles
is a family of 1-meshes with the joined stratification (`MeshJoin.T_eq_iff_family`), and a 1-mesh
bundle over a unibranch base join (`MeshJoin.isBundle_family`), but the tower recursion is not yet
proved.
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Mesh

/-! ### Coarsest members of a join-closed class -/

section Order

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- `m` is **the coarsest member** of `C` (DD Def 5.2.22): it lies in `C`, and every member of
`C` refines it. -/
structure IsCoarsest (C : Set α) (m : α) : Prop where
  mem : m ∈ C
  le : ∀ b ∈ C, b ≤ m

/-- Any two members of `C` have a common coarsening in `C`. -/
def IsJoinClosed (C : Set α) : Prop := ∀ a ∈ C, ∀ b ∈ C, ∃ c ∈ C, a ≤ c ∧ b ≤ c

/-- The size strictly decreases along proper coarsenings within `C`. -/
def IsStrictAnti (C : Set α) (size : α → ℕ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a < b → size b < size a

variable {C : Set α} {size : α → ℕ}

/-- **The coarsest member is unique** (DD after Def 5.2.22). -/
theorem IsCoarsest.unique {m m' : α} (h : IsCoarsest C m) (h' : IsCoarsest C m') : m = m' :=
  le_antisymm (h'.le m h.mem) (h.le m' h'.mem)

/-- A member of least size coarsens every member. -/
theorem isCoarsest_of_size_le (hC : IsJoinClosed C) (hs : IsStrictAnti C size) {m : α}
    (hm : m ∈ C) (hmin : ∀ b ∈ C, size m ≤ size b) : IsCoarsest C m := by
  refine ⟨hm, fun b hb ↦ ?_⟩
  obtain ⟨c, hc, hmc, hbc⟩ := hC m hm b hb
  rcases hmc.lt_or_eq with hlt | rfl
  · exact absurd (hmin c hc) (not_le.2 (hs m hm c hc hlt))
  · exact hbc

/-- **Coarsest refinements exist** (DD Thm 5.2.23, from join stability and finiteness). -/
theorem exists_isCoarsest (hC : IsJoinClosed C) (hs : IsStrictAnti C size) (hne : C.Nonempty) :
    ∃ m, IsCoarsest C m := by
  classical
  have hex : ∃ n, ∃ b ∈ C, size b = n := let ⟨b, hb⟩ := hne; ⟨_, b, hb, rfl⟩
  obtain ⟨m, hm, hmn⟩ := Nat.find_spec hex
  refine ⟨m, isCoarsest_of_size_le hC hs hm fun b hb ↦ ?_⟩
  rw [hmn]
  exact Nat.find_min' hex ⟨b, hb, rfl⟩

/-- **Least redundancy**: every other member has strictly more strata. -/
theorem IsCoarsest.size_lt (hs : IsStrictAnti C size) {m : α} (h : IsCoarsest C m) {b : α}
    (hb : b ∈ C) (hne : b ≠ m) : size m < size b :=
  hs b hb m h.mem (lt_of_le_of_ne (h.le b hb) hne)

/-- **The coarsest member is the member of least size.** -/
theorem isCoarsest_iff_size_le (hC : IsJoinClosed C) (hs : IsStrictAnti C size) {m : α}
    (hm : m ∈ C) : IsCoarsest C m ↔ ∀ b ∈ C, size m ≤ size b := by
  refine ⟨fun h b hb ↦ ?_, isCoarsest_of_size_le hC hs hm⟩
  rcases eq_or_ne b m with rfl | hne
  · exact le_rfl
  · exact (h.size_lt hs hb hne).le

/-- **Transport** (the proof of DD Prop 5.2.25): an order isomorphism carries the coarsest member
of a class to the coarsest member of the image class. -/
theorem IsCoarsest.map {m : α} (h : IsCoarsest C m) (e : α ≃o β) : IsCoarsest (e '' C) (e m) :=
  ⟨mem_image_of_mem e h.mem, by
    rintro _ ⟨b, hb, rfl⟩
    exact e.le_iff_le.2 (h.le b hb)⟩

/-- Transport, in the form of Prop 5.2.25: if `e` carries `C` onto `D`, it carries the coarsest
member of `C` to that of `D`. -/
theorem IsCoarsest.map_eq {D : Set β} {m : α} {m' : β} (h : IsCoarsest C m)
    (h' : IsCoarsest D m') (e : α ≃o β) (he : e '' C = D) : e m = m' :=
  (he ▸ h.map e).unique h'

end Order

/-! ### Stratifications as partitions -/

section Setoid

variable {X : Type*}

/-- The join of two stratifications is the supremum of their partitions. -/
theorem joinSetoid_eq_sup {I I' : Type*} (τ : X → I) (τ' : X → I') :
    joinSetoid τ τ' = Setoid.ker τ ⊔ Setoid.ker τ' := by
  rw [Setoid.sup_eq_eqvGen]
  rfl

/-- The partition of the join is the kernel of the join. -/
theorem ker_join {I I' : Type*} (τ : X → I) (τ' : X → I') :
    Setoid.ker (join τ τ') = Setoid.ker τ ⊔ Setoid.ker τ' := by
  rw [← joinSetoid_eq_sup]
  ext
  exact (Quotient.eq (r := joinSetoid τ τ')).trans Iff.rfl

/-- `h` coarsens `τ` exactly when the partition of `τ` refines that of `h`. -/
theorem coarsens_iff_ker_le {I K : Type*} {h : X → K} {τ : X → I} :
    Coarsens h τ ↔ Setoid.ker τ ≤ Setoid.ker h :=
  ⟨fun hc _ _ hxy ↦ hc _ _ hxy, fun hc _ _ hxy ↦ hc hxy⟩

/-- **A proper coarsening of a finite partition has fewer strata.** -/
theorem Setoid.card_quotient_lt_of_lt {r s : Setoid X} [Finite (Quotient r)] (h : r < s) :
    Nat.card (Quotient s) < Nat.card (Quotient r) := by
  classical
  have hle : r ≤ s := h.le
  let f : Quotient r → Quotient s := Quotient.map' id fun _ _ h ↦ hle h
  have hsurj : Function.Surjective f := by
    rintro ⟨x⟩
    exact ⟨Quotient.mk _ x, rfl⟩
  have : Finite (Quotient s) := Finite.of_surjective f hsurj
  have hninj : ¬ Function.Injective f := by
    intro hinj
    apply h.not_ge
    intro x y hxy
    exact Quotient.exact (hinj (Quotient.sound hxy : f (Quotient.mk _ x) = f (Quotient.mk _ y)))
  have := Fintype.ofFinite (Quotient r)
  have := Fintype.ofFinite (Quotient s)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective f hsurj hninj

/-- **Coarsest stratifications in a join-closed class of finite stratifications** (DD Thm 5.2.23
for one level): the class has a unique coarsest member, which has the fewest strata. -/
theorem exists_isCoarsest_setoid {C : Set (Setoid X)} (hfin : ∀ r ∈ C, Finite (Quotient r))
    (hC : ∀ r ∈ C, ∀ s ∈ C, r ⊔ s ∈ C) (hne : C.Nonempty) :
    ∃ m, IsCoarsest C m ∧ ∀ b ∈ C, b ≠ m → Nat.card (Quotient m) < Nat.card (Quotient b) := by
  have hs : IsStrictAnti C fun r ↦ Nat.card (Quotient r) := fun a ha b _ hab ↦
    have := hfin a ha; Setoid.card_quotient_lt_of_lt hab
  have hJ : IsJoinClosed C := fun r hr s hs ↦ ⟨r ⊔ s, hC r hr s hs, le_sup_left, le_sup_right⟩
  obtain ⟨m, hm⟩ := exists_isCoarsest hJ hs hne
  exact ⟨m, hm, fun b hb hne ↦ hm.size_lt hs hb hne⟩

/-- Transport of partitions along a bijection of the underlying sets. -/
def Setoid.congrEquiv {Y : Type*} (e : X ≃ Y) : Setoid X ≃o Setoid Y where
  toFun r := Setoid.comap e.symm r
  invFun s := Setoid.comap e s
  left_inv r := by ext x y; simp [Setoid.comap_rel]
  right_inv s := by ext x y; simp [Setoid.comap_rel]
  map_rel_iff' := by
    intro r s
    simp only [Equiv.coe_fn_mk, Setoid.le_def, Setoid.comap_rel]
    exact ⟨fun h x y hxy ↦ by simpa using @h (e x) (e y) (by simpa using hxy),
      fun h x y hxy ↦ h hxy⟩

end Setoid

/-! ### Towers of stratifications -/

section Tower

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

/-- The total number of strata of a tower of finite stratifications. -/
def totalCard (r : ∀ i, Setoid (X i)) : ℕ := ∑ i, Nat.card (Quotient (r i))

/-- **A proper levelwise coarsening of a finite tower has fewer strata in total.** -/
theorem totalCard_lt_of_lt {r s : ∀ i, Setoid (X i)} (hfin : ∀ i, Finite (Quotient (r i)))
    (h : r < s) : totalCard s < totalCard r := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rcases (hle j).lt_or_eq with hlt | heq
    · have := hfin j
      exact (Setoid.card_quotient_lt_of_lt hlt).le
    · rw [heq]
  · have := hfin i
    exact Setoid.card_quotient_lt_of_lt hi

/-- **Coarsest refining towers** (DD Thm 5.2.23, given join stability): a class of towers of
finite stratifications closed under levelwise joins has a unique coarsest member, which is the
member with the fewest strata in total, and every other member has strictly more. -/
theorem exists_isCoarsest_pi {C : Set (∀ i, Setoid (X i))}
    (hfin : ∀ r ∈ C, ∀ i, Finite (Quotient (r i))) (hC : ∀ r ∈ C, ∀ s ∈ C, r ⊔ s ∈ C)
    (hne : C.Nonempty) :
    ∃ m, IsCoarsest C m ∧ ∀ b ∈ C, b ≠ m → totalCard m < totalCard b := by
  have hs : IsStrictAnti C totalCard := fun a ha _ _ hab ↦ totalCard_lt_of_lt (hfin a ha) hab
  have hJ : IsJoinClosed C := fun r hr s hs ↦ ⟨r ⊔ s, hC r hr s hs, le_sup_left, le_sup_right⟩
  obtain ⟨m, hm⟩ := exists_isCoarsest hJ hs hne
  exact ⟨m, hm, fun b hb hne ↦ hm.size_lt hs hb hne⟩

end Tower

/-! ### Coarsest refining 1-meshes (Thm 5.2.23 for `n = 1`) -/

section Mesh1

namespace MeshFamily

/-- **Families over the point have singular limits.** -/
theorem hasSingularLimits_pointStrat (F : MeshFamily pointStrat.{0, 0}) : F.HasSingularLimits := by
  intro r i hi b _
  obtain rfl : r = pointStrat b := Subsingleton.elim _ _
  exact ⟨i, hi, (continuous_of_discreteTopology (f := F.cut (pointStrat b) i)).continuousWithinAt⟩

variable {S : Type} {σ : PUnit.{1} → S}

/-- A family over the point, relabelled over `pointStrat`. -/
def toPoint (F : MeshFamily σ) : MeshFamily pointStrat.{0, 0} where
  lo := F.lo
  hi := F.hi
  loClosed _ := F.loClosed (σ PUnit.unit)
  hiClosed _ := F.hiClosed (σ PUnit.unit)
  ncut _ := F.ncut (σ PUnit.unit)
  cut _ i := F.cut (σ PUnit.unit) i
  lo_le_hi := F.lo_le_hi
  closed_of_eq b := by cases b; exact F.closed_of_eq _
  cut_lt b := by cases b; exact F.cut_lt _
  cut_mem b := by cases b; exact F.cut_mem _
  lo_cut b := by cases b; exact F.lo_cut _
  hi_cut b := by cases b; exact F.hi_cut _
  continuousOn_lo _ := continuous_of_discreteTopology.continuousOn
  continuousOn_hi _ := continuous_of_discreteTopology.continuousOn
  continuousOn_cut _ _ _ := continuous_of_discreteTopology.continuousOn

lemma supp_toPoint (F : MeshFamily σ) (b : PUnit.{1}) : F.toPoint.supp b = F.supp b := by
  cases b; rfl

lemma height_toPoint (F : MeshFamily σ) (b : PUnit.{1}) (y : ℝ) :
    F.toPoint.height b y = F.height b y := by
  cases b; rfl

end MeshFamily

variable (Z : Set ℝ)

/-- The partition of `Z` into the strata of a 1-mesh over the point. -/
def meshSetoid (F : MeshFamily pointStrat.{0, 0}) : Setoid Z :=
  Setoid.ker fun y : Z ↦ F.height PUnit.unit y

/-- The partitions of `Z` given by **1-meshes with support `Z` refining `f`** (DD Term 5.2.21
and Def 5.2.22 for `n = 1`). -/
def refiningMeshes {I : Type*} (f : Z → I) : Set (Setoid Z) :=
  {r | ∃ F : MeshFamily pointStrat.{0, 0}, F.supp PUnit.unit = Z ∧ r = meshSetoid Z F ∧
    r ≤ Setoid.ker f}

variable {Z}

lemma finite_meshSetoid (F : MeshFamily pointStrat.{0, 0}) :
    Finite (Quotient (meshSetoid Z F)) := by
  have hfin : (range fun y : Z ↦ F.height PUnit.unit y).Finite :=
    (Set.finite_Iic (2 * F.ncut (pointStrat PUnit.unit))).subset (by
      rintro _ ⟨y, rfl⟩
      exact MeshFamily.height_le_two_ncut _ _)
  have := hfin.to_subtype
  exact Finite.of_equiv _ (Setoid.quotientKerEquivRange _).symm

/-- **The join of two refining 1-meshes is a refining 1-mesh** (DD Key Lemma 5.2.13 for `n = 1`:
the base is a point, so the join family is a 1-mesh over it). -/
theorem meshSetoid_sup {F F' : MeshFamily pointStrat.{0, 0}} (hF : F.supp PUnit.unit = Z)
    (hF' : F'.supp PUnit.unit = Z) :
    ∃ J : MeshFamily pointStrat.{0, 0}, J.supp PUnit.unit = Z ∧
      meshSetoid Z F ⊔ meshSetoid Z F' = meshSetoid Z J := by
  have hs : ∀ b, F'.supp b = F.supp b := fun b ↦ by cases b; rw [hF, hF']
  have hfin : ∀ {T : Type} (τ : PUnit.{1} → T), (range τ).Finite := fun τ ↦
    (Set.finite_singleton (τ PUnit.unit)).subset (by rintro _ ⟨b, rfl⟩; cases b; rfl)
  have hfc : ∀ {T : Type} (τ : PUnit.{1} → T), IsFrontierConstructible τ := by
    rintro T τ r s ⟨x, hcl, -⟩ y -
    rwa [Subsingleton.elim y x]
  set J' := MeshJoin.bundleFamily hs F.isBundle_pointStrat F.hasSingularLimits_pointStrat
    F'.isBundle_pointStrat F'.hasSingularLimits_pointStrat (hfin _) (hfin _) (hfc _) (hfc _)
    isEntrAntisymm_pointStrat
  refine ⟨J'.toPoint, ?_, ?_⟩
  · rw [MeshFamily.supp_toPoint]
    simp only [J', MeshJoin.bundleFamily]
    rw [MeshJoin.supp_family, hF]
  · -- transport along `Z ≃ F.total`
    have hmem : ∀ y : Z, ((PUnit.unit, (y : ℝ)) : PUnit.{1} × ℝ) ∈ F.total := fun y ↦
      (show (y : ℝ) ∈ F.supp PUnit.unit by rw [hF]; exact y.2)
    let e : Z ≃ F.total :=
      { toFun := fun y ↦ ⟨(PUnit.unit, y), hmem y⟩
        invFun := fun p ↦ ⟨p.1.2, by
          have : p.1.2 ∈ F.supp p.1.1 := p.2
          rw [Subsingleton.elim p.1.1 PUnit.unit, hF] at this; exact this⟩
        left_inv := fun y ↦ rfl
        right_inv := fun p ↦ by
          apply Subtype.ext
          exact Prod.ext (Subsingleton.elim _ _) rfl }
    have hc : ∀ (r : Setoid F.total), Setoid.comap e r = (Setoid.congrEquiv e.symm) r :=
      fun r ↦ rfl
    have h₁ : meshSetoid Z F = Setoid.comap e (Setoid.ker (MeshJoin.τ₁ F)) := by
      ext x y
      simp only [Setoid.comap_rel, Setoid.ker_def, MeshJoin.τ₁, MeshFamily.lab]
      exact ⟨fun h ↦ Prod.ext rfl h, fun h ↦ congrArg Prod.snd h⟩
    have h₂ : meshSetoid Z F' = Setoid.comap e (Setoid.ker (MeshJoin.τ₂ F F')) := by
      ext x y
      simp only [Setoid.comap_rel, Setoid.ker_def, MeshJoin.τ₂, MeshFamily.lab]
      exact ⟨fun h ↦ Prod.ext rfl h, fun h ↦ congrArg Prod.snd h⟩
    have h₃ : meshSetoid Z J'.toPoint = Setoid.comap e (Setoid.ker (MeshJoin.T F F')) := by
      ext x y
      simp only [Setoid.comap_rel, Setoid.ker_def]
      rw [MeshJoin.T_eq_iff_family hs]
      change J'.height _ _ = J'.height _ _ ↔ J'.lab _ = J'.lab _
      exact ⟨fun h ↦ Prod.ext (by simp [MeshFamily.lab]) h, fun h ↦ congrArg Prod.snd h⟩
    rw [h₁, h₂, h₃, MeshJoin.T, ker_join, hc, hc, hc, OrderIso.map_sup]

/-- **Coarsest refining 1-meshes** (DD Thm 5.2.23 for `n = 1`, with Def 5.2.22): if a
stratification `f` of `Z ⊆ ℝ` has a refining 1-mesh, it has a unique coarsest one, and every
other refining 1-mesh has strictly more strata. -/
theorem exists_coarsest_mesh1 {I : Type*} (f : Z → I) (hne : (refiningMeshes Z f).Nonempty) :
    ∃ m, IsCoarsest (refiningMeshes Z f) m ∧ ∀ b ∈ refiningMeshes Z f, b ≠ m →
      Nat.card (Quotient m) < Nat.card (Quotient b) := by
  refine exists_isCoarsest_setoid ?_ ?_ hne
  · rintro r ⟨F, -, rfl, -⟩
    exact finite_meshSetoid F
  · rintro r ⟨F, hF, rfl, hr⟩ s ⟨F', hF', rfl, hs⟩
    obtain ⟨J, hJ, he⟩ := meshSetoid_sup hF hF'
    exact ⟨J, hJ, he, sup_le hr hs⟩

end Mesh1

end FCT.Mesh
