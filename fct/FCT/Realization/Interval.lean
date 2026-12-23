module

public import FCT.Realization.EntranceTruss

/-!
# Realization of 1-trusses over the point

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Constr 4.103 and 4.115 (classifying
meshes, here for one stage over the point), Def 4.7 (1-meshes), Obs 4.121 (geometric
realization is inverse to `ETrs`) at `n = 1` on objects; `docs/ReferenceResults.md` rows DD6 and DD8.

Over the point every family of 1-meshes is a 1-mesh bundle (`MeshFamily.isBundle_pointStrat`),
and its entrance path 1-truss is defined for every end type (`MeshFamily.entrBundleDisc`).

* **`FCT.Mesh.realizeCoord n d`**: the 1-mesh realizing the coordinate 1-truss `𝕋(n, d)`.  The
  `i`-th singular element is the cut `2 i + 1`; the lower end is closed at `1` when the first
  element is singular and open at `0` otherwise; the upper end likewise.  This is the realization
  of a general (not necessarily closed) 1-truss over the point; DD obtain it by compactifying,
  realizing and restricting, which over the point gives the same mesh.
* **`FCT.Mesh.realizeCoord_iso`**: the entrance path 1-truss of the realization is `𝕋(n, d)`, and
  **`FCT.Mesh.realize_iso`**: for every 1-truss `X`, the entrance path 1-truss of `realize X` is
  isomorphic to `X` (`ETrs (CMsh X) ≅ X` at `n = 1`).
* Checks: **`Tests.supp_realize_open`**: the lone open regular element realizes to the open interval
  `(0, 1)`, an open 1-mesh with no cuts.  `Tests.supp_realize_point`: the lone singular element
  realizes to a point.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

namespace FCT.Mesh

/-! ### Families over the point -/

namespace MeshFamily

variable (F : MeshFamily pointStrat.{0, 0})

/-- The entrance path poset of the point is a point. -/
lemma fpos_pointStrat_subsingleton (x y : FPos pointStrat.{0, 0}) : x = y :=
  Subtype.ext (Subsingleton.elim _ _)

/-- **Every family of 1-meshes over the point is a 1-mesh bundle.** -/
theorem isBundle_pointStrat : F.IsBundle := by
  refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, ?_⟩
  intro r s _ p _ hsing
  refine ⟨F.tot p, ⟨Subsingleton.elim _ _, .refl, hsing⟩, fun v hv hpv ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := hsing
  obtain ⟨h₁, h₂⟩ := F.fibRel_of_entr isEntrAntisymm_pointStrat hpv
    (by rw [Subsingleton.elim v.1 (F.tot p).1]; exact .refl)
  unfold FibRel at h₂
  exact Prod.ext h₁ (by omega)

/-- The entrance path 1-truss bundle of a family over the point. -/
def entrBundlePt : Truss.Bundle (FPos pointStrat.{0, 0}) (FPos F.tot) :=
  F.entrBundleDisc fun x y _ ↦ fpos_pointStrat_subsingleton x y

/-- The point of the entrance path poset of the point. -/
def ptPos : FPos pointStrat.{0, 0} := ⟨PUnit.unit, ⟨PUnit.unit, rfl⟩⟩

end MeshFamily

/-- `ETrs` of a 1-mesh over the point, of any end type: a 1-truss over the point. -/
def ETrs₁ (F : MeshFamily pointStrat.{0, 0}) :
    Truss.Tower 1 (PartOrd.of (FPos pointStrat.{0, 0})) :=
  Tower.ofBundle (B := PartOrd.of (FPos pointStrat.{0, 0})) (E := PartOrd.of (FPos F.tot))
    F.entrBundlePt

/-! ### The realization of a coordinate 1-truss -/

section Coord

variable (n : ℕ) [NeZero n] (d : Fin 2)

/-- The number of singular elements of `𝕋(n, d)`. -/
def nsing : ℕ := (n + 1 - d.val) / 2

/-- The last element of `𝕋(n, d)` is singular. -/
def HiSing : Prop := (d.val + (n - 1)) % 2 = 0

instance : Decidable (HiSing n d) := inferInstanceAs (Decidable (_ = _))

lemma one_le_nsing_of_lo (h : d = 0) : 1 ≤ nsing n d := by
  have := NeZero.pos n; subst h; simp [nsing]; omega

lemma one_le_nsing_of_hi (h : HiSing n d) : 1 ≤ nsing n d := by
  have := NeZero.pos n; have := d.isLt; unfold HiSing at h; unfold nsing; omega

/-- **The realization of `𝕋(n, d)`** as a 1-mesh over the point: cuts at the odd numbers
`1, 3, …, 2 nsing - 1`, closed ends at the extreme cuts when the extreme elements are singular,
and open ends `0` and `2 nsing + 1` otherwise. -/
def realizeCoord : MeshFamily pointStrat.{0, 0} where
  lo _ := if d = 0 then 1 else 0
  hi _ := if HiSing n d then 2 * (nsing n d : ℝ) - 1 else 2 * (nsing n d : ℝ) + 1
  loClosed _ := d = 0
  hiClosed _ := HiSing n d
  ncut _ := nsing n d
  cut _ i _ := 2 * (i : ℝ) + 1
  lo_le_hi _ := by
    split_ifs with h₁ h₂ h₂
    · have : (1 : ℝ) ≤ nsing n d := by exact_mod_cast one_le_nsing_of_hi n d h₂
      linarith
    · have : (0 : ℝ) ≤ nsing n d := by positivity
      linarith
    · have : (1 : ℝ) ≤ nsing n d := by exact_mod_cast one_le_nsing_of_hi n d h₂
      linarith
    · have : (0 : ℝ) ≤ nsing n d := by positivity
      linarith
  closed_of_eq _ h := by
    split_ifs at h with h₁ h₂ h₂
    · exact ⟨h₁, h₂⟩
    · have : (1 : ℝ) ≤ nsing n d := by exact_mod_cast one_le_nsing_of_lo n d h₁
      linarith
    · have : (1 : ℝ) ≤ nsing n d := by exact_mod_cast one_le_nsing_of_hi n d h₂
      linarith
    · have : (0 : ℝ) ≤ nsing n d := by positivity
      linarith
  cut_lt _ i j hij _ := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  cut_mem _ i hi := by
    have hi' : (i : ℝ) + 1 ≤ nsing n d := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ i := by positivity
    refine ⟨?_, ?_⟩
    · split_ifs with h₁
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact Or.inr ⟨h₁, by simp⟩
        · have : (1 : ℝ) ≤ i := by exact_mod_cast hpos
          exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · split_ifs with h₂
      · rcases Nat.lt_or_ge (i + 1) (nsing n d) with h | h
        · have : (i : ℝ) + 2 ≤ nsing n d := by exact_mod_cast h
          exact Or.inl (by linarith)
        · have : (i : ℝ) + 1 = nsing n d := by exact_mod_cast (by omega : i + 1 = nsing n d)
          exact Or.inr ⟨h₂, by linarith⟩
      · exact Or.inl (by linarith)
  lo_cut _ h := ⟨one_le_nsing_of_lo n d h, by simp [h]⟩
  hi_cut _ h := by
    have h1 := one_le_nsing_of_hi n d h
    refine ⟨h1, ?_⟩
    simp only [h, ite_true]
    push_cast [h1]
    ring
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

/-- The least height of the realization: `1 - d`. -/
lemma minH_realizeCoord (s : PUnit) : (realizeCoord n d).minH s = 1 - d.val := by
  have := d.isLt
  by_cases h : d = 0
  · simp [MeshFamily.minH, realizeCoord, h]
  · have : d.val = 1 := by omega
    simp [MeshFamily.minH, realizeCoord, h, this]

/-- The heights of the realization run over `n` consecutive numbers. -/
lemma maxH_realizeCoord (s : PUnit) : (realizeCoord n d).maxH s = 1 - d.val + (n - 1) := by
  have := NeZero.pos n
  have := d.isLt
  simp only [MeshFamily.maxH, realizeCoord]
  by_cases h : HiSing n d
  · simp only [h, ite_true]; unfold HiSing at h; unfold nsing; omega
  · simp only [h, ite_false]; unfold HiSing at h; unfold nsing; omega

/-- **The entrance path 1-truss of the realization of `𝕋(n, d)` is `𝕋(n, d)`.** -/
def realizeCoord_iso :
    ((realizeCoord n d).fibStr MeshFamily.ptPos).Iso (Coord.str n d) where
  toOrderIso :=
    { toFun e := ⟨⟨MeshFamily.ht e - (1 - d.val), by
        have := MeshFamily.ht_mem e
        rw [minH_realizeCoord, maxH_realizeCoord] at this
        have := NeZero.pos n
        omega⟩⟩
      invFun c := MeshFamily.Fib.mk MeshFamily.ptPos (k := c.idx.val + (1 - d.val))
        (by rw [minH_realizeCoord]; omega)
        (by rw [maxH_realizeCoord]; have := c.idx.isLt; omega)
      left_inv e := by
        apply MeshFamily.ht_injective
        have := MeshFamily.ht_mem e
        rw [minH_realizeCoord] at this
        simp only [MeshFamily.ht_mk]
        omega
      right_inv c := by
        ext
        simp only [MeshFamily.ht_mk]
        omega
      map_rel_iff' := by
        intro a b
        have ha := MeshFamily.ht_mem a
        have hb := MeshFamily.ht_mem b
        rw [minH_realizeCoord] at ha hb
        have := d.isLt
        simp only [Equiv.coe_fn_mk, Coord.le_def, Coord.IsReg, Coord.Adj, MeshFamily.Fib.le_iff,
          MeshFamily.FibRel, Coord.ext_iff, Fin.ext_iff]
        omega }
  frame_iff a b := by
    have ha := MeshFamily.ht_mem a
    have hb := MeshFamily.ht_mem b
    rw [minH_realizeCoord] at ha hb
    rw [Coord.str_fLE]
    change _ ↔ MeshFamily.ht a ≤ MeshFamily.ht b
    simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    omega
  dim_eq a := by
    have ha := MeshFamily.ht_mem a
    rw [minH_realizeCoord] at ha
    have := d.isLt
    simp only [Coord.str_dim, Coord.dim, MeshFamily.fibStr_dim, RelIso.coe_fn_mk,
      Equiv.coe_fn_mk]
    split_ifs with h <;> ext <;> simp <;> omega

end Coord

/-! ### The realization of a 1-truss -/

section Truss

variable {T : Type} [PartialOrder T] (X : OneTrussStr T)

instance : NeZero X.card := ⟨X.card_pos.ne'⟩

/-- **The classifying mesh of a 1-truss over the point** (`CMsh` at `n = 1`). -/
def realize : MeshFamily pointStrat.{0, 0} := realizeCoord X.card X.initDim

/-- **`ETrs (CMsh X) ≅ X` for 1-trusses over the point**, of every end type. -/
def realize_iso : ((realize X).fibStr MeshFamily.ptPos).Iso X :=
  (realizeCoord_iso X.card X.initDim).trans X.classify.symm

end Truss

/-! ### Checks -/

namespace Tests

/-- **A lone open regular element realizes to an open interval**: the realization of the trivial
open 1-truss `𝕋(1, 1)` has support `(0, 1)` and no cuts. -/
theorem supp_realize_open (b : PUnit) :
    (realizeCoord 1 1).supp b = Ioo 0 1 ∧ (realizeCoord 1 1).ncut (pointStrat b) = 0 := by
  have h : ¬ HiSing 1 1 := by decide
  refine ⟨?_, by simp [realizeCoord, nsing]⟩
  ext y
  simp [MeshFamily.supp, realizeCoord, h, nsing]

/-- The realization of the lone open regular element is an open 1-mesh bundle. -/
theorem isOpenBundle_realize_open : (realizeCoord 1 1).IsOpenBundle :=
  ⟨MeshFamily.isBundle_pointStrat _, fun _ ↦ ⟨by simp [realizeCoord], show ¬ HiSing 1 1 by decide⟩⟩

/-- The lone singular element realizes to a point. -/
theorem supp_realize_point (b : PUnit) : (realizeCoord 1 0).supp b = {1} := by
  have h : HiSing 1 0 := by decide
  ext y
  simp only [MeshFamily.supp, realizeCoord, h, ite_true, nsing, mem_ofPred_eq, mem_singleton_iff]
  norm_num
  constructor
  · rintro ⟨h₁ | h₁, h₂ | h₂⟩ <;> linarith
  · rintro rfl; norm_num

/-- The closed 1-truss with three elements realizes to a closed 1-mesh bundle: `[1, 3]` cut at
both ends. -/
theorem isClosedBundle_realize_three : (realizeCoord 3 0).IsClosedBundle :=
  ⟨MeshFamily.isBundle_pointStrat _, fun _ ↦ ⟨rfl, show HiSing 3 0 by decide⟩⟩

end Tests

end FCT.Mesh
