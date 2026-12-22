module

public import FCT.Tangle.TorusSlabModel
public import FCT.Geometry.ApexCertificate
public import FCT.Geometry.IntCertificate

/-!
# Standard links at the apices of the torus pieces, from integer certificates (Wei's thesis Ex 4.33)

The link tests of Wei's Prop 3.28 at the critical cells of the torus pieces, checked by `decide`
on the cell models (`FCT.Truss.TotalModel`, TT `TorusCriticalTests.lean`; statements only).

* **`TotalModel.standardSpherePair_of_intCert`**: the hypotheses of
  `STower.standardSpherePair_of_isRayCert_orderIso`, all in decidable form on a model `Tab N T`.
  Chains are covered by triples under a rank (`forall_chain_cover_of_triples`), and the ray
  certificate and the marks are integer data (`FCT.Geometry.isRayCert_of_int`,
  `mem_coordinatePlane_of_int`, `exists_form_of_int`).
* **The `(1, 0)` link pair** of the once-marked interval at its marked point
  (`Torus.standardSpherePair_mi_one`).
* **The `(2, 1)` link pair** of the cup at its apex (`Torus.standardSpherePair_cup`): an octagon
  around the apex, the two strands on the horizontal axis.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry FCT.Truss.STower.Completion

namespace FCT.Truss

namespace TotalModel

variable {B : PartOrd.{0}} [Finite B] [Subsingleton B] [Nonempty B] {n : ℕ} {F : PartOrd.{0}}

/-- **Standard links from integer certificates on a model.**  Let `t` be a cell of total
dimension `0` of a fibrewise open tower over a point, sitting at `p` in a model `Tab N T` of the
top.  Suppose a rank `ρ` strictly increases along the lower link of `p` and stays below three,
every weakly increasing triple of the lower link lies in one facet `Fc i`, the facets are chains
of the lower link, and the facets, the integer vectors `u`, duals `d`, normals `nrm` and heights
`c` form a convex-position certificate.  Suppose the marked cells (`mk`) of each facet have
vectors in `ℤˢ`, and each facet has an integer form `ℓ i` vanishing on `ℤˢ` and positive at its
unmarked cells, and `mk` reads the labelling `L`.  Then the lower link of `t` with its marked
cells is a standard
`(n, s)` sphere pair. -/
theorem standardSpherePair_of_intCert (A : STower B n F) (hA : A.IsFibOpen) {t : F}
    (ht : totalDim (A.dimSig t) = 0) {N : ℕ} {T : ℕ → ℕ → Bool} (M : TotalModel F N T)
    [Tab.IsPoset N T] (p : Tab N T) (hp : M.orderIso t = p) {K : ℕ} [NeZero K]
    (Fc : Fin K → Finset (Tab N T)) (u : Tab N T → Fin n → ℤ) (ρ : Tab N T → ℕ)
    (hρ : ∀ a b : Tab N T, a < p → b < p → a < b → ρ a < ρ b) (hρ3 : ∀ a : Tab N T, a < p → ρ a < 3)
    (h3 : ∀ a b c : Tab N T, a < p → b < p → c < p → a ≤ b → b ≤ c →
      ∃ i, a ∈ Fc i ∧ b ∈ Fc i ∧ c ∈ Fc i)
    (hFc : ∀ i, ∀ a ∈ Fc i, a < p) (hch : ∀ i, ∀ a ∈ Fc i, ∀ b ∈ Fc i, a ≤ b ∨ b ≤ a)
    (S : Finset (Tab N T)) (hFS : ∀ i, Fc i ⊆ S) (d : Fin K → Tab N T → Fin n → ℤ)
    (hd : ∀ i, ∀ v ∈ Fc i, ∀ w ∈ Fc i, (idot (d i v) (u w) = 0 ↔ w ≠ v))
    (nrm : Fin K → Fin n → ℤ) (c : Fin K → ℤ) (hc : ∀ i, 0 < c i)
    (heq : ∀ i, ∀ v ∈ Fc i, idot (nrm i) (u v) = c i)
    (hlt : ∀ i, ∀ v ∈ S, v ∉ Fc i → idot (nrm i) (u v) < c i)
    (L : F ⥤ Bool) (mk : Tab N T → Bool) (hMe : ∀ a, L.obj a = mk (M.orderIso a)) (s : ℕ)
    (hM : ∀ i, ∀ v ∈ Fc i, mk v = true → ∀ k : Fin n, s ≤ k.val → u v k = 0)
    (ℓ : Fin K → Fin n → ℤ) (hℓ0 : ∀ i (k : Fin n), k.val < s → ℓ i k = 0)
    (hℓ : ∀ i, ∀ v ∈ Fc i, mk v = false → 0 < idot (ℓ i) (u v)) :
    StandardSpherePair (spanned (Iio t)) (spanned (marked L ∩ Iio t)) n s := by
  classical
  subst hp
  refine STower.standardSpherePair_of_isRayCert_orderIso A hA ht M.orderIso
    (fun v => realVec (u v)) Fc ?_ (fun i => ⟨fun a ha => hFc i a ha, fun a ha b hb _ =>
      hch i a ha b hb⟩) (isRayCert_of_int u Fc S hFS d hd nrm c hc heq hlt)
    (MY := {v | mk v = true}) (fun a => by simp only [marked, Set.mem_ofPred_eq, hMe a]) s
    (fun i v hv hvM => mem_coordinatePlane_of_int _
      (hM i v hv hvM)) fun i => ?_
  · exact forall_chain_cover_of_triples ρ (fun a ha b hb hab => hρ a b ha hb hab)
      (fun a ha => hρ3 a ha) fun a ha b hb c hc' hab hbc => h3 a b c ha hb hc' hab hbc
  · obtain ⟨L, hL0, hLpos⟩ := exists_form_of_int (ℓ i) (hℓ0 i)
      (fun v => v ∈ Fc i ∧ mk v = false) u fun v hv => hℓ i v hv.1 hv.2
    exact ⟨L, hL0, fun v hv hvM => hLpos v ⟨hv, by simpa using hvM⟩⟩

/-- A model with its size rewritten. -/
def castN {P : Type*} [PartialOrder P] {N N' : ℕ} {T : ℕ → ℕ → Bool} (M : TotalModel P N T)
    (h : N = N') : TotalModel P N' T where
  equiv := M.equiv.trans (finCongr h)
  le_iff p q := M.le_iff p q

end TotalModel

noncomputable section

namespace Torus

open Coord Zig LSTower TotalModel

instance : Finite (pointPoset.{0} : Type) := inferInstanceAs (Finite PUnit.{1})
instance : Nonempty (pointPoset.{0} : Type) := inferInstanceAs (Nonempty PUnit.{1})

/-- A finset of a model, from a Boolean membership table. -/
def tabSet {N : ℕ} {T : ℕ → ℕ → Bool} (f : ℕ → Bool) : Finset (Tab N T) :=
  Finset.univ.filter fun a => f a.val = true

/-- An integer vector of a model, from a list table. -/
def tabVec {N n : ℕ} {T : ℕ → ℕ → Bool} (l : List (List ℤ)) (a : Tab N T) (k : Fin n) : ℤ :=
  (l.getD a.val []).getD k.val 0

/-! ### The once-marked interval at its marked point -/

/-- The model of `mi 1` on three positions. -/
abbrev miOneModel : TotalModel (miTower 1).top 3 (miTab 1) := (miModel 1).castN (by decide)

instance : Tab.IsPoset 3 (miTab 1) := miOneModel.isPoset

/-- The facets of the link of the marked point of `mi 1`: its two regular positions. -/
def miFacet (i : Fin 2) : Finset (Tab 3 (miTab 1)) := tabSet fun a => a == 2 * i.val

/-- **The `(1, 0)` link pair at the marked point of the once-marked interval.** -/
theorem standardSpherePair_mi_one :
    StandardSpherePair (spanned (Iio (⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩ : (miTower 1).top)))
      (spanned (marked (miTower 1).label ∩ Iio (⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩ : (miTower 1).top)))
      1 0 := by
  refine standardSpherePair_of_intCert (miTower 1).tower
    (isFibOpen_unLast (A := ((⟨pointPoset.{0}, .base, (Functor.const _).obj (markedInterval 1)⟩ :
      LSTower pointPoset.{0} 0 (Cat.of (Ends (C := Cat.of Bool) false false))).mapLabel
        (Ends.forget false false))) trivial) (by decide +kernel) miOneModel
    (Tab.mk ⟨1, by decide⟩) rfl miFacet (tabVec [[-1], [0], [1]]) (fun _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (tabSet fun a => a != 1)
    (by decide) (fun _ => tabVec [[-1], [0], [1]]) (by decide) (fun i _ => if i = 0 then -1 else 1)
    (fun _ => 1) (by decide) (by decide) (by decide)
    (miTower 1).label (fun a => a.val % 2 == 1) ?_ 0 (by decide) (fun i _ => if i = 0 then -1 else 1) (by decide)
    (by decide)
  rintro ⟨⟨⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  decide +kernel

/-! ### The cup at its apex -/

/-- The cup in the form of its planar tower. -/
abbrev cupTower : LSTower pointPoset.{0} 2 Bool :=
  planarTower (C := Cat.of Bool) (s' := false) (t' := false) (s := mi 0) (t := mi 2) cupPiece

/-- The model of the cup on nine positions. -/
abbrev cupModel9 : TotalModel cupTower.top 9 (planarTab 1 (coneLen 0 1 2) coneSigma) :=
  cupModel.castN (by decide)

instance : Tab.IsPoset 9 (planarTab 1 (coneLen 0 1 2) coneSigma) := cupModel9.isPoset

/-- The apex of the cup: the critical time, the marked point of `mi 1`. -/
abbrev cupApex : cupTower.top :=
  ⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.sing (0 : Fin 1) : Open 1)⟩

/-- The eight edges of the link of the cup apex, as pairs of flat positions. -/
def cupEdges : List (ℕ × ℕ) := [(0, 1), (0, 3), (4, 1), (4, 5), (6, 5), (6, 7), (8, 3), (8, 7)]

/-- The facets of the cup link. -/
def cupFacet (i : Fin 8) : Finset (Tab 9 (planarTab 1 (coneLen 0 1 2) coneSigma)) :=
  tabSet fun a => a == (cupEdges.getD i.val (0, 0)).1 || a == (cupEdges.getD i.val (0, 0)).2

/-- The vectors of the cup link: an octagon, the strands at `(±10, 0)`. -/
def cupVecs : List (List ℤ) :=
  [[0, -10], [-5, -9], [0, 0], [5, -9], [-9, -5], [-10, 0], [0, 10], [10, 0], [9, -5]]

/-- The duals of the vectors of an edge: the vector of the other end, turned by a right angle. -/
def cupDual (i : Fin 8) (a : Tab 9 (planarTab 1 (coneLen 0 1 2) coneSigma)) (k : Fin 2) : ℤ :=
  let e := cupEdges.getD i.val (0, 0)
  let w := if a.val = e.1 then e.2 else e.1
  let x := cupVecs.getD w []
  if k.val = 0 then -(x.getD 1 0) else x.getD 0 0

/-- The outer normals of the edges of the octagon. -/
def cupNormals : List (List ℤ) :=
  [[-1, -5], [1, -5], [-4, -4], [-5, -1], [-10, 10], [10, 10], [4, -4], [5, -1]]

/-- The heights of the edges of the octagon. -/
def cupHeights : List ℤ := [50, 50, 56, 50, 100, 100, 56, 50]

/-- The sides of the strands: the edges of the middle region lie above the axis. -/
def cupSides : List ℤ := [-1, -1, -1, -1, 1, 1, -1, -1]

/-- The rank of a cell of the cup: its number of singular coordinates. -/
def cupRank (a : Tab 9 (planarTab 1 (coneLen 0 1 2) coneSigma)) : ℕ :=
  if a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 then 1 else 0

/-- **The `(2, 1)` link pair at the apex of the cup.** -/
theorem standardSpherePair_cup :
    StandardSpherePair (spanned (Iio cupApex)) (spanned (marked cupTower.label ∩ Iio cupApex))
      2 1 := by
  refine standardSpherePair_of_intCert cupTower.tower
    (isFibOpen_unLast (isFibOpen_unLast trivial)) (by decide +kernel) cupModel9
    (Tab.mk ⟨2, by decide⟩) rfl cupFacet (tabVec cupVecs) cupRank
    (by decide) (by decide) (by decide) (by decide) (by decide) (tabSet fun a => a != 2)
    (by decide) cupDual (by decide) (fun i k => (cupNormals.getD i.val []).getD k.val 0)
    (fun i => cupHeights.getD i.val 0) (by decide) (by decide) (by decide)
    cupTower.label (fun a => (Flat.dec (TotalModel.widths (coneLen 0 1 2)) 0 a.val 3).2 % 2 == 1) ?_ 1
    (by decide) (fun i k => if k.val = 0 then 0 else cupSides.getD i.val 0) (by decide)
    (by decide)
  rintro ⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert i
  decide +kernel

end Torus

end

end FCT.Truss
