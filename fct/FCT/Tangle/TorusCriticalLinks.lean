module

public import FCT.Tangle.TorusLinks

/-!
# Standard links at the apices of the critical torus pieces (Wei's thesis Ex 4.33)

The `(3, 2)` link pairs of Wei's Prop 3.28 at the apices of the birth, the death and the two
saddles of the torus movie, from integer certificates checked by `decide` on the slab models
(`FCT.Tangle.TorusSlabModel`).

* **`TotalModel.standardSpherePair_of_boolCert`**: `standardSpherePair_of_intCert` with the
  facets given by a Boolean membership table and every hypothesis stated with nested, pruned
  quantifiers, so that `decide` stays cheap on tables of thirty-odd cells.
* The certificates.  Each lower link is a simplicial `2`-sphere, and its marked cells form a
  cycle that cuts it into two disks.  The cycle goes on a convex polygon in the plane `x₂ = 0`;
  each disk is a Tutte embedding into that polygon, lifted to a strictly convex cap (one up, one
  down) by rational heights from a linear program, so that the link is the boundary of a convex
  polytope around the origin.  The duals are cross products, the normals reduced ones.
* **`Torus.standardSpherePair_birth`**, `_death`, `_split` and `_merge`.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry FCT.Truss.STower.Completion

namespace FCT.Truss

namespace TotalModel

variable {B : PartOrd.{0}} [Finite B] [Subsingleton B] [Nonempty B] {n : ℕ} {F : PartOrd.{0}}

/-- **Standard links from a Boolean certificate on a model.**  The hypotheses of
`standardSpherePair_of_intCert`, with the facets read off a membership table `inF` and with
nested quantifiers, so that `decide` checks only the triples that are chains. -/
theorem standardSpherePair_of_boolCert (A : STower B n F) (hA : A.IsFibOpen) {t : F}
    (ht : totalDim (A.dimSig t) = 0) {N : ℕ} {T : ℕ → ℕ → Bool} (M : TotalModel F N T)
    [Tab.IsPoset N T] (p : Tab N T) (hp : M.orderIso t = p) {K : ℕ} [NeZero K]
    (inF : Fin K → Tab N T → Bool) (u : Tab N T → Fin n → ℤ) (ρ : Tab N T → ℕ)
    (hρ : ∀ a : Tab N T, a < p → ∀ b : Tab N T, b < p → a < b → ρ a < ρ b)
    (hρ3 : ∀ a : Tab N T, a < p → ρ a < 3)
    (h3 : ∀ a : Tab N T, a < p → ∀ b : Tab N T, b < p → a ≤ b → ∀ c : Tab N T, c < p → b ≤ c →
      ∃ i, inF i a = true ∧ inF i b = true ∧ inF i c = true)
    (hFc : ∀ i a, inF i a = true → a < p)
    (hch : ∀ i a, inF i a = true → ∀ b, inF i b = true → a ≤ b ∨ b ≤ a)
    (d : Fin K → Tab N T → Fin n → ℤ)
    (hd : ∀ i v, inF i v = true → ∀ w, inF i w = true → (idot (d i v) (u w) = 0 ↔ w ≠ v))
    (nrm : Fin K → Fin n → ℤ) (c : Fin K → ℤ) (hc : ∀ i, 0 < c i)
    (heq : ∀ i v, inF i v = true → idot (nrm i) (u v) = c i)
    (hlt : ∀ i v, v < p → inF i v = false → idot (nrm i) (u v) < c i)
    (L : F ⥤ Bool) (mk : Tab N T → Bool) (hMe : ∀ a, L.obj a = mk (M.orderIso a)) (s : ℕ)
    (hM : ∀ i v, inF i v = true → mk v = true → ∀ k : Fin n, s ≤ k.val → u v k = 0)
    (ℓ : Fin K → Fin n → ℤ) (hℓ0 : ∀ i (k : Fin n), k.val < s → ℓ i k = 0)
    (hℓ : ∀ i v, inF i v = true → mk v = false → 0 < idot (ℓ i) (u v)) :
    StandardSpherePair (spanned (Iio t)) (spanned (marked L ∩ Iio t)) n s := by
  classical
  have hmem : ∀ i a, a ∈ Finset.univ.filter (fun a => inF i a = true) ↔ inF i a = true := by
    simp
  refine standardSpherePair_of_intCert A hA ht M p hp (fun i => Finset.univ.filter
      (fun a => inF i a = true)) u ρ (fun a b ha hb hab => hρ a ha b hb hab) hρ3
    (fun a b c ha hb hc hab hbc => by
      obtain ⟨i, h1, h2, h3⟩ := h3 a ha b hb hab c hc hbc
      exact ⟨i, (hmem i a).2 h1, (hmem i b).2 h2, (hmem i c).2 h3⟩)
    (fun i a ha => hFc i a ((hmem i a).1 ha))
    (fun i a ha b hb => hch i a ((hmem i a).1 ha) b ((hmem i b).1 hb))
    (Finset.univ.filter (· < p)) (fun i a ha => by simpa using hFc i a ((hmem i a).1 ha)) d
    (fun i v hv w hw => hd i v ((hmem i v).1 hv) w ((hmem i w).1 hw)) nrm c hc
    (fun i v hv => heq i v ((hmem i v).1 hv))
    (fun i v hv hvi => hlt i v (by simpa using hv) (by simpa using hvi)) L mk hMe s
    (fun i v hv => hM i v ((hmem i v).1 hv)) ℓ hℓ0 (fun i v hv => hℓ i v ((hmem i v).1 hv))

end TotalModel

noncomputable section

namespace Torus

open Coord Zig LSTower TotalModel

/-- The cross product of integer vectors. -/
def cross3 (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Membership in the `i`-th triple of a list of triples. -/
def triMem (l : List (ℕ × ℕ × ℕ)) (i a : ℕ) : Bool :=
  let e := l.getD i (0, 0, 0)
  a == e.1 || a == e.2.1 || a == e.2.2

/-- The dual of a vertex of a triangle: the cross product of the vectors of the other two
vertices, in cyclic order. -/
def triDual (l : List (ℕ × ℕ × ℕ)) (vs : List (List ℤ)) (i a : ℕ) : Fin 3 → ℤ :=
  let e := l.getD i (0, 0, 0)
  let v (x : ℕ) : Fin 3 → ℤ := fun k => (vs.getD x []).getD k.val 0
  if a = e.1 then cross3 (v e.2.1) (v e.2.2)
  else if a = e.2.1 then cross3 (v e.2.2) (v e.1) else cross3 (v e.1) (v e.2.1)

/-! ### The birth -/

/-- The vectors of the cells of the lower link (the apex at the origin): the marked cycle on a
polygon in `x₂ = 0`, the two disks as convex caps above and below it. -/
def birthVecs : List (List ℤ) :=
  [[0, 0, 41], [1, 0, 39], [0, 1, 40], [0, 0, 0], [0, -1, 40], [-1, 0, 39], [4, 0, 31], [5, 1, 26],
   [15, 0, 0], [5, -1, 26], [0, 3, 35], [0, 15, 0], [0, 0, -1], [0, -15, 0], [0, -3, 35],
   [-5, 1, 26], [-15, 0, 0], [-5, -1, 26], [-4, 0, 31]]

/-- The triangles of the lower link, as triples of flat positions. -/
def birthFacets : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 4), (0, 5, 2), (0, 5, 4), (6, 1, 2), (6, 1, 4), (6, 7, 2), (6, 7, 8),
   (6, 9, 4), (6, 9, 8), (10, 7, 2), (10, 7, 8), (10, 11, 8), (10, 11, 16), (10, 15, 2),
   (10, 15, 16), (12, 11, 8), (12, 11, 16), (12, 13, 8), (12, 13, 16), (14, 9, 4), (14, 9, 8),
   (14, 13, 8), (14, 13, 16), (14, 17, 4), (14, 17, 16), (18, 5, 2), (18, 5, 4), (18, 15, 2),
   (18, 15, 16), (18, 17, 4), (18, 17, 16)]

/-- The outer normals of the triangles. -/
def birthNormals : List (List ℤ) :=
  [[2, 1, 1], [2, -1, 1], [-2, 1, 1], [-2, -1, 1], [8, 5, 3], [8, -5, 3], [14, 11, 5], [31, 24, 11],
   [14, -11, 5], [31, -24, 11], [28, 25, 10], [43, 40, 15], [35, 35, 12], [-35, 35, 12],
   [-28, 25, 10], [-43, 40, 15], [1, 1, -15], [-1, 1, -15], [1, -1, -15], [-1, -1, -15],
   [28, -25, 10], [43, -40, 15], [35, -35, 12], [-35, -35, 12], [-28, -25, 10], [-43, -40, 15],
   [-8, 5, 3], [-8, -5, 3], [-14, 11, 5], [-31, 24, 11], [-14, -11, 5], [-31, -24, 11]]

/-- The heights of the triangles: the values of their normals on their vertices. -/
def birthHeights : List ℤ :=
  [41, 41, 41, 41, 125, 125, 211, 465, 211, 465, 425, 645, 525, 525, 425, 645, 15, 15, 15, 15, 425,
   645, 525, 525, 425, 645, 125, 125, 211, 465, 211, 465]

/-- The side of the plane `x₂ = 0` on which each triangle lies. -/
def birthSides : List ℤ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1]

/-- The rank of a cell: its number of singular coordinates. -/
def birthRanks : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 0]

/-- The marked cells: odd positions in the marked interval. -/
def birthMarks : List Bool :=
  [false, false, false, true, false, false, false, false, true, false, false, true, false, true,
   false, false, true, false, false]

/-- The apex of the birth. -/
abbrev birthApex : (slabTower birthDiagram).top :=
  ⟨⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.sing (0 : Fin 1) : Open 1)⟩,
    (Open.sing (0 : Fin 1) : Open 1)⟩

instance : Tab.IsPoset 19 birthTab := birthModel.isPoset

/-- **The `(3, 2)` link pair at the apex of the birth.** -/
theorem standardSpherePair_birth :
    StandardSpherePair (spanned (Iio birthApex))
      (spanned (marked (slabTower birthDiagram).label ∩ Iio birthApex)) 3 2 := by
  refine standardSpherePair_of_boolCert (K := 32) (slabTower birthDiagram).tower
    (Boundary.isFibOpen_tower (slabBoundary _ _) birthDiagram) (by decide +kernel) birthModel
    (Tab.mk ⟨3, by decide⟩) rfl (fun i a => triMem birthFacets i.val a.val) (tabVec birthVecs)
    (fun a => birthRanks.getD a.val 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun i a => triDual birthFacets birthVecs i.val a.val) (by decide)
    (fun i k => (birthNormals.getD i.val []).getD k.val 0)
    (fun i => birthHeights.getD i.val 0) (by decide) (by decide) (by decide)
    (slabTower birthDiagram).label (fun a => birthMarks.getD a.val false) ?_ 2 (by decide)
    (fun i k => if k.val = 2 then birthSides.getD i.val 0 else 0) (by decide) (by decide)
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-! ### The death -/

/-- The vectors of the cells of the lower link (the apex at the origin): the marked cycle on a
polygon in `x₂ = 0`, the two disks as convex caps above and below it. -/
def deathVecs : List (List ℤ) :=
  [[4, 0, 31], [5, 1, 26], [15, 0, 0], [5, -1, 26], [0, 3, 35], [0, 15, 0], [0, 0, -1], [0, -15, 0],
   [0, -3, 35], [-5, 1, 26], [-15, 0, 0], [-5, -1, 26], [-4, 0, 31], [1, 0, 39], [0, 1, 40],
   [0, 0, 0], [0, -1, 40], [-1, 0, 39], [0, 0, 41]]

/-- The triangles of the lower link, as triples of flat positions. -/
def deathFacets : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 14), (0, 3, 2), (0, 3, 16), (0, 13, 14), (0, 13, 16), (4, 1, 2), (4, 1, 14),
   (4, 5, 2), (4, 5, 10), (4, 9, 10), (4, 9, 14), (6, 5, 2), (6, 5, 10), (6, 7, 2), (6, 7, 10),
   (8, 3, 2), (8, 3, 16), (8, 7, 2), (8, 7, 10), (8, 11, 10), (8, 11, 16), (12, 9, 10), (12, 9, 14),
   (12, 11, 10), (12, 11, 16), (12, 17, 14), (12, 17, 16), (18, 13, 14), (18, 13, 16), (18, 17, 14),
   (18, 17, 16)]

/-- The outer normals of the triangles. -/
def deathNormals : List (List ℤ) :=
  [[31, 24, 11], [14, 11, 5], [31, -24, 11], [14, -11, 5], [8, 5, 3], [8, -5, 3], [43, 40, 15],
   [28, 25, 10], [35, 35, 12], [-35, 35, 12], [-43, 40, 15], [-28, 25, 10], [1, 1, -15],
   [-1, 1, -15], [1, -1, -15], [-1, -1, -15], [43, -40, 15], [28, -25, 10], [35, -35, 12],
   [-35, -35, 12], [-43, -40, 15], [-28, -25, 10], [-31, 24, 11], [-14, 11, 5], [-31, -24, 11],
   [-14, -11, 5], [-8, 5, 3], [-8, -5, 3], [2, 1, 1], [2, -1, 1], [-2, 1, 1], [-2, -1, 1]]

/-- The heights of the triangles: the values of their normals on their vertices. -/
def deathHeights : List ℤ :=
  [465, 211, 465, 211, 125, 125, 645, 425, 525, 525, 645, 425, 15, 15, 15, 15, 645, 425, 525, 525,
   645, 425, 465, 211, 465, 211, 125, 125, 41, 41, 41, 41]

/-- The side of the plane `x₂ = 0` on which each triangle lies. -/
def deathSides : List ℤ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1]

/-- The rank of a cell: its number of singular coordinates. -/
def deathRanks : List ℕ := [0, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0]

/-- The marked cells: odd positions in the marked interval. -/
def deathMarks : List Bool :=
  [false, false, true, false, false, true, false, true, false, false, true, false, false, false,
   false, true, false, false, false]

/-- The apex of the death. -/
abbrev deathApex : (slabTower deathDiagram).top :=
  ⟨⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.sing (0 : Fin 1) : Open 1)⟩,
    (Open.sing (0 : Fin 1) : Open 1)⟩

instance : Tab.IsPoset 19 deathTab := deathModel.isPoset

/-- **The `(3, 2)` link pair at the apex of the death.** -/
theorem standardSpherePair_death :
    StandardSpherePair (spanned (Iio deathApex))
      (spanned (marked (slabTower deathDiagram).label ∩ Iio deathApex)) 3 2 := by
  refine standardSpherePair_of_boolCert (K := 32) (slabTower deathDiagram).tower
    (Boundary.isFibOpen_tower (slabBoundary _ _) deathDiagram) (by decide +kernel) deathModel
    (Tab.mk ⟨15, by decide⟩) rfl (fun i a => triMem deathFacets i.val a.val) (tabVec deathVecs)
    (fun a => deathRanks.getD a.val 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun i a => triDual deathFacets deathVecs i.val a.val) (by decide)
    (fun i k => (deathNormals.getD i.val []).getD k.val 0)
    (fun i => deathHeights.getD i.val 0) (by decide) (by decide) (by decide)
    (slabTower deathDiagram).label (fun a => deathMarks.getD a.val false) ?_ 2 (by decide)
    (fun i k => if k.val = 2 then deathSides.getD i.val 0 else 0) (by decide) (by decide)
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-! ### The split saddle -/

/-- The vectors of the cells of the lower link (the apex at the origin): the marked cycle on a
polygon in `x₂ = 0`, the two disks as convex caps above and below it. -/
def splitVecs : List (List ℤ) :=
  [[6, 0, 17], [8, 0, 0], [0, 0, -7], [-8, 0, 0], [-6, 0, 17], [5, 2, 15], [7, 4, 0], [0, 3, -6],
   [-7, 4, 0], [-5, 2, 15], [3, 0, 29], [0, 0, 0], [-3, 0, 29], [5, -2, 15], [7, -4, 0],
   [0, -3, -6], [-7, -4, 0], [-5, -2, 15], [3, 4, 16], [4, 7, 0], [0, 6, -4], [-4, 7, 0],
   [-3, 4, 16], [2, 3, 21], [0, 8, 0], [-2, 3, 21], [0, 0, 34], [2, -3, 21], [0, -8, 0],
   [-2, -3, 21], [3, -4, 16], [4, -7, 0], [0, -6, -4], [-4, -7, 0], [-3, -4, 16]]

/-- The triangles of the lower link, as triples of flat positions. -/
def splitFacets : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 6), (0, 1, 14), (0, 5, 6), (0, 5, 10), (0, 13, 10), (0, 13, 14), (2, 1, 6), (2, 1, 14),
   (2, 3, 8), (2, 3, 16), (2, 7, 6), (2, 7, 8), (2, 15, 14), (2, 15, 16), (4, 3, 8), (4, 3, 16),
   (4, 9, 8), (4, 9, 12), (4, 17, 12), (4, 17, 16), (18, 5, 6), (18, 5, 10), (18, 19, 6),
   (18, 19, 24), (18, 23, 10), (18, 23, 24), (20, 7, 6), (20, 7, 8), (20, 19, 6), (20, 19, 24),
   (20, 21, 8), (20, 21, 24), (22, 9, 8), (22, 9, 12), (22, 21, 8), (22, 21, 24), (22, 25, 12),
   (22, 25, 24), (26, 23, 10), (26, 23, 24), (26, 25, 12), (26, 25, 24), (26, 27, 10), (26, 27, 28),
   (26, 29, 12), (26, 29, 28), (30, 13, 10), (30, 13, 14), (30, 27, 10), (30, 27, 28), (30, 31, 14),
   (30, 31, 28), (32, 15, 14), (32, 15, 16), (32, 31, 14), (32, 31, 28), (32, 33, 16), (32, 33, 28),
   (34, 17, 12), (34, 17, 16), (34, 29, 12), (34, 29, 28), (34, 33, 16), (34, 33, 28)]

/-- The outer normals of the triangles. -/
def splitNormals : List (List ℤ) :=
  [[68, 17, 8], [68, -17, 8], [26, 19, 6], [4, 3, 1], [4, -3, 1], [26, -19, 6], [28, 7, -32],
   [28, -7, -32], [-28, 7, -32], [-28, -7, -32], [17, 7, -21], [-17, 7, -21], [17, -7, -21],
   [-17, -7, -21], [-68, 17, 8], [-68, -17, 8], [-26, 19, 6], [-4, 3, 1], [-4, -3, 1],
   [-26, -19, 6], [8, 7, 2], [15, 13, 4], [4, 4, 1], [16, 64, 13], [7, 13, 4], [4, 31, 7],
   [16, 14, -21], [-16, 14, -21], [4, 4, -5], [1, 4, -2], [-4, 4, -5], [-1, 4, -2], [-8, 7, 2],
   [-15, 13, 4], [-4, 4, 1], [-16, 64, 13], [-7, 13, 4], [-4, 31, 7], [15, 29, 9], [1, 34, 8],
   [-15, 29, 9], [-1, 34, 8], [15, -29, 9], [1, -34, 8], [-15, -29, 9], [-1, -34, 8], [15, -13, 4],
   [8, -7, 2], [7, -13, 4], [4, -31, 7], [4, -4, 1], [16, -64, 13], [16, -14, -21], [-16, -14, -21],
   [4, -4, -5], [1, -4, -2], [-4, -4, -5], [-1, -4, -2], [-15, -13, 4], [-8, -7, 2], [-7, -13, 4],
   [-4, -31, 7], [-4, -4, 1], [-16, -64, 13]]

/-- The heights of the triangles: the values of their normals on their vertices. -/
def splitHeights : List ℤ :=
  [544, 544, 258, 41, 41, 258, 224, 224, 224, 224, 147, 147, 147, 147, 544, 544, 258, 41, 41, 258,
   84, 161, 44, 512, 137, 248, 168, 168, 44, 32, 44, 32, 84, 161, 44, 512, 137, 248, 306, 272, 306,
   272, 306, 272, 306, 272, 161, 84, 137, 248, 44, 512, 168, 168, 44, 32, 44, 32, 161, 84, 137, 248,
   44, 512]

/-- The side of the plane `x₂ = 0` on which each triangle lies. -/
def splitSides : List ℤ :=
  [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1,
   -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1,
   1, 1, 1, 1, 1, 1]

/-- The rank of a cell: its number of singular coordinates. -/
def splitRanks : List ℕ :=
  [0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1,
   0, 1, 0]

/-- The marked cells: odd positions in the marked interval. -/
def splitMarks : List Bool :=
  [false, true, false, true, false, false, true, false, true, false, false, true, false, false,
   true, false, true, false, false, true, false, true, false, false, true, false, false, false,
   true, false, false, true, false, true, false]

/-- The apex of the split saddle. -/
abbrev splitApex : (slabTower splitCone).top :=
  ⟨⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.sing (0 : Fin 1) : Open 1)⟩,
    (Open.sing (0 : Fin 1) : Open 1)⟩

instance : Tab.IsPoset 35 splitTab := splitModel.isPoset

/-- **The `(3, 2)` link pair at the apex of the split saddle.** -/
theorem standardSpherePair_split :
    StandardSpherePair (spanned (Iio splitApex))
      (spanned (marked (slabTower splitCone).label ∩ Iio splitApex)) 3 2 := by
  refine standardSpherePair_of_boolCert (K := 64) (slabTower splitCone).tower
    (Boundary.isFibOpen_tower (slabBoundary _ _) splitCone) (by decide +kernel) splitModel
    (Tab.mk ⟨11, by decide⟩) rfl (fun i a => triMem splitFacets i.val a.val) (tabVec splitVecs)
    (fun a => splitRanks.getD a.val 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (fun i a => triDual splitFacets splitVecs i.val a.val) (by decide +kernel)
    (fun i k => (splitNormals.getD i.val []).getD k.val 0)
    (fun i => splitHeights.getD i.val 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (slabTower splitCone).label (fun a => splitMarks.getD a.val false) ?_ 2 (by decide +kernel)
    (fun i k => if k.val = 2 then splitSides.getD i.val 0 else 0) (by decide +kernel)
    (by decide +kernel)
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

/-! ### The merge saddle -/

/-- The vectors of the cells of the lower link (the apex at the origin): the marked cycle on a
polygon in `x₂ = 0`, the two disks as convex caps above and below it. -/
def mergeVecs : List (List ℤ) :=
  [[5, -1, 24], [8, 0, 0], [5, 3, -3], [4, 7, 0], [2, 5, 21], [3, 0, 35], [7, 4, 0], [2, 3, 31],
   [0, 0, 52], [-2, -3, 31], [-7, -4, 0], [-3, 0, 35], [-2, -5, 21], [-4, -7, 0], [-5, -3, -3],
   [-8, 0, 0], [-5, 1, 24], [4, -3, 28], [7, -4, 0], [3, 2, -4], [0, 8, 0], [-1, 5, 27],
   [2, -3, 44], [0, 0, 0], [-2, 3, 44], [1, -5, 27], [0, -8, 0], [-3, -2, -4], [-7, 4, 0],
   [-4, 3, 28], [3, -5, 30], [4, -7, 0], [0, 0, -5], [-4, 7, 0], [-3, 5, 30]]

/-- The triangles of the lower link, as triples of flat positions. -/
def mergeFacets : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 6), (0, 1, 18), (0, 5, 6), (0, 5, 22), (0, 17, 18), (0, 17, 22), (2, 1, 6), (2, 1, 18),
   (2, 3, 6), (2, 3, 20), (2, 19, 18), (2, 19, 20), (4, 3, 6), (4, 3, 20), (4, 7, 6), (4, 7, 24),
   (4, 21, 20), (4, 21, 24), (8, 5, 6), (8, 5, 22), (8, 7, 6), (8, 7, 24), (8, 9, 10), (8, 9, 22),
   (8, 11, 10), (8, 11, 24), (12, 9, 10), (12, 9, 22), (12, 13, 10), (12, 13, 26), (12, 25, 22),
   (12, 25, 26), (14, 13, 10), (14, 13, 26), (14, 15, 10), (14, 15, 28), (14, 27, 26), (14, 27, 28),
   (16, 11, 10), (16, 11, 24), (16, 15, 10), (16, 15, 28), (16, 29, 24), (16, 29, 28), (30, 17, 18),
   (30, 17, 22), (30, 25, 22), (30, 25, 26), (30, 31, 18), (30, 31, 26), (32, 19, 18), (32, 19, 20),
   (32, 27, 26), (32, 27, 28), (32, 31, 18), (32, 31, 26), (32, 33, 20), (32, 33, 28), (34, 21, 20),
   (34, 21, 24), (34, 29, 24), (34, 29, 28), (34, 33, 20), (34, 33, 28)]

/-- The outer normals of the triangles. -/
def mergeNormals : List (List ℤ) :=
  [[96, 24, 13], [96, -24, 11], [79, 26, 12], [6, 1, 1], [60, -16, 7], [8, -2, 1], [4, 1, -3],
   [4, -1, -5], [1, 1, -1], [1, 4, -5], [5, -2, -8], [2, 11, -15], [21, 21, 4], [21, 84, 10],
   [26, 25, 5], [13, 20, 4], [6, 25, 3], [4, 15, 2], [68, 37, 12], [51, 10, 9], [72, 43, 13],
   [39, 58, 12], [-72, -43, 13], [-39, -58, 12], [-68, -37, 12], [-51, -10, 9], [-26, -25, 5],
   [-13, -20, 4], [-21, -21, 4], [-21, -84, 10], [-4, -15, 2], [-6, -25, 3], [-1, -1, -1],
   [-1, -4, -5], [-4, -1, -3], [-4, 1, -5], [-2, -11, -15], [-5, 2, -8], [-79, -26, 12],
   [-6, -1, 1], [-96, -24, 13], [-96, 24, 11], [-8, 2, 1], [-60, 16, 7], [58, -22, 7], [8, -3, 1],
   [-6, -31, 4], [-3, -17, 2], [10, -10, 1], [10, -40, 3], [7, -4, -13], [-2, 15, -24],
   [2, -15, -24], [-7, 4, -13], [5, -5, -11], [5, -20, -32], [-5, 20, -32], [-5, 5, -11],
   [3, 17, 2], [6, 31, 4], [-8, 3, 1], [-58, 22, 7], [-10, 40, 3], [-10, 10, 1]]

/-- The heights of the triangles: the values of their normals on their vertices. -/
def mergeHeights : List ℤ :=
  [768, 768, 657, 53, 484, 66, 32, 32, 11, 32, 43, 88, 231, 672, 282, 210, 200, 125, 624, 468, 676,
   624, 676, 624, 624, 468, 282, 210, 231, 672, 125, 200, 11, 32, 32, 32, 88, 43, 657, 53, 768, 768,
   66, 484, 494, 69, 257, 136, 110, 320, 65, 120, 120, 65, 55, 160, 160, 55, 136, 257, 69, 494, 320,
   110]

/-- The side of the plane `x₂ = 0` on which each triangle lies. -/
def mergeSides : List ℤ :=
  [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1,
   1, 1, 1, 1, 1, 1]

/-- The rank of a cell: its number of singular coordinates. -/
def mergeRanks : List ℕ :=
  [0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 1, 0, 1,
   0, 1, 0]

/-- The marked cells: odd positions in the marked interval. -/
def mergeMarks : List Bool :=
  [false, true, false, true, false, false, true, false, false, false, true, false, false, true,
   false, true, false, false, true, false, true, false, false, true, false, false, true, false,
   true, false, false, true, false, true, false]

/-- The apex of the merge saddle. -/
abbrev mergeApex : (slabTower mergeCone).top :=
  ⟨⟨⟨PUnit.unit, (Open.sing (0 : Fin 1) : Open 1)⟩, (Open.sing (0 : Fin 1) : Open 1)⟩,
    (Open.sing (0 : Fin 1) : Open 1)⟩

instance : Tab.IsPoset 35 mergeTab := mergeModel.isPoset

/-- **The `(3, 2)` link pair at the apex of the merge saddle.** -/
theorem standardSpherePair_merge :
    StandardSpherePair (spanned (Iio mergeApex))
      (spanned (marked (slabTower mergeCone).label ∩ Iio mergeApex)) 3 2 := by
  refine standardSpherePair_of_boolCert (K := 64) (slabTower mergeCone).tower
    (Boundary.isFibOpen_tower (slabBoundary _ _) mergeCone) (by decide +kernel) mergeModel
    (Tab.mk ⟨23, by decide⟩) rfl (fun i a => triMem mergeFacets i.val a.val) (tabVec mergeVecs)
    (fun a => mergeRanks.getD a.val 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (fun i a => triDual mergeFacets mergeVecs i.val a.val) (by decide +kernel)
    (fun i k => (mergeNormals.getD i.val []).getD k.val 0)
    (fun i => mergeHeights.getD i.val 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (slabTower mergeCone).label (fun a => mergeMarks.getD a.val false) ?_ 2 (by decide +kernel)
    (fun i k => if k.val = 2 then mergeSides.getD i.val 0 else 0) (by decide +kernel)
    (by decide +kernel)
  rintro ⟨⟨⟨⟨⟩, ⟨⟨i, hi⟩⟩⟩, ⟨⟨j, hj⟩⟩⟩, ⟨⟨a, ha⟩⟩⟩
  revert a
  revert j
  revert i
  decide +kernel

end Torus

end

end FCT.Truss
