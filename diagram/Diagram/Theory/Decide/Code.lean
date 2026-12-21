module

public import Diagram.Theory.Decide.Equiv
public import Diagram.Theory.Normalize.Canonical
public import Diagram.Theory.Normalize.Relative.DenseAgreeN

/-!
# Diagram.Theory.Decide.Code — canonical codes of dense `n`-diagrams (PLAN §7.2 N4)

* **Serialization.** `SerL L`: injective list codes for the objects and morphisms of a level.
  `SerL.zz` serializes a zigzag in frame order (length, then regular and singular objects
  and both legs, numbered by height) and a zigzag map by its ends, its singular and regular
  maps and its components in frame order; both are injective (`codeZig_injective`,
  `codeMap_injective`).  `SerL.iter S n` serializes `L.iter n`.  Labels are serialized by
  the given base serialization only; no transient node ids occur.
* **Residual symmetry.** A dense diagram over the point has frame-ordered coordinates at
  every level, and an order-preserving bijection of a finite frame is the identity
  (`Normalize.eq_id_of_isCoarsening`), so the group of compatible bijections is trivial and
  the least serialization over it is the serialization itself (`leastCode_unit`).  The
  factorial search over a nontrivial residual symmetry is `Normalize.leastCode` with
  `leastCode_eq_iff`, used for unframed bases in `Normalize.Canonical`.
* **Canonical code.** `canon S X`: the serialization of the strict normal form.
  **`canon_eq_iff : canon S X = canon S Y ↔ Equivalent L n X Y`**, for every `n`.
* **The named fragment.** Thin labels `Level.ofPreorder P` over a partial order with
  decidable equality (RV's label posets, HRV's `Zⁿ(ℕ)`): `Thin.equivalent_iff`, with the
  `Decidable` instance from `Fact (Lawful (Level.ofPreorder P))`; and the HRV comparison
  `Thin.equivalent_iff_absNorm`: two diagrams are equivalent iff HRV's absolute normalising
  degeneracies have the same domain.
-/

@[expose] public section

namespace Diagram.Theory.Decide

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.Relative

variable {L : Level}

/-! ## Serialization in every dimension -/

/-- Injective list codes for the objects and morphisms of a level. -/
structure SerL (L : Level) where
  obj : L.Obj → List ℕ
  mor : L.Mor → List ℕ
  obj_inj : Function.Injective obj
  mor_inj : Function.Injective mor

namespace SerL

/-- A numeric label serialization as a list serialization. -/
def ofSer (S : Ser L) : SerL L where
  obj a := [S.obj a]
  mor f := [S.mor f]
  obj_inj _ _ h := S.obj_inj (List.singleton_injective h)
  mor_inj _ _ h := S.mor_inj (List.singleton_injective h)

/-- Serialization of a zigzag in frame order. -/
def codeZig (S : SerL L) (X : Zigzag L) : List ℕ :=
  enc [[X.len], encFn (fun i => S.obj (X.reg i)), encFn (fun j => S.obj (X.sing j)),
    encFn (fun j => S.mor (X.fwd j)), encFn (fun j => S.mor (X.bwd j))]

theorem codeZig_injective (S : SerL L) : Function.Injective (codeZig S) := by
  intro X Y h
  have h := enc_injective h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨hl, h1, h2, h3, h4⟩ := h
  obtain ⟨k, r, s, f, b⟩ := X
  obtain ⟨k', r', s', f', b'⟩ := Y
  obtain rfl : k = k' := hl
  have e1 := encFn_inj h1
  have e2 := encFn_inj h2
  have e3 := encFn_inj h3
  have e4 := encFn_inj h4
  obtain rfl : r = r' := funext fun i => S.obj_inj (congrFun e1 i)
  obtain rfl : s = s' := funext fun i => S.obj_inj (congrFun e2 i)
  obtain rfl : f = f' := funext fun i => S.mor_inj (congrFun e3 i)
  obtain rfl : b = b' := funext fun i => S.mor_inj (congrFun e4 i)
  rfl

/-- Serialization of a zigzag map: ends, singular and regular maps, components. -/
def codeMap (S : SerL L) (f : ZMap L) : List ℕ :=
  enc [codeZig S f.dom, codeZig S f.cod, List.ofFn (fun j => (f.sing j).val),
    List.ofFn (fun i => (f.reg i).val), encFn (fun j => S.mor (f.singC j)),
    encFn (fun i => S.mor (f.regC i))]

theorem codeMap_injective (S : SerL L) : Function.Injective (codeMap S) := by
  intro f g h
  have h := enc_injective h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨hd, hc, h1, h2, h3, h4⟩ := h
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  obtain ⟨d', c', s', r', sc', rc'⟩ := g
  obtain rfl : d = d' := codeZig_injective S hd
  obtain rfl : c = c' := codeZig_injective S hc
  have e1 := List.ofFn_injective h1
  have e2 := List.ofFn_injective h2
  obtain rfl : s = s' := funext fun j => Fin.ext (congrFun e1 j)
  obtain rfl : r = r' := funext fun i => Fin.ext (congrFun e2 i)
  obtain rfl : sc = sc' := funext fun j => S.mor_inj (congrFun (encFn_inj h3) j)
  obtain rfl : rc = rc' := funext fun i => S.mor_inj (congrFun (encFn_inj h4) i)
  rfl

/-- Serialization one level up. -/
def zz (S : SerL L) : SerL L.zz where
  obj := codeZig S
  mor := codeMap S
  obj_inj := codeZig_injective S
  mor_inj := codeMap_injective S

/-- Serialization of `L.iter n`. -/
def iter (S : SerL L) : (n : ℕ) → SerL (L.iter n)
  | 0 => S
  | n + 1 => (S.iter n).zz

end SerL

/-! ## Residual symmetry -/

/-- Over the trivial group of compatible bijections, the least serialization is the
serialization. -/
theorem leastCode_unit {α β : Type*} [DecidableEq β] [LinearOrder β] (code : α → β) (x : α) :
    leastCode (G := Unit) (fun _ y => y) code x = code x := by
  obtain ⟨g, hg⟩ := leastCode_mem (G := Unit) (fun _ y => y) code x
  exact hg.symm

/-- The frame coordinates of an interval have no nontrivial order-preserving bijection
compatible with coarsening: every endo-coarsening is the identity. -/
theorem coord_rigid {k : ℕ} {c : Pos k → Pos k} (hc : IsCoarsening c) : c = id :=
  eq_id_of_isCoarsening hc

/-! ## Canonical codes and the decision theorem -/

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- **The canonical code** of a valid dense `(n + 1)`-diagram: the serialization of its
strict normal form. -/
def canon (S : SerL L) {n : ℕ} (X : VDiag L n) : List ℕ := (S.iter n).codeZig (nfZ X)

/-- The Boolean decision procedure. -/
def decideEquiv (S : SerL L) {n : ℕ} (X Y : VDiag L n) : Bool := canon S X == canon S Y

variable (hL : Lawful L)
include hL

/-- **N4 decision theorem**: two valid dense diagrams are equivalent iff their canonical codes
agree, in every dimension. -/
theorem canon_eq_iff (S : SerL L) {n : ℕ} (X Y : VDiag L n) :
    canon S X = canon S Y ↔ Equivalent L n X Y := by
  rw [canon, canon, (SerL.codeZig_injective _).eq_iff, equivalent_iff hL]

theorem decideEquiv_iff (S : SerL L) {n : ℕ} (X Y : VDiag L n) :
    decideEquiv S X Y = true ↔ Equivalent L n X Y := by
  rw [decideEquiv, beq_iff_eq, canon_eq_iff hL]

/-- Canonical codes are invariant under the normaliser. -/
theorem canon_nf (S : SerL L) {n : ℕ} (X : VDiag L n) : canon S (nfV hL X) = canon S X :=
  (canon_eq_iff hL S _ _).2 (Relation.EqvGen.symm _ _ (equivalent_nf hL X))

end

/-! ## The named fragment: thin labels -/

namespace Thin

variable (P : Type) [PartialOrder P] [DecidableEq P]

instance : Fact (Lawful (Level.ofPreorder P)) := ⟨Lawful.ofPartialOrder P⟩

/-- The serialization of thin labels from an injective numbering of the poset. -/
def ser (e : P → ℕ) (he : Function.Injective e) : SerL (Level.ofPreorder P) where
  obj a := [e a]
  mor f := [e f.1, e f.2]
  obj_inj _ _ h := he (List.singleton_injective h)
  mor_inj f g h := by
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext (he h.1) (he h.2)

/-- **N4 for thin labels, every dimension.** -/
theorem equivalent_iff (e : P → ℕ) (he : Function.Injective e) {n : ℕ}
    (X Y : VDiag (Level.ofPreorder P) n) :
    Equivalent _ n X Y ↔ canon (ser P e he) X = canon (ser P e he) Y :=
  (canon_eq_iff (Lawful.ofPartialOrder P) _ X Y).symm

/-- **The HRV comparison**: equivalence is equality of the domains of HRV's absolute
normalising degeneracies. -/
theorem equivalent_iff_absNorm {n : ℕ} (X Y : VDiag (Level.ofPreorder P) n) :
    Equivalent _ n X Y ↔
      ((absNorm P (n + 1) X.1 : ZMap ((Level.ofPreorder P).iter n))).dom =
        ((absNorm P (n + 1) Y.1 : ZMap ((Level.ofPreorder P).iter n))).dom := by
  rw [absNorm_eq_normalizeZ P n X.1 X.2, absNorm_eq_normalizeZ P n Y.1 Y.2]
  exact Decide.equivalent_iff (Lawful.ofPartialOrder P) X Y

end Thin

end Diagram.Theory.Decide
