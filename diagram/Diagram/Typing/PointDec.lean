module

public import Diagram.Typing.Typed
public import Diagram.Typing.NbhdMin
public import Diagram.Typing.SoundAll

/-!
# Diagram.Typing.PointDec — code points are the points of the decoded diagram

`points sig n d` (`Diagram.Typing.Point`) lists the coordinate vectors of a code by slicing.
`𝒢ⁿ(X)` (`Diagram.Typing.NbhdOrder`) is the poset of points of a dense diagram. This file
connects the two, so that `LocalTyped` quantifies over Dorn's points.

* `labD`: the label at a point of a dense diagram over the label level, read off the zigzag.
* `mem_points_iff`: if `d` decodes to `D`, then `p ∈ points sig n d ↔ le D p p`. This needs
  no checking: decoding succeeds only when every slice decodes.
* `labelAt_eq_labD`: the label of a code point is the label of the decoded point.
* `localTyped_iff_dense`: `LocalTyped` restated over the valid dense points `le D p p`, with
  the label read from `D`.
* `nbhd_points`: for a checked code under `LabelLawful`, every code point has a minimal
  neighbourhood in the decoded diagram, its restriction exists, and its image is the
  down-set of the point (`nbhd_spec`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

variable (sig : Signature)

/-- The label at a point of a dense diagram over the label level (`none` off the diagram). -/
def labD : (n : Nat) → (LL sig n).Obj → List Height → Option Cell0
  | 0, c, [] => some (show Cell0 from c)
  | n + 1, X, .regular i :: rest =>
    let X : Zigzag (LL sig n) := X
    if h : i < X.len + 1 then labD n (X.reg ⟨i, h⟩) rest else none
  | n + 1, X, .singular j :: rest =>
    let X : Zigzag (LL sig n) := X
    if h : j < X.len then labD n (X.sing ⟨j, h⟩) rest else none
  | _, _, _ => none

variable {sig}

/-- What a successful one-level decode reads off the slices. -/
theorem decD_succ_spec {n : Nat} {d : Diag (n + 1)} {X : Zigzag (LL sig n)}
    (h : decD sig (n + 1) d = some X) :
    letI := Diagram.Internal.instInhabitedDiag n
    ∃ sl, Diag.slices sig d = .ok sl ∧ sl.length = 2 * X.len + 1 ∧
      (∀ i (hi : i < X.len + 1), decD sig n (sl.getD (2 * i) default) = some (X.reg ⟨i, hi⟩)) ∧
      (∀ j (hj : j < X.len), decD sig n (sl.getD (2 * j + 1) default) = some (X.sing ⟨j, hj⟩)) := by
  let _ := Diagram.Internal.instInhabitedDiag n
  obtain ⟨sl, hsl, hk, hreg, hsing, -, -⟩ := decZ_some (o := ops sig n) (L := LL sig n)
    (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) h
  refine ⟨sl, hsl, ?_, fun i hi => hreg ⟨i, hi⟩, fun j hj => hsing ⟨j, hj⟩⟩
  rw [(Diagram.Internal.slicesAux_spec hsl).1, hk]

theorem getD_eq_getElem {α : Type} [Inhabited α] {l : List α} {i : Nat} (h : i < l.length) :
    l.getD i default = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **Code points are the valid points of the decoding.** No checking is needed: decoding
succeeds only when every slice decodes. -/
theorem mem_points_iff : ∀ (n : Nat) {d : Diag n} {X : (LL sig n).Obj},
    decD sig n d = some X →
      ∀ p, p ∈ points sig n d ↔ (PtOps.iter (labLevel sig) n).le X p p
  | 0, d, X, _, p => by
    simp [points, PtOps.iter, PtOps.base]
  | n + 1, d, (X : Zigzag (LL sig n)), hX, p => by
    let _ := Diagram.Internal.instInhabitedDiag n
    obtain ⟨sl, hsl, hlen, hreg, hsing⟩ := decD_succ_spec hX
    have hpts : points sig (n + 1) d = (sl.zipIdx).flatMap fun (s, i) =>
        (points sig n s).map fun p => Height.ofNat i :: p := by
      simp only [points, hsl]
    rw [hpts]
    change _ ↔ leZ (PtOps.iter (labLevel sig) n) X p p
    simp only [List.mem_flatMap, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨s, i, hs, q, hq, rfl⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hs
      obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
      · have hk : k < X.len + 1 := by omega
        have hd := hreg k hk
        rw [getD_eq_getElem hi] at hd
        have hof : Height.ofNat (2 * k) = .regular k := by simp [Height.ofNat]
        rw [hof]
        exact ⟨rfl, hk, (mem_points_iff n hd q).mp hq⟩
      · have hk : k < X.len := by omega
        have hd := hsing k hk
        rw [getD_eq_getElem hi] at hd
        have hof : Height.ofNat (2 * k + 1) = .singular k := by
          simp only [Height.ofNat]; split <;> first | omega | congr 1; omega
        rw [hof]
        exact ⟨rfl, hk, (mem_points_iff n hd q).mp hq⟩
    · intro hp
      match p, hp with
      | .regular i :: q, ⟨_, hi, hq⟩ =>
        have hi' : 2 * i < sl.length := by omega
        have hd := hreg i hi
        rw [getD_eq_getElem hi'] at hd
        exact ⟨sl[2 * i], 2 * i, List.getElem?_eq_getElem hi', q, (mem_points_iff n hd q).mpr hq,
          by simp [Height.ofNat]⟩
      | .singular j :: q, ⟨_, hj, hq⟩ =>
        have hj' : 2 * j + 1 < sl.length := by omega
        have hd := hsing j hj
        rw [getD_eq_getElem hj'] at hd
        refine ⟨sl[2 * j + 1], 2 * j + 1, List.getElem?_eq_getElem hj', q,
          (mem_points_iff n hd q).mpr hq, ?_⟩
        have : (2 * j + 1) / 2 = j := by omega
        simp [Height.ofNat, this]

/-- **The label of a code point is the label of the decoded point.** -/
theorem labelAt_eq_labD : ∀ (n : Nat) {d : Diag n} {X : (LL sig n).Obj},
    decD sig n d = some X → ∀ p, labelAt sig n d p = labD sig n X p
  | 0, d, X, hX, p => by
    simp only [decD, dec] at hX
    cases hX
    cases p <;> rfl
  | n + 1, d, X, hX, [] => rfl
  | n + 1, d, (X : Zigzag (LL sig n)), hX, h :: q => by
    let _ := Diagram.Internal.instInhabitedDiag n
    obtain ⟨sl, hsl, hlen, hreg, hsing⟩ := decD_succ_spec hX
    have hsa : sliceAt sig d h = sl[h.toNat]? := by simp only [sliceAt, hsl]
    simp only [labelAt, hsa]
    cases h with
    | regular i =>
      simp only [Height.toNat, labD]
      by_cases hi : i < X.len + 1
      · have hi' : 2 * i < sl.length := by omega
        have hd := hreg i hi
        rw [getD_eq_getElem hi'] at hd
        simp only [hi, ↓reduceDIte]; rw [List.getElem?_eq_getElem hi', Option.bind_some]
        exact labelAt_eq_labD n hd q
      · simp only [hi, ↓reduceDIte]; rw [List.getElem?_eq_none (by omega)]; rfl
    | singular j =>
      simp only [Height.toNat, labD]
      by_cases hj : j < X.len
      · have hj' : 2 * j + 1 < sl.length := by omega
        have hd := hsing j hj
        rw [getD_eq_getElem hj'] at hd
        simp only [hj, ↓reduceDIte]; rw [List.getElem?_eq_getElem hj', Option.bind_some]
        exact labelAt_eq_labD n hd q
      · simp only [hj, ↓reduceDIte]; rw [List.getElem?_eq_none (by omega)]; rfl

/-- **Local typing over Dorn's points.** For a code that decodes to `D`, `LocalTyped`
quantifies exactly over the valid points `le D p p` of `𝒢ᵐ(D)`, and the label at a point is
read from `D`. -/
theorem localTyped_iff_dense (P : CheckedPres) (m : Nat) {d : Diag m} {D : (LL P.sig m).Obj}
    (hD : decD P.sig m d = some D) :
    LocalTyped P m d ↔ ∀ p, (PtOps.iter (labLevel P.sig) m).le D p p →
      (∃ c, labD P.sig m D p = some c ∧ c.ori = .pos) ∧
      ∃ N G, sides P m d p = some (N, G) ∧ nf P.sig m N = nf P.sig m G := by
  unfold LocalTyped PointTyped
  simp only [mem_points_iff m hD, labelAt_eq_labD m hD]

/-- **Every code point of a checked diagram has its minimal neighbourhood** in the decoded
diagram (for a lawful label table): `nbhd` and the restriction succeed, and the image is the
down-set of the point in `𝒢ᵐ(D)`. -/
theorem nbhd_points (hL : LabelLawful sig) (m : Nat) {d : Diag m}
    (hd : (ops sig m).checkD d = .ok ()) {p : List Height} (hp : p ∈ points sig m d) :
    ∃ D, decD sig m d = some D ∧ ∃ e, (NbOps.iter (labLevel sig) m).nbhd D p = some e ∧
      (∃ N, (NbOps.iter (labLevel sig) m).restrict D e = some N) ∧
      ∀ q, inImg q e ↔ (PtOps.iter (labLevel sig) m).le D q p := by
  obtain ⟨D, hD, hok⟩ := decD_sound hL m hd
  exact ⟨D, hD, nbhd_spec (labLevel sig) m hok ((mem_points_iff m hD p).mp hp)⟩

end Diagram.Typing
