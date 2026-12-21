module

public import Diagram.Typing.Label
public import Diagram.Typing.Decode
public import Diagram.Theory.Decide

/-!
# Diagram.Typing.Decide — N4 for signature labels (PLAN §7.2 N4)

The named fragment of internal-mode proofs: dense diagrams labelled in the K2 label level
`labLevel sig` of a finite signature (points `Cell0` with generator and orientation;
morphisms the identities and the typed framed incidences `(a, l, b)`).

* **Lawfulness.** `labLevel sig` is lawful exactly under the table condition `LabelLawful sig`
  (closure and associativity of the label composition table, `lawful_labLevel`), which
  `labelLawful?` decides (`labelLawful?_sound`).  So the largest fragment is: signatures whose
  label table passes `labelLawful?`.
* **Serialization.** `serCell0`, `serFrameLabel`, `serOptLabel`, `serLMor`: injective list
  codes of points, frame labels (boundary path, then the coordinate class in frame order) and
  morphisms, giving `sigSer sig : SerL (labLevel sig)`.
* **Decision.** `Sig.canon_eq_iff`: two valid dense diagrams are equivalent iff their
  canonical codes agree, every dimension.  On sparse codes, `codeCanon? sig n d` decodes `d`,
  checks validity by kernel-reducible decision and returns the canonical code;
  `codeEquiv? sig n d e = true ↔ Equivalent` of the decoded diagrams (`codeEquiv?_iff`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Decide
open scoped Diagram.Theory.Normalize.IterDec

/-! ## Serialization of points, frame labels and incidences -/

def oriNat : Orientation → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

theorem oriNat_injective : Function.Injective oriNat := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

def serCell0 (a : Cell0) : List ℕ := [a.gen.id, a.gen.dim, oriNat a.ori]

theorem serCell0_injective : Function.Injective serCell0 := by
  rintro ⟨⟨i, d⟩, o⟩ ⟨⟨i', d'⟩, o'⟩ h
  simp only [serCell0, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, h⟩ := h
  rw [oriNat_injective h]

def boundaryNat : Boundary → ℕ
  | .source => 0
  | .target => 1

theorem boundaryNat_injective : Function.Injective boundaryNat := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

def serFrameLabel (l : FrameLabel) : List ℕ :=
  enc [[boundaryNat l.path.boundary, l.path.depth], enc (l.coords.map (List.map Height.toNat))]

theorem serFrameLabel_injective : Function.Injective serFrameLabel := by
  rintro ⟨⟨b, d⟩, c⟩ ⟨⟨b', d'⟩, c'⟩ h
  have h := enc_injective h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨⟨hb, rfl⟩, hc⟩ := h
  obtain rfl := boundaryNat_injective hb
  have hm : Function.Injective (List.map Height.toNat) :=
    List.map_injective_iff.2 fun _ _ e => Height.toNat_injective e
  obtain rfl := (List.map_injective_iff.2 hm) (enc_injective hc)
  rfl

def serOptLabel : Option FrameLabel → List ℕ
  | none => [0]
  | some l => 1 :: serFrameLabel l

theorem serOptLabel_injective : Function.Injective serOptLabel := by
  intro a b h
  cases a <;> cases b <;> simp only [serOptLabel, List.cons.injEq, reduceCtorEq,
    false_and] at h
  · rfl
  · rw [serFrameLabel_injective h.2]

def serLMor (f : LMor) : List ℕ := enc [serCell0 f.1, serOptLabel f.2.1, serCell0 f.2.2]

theorem serLMor_injective : Function.Injective serLMor := by
  rintro ⟨a, l, b⟩ ⟨a', l', b'⟩ h
  have h := enc_injective h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [serCell0_injective h1, serOptLabel_injective h2, serCell0_injective h3]

variable (sig : Signature)

/-- **The label serialization** of a signature's label level. -/
def sigSer : SerL (labLevel sig) := ⟨serCell0, serLMor, serCell0_injective, serLMor_injective⟩

/-! ## Decidable validity at every iterate -/

instance : DecidablePred (labLevel sig).ObjOK := fun a => inferInstanceAs (Decidable (ptOK sig a))

instance : DecidablePred (labLevel sig).MorOK := fun m =>
  inferInstanceAs (Decidable (if m.1 = m.2.2 then m.2.1 = none ∧ ptOK sig m.1
    else stepOK sig m.1 m.2.1 m.2.2))

/-- Decidable validity of objects and morphisms of every iterate. -/
def iterDecOK : ∀ n, DecidablePred (LL sig n).ObjOK × DecidablePred (LL sig n).MorOK
  | 0 => (inferInstanceAs (DecidablePred (labLevel sig).ObjOK),
      inferInstanceAs (DecidablePred (labLevel sig).MorOK))
  | n + 1 =>
    letI := (iterDec (labLevel sig) n).1
    letI := (iterDec (labLevel sig) n).2
    letI := (iterDecOK n).1
    letI := (iterDecOK n).2
    (inferInstanceAs (DecidablePred (Level.zz (LL sig n)).ObjOK),
      inferInstanceAs (DecidablePred (Level.zz (LL sig n)).MorOK))

/-! ## The decision theorems -/

/-- `labLevel sig` is lawful for a lawful label table. -/
theorem lawful (hL : LabelLawful sig) : Relative.Lawful (labLevel sig) := lawful_labLevel hL

/-- **N4 for signature labels, every dimension.** -/
theorem Sig.canon_eq_iff (hL : LabelLawful sig) {n : ℕ} (X Y : VDiag (labLevel sig) n) :
    canon (sigSer sig) X = canon (sigSer sig) Y ↔ Equivalent _ n X Y :=
  Diagram.Theory.Decide.canon_eq_iff (lawful sig hL) _ X Y

theorem Sig.decideEquiv_iff (hL : LabelLawful sig) {n : ℕ} (X Y : VDiag (labLevel sig) n) :
    decideEquiv (sigSer sig) X Y = true ↔ Equivalent _ n X Y :=
  Diagram.Theory.Decide.decideEquiv_iff (lawful sig hL) _ X Y

/-- Decode a sparse `(n + 1)`-diagram to a valid dense diagram, if it decodes and is valid. -/
def decV? (n : ℕ) (d : Diag (n + 1)) : Option (VDiag (labLevel sig) n) :=
  match decD sig (n + 1) d with
  | some X =>
    letI := (iterDecOK sig (n + 1)).1
    if h : (LL sig (n + 1)).ObjOK X then some ⟨X, h⟩ else none
  | none => none

/-- The canonical code of a sparse diagram, if it decodes to a valid dense diagram. -/
def codeCanon? (n : ℕ) (d : Diag (n + 1)) : Option (List ℕ) :=
  (decV? sig n d).map (canon (sigSer sig))

/-- **The decision procedure on sparse codes.** -/
def codeEquiv? (n : ℕ) (d e : Diag (n + 1)) : Bool :=
  match codeCanon? sig n d, codeCanon? sig n e with
  | some c, some c' => c == c'
  | _, _ => false

theorem codeEquiv?_iff (hL : LabelLawful sig) {n : ℕ} {d e : Diag (n + 1)}
    {X Y : VDiag (labLevel sig) n} (hd : decV? sig n d = some X) (he : decV? sig n e = some Y) :
    codeEquiv? sig n d e = true ↔ Equivalent _ n X Y := by
  simp only [codeEquiv?, codeCanon?, hd, he, Option.map_some, beq_iff_eq]
  exact Sig.canon_eq_iff sig hL X Y

/-- A negative answer on two decodable codes is a checked inequivalence. -/
theorem not_equivalent_of_codeEquiv? (hL : LabelLawful sig) {n : ℕ} {d e : Diag (n + 1)}
    {X Y : VDiag (labLevel sig) n} (hd : decV? sig n d = some X) (he : decV? sig n e = some Y)
    (h : codeEquiv? sig n d e = false) : ¬ Equivalent _ n X Y := fun h' => by
  rw [(codeEquiv?_iff sig hL hd he).2 h'] at h
  exact absurd h (by decide)

end Diagram.Typing
