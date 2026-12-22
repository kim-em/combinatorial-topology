module

public import FCT.Truss.SingMap
public import FCT.Truss.Zigzag
public import Mathlib.Data.Fintype.Option

/-!
# Completion of a 1-truss and of a bordism

The fibrewise step of cubical completion (Wei's transfer thesis, Construction 3.4 and
Appendix A.15; `docs/ReferenceResults.md` row GE2): a 1-truss `X` is completed to a closed 1-truss
`X.cpl` by adding a singular frame endpoint on each side where the frame end of `X` is regular.  A
bordism `X ⇸ Y` extends uniquely to a bordism `X.cpl ⇸ Y.cpl` that sends new endpoints to
endpoints; by singular determination (DD Lemma 2.1.53, `FCT.Truss.SingMap`) it is the bordism of the
extended singular map.

## Main declarations

* `OneTrussStr.LOpen`, `ROpen`: the frame-first (frame-last) element is regular
  (`lOpen_iff_dim_fmin`); `IsOpen ↔ LOpen ∧ ROpen` (`isOpen_iff`).  `OneTrussStr.IsClosed`: both
  frame ends are singular (`isClosed_iff`).
* `OneTrussStr.Cpl X`: the carrier of the completion, with constructors `lft`, `old`, `rgt`; the
  new ends carry the proof that they are needed.  Its face order is an instance and its frame
  order is the lift of `⊥ < old < ⊤`.  **`OneTrussStr.cpl X`** is the 1-truss structure, and
  `cpl_isClosed` says it is closed.
* `Cpl.inclHom : X.Hom X.cpl` (old elements) and `Cpl.retrHom : X.cpl.Hom X` (new ends to the
  adjacent regular end), with `retr_incl` and `incl_retr_le` (`i ∘ r ≤ id` in the face order).
* `Iso.cpl`: completion is functorial for isomorphisms of 1-trusses; `Iso.ofEquiv` builds an
  isomorphism from a frame bijection preserving dimensions, `isoOfOrderIso` compares a transported
  1-truss with the original.
* `SingMap.cpl f`: the extension of a singular map to the completions, new ends to the frame
  ends `Cpl.bot`, `Cpl.top`.
* `IsBordism.cplRel h`: the completed bordism, `isBordism_cplRel`; it restricts to `R` on old
  elements (`cplRel_old_old`), is the face order for the identity (`cplRel_iff_le`), composes
  (`cplRel_trans`), is carried to `R` by the retraction (`cplRel_retr`), and relates a new end
  to an old element only when the target end is singular (`cplRel_lft_old`, `cplRel_rgt_old`).
* `Coord.openCplIso k : (str (2k+1) 1).cpl ≅ str (2k+3) 0`: the open 1-truss of length `k`
  completes to the closed one with `k + 1` regular elements; for `k = 0` the lone regular element
  completes to the closed interval.
-/

@[expose] public section

namespace FCT.Truss

universe u v w

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-! ### Endpoint types -/

/-- The **left end is regular**: every singular element has a frame predecessor. -/
def LOpen : Prop := ∀ a, X.dim a = 0 → ∃ b, X.FLT b a

/-- The **right end is regular**: every singular element has a frame successor. -/
def ROpen : Prop := ∀ a, X.dim a = 0 → ∃ b, X.FLT a b

/-- A 1-truss is **closed** if both frame ends are singular: every regular element has a frame
predecessor and a frame successor.  This is openness of the dual. -/
def IsClosed : Prop := ∀ a, X.dim a = 1 → (∃ b, X.FLT b a) ∧ ∃ b, X.FLT a b

theorem isOpen_iff : X.IsOpen ↔ X.LOpen ∧ X.ROpen :=
  ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

/-- The frame-first element. -/
noncomputable def fmin : T := X.exists_fMin.choose

/-- The frame-last element. -/
noncomputable def fmax : T := X.exists_fMax.choose

lemma fmin_fLE (t : T) : X.FLE X.fmin t := X.exists_fMin.choose_spec t

lemma fLE_fmax (t : T) : X.FLE t X.fmax := X.exists_fMax.choose_spec t

variable {X}

lemma eq_fmin {a : T} (h : ∀ t, X.FLE a t) : a = X.fmin :=
  X.fLE_antisymm' (h _) (X.fmin_fLE a)

lemma eq_fmax {a : T} (h : ∀ t, X.FLE t a) : a = X.fmax :=
  X.fLE_antisymm' (X.fLE_fmax a) (h _)

lemma dim_eq_zero_or_one (a : T) : X.dim a = 0 ∨ X.dim a = 1 := fin2_eq_zero_or_one _

variable (X)

/-- The left end is regular iff the frame-first element is. -/
theorem lOpen_iff_dim_fmin : X.LOpen ↔ X.dim X.fmin = 1 := by
  constructor
  · intro h
    rcases dim_eq_zero_or_one (X := X) X.fmin with h0 | h1
    · obtain ⟨b, hb⟩ := h _ h0
      exact (X.not_fLT_of_fLE (X.fmin_fLE b) hb).elim
    · exact h1
  · intro h a ha
    refine ⟨X.fmin, X.fLT_of_fLE_of_ne (X.fmin_fLE a) ?_⟩
    rintro rfl
    rw [h] at ha
    exact absurd ha (by decide)

/-- The right end is regular iff the frame-last element is. -/
theorem rOpen_iff_dim_fmax : X.ROpen ↔ X.dim X.fmax = 1 := by
  constructor
  · intro h
    rcases dim_eq_zero_or_one (X := X) X.fmax with h0 | h1
    · obtain ⟨b, hb⟩ := h _ h0
      exact (X.not_fLT_of_fLE (X.fLE_fmax b) hb).elim
    · exact h1
  · intro h a ha
    refine ⟨X.fmax, X.fLT_of_fLE_of_ne (X.fLE_fmax a) ?_⟩
    rintro rfl
    rw [h] at ha
    exact absurd ha (by decide)

/-- A 1-truss is closed iff both frame ends are singular. -/
theorem isClosed_iff : X.IsClosed ↔ X.dim X.fmin = 0 ∧ X.dim X.fmax = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases dim_eq_zero_or_one (X := X) X.fmin with h0 | h1
      · exact h0
      · obtain ⟨b, hb⟩ := (h _ h1).1
        exact (X.not_fLT_of_fLE (X.fmin_fLE b) hb).elim
    · rcases dim_eq_zero_or_one (X := X) X.fmax with h0 | h1
      · exact h0
      · obtain ⟨b, hb⟩ := (h _ h1).2
        exact (X.not_fLT_of_fLE (X.fLE_fmax b) hb).elim
  · rintro ⟨h0, h0'⟩ a ha
    refine ⟨⟨X.fmin, X.fLT_of_fLE_of_ne (X.fmin_fLE a) ?_⟩,
      ⟨X.fmax, X.fLT_of_fLE_of_ne (X.fLE_fmax a) ?_⟩⟩
    · rintro rfl; rw [h0] at ha; exact absurd ha (by decide)
    · rintro rfl; rw [h0'] at ha; exact absurd ha (by decide)

variable {X}

lemma dim_fmin_of_not_lOpen (h : ¬ X.LOpen) : X.dim X.fmin = 0 := by
  rcases dim_eq_zero_or_one (X := X) X.fmin with h0 | h1
  · exact h0
  · exact (h ((X.lOpen_iff_dim_fmin).2 h1)).elim

lemma dim_fmax_of_not_rOpen (h : ¬ X.ROpen) : X.dim X.fmax = 0 := by
  rcases dim_eq_zero_or_one (X := X) X.fmax with h0 | h1
  · exact h0
  · exact (h ((X.rOpen_iff_dim_fmax).2 h1)).elim

/-- Endpoint types are invariant under transport along an order isomorphism. -/
lemma lOpen_ofOrderIso {T' : Type v} [PartialOrder T'] (e : T' ≃o T) :
    (X.ofOrderIso e).LOpen ↔ X.LOpen := by
  constructor
  · intro h a ha
    obtain ⟨b, hb⟩ := h (e.symm a) (by simpa using ha)
    exact ⟨e b, by simpa [ofOrderIso_fLT] using hb⟩
  · intro h a ha
    obtain ⟨b, hb⟩ := h (e a) ha
    exact ⟨e.symm b, by simpa [ofOrderIso_fLT] using hb⟩

lemma rOpen_ofOrderIso {T' : Type v} [PartialOrder T'] (e : T' ≃o T) :
    (X.ofOrderIso e).ROpen ↔ X.ROpen := by
  constructor
  · intro h a ha
    obtain ⟨b, hb⟩ := h (e.symm a) (by simpa using ha)
    exact ⟨e b, by simpa [ofOrderIso_fLT] using hb⟩
  · intro h a ha
    obtain ⟨b, hb⟩ := h (e a) ha
    exact ⟨e.symm b, by simpa [ofOrderIso_fLT] using hb⟩

lemma isOpen_ofOrderIso {T' : Type v} [PartialOrder T'] (e : T' ≃o T) :
    (X.ofOrderIso e).IsOpen ↔ X.IsOpen := by
  rw [isOpen_iff, isOpen_iff, lOpen_ofOrderIso, rOpen_ofOrderIso]

lemma isClosed_ofOrderIso {T' : Type v} [PartialOrder T'] (e : T' ≃o T) :
    (X.ofOrderIso e).IsClosed ↔ X.IsClosed := by
  constructor
  · intro h a ha
    obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := h (e.symm a) (by simpa using ha)
    exact ⟨⟨e b, by simpa [ofOrderIso_fLT] using hb⟩, ⟨e c, by simpa [ofOrderIso_fLT] using hc⟩⟩
  · intro h a ha
    obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := h (e a) ha
    exact ⟨⟨e.symm b, by simpa [ofOrderIso_fLT] using hb⟩,
      ⟨e.symm c, by simpa [ofOrderIso_fLT] using hc⟩⟩

/-! ### The carrier of the completion -/

variable (X)

/-- The carrier of the **completion** of `X`: the old elements, and a new left (right) end
exactly when the left (right) end of `X` is regular. -/
inductive Cpl : Type u
  /-- The new left end. -/
  | lft (h : X.LOpen) : Cpl
  /-- An element of `X`. -/
  | old (a : T) : Cpl
  /-- The new right end. -/
  | rgt (h : X.ROpen) : Cpl

variable {X}

namespace Cpl

/-- The frame position of an element of the completion. -/
def key : X.Cpl → WithBot (WithTop X.Fr)
  | lft _ => ⊥
  | old a => ((X.toFr a : WithTop X.Fr) : WithBot (WithTop X.Fr))
  | rgt _ => ((⊤ : WithTop X.Fr) : WithBot (WithTop X.Fr))

lemma key_injective : Function.Injective (key (X := X)) := by
  rintro (_ | a | _) (_ | b | _) h <;> simp_all [key]

/-- The face order of the completion: `old a ⊴ old b` iff `a ⊴ b`, the frame-first (frame-last)
old element lies below the new left (right) end, and nothing else. -/
protected def le : X.Cpl → X.Cpl → Prop
  | old a, old b => a ≤ b
  | old a, lft _ => ∀ t, X.FLE a t
  | old a, rgt _ => ∀ t, X.FLE t a
  | lft _, lft _ => True
  | rgt _, rgt _ => True
  | _, _ => False

lemma dim_of_fmin (hL : X.LOpen) {a : T} (ha : ∀ t, X.FLE a t) : X.dim a = 1 := by
  rw [eq_fmin ha]; exact (X.lOpen_iff_dim_fmin).1 hL

lemma dim_of_fmax (hR : X.ROpen) {a : T} (ha : ∀ t, X.FLE t a) : X.dim a = 1 := by
  rw [eq_fmax ha]; exact (X.rOpen_iff_dim_fmax).1 hR

instance : PartialOrder X.Cpl where
  le := Cpl.le
  le_refl z := by cases z <;> simp [Cpl.le]
  le_trans := by
    rintro (h1 | a | h1) (h2 | b | h2) (h3 | c | h3) hab hbc <;>
      simp only [Cpl.le] at hab hbc ⊢ <;>
      first
        | trivial
        | exact hab.trans hbc
        | (rw [X.eq_of_le_of_dim_eq_one hab (dim_of_fmin ‹_› hbc)]; exact hbc)
        | (rw [X.eq_of_le_of_dim_eq_one hab (dim_of_fmax ‹_› hbc)]; exact hbc)
  le_antisymm := by
    rintro (_ | a | _) (_ | b | _) hab hba <;> simp only [Cpl.le] at hab hba <;> try trivial
    exact congrArg old (le_antisymm hab hba)

@[simp] lemma old_le_old {a b : T} : (old a : X.Cpl) ≤ old b ↔ a ≤ b := Iff.rfl
@[simp] lemma old_le_lft {a : T} {h} : (old a : X.Cpl) ≤ lft h ↔ ∀ t, X.FLE a t := Iff.rfl
@[simp] lemma old_le_rgt {a : T} {h} : (old a : X.Cpl) ≤ rgt h ↔ ∀ t, X.FLE t a := Iff.rfl
@[simp] lemma lft_le_iff {h} {z : X.Cpl} : lft h ≤ z ↔ z = lft h := by
  cases z <;> simp [LE.le, Cpl.le]
@[simp] lemma rgt_le_iff {h} {z : X.Cpl} : rgt h ≤ z ↔ z = rgt h := by
  cases z <;> simp [LE.le, Cpl.le]

/-- The dimension of the completion: new ends are singular. -/
def dim : X.Cpl → Fin 2
  | lft _ => 0
  | old a => X.dim a
  | rgt _ => 0

/-- The frame order of the completion. -/
@[instance_reducible]
def frame : LinearOrder X.Cpl := LinearOrder.lift' key key_injective

/-! #### Strict face order and frame covers on constructors -/

@[simp] lemma old_lt_old {a b : T} : (old a : X.Cpl) < old b ↔ a < b := by
  simp [lt_iff_le_not_ge]
@[simp] lemma old_lt_lft {a : T} {h} : (old a : X.Cpl) < lft h ↔ ∀ t, X.FLE a t := by
  simp [lt_iff_le_not_ge]
@[simp] lemma old_lt_rgt {a : T} {h} : (old a : X.Cpl) < rgt h ↔ ∀ t, X.FLE t a := by
  simp [lt_iff_le_not_ge]
@[simp] lemma not_lft_lt {h} {z : X.Cpl} : ¬ lft h < z := by
  intro h'; exact h'.ne (lft_le_iff.1 h'.le).symm
@[simp] lemma not_rgt_lt {h} {z : X.Cpl} : ¬ rgt h < z := by
  intro h'; exact h'.ne (rgt_le_iff.1 h'.le).symm

lemma isMin_iff {α : Type*} [LinearOrder α] {a : α} : IsMin a ↔ ∀ b, a ≤ b :=
  ⟨fun h b => (le_total a b).elim id (fun hb => h hb), fun h b _ => h b⟩

lemma isMax_iff {α : Type*} [LinearOrder α] {a : α} : IsMax a ↔ ∀ b, b ≤ a :=
  ⟨fun h b => (le_total b a).elim id (fun hb => h hb), fun h b _ => h b⟩

/-- Frame covers in the completion are covers of frame positions: every position strictly between
two positions of the completion is an old element. -/
lemma frame_covBy_iff {z w : X.Cpl} : @CovBy _ frame.toLT z w ↔ key z ⋖ key w := by
  constructor
  · rintro ⟨hzw, h⟩
    refine ⟨hzw, fun v hzv hvw => ?_⟩
    induction v using WithBot.recBotCoe with
    | bot => exact not_lt_bot hzv
    | coe v =>
      induction v using WithTop.recTopCoe with
      | top => exact not_top_lt hvw
      | coe a => exact h (c := old a) hzv hvw
  · rintro ⟨hzw, h⟩
    exact ⟨hzw, fun c hzc hcw => h hzc hcw⟩

@[simp] lemma covBy_old_old {a b : T} : @CovBy _ frame.toLT (old a : X.Cpl) (old b) ↔ X.FCov a b := by
  rw [frame_covBy_iff]; simp [key, WithBot.coe_covBy_coe, WithTop.coe_covBy_coe, fCov_iff]

@[simp] lemma covBy_lft_old {h} {b : T} :
    @CovBy _ frame.toLT (lft h : X.Cpl) (old b) ↔ ∀ t, X.FLE b t := by
  rw [frame_covBy_iff]
  simp only [key]
  rw [WithBot.bot_covBy_coe, WithTop.isMin_coe_iff, isMin_iff]
  exact Iff.rfl

@[simp] lemma covBy_old_rgt {h} {a : T} :
    @CovBy _ frame.toLT (old a : X.Cpl) (rgt h) ↔ ∀ t, X.FLE t a := by
  rw [frame_covBy_iff]
  simp only [key, WithBot.coe_covBy_coe, WithTop.coe_covBy_top, isMax_iff]
  exact Iff.rfl

@[simp] lemma not_covBy_lft {h} {z : X.Cpl} : ¬ @CovBy _ frame.toLT z (lft h) := by
  rw [frame_covBy_iff]; exact fun h' => not_lt_bot h'.1

@[simp] lemma not_rgt_covBy {h} {z : X.Cpl} : ¬ @CovBy _ frame.toLT (rgt h) z := by
  rw [frame_covBy_iff]; exact fun h' => not_top_lt h'.1

@[simp] lemma not_covBy_lft_rgt {h h'} : ¬ @CovBy _ frame.toLT (lft h : X.Cpl) (rgt h') := by
  obtain ⟨a⟩ := X.nonempty
  rintro ⟨-, h''⟩
  exact h'' (c := old a) (show key _ < key _ by simp [key])
    (show key (old a) < key (rgt h') from WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _))

@[simp] lemma not_covBy_rgt_lft {h h'} : ¬ @CovBy _ frame.toLT (rgt h : X.Cpl) (lft h') :=
  not_rgt_covBy

@[simp] lemma not_covBy_old_lft {h} {a : T} : ¬ @CovBy _ frame.toLT (old a : X.Cpl) (lft h) :=
  not_covBy_lft

@[simp] lemma not_covBy_rgt_old {h} {a : T} : ¬ @CovBy _ frame.toLT (rgt h : X.Cpl) (old a) :=
  not_rgt_covBy

@[simp] lemma not_covBy_lft_lft {h h'} : ¬ @CovBy _ frame.toLT (lft h : X.Cpl) (lft h') :=
  not_covBy_lft

@[simp] lemma not_covBy_rgt_rgt {h h'} : ¬ @CovBy _ frame.toLT (rgt h : X.Cpl) (rgt h') :=
  not_rgt_covBy

end Cpl

open Cpl

variable (X) in
/-- **The completion of a 1-truss.** -/
def cpl : OneTrussStr X.Cpl where
  frame := Cpl.frame
  dim := Cpl.dim
  finite := by
    have := X.finite
    let g : X.Cpl → Option (Option T) := fun
      | lft _ => none
      | old a => some (some a)
      | rgt _ => some none
    exact Finite.of_injective g (by rintro (_ | a | _) (_ | b | _) h <;> simp_all [g])
  nonempty := by obtain ⟨a⟩ := X.nonempty; exact ⟨old a⟩
  dim_of_lt := by
    rintro (h1 | a | h1) (h2 | b | h2) hab <;>
      simp only [lt_iff_le_not_ge, old_le_old, old_le_lft, old_le_rgt, lft_le_iff,
        rgt_le_iff, reduceCtorEq, false_and, not_true_eq_false, and_false] at hab <;>
      first
        | exact ⟨dim_of_fmin ‹_› hab.1, rfl⟩
        | exact ⟨dim_of_fmax ‹_› hab.1, rfl⟩
        | exact X.dim_of_lt (lt_iff_le_not_ge.2 hab)
  lt_or_gt_iff := by
    rintro (_ | a | _) (_ | b | _) <;>
      simp only [old_lt_old, old_lt_lft, old_lt_rgt, not_lft_lt, not_rgt_lt, covBy_old_old,
        covBy_lft_old, covBy_old_rgt, not_covBy_lft_lft, not_covBy_rgt_rgt, not_covBy_lft_rgt,
        not_covBy_rgt_lft, not_covBy_old_lft, not_covBy_rgt_old, or_false, false_or]
    exact X.lt_or_gt_iff a b

/-! ### The completion: frame order, closedness, inclusion and retraction -/

namespace Cpl

@[simp] lemma cpl_dim_lft {h} : X.cpl.dim (lft h) = 0 := rfl
@[simp] lemma cpl_dim_old {a : T} : X.cpl.dim (old a) = X.dim a := rfl
@[simp] lemma cpl_dim_rgt {h} : X.cpl.dim (rgt h) = 0 := rfl

lemma cpl_fLE_iff {z w : X.Cpl} : X.cpl.FLE z w ↔ key z ≤ key w := Iff.rfl
lemma cpl_fLT_iff {z w : X.Cpl} : X.cpl.FLT z w ↔ key z < key w := Iff.rfl

@[simp] lemma fLE_lft {h} {z : X.Cpl} : X.cpl.FLE (lft h) z := by
  rw [cpl_fLE_iff]; exact bot_le
@[simp] lemma fLE_rgt {h} {z : X.Cpl} : X.cpl.FLE z (rgt h) := by
  rw [cpl_fLE_iff]; exact le_top
@[simp] lemma fLE_old_old {a b : T} : X.cpl.FLE (old a) (old b) ↔ X.FLE a b := by
  rw [cpl_fLE_iff]; simp [key, fLE_iff]
@[simp] lemma not_fLE_old_lft {a : T} {h} : ¬ X.cpl.FLE (old a) (lft h) := by
  rw [cpl_fLE_iff]; simp [key]
@[simp] lemma not_fLE_rgt_old {a : T} {h} : ¬ X.cpl.FLE (rgt h) (old a) := by
  rw [cpl_fLE_iff]; exact fun h' => not_top_lt (lt_of_le_of_lt h' (WithBot.coe_lt_coe.2
    (WithTop.coe_lt_top _)))
@[simp] lemma not_fLE_rgt_lft {h h'} : ¬ X.cpl.FLE (rgt h) (lft h') := by
  rw [cpl_fLE_iff]; simp [key]
@[simp] lemma fLT_old_old {a b : T} : X.cpl.FLT (old a) (old b) ↔ X.FLT a b := by
  rw [cpl_fLT_iff]; simp [key]; rfl
@[simp] lemma fLT_lft_old {a : T} {h} : X.cpl.FLT (lft h) (old a) := by
  rw [cpl_fLT_iff]; simp [key]
@[simp] lemma fLT_old_rgt {a : T} {h} : X.cpl.FLT (old a) (rgt h) := by
  rw [cpl_fLT_iff]; exact WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)

end Cpl

/-- **The completion is closed.** -/
theorem cpl_isClosed : X.cpl.IsClosed := by
  rintro (_ | a | _) ha
  · simp at ha
  · rw [Cpl.cpl_dim_old] at ha
    refine ⟨?_, ?_⟩
    · by_cases hb : ∃ b, X.FLT b a
      · obtain ⟨b, hb⟩ := hb
        exact ⟨.old b, by simpa using hb⟩
      · have hmin : ∀ t, X.FLE a t := fun t => (X.fLT_or_fLE t a).resolve_left fun h => hb ⟨t, h⟩
        have hL : X.LOpen := (X.lOpen_iff_dim_fmin).2 (eq_fmin hmin ▸ ha)
        exact ⟨.lft hL, Cpl.fLT_lft_old⟩
    · by_cases hb : ∃ b, X.FLT a b
      · obtain ⟨b, hb⟩ := hb
        exact ⟨.old b, by simpa using hb⟩
      · have hmax : ∀ t, X.FLE t a := fun t => (X.fLT_or_fLE a t).resolve_left fun h => hb ⟨t, h⟩
        have hR : X.ROpen := (X.rOpen_iff_dim_fmax).2 (eq_fmax hmax ▸ ha)
        exact ⟨.rgt hR, Cpl.fLT_old_rgt⟩
  · simp at ha

namespace Cpl

/-- The inclusion of the old elements. -/
def inclHom : X.Hom X.cpl where
  toFun := old
  face_mono := fun _ _ h => h
  frame_mono := fun _ _ h => fLE_old_old.2 h

/-- The retraction: a new end goes to the adjacent regular frame end. -/
noncomputable def retr : X.Cpl → T
  | lft _ => X.fmin
  | old a => a
  | rgt _ => X.fmax

@[simp] lemma retr_old (a : T) : retr (old a : X.Cpl) = a := rfl
@[simp] lemma retr_lft {h} : retr (lft h : X.Cpl) = X.fmin := rfl
@[simp] lemma retr_rgt {h} : retr (rgt h : X.Cpl) = X.fmax := rfl

/-- The retraction as a 1-truss map. -/
noncomputable def retrHom : X.cpl.Hom X where
  toFun := retr
  face_mono := by
    rintro (_ | a | _) (_ | b | _) h <;>
      simp only [old_le_old, old_le_lft, old_le_rgt, lft_le_iff, rgt_le_iff,
        reduceCtorEq] at h <;>
      simp only [retr_old, retr_lft, retr_rgt] <;>
      first | exact le_rfl | exact h | (rw [← eq_fmin h]) | (rw [← eq_fmax h])
  frame_mono := by
    rintro (_ | a | _) (_ | b | _) h <;>
      (try simp only [fLE_old_old, not_fLE_old_lft, not_fLE_rgt_old, not_fLE_rgt_lft] at h) <;>
      simp only [retr_old, retr_lft, retr_rgt] <;>
      first | exact h | exact X.fmin_fLE _ | exact X.fLE_fmax _

lemma retr_incl (a : T) : retr (inclHom.toFun a : X.Cpl) = a := rfl

/-- `i ∘ r ≤ id`: the retraction moves an element of the completion only towards its generic
neighbour. -/
lemma incl_retr_le (z : X.Cpl) : old (retr z) ≤ z := by
  rcases z with _ | a | _
  · exact X.fmin_fLE
  · exact le_rfl
  · exact X.fLE_fmax

open scoped Classical in
/-- The new left end of the completion if there is one, otherwise the old frame-first element:
the frame-first element of the completion. -/
noncomputable def bot (X : OneTrussStr T) : X.Cpl := if h : X.LOpen then lft h else old X.fmin

open scoped Classical in
/-- The frame-last element of the completion. -/
noncomputable def top (X : OneTrussStr T) : X.Cpl := if h : X.ROpen then rgt h else old X.fmax

lemma cpl_dim_bot : X.cpl.dim (bot X) = 0 := by
  unfold bot; split_ifs with h
  · rfl
  · exact dim_fmin_of_not_lOpen h

lemma cpl_dim_top : X.cpl.dim (top X) = 0 := by
  unfold top; split_ifs with h
  · rfl
  · exact dim_fmax_of_not_rOpen h

lemma bot_fLE (z : X.Cpl) : X.cpl.FLE (bot X) z := by
  unfold bot; split_ifs with h
  · exact fLE_lft
  · rcases z with h' | a | _
    · exact (h h').elim
    · exact fLE_old_old.2 (X.fmin_fLE a)
    · exact fLE_rgt

lemma fLE_top (z : X.Cpl) : X.cpl.FLE z (top X) := by
  unfold top; split_ifs with h
  · exact fLE_rgt
  · rcases z with _ | a | h'
    · exact fLE_lft
    · exact fLE_old_old.2 (X.fLE_fmax a)
    · exact (h h').elim

lemma eq_bot {z : X.Cpl} (h : ∀ w, X.cpl.FLE z w) : z = bot X :=
  X.cpl.fLE_antisymm' (h _) (bot_fLE z)

lemma eq_top {z : X.Cpl} (h : ∀ w, X.cpl.FLE w z) : z = top X :=
  X.cpl.fLE_antisymm' (fLE_top z) (h _)

lemma bot_eq_lft (h : X.LOpen) : bot X = lft h := by simp [bot, h]

lemma top_eq_rgt (h : X.ROpen) : top X = rgt h := by simp [top, h]

@[simp] lemma retr_bot : retr (bot X) = X.fmin := by
  unfold bot; split_ifs <;> rfl

@[simp] lemma retr_top : retr (top X) = X.fmax := by
  unfold top; split_ifs <;> rfl

end Cpl

/-! ### Functoriality under isomorphisms -/

variable {S : Type v} [PartialOrder S] {Y : OneTrussStr S}

/-- Transport along an order isomorphism is isomorphic to the original 1-truss. -/
def isoOfOrderIso {T' : Type v} [PartialOrder T'] (e : T' ≃o T) : (X.ofOrderIso e).Iso X where
  toOrderIso := e
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

/-- **An isomorphism of 1-trusses from a frame isomorphism preserving dimensions**: the face
order is determined by the frame order and the dimension (`OneTrussStr.le_iff`). -/
def Iso.ofEquiv (e : T ≃ S) (hfr : ∀ a b, Y.FLE (e a) (e b) ↔ X.FLE a b)
    (hdim : ∀ a, Y.dim (e a) = X.dim a) : X.Iso Y :=
  let φ : X.Fr ≃o Y.Fr := ⟨X.toFr.symm.trans (e.trans Y.toFr), fun {a b} => hfr a b⟩
  have hcov : ∀ a b, Y.FCov (e a) (e b) ↔ X.FCov a b := fun a b => by
    rw [fCov_iff, fCov_iff]; exact apply_covBy_apply_iff φ
  { toOrderIso := ⟨e, fun {a b} => by
      rw [X.le_iff, Y.le_iff, e.injective.eq_iff, FAdj, FAdj, hcov, hcov, hdim]⟩
    frame_iff := hfr
    dim_eq := hdim }

lemma Iso.lOpen (e : X.Iso Y) (h : X.LOpen) : Y.LOpen := by
  intro b hb
  have hb' : X.dim (e.toOrderIso.symm b) = 0 := by
    rw [← e.dim_eq, OrderIso.apply_symm_apply]; exact hb
  obtain ⟨c, hc⟩ := h _ hb'
  refine ⟨e.toOrderIso c, ?_⟩
  have := (e.fLT_iff c (e.toOrderIso.symm b)).2 hc
  rwa [OrderIso.apply_symm_apply] at this

lemma Iso.rOpen (e : X.Iso Y) (h : X.ROpen) : Y.ROpen := by
  intro b hb
  have hb' : X.dim (e.toOrderIso.symm b) = 0 := by
    rw [← e.dim_eq, OrderIso.apply_symm_apply]; exact hb
  obtain ⟨c, hc⟩ := h _ hb'
  refine ⟨e.toOrderIso c, ?_⟩
  have := (e.fLT_iff (e.toOrderIso.symm b) c).2 hc
  rwa [OrderIso.apply_symm_apply] at this

/-- The map of completions induced by an isomorphism. -/
def Iso.cplMap (e : X.Iso Y) : X.Cpl → Y.Cpl
  | lft h => lft (e.lOpen h)
  | old a => old (e.toOrderIso a)
  | rgt h => rgt (e.rOpen h)

lemma Iso.fmin_iff (e : X.Iso Y) {a : T} :
    (∀ t, Y.FLE (e.toOrderIso a) t) ↔ ∀ t, X.FLE a t :=
  ⟨fun h t => (e.frame_iff _ _).1 (h _), fun h t => by
    rw [← OrderIso.apply_symm_apply e.toOrderIso t, e.frame_iff]; exact h _⟩

lemma Iso.fmax_iff (e : X.Iso Y) {a : T} :
    (∀ t, Y.FLE t (e.toOrderIso a)) ↔ ∀ t, X.FLE t a :=
  ⟨fun h t => (e.frame_iff _ _).1 (h _), fun h t => by
    rw [← OrderIso.apply_symm_apply e.toOrderIso t, e.frame_iff]; exact h _⟩

/-- **Completion is functorial for isomorphisms.** -/
def Iso.cpl (e : X.Iso Y) : X.cpl.Iso Y.cpl where
  toOrderIso :=
    { toFun := e.cplMap
      invFun := e.symm.cplMap
      left_inv := by rintro (_ | a | _) <;> simp [Iso.cplMap, Iso.symm]
      right_inv := by rintro (_ | a | _) <;> simp [Iso.cplMap, Iso.symm]
      map_rel_iff' := by
        rintro (_ | a | _) (_ | b | _) <;>
          simp [Iso.cplMap, e.fmin_iff, e.fmax_iff] }
  frame_iff := by
    rintro (_ | a | _) (_ | b | _) <;>
      simp [Iso.cplMap, e.frame_iff]
  dim_eq := by
    rintro (_ | a | _) <;> simp [Iso.cplMap, e.dim_eq]

end OneTrussStr

/-! ### The coordinate check: open 1-trusses complete to closed ones -/

namespace Coord

open OneTrussStr OneTrussStr.Cpl

lemma lOpen_open (k : ℕ) : (str (2 * k + 1) 1).LOpen := ((isOpen_iff _).1 (isOpen_open k)).1

lemma rOpen_open (k : ℕ) : (str (2 * k + 1) 1).ROpen := ((isOpen_iff _).1 (isOpen_open k)).2

lemma forall_fLE_iff {n : ℕ} [NeZero n] {d : Fin 2} (a : Coord n d) :
    (∀ t, (str n d).FLE a t) ↔ a.idx.val = 0 :=
  ⟨fun h => Nat.le_zero.1 (str_fLE.1 (h ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩)),
    fun h t => str_fLE.2 (by omega)⟩

lemma forall_le_fLE_iff {n : ℕ} [NeZero n] {d : Fin 2} (a : Coord n d) :
    (∀ t, (str n d).FLE t a) ↔ a.idx.val = n - 1 := by
  refine ⟨fun h => ?_, fun h t => str_fLE.2 (by have := t.idx.isLt; omega)⟩
  have h1 := str_fLE.1 (h ⟨⟨n - 1, by have := NeZero.ne n; omega⟩⟩)
  have := a.idx.isLt
  simp only at h1
  omega

/-- The completion of the open 1-truss of length `k` as a map to positions. -/
def openCplFun (k : ℕ) : (str (2 * k + 1) 1).Cpl → Coord (2 * k + 3) 0
  | lft _ => ⟨⟨0, by omega⟩⟩
  | old a => ⟨⟨a.idx.val + 1, by have := a.idx.isLt; omega⟩⟩
  | rgt _ => ⟨⟨2 * k + 2, by omega⟩⟩

/-- Its inverse. -/
def openCplInv (k : ℕ) (j : Coord (2 * k + 3) 0) : (str (2 * k + 1) 1).Cpl :=
  if j.idx.val = 0 then lft (lOpen_open k)
  else if h : j.idx.val = 2 * k + 2 then rgt (rOpen_open k)
  else old ⟨⟨j.idx.val - 1, by have := j.idx.isLt; omega⟩⟩

/-- **The open 1-truss of length `k` completes to the closed 1-truss with `k + 1` regular
elements** (`𝕋̊_k ↦ 𝕋̄_(k+1)`, the coordinate form of Wei's `Compactification.compact`).  For
`k = 0` the lone regular element completes to the closed interval `s ≺ r ≺ s`. -/
def openCplIso (k : ℕ) : (str (2 * k + 1) 1).cpl.Iso (str (2 * k + 3) 0) :=
  Iso.ofEquiv
    { toFun := openCplFun k
      invFun := openCplInv k
      left_inv := by
        rintro (_ | a | _) <;> (try have := a.idx.isLt) <;> unfold openCplInv <;>
          split_ifs with h0 h1 <;> dsimp only [openCplFun] at * <;> first | rfl | omega
      right_inv := by
        rintro ⟨j⟩
        have := j.isLt
        unfold openCplInv
        split_ifs with h0 h1 <;> apply Coord.ext <;> apply Fin.ext <;>
          dsimp only [openCplFun] at * <;> omega }
    (by
      rintro (_ | a | _) (_ | b | _) <;>
        simp only [Equiv.coe_fn_mk, openCplFun, str_fLE, fLE_lft, fLE_rgt, fLE_old_old,
          not_fLE_old_lft, not_fLE_rgt_old, not_fLE_rgt_lft, iff_true, iff_false] <;>
        (try have := a.idx.isLt) <;> (try have := b.idx.isLt) <;> omega)
    (by
      rintro (_ | a | _) <;>
        simp only [Equiv.coe_fn_mk, openCplFun, str_dim, cpl_dim_old, cpl_dim_lft, cpl_dim_rgt,
          Coord.dim, Fin.ext_iff, Fin.val_zero, Fin.val_one] <;> omega)

end Coord

namespace OneTrussStr

end OneTrussStr

open OneTrussStr OneTrussStr.Cpl

/-! ### Completing singular maps and bordisms -/

namespace SingMap

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w} [PartialOrder U]
  {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-- A singular frame-first element is the frame-first element `fmin`. -/
lemma not_lOpen_of_fmin {s : T} (hs : X.dim s = 0) (h : ∀ t, X.FLE s t) : ¬ X.LOpen := by
  intro hL; obtain ⟨b, hb⟩ := hL s hs; exact X.not_fLT_of_fLE (h b) hb

lemma not_rOpen_of_fmax {s : T} (hs : X.dim s = 0) (h : ∀ t, X.FLE t s) : ¬ X.ROpen := by
  intro hR; obtain ⟨b, hb⟩ := hR s hs; exact X.not_fLT_of_fLE (h b) hb

variable (f : SingMap X Y)

/-- The completed singular map on singular elements: new ends go to the frame ends. -/
noncomputable def cplFun : {z : X.Cpl // X.cpl.dim z = 0} → {w : Y.Cpl // Y.cpl.dim w = 0}
  | ⟨.lft _, _⟩ => ⟨bot Y, cpl_dim_bot⟩
  | ⟨.old a, h⟩ => ⟨.old (f.toFun ⟨a, h⟩).1, (f.toFun ⟨a, h⟩).2⟩
  | ⟨.rgt _, _⟩ => ⟨top Y, cpl_dim_top⟩

@[simp] lemma cplFun_lft {h} {h'} : (f.cplFun ⟨.lft h, h'⟩).1 = bot Y := rfl
@[simp] lemma cplFun_old {a : T} {h} : (f.cplFun ⟨.old a, h⟩).1 = .old (f.toFun ⟨a, h⟩).1 := rfl
@[simp] lemma cplFun_rgt {h} {h'} : (f.cplFun ⟨.rgt h, h'⟩).1 = top Y := rfl

/-- **The completion of a singular map**, a singular map between the completions. -/
noncomputable def cpl : SingMap X.cpl Y.cpl where
  toFun := f.cplFun
  mono := by
    rintro ⟨_ | a | _, ha⟩ ⟨_ | b | _, hb⟩ h <;>
      simp only [fLE_old_old, not_fLE_old_lft, not_fLE_rgt_old, not_fLE_rgt_lft] at h <;>
      simp only [cplFun_lft, cplFun_old, cplFun_rgt] <;>
      first
        | exact bot_fLE _
        | exact fLE_top _
        | exact fLE_old_old.2 (f.mono ⟨a, ha⟩ ⟨b, hb⟩ h)
  lower := by
    rintro ⟨_ | a | h, ha⟩ hmin w
    · exact bot_fLE w
    · have hX : ∀ t, X.FLE a t := fun t => fLE_old_old.1 (hmin (.old t))
      have hY := f.lower ⟨a, ha⟩ hX
      have hnY := not_lOpen_of_fmin (f.toFun ⟨a, ha⟩).2 hY
      rcases w with hw | b | _
      · exact (hnY hw).elim
      · exact fLE_old_old.2 (hY b)
      · exact fLE_rgt
    · obtain ⟨t⟩ := X.nonempty
      exact (not_fLE_rgt_old (hmin (.old t))).elim
  upper := by
    rintro ⟨h | a | _, ha⟩ hmax w
    · obtain ⟨t⟩ := X.nonempty
      exact (not_fLE_old_lft (hmax (.old t))).elim
    · have hX : ∀ t, X.FLE t a := fun t => fLE_old_old.1 (hmax (.old t))
      have hY := f.upper ⟨a, ha⟩ hX
      have hnY := not_rOpen_of_fmax (f.toFun ⟨a, ha⟩).2 hY
      rcases w with _ | b | hw
      · exact fLE_lft
      · exact fLE_old_old.2 (hY b)
      · exact (hnY hw).elim
    · exact fLE_top w

@[simp] lemma cpl_toFun {z} : f.cpl.toFun z = f.cplFun z := rfl

/-- Singular rows of the completion. -/
lemma cpl_rel_sing {z : X.Cpl} (hz : X.cpl.dim z = 0) (w : Y.Cpl) :
    f.cpl.rel z w ↔ w = (f.cplFun ⟨z, hz⟩).1 :=
  ⟨fun h => f.cpl.rel_sing hz h, fun h => Or.inl ⟨hz, h⟩⟩

/-- **On old elements the completed bordism is the original one.** -/
theorem cpl_rel_old_old {a : T} {b : S} : f.cpl.rel (.old a) (.old b) ↔ f.rel a b := by
  constructor
  · rintro (⟨h0, hb⟩ | ⟨h1, h⟩)
    · exact Or.inl ⟨h0, Cpl.old.inj hb⟩
    · refine Or.inr ⟨h1, fun s => ?_⟩
      obtain ⟨h₁, h₂⟩ := h ⟨.old s.1, s.2⟩
      exact ⟨fun hs => fLE_old_old.1 (h₁ (fLT_old_old.2 hs)),
        fun hs => fLE_old_old.1 (h₂ (fLT_old_old.2 hs))⟩
  · rintro (⟨h0, rfl⟩ | ⟨h1, h⟩)
    · exact Or.inl ⟨h0, rfl⟩
    · refine Or.inr ⟨h1, ?_⟩
      rintro ⟨_ | s | _, hs⟩
      · exact ⟨fun _ => bot_fLE _, fun h' => (not_fLE_old_lft (X.cpl.fLE_of_fLT h')).elim⟩
      · exact ⟨fun h' => fLE_old_old.2 ((h ⟨s, hs⟩).1 (fLT_old_old.1 h')),
          fun h' => fLE_old_old.2 ((h ⟨s, hs⟩).2 (fLT_old_old.1 h'))⟩
      · refine ⟨fun h' => ?_, fun _ => fLE_top _⟩
        exact (X.cpl.not_fLT_of_fLE (fLE_rgt (z := .old a)) h').elim

/-- A singular map relates the frame-first elements. -/
lemma rel_fmin : f.rel X.fmin Y.fmin := by
  rcases dim_eq_zero_or_one (X := X) X.fmin with h0 | h1
  · refine Or.inl ⟨h0, (eq_fmin (f.lower ⟨_, h0⟩ X.fmin_fLE)).symm⟩
  · exact Or.inr ⟨h1, fun s => ⟨fun hs => (X.not_fLT_of_fLE (X.fmin_fLE _) hs).elim,
      fun _ => Y.fmin_fLE _⟩⟩

/-- A singular map relates the frame-last elements. -/
lemma rel_fmax : f.rel X.fmax Y.fmax := by
  rcases dim_eq_zero_or_one (X := X) X.fmax with h0 | h1
  · refine Or.inl ⟨h0, (eq_fmax (f.upper ⟨_, h0⟩ X.fLE_fmax)).symm⟩
  · exact Or.inr ⟨h1, fun s => ⟨fun _ => Y.fLE_fmax _,
      fun hs => (X.not_fLT_of_fLE (X.fLE_fmax _) hs).elim⟩⟩

/-- **The retraction carries the completed bordism to the original one.** -/
theorem cpl_rel_retr {z : X.Cpl} {w : Y.Cpl} (h : f.cpl.rel z w) : f.rel (retr z) (retr w) := by
  rcases z with hz | a | hz
  · obtain rfl := (f.cpl_rel_sing (z := .lft hz) rfl w).1 h
    show f.rel X.fmin (retr (bot Y))
    rw [retr_bot]; exact f.rel_fmin
  · rcases dim_eq_zero_or_one (X := X) a with ha | ha
    · obtain rfl := (f.cpl_rel_sing (z := .old a) ha w).1 h
      exact Or.inl ⟨ha, rfl⟩
    · rcases w with hw | b | hw
      · -- no singular element lies frame-before `a`
        rw [retr_old, retr_lft]
        refine Or.inr ⟨ha, fun s => ⟨fun hs => ?_, fun _ => Y.fmin_fLE _⟩⟩
        have := (f.cpl.rel_reg (a := .old a) ha h ⟨.old s.1, s.2⟩).1 (fLT_old_old.2 hs)
        exact (not_fLE_old_lft this).elim
      · exact (f.cpl_rel_old_old).1 h
      · rw [retr_old, retr_rgt]
        refine Or.inr ⟨ha, fun s => ⟨fun _ => Y.fLE_fmax _, fun hs => ?_⟩⟩
        have := (f.cpl.rel_reg (a := .old a) ha h ⟨.old s.1, s.2⟩).2 (fLT_old_old.2 hs)
        exact (not_fLE_rgt_old this).elim
  · obtain rfl := (f.cpl_rel_sing (z := .rgt hz) rfl w).1 h
    show f.rel X.fmax (retr (top Y))
    rw [retr_top]; exact f.rel_fmax

/-- A new left end is related to an old element only if the left end of the target is
singular. -/
theorem cpl_rel_lft_old {h} {b : S} (hr : f.cpl.rel (.lft h : X.Cpl) (.old b)) : ¬ Y.LOpen := by
  intro hY
  have : (Cpl.old b : Y.Cpl) = bot Y := (f.cpl_rel_sing rfl _).1 hr
  rw [bot_eq_lft hY] at this
  exact absurd this (by simp)

theorem cpl_rel_rgt_old {h} {b : S} (hr : f.cpl.rel (.rgt h : X.Cpl) (.old b)) : ¬ Y.ROpen := by
  intro hY
  have : (Cpl.old b : Y.Cpl) = top Y := (f.cpl_rel_sing rfl _).1 hr
  rw [top_eq_rgt hY] at this
  exact absurd this (by simp)

/-- Completion preserves composites of singular maps. -/
lemma cplFun_comp (g : SingMap Y Z) (k : SingMap X Z) (h : ∀ s, g.toFun (f.toFun s) = k.toFun s)
    (s : {z : X.Cpl // X.cpl.dim z = 0}) : g.cplFun (f.cplFun s) = k.cplFun s := by
  rcases s with ⟨_ | a | _, ha⟩
  · exact Subtype.ext (eq_bot (g.cpl.lower ⟨bot Y, cpl_dim_bot⟩ bot_fLE))
  · exact Subtype.ext (congrArg (fun x : {c // Z.dim c = 0} => (Cpl.old x.1 : Z.Cpl)) (h ⟨a, ha⟩))
  · exact Subtype.ext (eq_top (g.cpl.upper ⟨top Y, cpl_dim_top⟩ fLE_top))

/-- Completion preserves the identity. -/
lemma cplFun_id (f : SingMap X X) (h : ∀ s, f.toFun s = s) (s : {z : X.Cpl // X.cpl.dim z = 0}) :
    f.cplFun s = s := by
  rcases s with ⟨hl | a | hr, ha⟩
  · exact Subtype.ext (bot_eq_lft hl)
  · exact Subtype.ext (congrArg (fun x : {c // X.dim c = 0} => (Cpl.old x.1 : X.Cpl)) (h ⟨a, ha⟩))
  · exact Subtype.ext (top_eq_rgt hr)

end SingMap

namespace IsBordism

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w} [PartialOrder U]
  {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U} {R : T → S → Prop}

/-- The singular map of a bordism. -/
noncomputable def singMap (h : IsBordism X Y R) : SingMap X Y :=
  (Bordism.ofIsBordism h).toSingMap

lemma rel_singMap (h : IsBordism X Y R) (s : {a // X.dim a = 0}) : R s.1 (h.singMap.toFun s).1 :=
  (Bordism.ofIsBordism h).rel_sing s

/-- A bordism is the bordism of its singular map. -/
lemma eq_singMap_rel (h : IsBordism X Y R) : R = h.singMap.rel :=
  h.eq_of_sing h.singMap.isBordism_rel fun a b ha =>
    (h.rel_iff_of_dim_eq_zero ha (h.singMap.toFun ⟨a, ha⟩).2 (h.rel_singMap ⟨a, ha⟩) b).trans
      ⟨fun e => Or.inl ⟨ha, e⟩, fun e => h.singMap.rel_sing ha e⟩

/-- **The completed bordism** `X.cpl ⇸ Y.cpl`. -/
noncomputable def cplRel (h : IsBordism X Y R) : X.Cpl → Y.Cpl → Prop := h.singMap.cpl.rel

theorem isBordism_cplRel (h : IsBordism X Y R) : IsBordism X.cpl Y.cpl h.cplRel :=
  h.singMap.cpl.isBordism_rel

/-- The completed bordism restricts to the original one. -/
@[simp] theorem cplRel_old_old (h : IsBordism X Y R) {a : T} {b : S} :
    h.cplRel (.old a) (.old b) ↔ R a b := by
  rw [cplRel, SingMap.cpl_rel_old_old, ← h.eq_singMap_rel]

/-- The retraction carries the completed bordism to the original one. -/
theorem cplRel_retr (h : IsBordism X Y R) {z : X.Cpl} {w : Y.Cpl} (hr : h.cplRel z w) :
    R (retr z) (retr w) := by
  rw [h.eq_singMap_rel]; exact h.singMap.cpl_rel_retr hr

theorem cplRel_lft_old (h : IsBordism X Y R) {hl} {b : S}
    (hr : h.cplRel (.lft hl : X.Cpl) (.old b)) : ¬ Y.LOpen :=
  h.singMap.cpl_rel_lft_old hr

theorem cplRel_rgt_old (h : IsBordism X Y R) {hl} {b : S}
    (hr : h.cplRel (.rgt hl : X.Cpl) (.old b)) : ¬ Y.ROpen :=
  h.singMap.cpl_rel_rgt_old hr

/-- **The completion of the identity bordism is the identity**: the completed face order. -/
theorem cplRel_iff_le {R : T → T → Prop} (h : IsBordism X X R) (hR : ∀ a b, R a b ↔ a ≤ b)
    (z w : X.Cpl) : h.cplRel z w ↔ z ≤ w := by
  have hid : ∀ s, h.singMap.toFun s = s := fun s =>
    Subtype.ext (h.sing_unique s.1 _ _ (h.singMap.toFun s).2 s.2 (h.rel_singMap s)
      ((hR _ _).2 le_rfl) s.2)
  have := h.isBordism_cplRel.eq_of_sing (IsBordism.id X.cpl) fun z w hz => by
    rw [cplRel, SingMap.cpl_rel_sing _ hz, SingMap.cplFun_id _ hid]
    exact ⟨fun e => e ▸ le_rfl, fun e => (X.cpl.eq_of_le_of_dim_eq_zero e hz).symm⟩
  rw [this]

/-- **Completed bordisms compose**: if `R'' ⊇ R ; R'` then the completed relations satisfy the
same inclusion. -/
theorem cplRel_trans {R' : S → U → Prop} {R'' : T → U → Prop} (h : IsBordism X Y R)
    (h' : IsBordism Y Z R') (h'' : IsBordism X Z R'') (hc : ∀ a b c, R a b → R' b c → R'' a c)
    {z : X.Cpl} {w : Y.Cpl} {v : Z.Cpl} (hzw : h.cplRel z w) (hwv : h'.cplRel w v) :
    h''.cplRel z v := by
  have hk : ∀ s, h'.singMap.toFun (h.singMap.toFun s) = h''.singMap.toFun s := fun s =>
    Subtype.ext (h''.sing_unique s.1 _ _ (h'.singMap.toFun _).2 (h''.singMap.toFun s).2
      (hc _ _ _ (h.rel_singMap s) (h'.rel_singMap _)) (h''.rel_singMap s) s.2)
  have := (h.isBordism_cplRel.comp h'.isBordism_cplRel).eq_of_sing h''.isBordism_cplRel
    fun z v hz => by
      show (∃ w, h.singMap.cpl.rel z w ∧ h'.singMap.cpl.rel w v) ↔ h''.singMap.cpl.rel z v
      rw [h''.singMap.cpl_rel_sing hz v, ← SingMap.cplFun_comp _ _ _ hk]
      constructor
      · rintro ⟨w, hzw, hwv⟩
        rw [(h.singMap.cpl_rel_sing hz w).1 hzw] at hwv
        exact (h'.singMap.cpl_rel_sing (h.singMap.cplFun ⟨z, hz⟩).2 v).1 hwv
      · intro e
        exact ⟨_, (h.singMap.cpl_rel_sing hz _).2 rfl,
          (h'.singMap.cpl_rel_sing (h.singMap.cplFun ⟨z, hz⟩).2 v).2 e⟩
  have h3 : (fun z v => ∃ w, h.cplRel z w ∧ h'.cplRel w v) z v := ⟨w, hzw, hwv⟩
  rw [this] at h3
  exact h3

end IsBordism

end FCT.Truss
