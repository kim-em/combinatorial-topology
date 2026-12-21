module

public import FCT.Tangle.Sides
public import FCT.Geometry.LocalBrace

/-!
# Frame reflection (Wei Def 4.8)

The frame reflection of a tower in direction `i` reverses the frame order of every fibre of
level `i` and keeps everything else: the total posets, the projections, the dimensions and the
labels (Wei's thesis Def 4.8; TT `FrameReflection.lean` `bundle`, `reflect`, `labelled`,
`reflect_invol`, `labelled_invol`, `source_reflect`, `target_reflect`; statements only).  Since a
native tower stores the frame order of a fibre as data next to its face order, the reflection is
a change of that datum only, and it is an involution on the nose.

## Main declarations

* `OneTrussStr.frameRev`: the same face order and dimensions, the reversed frame order; it is an
  involution (`frameRev_frameRev`), keeps openness (`IsOpen.frameRev`) and swaps the frame ends
  (`frameEnd_frameRev`).
* `IsBordism.frameRev`: a bordism stays a bordism between the reflected 1-trusses.
* `Bundle.frameRev`, with `Bundle.endSec_frameRev`: reflecting a bundle swaps its end sections,
  so it swaps the two sides in its direction (Wei `source_reflect`, `target_reflect`).
* **`STower.reflect T i`** and **`LSTower.reflect A i`**, reflection in direction `i`, with
  `reflect_reflect` (Wei `reflect_invol`, `labelled_invol`), `isFibOpen_reflect` and
  `dimSig_reflect`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-- The other frame end. -/
def FrameEnd.swap : FrameEnd → FrameEnd
  | .lower => .upper
  | .upper => .lower

@[simp] lemma FrameEnd.swap_swap (e : FrameEnd) : e.swap.swap = e := by cases e <;> rfl

namespace OneTrussStr

variable {T : Type*} [PartialOrder T] (X : OneTrussStr T)

/-- **The frame reflection of a 1-truss**: the same face order and dimensions, the reversed frame
order. -/
def frameRev : OneTrussStr T where
  frame := (inferInstance : LinearOrder X.Frᵒᵈ)
  dim := X.dim
  finite := X.finite
  nonempty := X.nonempty
  dim_of_lt := X.dim_of_lt
  lt_or_gt_iff a b := by
    rw [X.lt_or_gt_iff a b, or_comm]
    exact Iff.or (toDual_covBy_toDual_iff (α := X.Fr)).symm
      (toDual_covBy_toDual_iff (α := X.Fr)).symm

variable {X}

@[simp] lemma frameRev_dim : X.frameRev.dim = X.dim := rfl

lemma frameRev_fLE {a b : T} : X.frameRev.FLE a b ↔ X.FLE b a := Iff.rfl

lemma frameRev_fLT {a b : T} : X.frameRev.FLT a b ↔ X.FLT b a := Iff.rfl

/-- A 1-truss structure is determined by its frame order and its dimensions. -/
lemma ext_of_fLE {Y : OneTrussStr T} (hf : ∀ a b, X.FLE a b ↔ Y.FLE a b) (hd : X.dim = Y.dim) :
    X = Y := by
  obtain ⟨fr, d, h₁, h₂, h₃, h₄⟩ := X
  obtain ⟨fr', d', h₁', h₂', h₃', h₄'⟩ := Y
  obtain rfl : fr = fr' := LinearOrder.ext hf
  obtain rfl : d = d' := hd
  rfl

variable (X)

/-- **Frame reflection is an involution.** -/
@[simp] theorem frameRev_frameRev : X.frameRev.frameRev = X :=
  ext_of_fLE (fun _ _ => Iff.rfl) rfl

variable {X}

/-- Reflection keeps openness. -/
theorem IsOpen.frameRev (h : X.IsOpen) : X.frameRev.IsOpen := fun a ha =>
  ⟨(h a ha).2, (h a ha).1⟩

/-- **Reflection swaps the frame ends.** -/
theorem frameEnd_frameRev (e : FrameEnd) : X.frameRev.frameEnd e = X.frameEnd e.swap := by
  cases e
  · exact (eq_fmin (X := X.frameRev) fun t => X.fLE_fmax t).symm
  · exact (eq_fmax (X := X.frameRev) fun t => X.fmin_fLE t).symm

end OneTrussStr

/-- **Bordisms stay bordisms between the reflected 1-trusses.** -/
theorem IsBordism.frameRev {T S : Type*} [PartialOrder T] [PartialOrder S] {X : OneTrussStr T}
    {Y : OneTrussStr S} {R : T → S → Prop} (h : IsBordism X Y R) :
    IsBordism X.frameRev Y.frameRev R where
  nonempty := h.nonempty
  mono := h.mono
  sing_exists := h.sing_exists
  sing_unique := h.sing_unique
  reg_exists := h.reg_exists
  reg_unique := h.reg_unique
  bimono _ _ _ _ ha hb h₁ h₂ := h.bimono ha hb h₂ h₁

namespace Bundle

variable {B : Type*} [PartialOrder B] {E : Type*} [PartialOrder E] (p : Bundle B E)

/-- **The frame reflection of a bundle**: every fibre reflected. -/
def frameRev : Bundle B E where
  proj := p.proj
  fibre x := (p.fibre x).frameRev
  arrow _ _ h := (p.arrow h).frameRev

@[simp] theorem frameRev_frameRev : p.frameRev.frameRev = p := by
  obtain ⟨proj, fib, arr⟩ := p
  simp only [frameRev]
  congr

@[simp] lemma frameRev_dim : p.frameRev.dim = p.dim := rfl

/-- **Reflection swaps the end sections**, so it swaps the sides in its direction (Wei
`source_reflect`, `target_reflect`). -/
theorem endSec_frameRev (ho : ∀ x, (p.fibre x).IsOpen) (e : FrameEnd) :
    p.frameRev.endSec (fun x => (ho x).frameRev) e = p.endSec ho e.swap := by
  ext x
  exact congrArg Subtype.val ((p.fibre x).frameEnd_frameRev e)

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **Frame reflection of a tower in direction `i`** (Wei `reflect`): the bundle of level `i + 1`
reflected, the others kept. -/
def reflect : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → Fin n → STower B n F
  | _, _, base, i => i.elim0
  | _, _, snoc T p, i => Fin.lastCases (snoc T p.frameRev) (fun i => snoc (reflect T i) p) i

@[simp] lemma reflect_last {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) :
    (snoc T p).reflect (Fin.last n) = snoc T p.frameRev := by
  simp [reflect]

@[simp] lemma reflect_castSucc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F)
    (i : Fin n) : (snoc T p).reflect i.castSucc = snoc (T.reflect i) p := by
  simp [reflect]

/-- **Frame reflection is an involution** (Wei `reflect_invol`). -/
@[simp] theorem reflect_reflect : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (i : Fin n),
    (T.reflect i).reflect i = T
  | _, _, base, i => i.elim0
  | _, _, snoc T p, i => by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [reflect_reflect T i]

/-- Reflection keeps fibrewise openness. -/
theorem isFibOpen_reflect : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (i : Fin n),
    (T.reflect i).IsFibOpen ↔ T.IsFibOpen
  | _, _, base, i => i.elim0
  | _, _, snoc T p, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [reflect_last]
      exact and_congr Iff.rfl ⟨fun h x => (OneTrussStr.frameRev_frameRev (p.fibre x)) ▸ (h x).frameRev,
        fun h x => (h x).frameRev⟩
    | cast i =>
      rw [reflect_castSucc]
      exact and_congr (isFibOpen_reflect T i) Iff.rfl

/-- Reflection keeps the projection to the base. -/
theorem proj_reflect : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (i : Fin n),
    (T.reflect i).proj = T.proj
  | _, _, base, i => i.elim0
  | _, _, snoc T p, i => by
    induction i using Fin.lastCases with
    | last => rw [reflect_last]; rfl
    | cast i => rw [reflect_castSucc, proj_snoc, proj_snoc, proj_reflect T i]

/-- Reflection keeps dimension signatures. -/
theorem dimSig_reflect : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (i : Fin n),
    (T.reflect i).dimSig = T.dimSig
  | _, _, base, i => i.elim0
  | _, _, snoc T p, i => by
    induction i using Fin.lastCases with
    | last => rw [reflect_last]; rfl
    | cast i =>
      rw [reflect_castSucc]
      funext x
      rw [dimSig_snoc, dimSig_snoc, dimSig_reflect T i]

end STower

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {n : ℕ}

/-- **The frame reflection of a labelled tower in direction `i`** (Wei `FrameReflection.labelled`):
the same cells and labels. -/
def reflect (A : LSTower B n C) (i : Fin n) : LSTower B n C :=
  ⟨A.top, A.tower.reflect i, A.label⟩

/-- **Labelled frame reflection is an involution** (Wei `labelled_invol`). -/
@[simp] theorem reflect_reflect (A : LSTower B n C) (i : Fin n) : (A.reflect i).reflect i = A := by
  obtain ⟨F, T, L⟩ := A
  simp only [reflect, STower.reflect_reflect]

end LSTower

end FCT.Truss
