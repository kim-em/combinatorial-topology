module

public import Diagram.Typing.Boundary

/-!
# Diagram.Typing.ConesTyped — atomic cones are typed

`ConesTyped P` says every atomic cone of the presentation is locally typed. `conesTyped?`
decides it (`conesTyped?_sound`), so the kernel discharges it for a concrete presentation.
`BoundariesTyped P` says the declared boundaries are typed, decided by `boundariesTyped?`
(`boundariesTyped?_sound`).

For the general argument (Dorn, `anc.tex`, construction "Adjoining a generating
`k`-morphism"), a point of an `(m+1)`-diagram at a regular height is typed when its point in the
regular slice is typed (`pointTypedD_reg_up`). This is the converse of `localTypedD_reg` and
needs no hypothesis on the cones. So a dense diagram is typed when its regular slices are typed
and its points at singular heights are typed (`localTypedD_of_parts`), and a checked code is
typed when its regular slices and its points at singular heights are (`localTyped_of_parts`).
For an atomic cone the regular slices are its source and target, which are typed whenever the
declared boundaries are.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## The decision procedure -/

/-- **Atomic cones are typed**: the atomic cone of every generator is locally typed. -/
def ConesTyped (P : CheckedPres) : Prop :=
  ∀ (g : Gen) (k : Nat) (cg : Diag k), coneOf P g = some ⟨k, cg⟩ → LocalTyped P k cg

/-- One cone is typed. -/
def coneTyped? (P : CheckedPres) : Option (Σ n, Diag n) → Bool
  | some ⟨k, cg⟩ => checkLocalF P k cg
  | none => true

/-- **The decision procedure for `ConesTyped`**: every compiled atomic cone passes the
checker. -/
def conesTyped? (P : CheckedPres) : Bool := P.cones.all (coneTyped? P)

theorem conesTyped?_sound {P : CheckedPres} (h : conesTyped? P = true) : ConesTyped P := by
  intro g k cg hc
  unfold coneOf at hc
  split at hc
  · rename_i c hgc
    split at hc
    · obtain rfl := Option.some.inj hc
      have hmem : some ⟨k, cg⟩ ∈ P.cones := List.mem_of_getElem? hgc
      have := List.all_eq_true.mp h _ hmem
      simp only [coneTyped?, checkLocalF_eq] at this
      exact (checkLocal_iff P k cg).mp this
    · cases hc
  · cases hc

/-- **Declared boundaries are typed**: both sides of every declaration with a boundary, cells and
relations alike, are locally typed. Compilation checks only that they are well formed, so this is
the hypothesis of the general theorem that atomic cones are typed. -/
def BoundariesTyped (P : CheckedPres) : Prop :=
  ∀ decl ∈ P.pres.gens, ∀ b : BdryPair, decl.bdry = some b →
    LocalTyped P b.n b.src ∧ LocalTyped P b.n b.tgt

/-- The boundary of one declaration is typed. -/
def bdryTyped? (P : CheckedPres) (decl : GenDecl) : Bool :=
  match decl.bdry with
  | some b => checkLocalF P b.n b.src && checkLocalF P b.n b.tgt
  | none => true

/-- **The decision procedure for `BoundariesTyped`**. -/
def boundariesTyped? (P : CheckedPres) : Bool := P.pres.gens.all (bdryTyped? P)

theorem boundariesTyped?_sound {P : CheckedPres} (h : boundariesTyped? P = true) :
    BoundariesTyped P := by
  intro decl hmem b hb
  have := List.all_eq_true.mp h _ hmem
  simp only [bdryTyped?, hb, checkLocalF_eq, Bool.and_eq_true] at this
  exact ⟨(checkLocal_iff P _ _).mp this.1, (checkLocal_iff P _ _).mp this.2⟩

/-! ## Points at regular heights -/

variable {P : CheckedPres}

/-- **A point at a regular height is typed when its point in the slice is.** -/
theorem pointTypedD_reg_up {m : Nat} (Z : Zigzag (LL P.sig m)) (i : Fin (Z.len + 1))
    {p : List Height} (h : PointTypedD P m (Z.reg i) p) :
    PointTypedD P (m + 1) Z (.regular i.val :: p) := by
  obtain ⟨c, hc, hpos, G, hG, N, hN, hnf⟩ := (pointTypedD_iff P m _ p).mp h
  refine (pointTypedD_iff P (m + 1) Z _).mpr
    ⟨c, by rw [labD_reg' Z i]; exact hc, hpos, _, refSide_succ hG,
      (Zigzag.identity N : (LL P.sig (m + 1)).Obj), ?_, ?_⟩
  · rw [nbRes_reg' Z i]
    unfold resReg
    unfold nbRes at hN
    obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.mp hN
    rw [he, Option.bind_some, hr]
    rfl
  · rw [nf_identity, nf_identity, hnf]

/-- **A dense diagram is typed when its regular slices and its points at singular heights
are.** -/
theorem localTypedD_of_parts {m : Nat} {Z : Zigzag (LL P.sig m)}
    (hr : ∀ i, LocalTypedD P m (Z.reg i))
    (hs : ∀ (j : Fin Z.len) q, (PtOps.iter (labLevel P.sig) m).le (Z.sing j) q q →
      PointTypedD P (m + 1) Z (.singular j.val :: q)) :
    LocalTypedD P (m + 1) Z := by
  intro p hp
  match p, hp with
  | [], hp => simp [PtOps.iter, PtOps.zz, leZ] at hp
  | .regular i :: q, hp =>
    obtain ⟨hi, hq⟩ := (le_reg_iff Z i q).mp hp
    exact pointTypedD_reg_up Z ⟨i, hi⟩ (hr _ q hq)
  | .singular j :: q, hp =>
    obtain ⟨hj, hq⟩ := (le_sing_iff Z j q).mp hp
    exact hs ⟨j, hj⟩ q hq

/-- With non-degenerate cones, **a dense diagram is typed iff its regular slices and its points
at singular heights are**. -/
theorem localTypedD_iff_parts (hN : ConesNondeg P) {m : Nat} {Z : Zigzag (LL P.sig m)} :
    LocalTypedD P (m + 1) Z ↔ (∀ i, LocalTypedD P m (Z.reg i)) ∧
      ∀ (j : Fin Z.len) q, (PtOps.iter (labLevel P.sig) m).le (Z.sing j) q q →
        PointTypedD P (m + 1) Z (.singular j.val :: q) :=
  ⟨fun h => ⟨localTypedD_reg hN h, fun j q hq => h _ ((le_sing_iff Z j q).mpr ⟨j.isLt, hq⟩)⟩,
    fun ⟨hr, hs⟩ => localTypedD_of_parts hr hs⟩

end Diagram.Typing
