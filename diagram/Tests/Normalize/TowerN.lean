import Diagram.Theory.Normalize.TowerN
import Tests.Normalize.LBundle

/-!
# Tests.Normalize.TowerN — the tower normaliser, and where terminality fails

Kernel-checked (`decide`) runs of `normalizeN` at heights 2 and 3, and two towers with
no terminal coarsening in the law-free model (`not_exists_isTop_one`,
`not_exists_isTop_two`).

* Height 2: the bottom is one interval with two singulars.  The top cross labels are
  not identities over the leg `r₁ → s₀`, so the top singular over `r₁` is pinned.  The
  normal form keeps it and its images over `s₀` and `s₁`, so the bottom singular `s₁` is
  nontrivially labelled (the fibres over `r₂` and `s₁` differ).  The top coarsening that
  retains everything lets the bottom delete `s₁`.
* Height 3: the tower of `Tests.Normalize.LBundle`, whose top has no pins beyond its
  nontrivially labelled singulars.  The reclassified middle bundle acquires a pin, and
  the same thing happens one level down.

Pins are an artefact of the law-free model (in the real theory cross labels are
determined by the fibre labels), so this is not a counterexample to Thm. 2.45.
-/

namespace Tests.Normalize.TowerN

open Diagram.Theory.Shape Diagram.Theory.Normalize Tests.Normalize Tests.Normalize.LBundle

/-- The coarsening retaining every singular. -/
def keepAll {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor] {B : OBundle} {X : B.Labels L}
    {cr : B.Cross L} : LBCoarsening B X cr :=
  BCoarsening.ofFamily B (B.aug X cr) (fun _ _ => true) (fun _ _ _ => rfl) fun _ _ _ => rfl

/-! ### Height 2 -/

/-- Shape of height 1: the bottom interval `E1` over the point. -/
def S1 : TShape 1 := ⟨(), E1, φ1⟩

/-- The leg `r₁ → s₀` of the bottom interval. -/
def leg10 : Fin (E1.total φ1).na := E1.leg φ1 0 (⟨1, by decide⟩ : Fin 4)

/-- Top cross labels: `(false, true)` at the singular over the leg `r₁ → s₀`, identities
elsewhere. -/
def crY : E2.toO.Cross PB := fun e x =>
  if e = leg10 ∧ x.val = 1 then (false, true) else (false, false)

/-- The height-2 tower: fibres of length 1, trivially labelled, over the bottom interval. -/
def T2 : Tower 1 PB := ⟨S1, E2, fun _ => thin 1 [false, false, false], crY⟩

def R2 : TowerNC 1 T2 := ⟨keepAll, normalizeLB _ _ _⟩

-- The normal form retains the top singulars over `s₀`, `r₁`, `s₁`, then both bottom ones.
example : List.ofFn (fun i : Fin 5 => (normalizeN 1 T2).1.ret i j0) =
    [false, true, true, true, false] := by decide +kernel
theorem nf2_bottom : List.ofFn (fun j : Fin 2 => (normalizeN 1 T2).2.ret j0 j) = [true, true] := by
  decide +kernel
-- Over the coarsening retaining everything, the bottom deletes `s₁`.
theorem R2_bottom : List.ofFn (fun j : Fin 2 => R2.2.ret j0 j) = [true, false] := by
  decide +kernel

/-- **No terminal tower coarsening at height 2** in the law-free model. -/
theorem T2_not_exists_isTop : ¬ ∃ R : TowerNC 1 T2, IsTop R :=
  not_exists_isTop_one R2 j0 ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel)

theorem T2_not_compat : ¬ Compat 1 T2 := fun h =>
  T2_not_exists_isTop ⟨_, normalizeN_isTop 1 T2 h⟩

/-! ### Height 3 -/

/-- The height-3 tower of `Tests.Normalize.LBundle`. -/
def T3 : Tower 2 PB := ⟨⟨S1, E2, φ2⟩, E3, X3, cr3⟩

def R3 : TowerNC 2 T3 := ⟨keepAll, keepAll, normalizeLB _ _ _⟩

-- `normalizeN` runs the three stages of `Tests.Normalize.LBundle`.
example : List.ofFn (fun i : Fin 5 => (normalizeN 2 T3).2.1.ret i j0) =
    [false, true, true, true, false] := by decide +kernel
example : List.ofFn (fun j : Fin 2 => (normalizeN 2 T3).2.2.ret j0 j) = [true, true] := by
  decide +kernel
-- Over the coarsenings retaining everything, the bottom deletes `s₁`.
theorem R3_bottom : List.ofFn (fun j : Fin 2 => R3.2.2.ret j0 j) = [true, false] := by
  decide +kernel

/-- **No terminal tower coarsening at height 3**, although the top has no pins beyond
its nontrivially labelled singulars. -/
theorem T3_not_exists_isTop : ¬ ∃ R : TowerNC 2 T3, IsTop R :=
  not_exists_isTop_two R3 j0 ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel)

end Tests.Normalize.TowerN
