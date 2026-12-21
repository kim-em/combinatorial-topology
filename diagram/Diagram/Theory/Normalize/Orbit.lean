module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# Diagram.Theory.Normalize.Orbit — least serialization over a finite symmetry

PLAN §7.2 N4: "for residual finite symmetry use the least serialization over all
compatible bijections and prove that it classifies isomorphism".

`leastCode act code x` is the least `code (act g x)` over all `g` in a finite
type `G` of symmetries.  If `act` is closed under composition and inverses (a
group action presented without the group laws: `ActClosed`) and `code` is
injective, then `leastCode_eq_iff`: two inputs have the same least code iff one
is carried to the other by a symmetry.  The search is over every element of `G`
(factorial for permutations); that is accepted (PLAN §11.2 exemption), and a faster
refinement must prove the same theorem.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

variable {G α β : Type*} [Fintype G] [Nonempty G] [DecidableEq β] [LinearOrder β]

/-- Closure of a family of maps `act g` under identity, composition and inverses. -/
structure ActClosed (act : G → α → α) : Prop where
  one : ∃ e, ∀ x, act e x = x
  mul : ∀ g h, ∃ k, ∀ x, act k x = act g (act h x)
  inv : ∀ g, ∃ g', ∀ x, act g' (act g x) = x

/-- The orbit codes of `x`. -/
def orbitCodes (act : G → α → α) (code : α → β) (x : α) : Finset β :=
  Finset.univ.image fun g => code (act g x)

theorem orbitCodes_nonempty (act : G → α → α) (code : α → β) (x : α) :
    (orbitCodes act code x).Nonempty :=
  Finset.univ_nonempty.image _

/-- **The least serialization over all symmetries.** -/
def leastCode (act : G → α → α) (code : α → β) (x : α) : β :=
  (orbitCodes act code x).min' (orbitCodes_nonempty act code x)

theorem leastCode_mem (act : G → α → α) (code : α → β) (x : α) :
    ∃ g, code (act g x) = leastCode act code x := by
  have := Finset.min'_mem _ (orbitCodes_nonempty act code x)
  simp only [orbitCodes, Finset.mem_image, Finset.mem_univ, true_and] at this
  exact this

theorem leastCode_le (act : G → α → α) (code : α → β) (x : α) (g : G) :
    leastCode act code x ≤ code (act g x) :=
  Finset.min'_le _ _ (by simp [orbitCodes])

/-- One symmetry step does not change the least code. -/
theorem leastCode_act {act : G → α → α} (hA : ActClosed act) (code : α → β) (g : G) (x : α) :
    leastCode act code (act g x) = leastCode act code x := by
  unfold leastCode
  congr 1
  ext c
  simp only [orbitCodes, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨k, hk⟩ := hA.mul h g
    exact ⟨k, by rw [hk]⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g', hg'⟩ := hA.inv g
    obtain ⟨k, hk⟩ := hA.mul h g'
    exact ⟨k, by rw [hk, hg']⟩

/-- **Classification**: the least code is a complete invariant of the orbit. -/
theorem leastCode_eq_iff {act : G → α → α} (hA : ActClosed act) {code : α → β}
    (hc : Function.Injective code) (x y : α) :
    leastCode act code x = leastCode act code y ↔ ∃ g, act g x = y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := leastCode_mem act code x
    obtain ⟨g₂, hg₂⟩ := leastCode_mem act code y
    have e : act g x = act g₂ y := hc (by rw [hg, hg₂, h])
    obtain ⟨g', hg'⟩ := hA.inv g₂
    obtain ⟨k, hk⟩ := hA.mul g' g
    exact ⟨k, by rw [hk, e, hg']⟩
  · rintro ⟨g, rfl⟩
    exact (leastCode_act hA code g x).symm

end Diagram.Theory.Normalize
