module

public import Diagram.Typing.Orient
public import Diagram.Typing.PointDec

/-!
# Diagram.Typing.OrientAgree — typing agrees with the declared invertible generators

`LocalTypedI P inv` takes the set `inv` of invertible generators as a parameter, and
`LocalTypedP` instantiates it with the signature's own `isInvertible`. On checked codes the two
agree. Every label of a checked code passes `oriOK`, so a non-positive point is labelled by a
declared invertible generator (`labD_ptOK`, `labelAt_inv`). Hence:
* typing for any `inv` implies typing for the declared one (`localTypedP_of_localTypedI`);
* typing for the declared one implies typing for any larger `inv`
  (`localTypedI_of_localTypedP`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

variable {P : CheckedPres}

/-- Every label of a valid dense diagram is a valid point. -/
theorem labD_ptOK {sig : Signature} : ∀ (n : Nat) {X : (LL sig n).Obj}, (LL sig n).ObjOK X →
    ∀ {p : List Height} {c : Cell0}, labD sig n X p = some c → ptOK sig c
  | 0, X, hX, [], c, h => by
    simp only [labD] at h; cases h; exact hX
  | 0, _, _, _ :: _, _, h => by simp [labD] at h
  | n + 1, X, hX, .regular i :: rest, c, h => by
    simp only [labD] at h
    split at h
    · exact labD_ptOK n (hX.reg_ok _) h
    · cases h
  | n + 1, X, hX, .singular j :: rest, c, h => by
    simp only [labD] at h
    split at h
    · exact labD_ptOK n (hX.sing_ok _) h
    · cases h
  | n + 1, _, _, [], _, h => by simp [labD] at h

/-- **A non-positive point of a checked code is labelled by a declared invertible generator.** -/
theorem labelAt_inv (hL : LabelLawful P.sig) {m : Nat} {d : Diag m}
    (hd : d.check P.sig = .ok ()) {p : List Height} {c : Cell0}
    (hc : labelAt P.sig m d p = some c) (hpos : c.ori ≠ .pos) :
    isInvertible P.sig c.gen = true := by
  obtain ⟨X, hX, hok⟩ := decD_sound hL m hd
  have h := ((ptOK_iff P.sig).mp (labD_ptOK m hok ((labelAt_eq_labD m hX p).symm.trans hc))).2
  unfold oriOK at h
  simpa [hpos] using h

/-- The references of a label depend on `inv` only at its generator. -/
theorem refsI_congr {inv inv' : Gen → Bool} {c : Cell0} (h : inv c.gen = inv' c.gen) :
    refsI P inv c = refsI P inv' c := by
  unfold refsI
  rcases coneOf P c.gen with _ | ⟨k, cg⟩
  · rfl
  · rcases c with ⟨g, o⟩
    cases o <;> cases k <;> simp_all [refsOf]

/-- A positive point has the same references for every `inv`. -/
theorem refsI_pos_congr (inv inv' : Gen → Bool) {c : Cell0} (h : c.ori = .pos) :
    refsI P inv c = refsI P inv' c := by
  rw [refsI_pos P inv h, refsI_pos P inv' h]

/-- A non-positive point has no references for an `inv` that does not contain its generator. -/
theorem refsI_nil {inv : Gen → Bool} {c : Cell0} (hpos : c.ori ≠ .pos) (h : inv c.gen = false) :
    refsI P inv c = [] := by
  unfold refsI
  rcases coneOf P c.gen with _ | ⟨k, cg⟩
  · rfl
  · rcases c with ⟨g, o⟩
    cases o <;> cases k <;> simp_all [refsOf]

/-- **On checked codes, typing for any set of invertible generators implies typing for the
declared one.** -/
theorem localTypedP_of_localTypedI (hL : LabelLawful P.sig) {inv : Gen → Bool} {m : Nat}
    {d : Diag m} (hd : d.check P.sig = .ok ()) (h : LocalTypedI P inv m d) :
    LocalTypedP P m d := by
  intro p hp
  obtain ⟨c, hc, r, hr, hrest⟩ := h p hp
  refine ⟨c, hc, r, ?_, hrest⟩
  by_cases hpos : c.ori = .pos
  · rwa [refsI_pos_congr (P := P) (isInvertible P.sig) inv hpos]
  · have hi := labelAt_inv hL hd hc hpos
    cases hg : inv c.gen
    · rw [refsI_nil hpos hg] at hr; cases hr
    · rwa [refsI_congr (P := P) (inv := isInvertible P.sig) (inv' := inv) (hi.trans hg.symm)]

/-- **Typing for the declared invertible generators implies typing for any larger set.** -/
theorem localTypedI_of_localTypedP {inv : Gen → Bool}
    (hinv : ∀ g, isInvertible P.sig g = true → inv g = true) {m : Nat} {d : Diag m}
    (h : LocalTypedP P m d) : LocalTypedI P inv m d := by
  intro p hp
  obtain ⟨c, hc, r, hr, hrest⟩ := h p hp
  refine ⟨c, hc, r, ?_, hrest⟩
  by_cases hpos : c.ori = .pos
  · rwa [refsI_pos_congr (P := P) inv (isInvertible P.sig) hpos]
  · cases hg : isInvertible P.sig c.gen
    · rw [refsI_nil hpos hg] at hr; cases hr
    · rwa [refsI_congr (P := P) (inv := inv) (inv' := isInvertible P.sig)
        ((hinv _ hg).trans hg.symm)]

/-- **On checked codes, `LocalTypedP` is typing for some set of invertible generators.** -/
theorem localTypedP_iff_exists (hL : LabelLawful P.sig) {m : Nat} {d : Diag m}
    (hd : d.check P.sig = .ok ()) :
    LocalTypedP P m d ↔ ∃ inv, LocalTypedI P inv m d :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => localTypedP_of_localTypedI hL hd h⟩

end Diagram.Typing
