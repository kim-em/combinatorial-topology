module

public import Diagram.Typing.SubTyped
public import Diagram.Typing.Formation
public import Diagram.Typing.ConesTyped

/-!
# Diagram.Typing.Cover — local typing from the deepest points

`LocalTyped P m d` asks for the local condition at every point of `d`. Dorn's argument
reduces this to a few points (`anc.tex:9392`). If `p` is typed, its restricted neighbourhood
`N` has the normal form of `Id^{m-k} ⟦g⟧`, which is typed (the cones are typed, and identities
of typed diagrams are typed), so `N` is typed (`localTypedD_nf`). Every point of the down-set
of `p` is typed as in `N` (`pointTypedD_sub`). So a diagram is typed once a family of typed
points has down-sets covering all points (`localTypedD_cover`).

The family used here is `deepPts`: at every level a singular height, or the only height of a
slice of length zero. These are the maximal points, so every cover contains them. For the
syllepsis (`Tests/Internal/Syllepsis.lean`) there are 8 of them among 375 points, and their
neighbourhoods cover everything.

`checkCover P m d` checks, by evaluation:

* the label table is lawful (`labelLawful?`), the atomic cones are checked codes
  (`conesChecked?`) and typed (`conesTyped?`);
* the local condition at every point of `deepPts` (`pointOKF`; their neighbourhoods are
  usually distinct, so there is no memo);
* every point of `d` lies in the neighbourhood of one of them (`inImgB`, the Boolean `inImg`).

`localTyped_of_checkCover`: for a checked code (`Diag.check`), `checkCover = true` implies
`LocalTyped`. The converse fails only when the cover does not exist or a cone is not checked,
so it is a sufficient test; `checkLocalF` stays the decision procedure.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Points and images, as Booleans -/

/-- `inImg`, as a Boolean. -/
def inImgB : List Height → Emb → Bool
  | [], .pt => true
  | h :: q, .win lo _ ss =>
    decide (2 * lo ≤ h.toNat) &&
      match ss[h.toNat - 2 * lo]? with
      | some e => inImgB q e
      | none => false
  | _, _ => false

theorem inImgB_iff : ∀ (q : List Height) (e : Emb), inImgB q e = true ↔ inImg q e
  | [], .pt => by simp [inImgB, inImg]
  | [], .win _ _ _ => by simp [inImgB, inImg]
  | _ :: _, .pt => by simp [inImgB, inImg]
  | h :: q, .win lo hi ss => by
    simp only [inImgB, inImg, Bool.and_eq_true, decide_eq_true_eq]
    rcases hx : ss[h.toNat - 2 * lo]? with _ | e
    · simp
    · simp [inImgB_iff q e]

variable (sig : Signature)

/-- The deepest points of a code: at every level a singular height, or the only height of a
slice of length zero. -/
def deepPts : (n : Nat) → Diag n → List (List Height)
  | 0, _ => [[]]
  | n + 1, d =>
    match Diag.slices sig d with
    | .ok sl => (sl.zipIdx).flatMap fun (s, i) =>
        if i % 2 = 1 ∨ sl.length = 1 then (deepPts n s).map fun p => Height.ofNat i :: p
        else []
    | .error _ => []

variable {sig}

theorem deepPts_sub : ∀ (n : Nat) (d : Diag n) (p : List Height),
    p ∈ deepPts sig n d → p ∈ points sig n d
  | 0, _, p, hp => hp
  | n + 1, d, p, hp => by
    unfold deepPts at hp
    unfold points
    split at hp
    · rename_i sl hsl
      rw [hsl]
      simp only [List.mem_flatMap] at hp ⊢
      obtain ⟨⟨s, i⟩, hmem, hp⟩ := hp
      refine ⟨(s, i), hmem, ?_⟩
      split at hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact List.mem_map.mpr ⟨q, deepPts_sub n s q hq, rfl⟩
      · cases hp
    · cases hp

/-! ## Checked cones -/

/-- Every atomic cone is a checked code. -/
def conesChecked? (P : CheckedPres) : Bool :=
  P.cones.all fun
    | some ⟨k, cg⟩ => isOk ((ops P.sig k).checkD cg)
    | none => true

theorem conesChecked?_sound {P : CheckedPres} (h : conesChecked? P = true) {g : Gen} {k : Nat}
    {cg : Diag k} (hc : coneOf P g = some ⟨k, cg⟩) : (ops P.sig k).checkD cg = .ok () := by
  unfold coneOf at hc
  split at hc
  · rename_i c hgc
    split at hc
    · cases hc
      have hmem := List.mem_of_getElem? hgc
      have := List.all_eq_true.mp h _ hmem
      simp only at this
      revert this
      rcases (ops P.sig k).checkD cg with _ | ⟨⟩ <;> simp [isOk]
    · cases hc
  · cases hc

/-! ## The reference side is typed -/

variable {P : CheckedPres}

/-- Iterated identities of a valid typed diagram are valid and typed. -/
theorem idTo_typed (k : Nat) : ∀ (m : Nat) {X : (LL P.sig k).Obj} {Y : (LL P.sig m).Obj},
    idTo P.sig k m X = some Y → LocalTypedD P k X → (LL P.sig k).ObjOK X →
      LocalTypedD P m Y ∧ (LL P.sig m).ObjOK Y
  | 0, X, Y, h, hT, hX => by
    unfold idTo at h
    split at h
    · rename_i hk
      subst hk
      cases h
      exact ⟨hT, hX⟩
    · cases h
  | m + 1, X, Y, h, hT, hX => by
    unfold idTo at h
    split at h
    · rename_i hk
      subst hk
      cases h
      exact ⟨hT, hX⟩
    · rcases hZ : idTo P.sig k m X with _ | Z
      · rw [hZ] at h; cases h
      · rw [hZ] at h
        cases h
        obtain ⟨hTZ, hZok⟩ := idTo_typed k m hZ hT hX
        exact ⟨localTypedD_identity hTZ, identity_ok hZok⟩

/-- The reference side of a label is valid and typed, when the cones are checked and typed. -/
theorem refSide_typed (hL : LabelLawful P.sig) (hK : conesChecked? P = true)
    (hC : ConesTyped P) {m : Nat} {c : Cell0} {G : (LL P.sig m).Obj}
    (h : refSide P m c = some G) : LocalTypedD P m G ∧ (LL P.sig m).ObjOK G := by
  unfold refSide at h
  rcases hc : coneOf P c.gen with _ | ⟨k, cg⟩
  · rw [hc] at h; cases h
  rw [hc] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨G₀, hG₀, hok⟩ := decD_sound hL k (conesChecked?_sound hK hc)
  rw [hG₀, Option.bind_some] at h
  exact idTo_typed k m h ((localTyped_iff_D P k hG₀).mp (hC _ _ _ hc)) hok

/-- **A typed point has a typed neighbourhood.** -/
theorem nbRes_typed (hL : LabelLawful P.sig) (hK : conesChecked? P = true) (hC : ConesTyped P)
    {m : Nat} {D : (LL P.sig m).Obj} (hD : (LL P.sig m).ObjOK D) {p : List Height}
    (hp : PointTypedD P m D p) {e : Emb} (he : (NbOps.iter (labLevel P.sig) m).nbhd D p = some e)
    (hg : (PtOps.iter (labLevel P.sig) m).good D e) :
    ∃ N, (NbOps.iter (labLevel P.sig) m).restrict D e = some N ∧ LocalTypedD P m N := by
  obtain ⟨c, -, -, G, hG, N, hN, hnf⟩ := (pointTypedD_iff P m D p).mp hp
  unfold nbRes at hN
  rw [he, Option.bind_some] at hN
  obtain ⟨hGT, hGok⟩ := refSide_typed hL hK hC hG
  have hNok := (PbBnd.iter (lawful_labLevel hL) m).RV D e N hD hg hN
  refine ⟨N, hN, (localTypedD_nf P hL m hNok).mpr ?_⟩
  rw [hnf]
  exact (localTypedD_nf P hL m hGok).mp hGT

/-! ## The check -/

/-- Typing from the deepest points (see the module docstring). -/
def checkCover (P : CheckedPres) (m : Nat) (d : Diag m) : Bool :=
  labelLawful? P.sig && conesChecked? P && conesTyped? P &&
  match decDF P.sig m d with
  | none => false
  | some D =>
    (deepPts P.sig m d).all (pointOKF P m d) &&
    (points P.sig m d).all fun q => (deepPts P.sig m d).any fun p =>
      match (NbOps.iterC (labLevel P.sig) m).nbhd D p with
      | some e => inImgB q e
      | none => false

/-- **`checkCover` is sound** for checked codes. -/
theorem localTyped_of_checkCover {m : Nat} {d : Diag m} (hd : (ops P.sig m).checkD d = .ok ())
    (h : checkCover P m d = true) : LocalTyped P m d := by
  simp only [checkCover, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hL, hK⟩, hC⟩, h⟩ := h
  have hL := labelLawful?_sound hL
  have hC := conesTyped?_sound hC
  obtain ⟨D, hD, hok⟩ := decD_sound hL m hd
  rw [decDF_eq, hD] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hgo, hcov⟩ := h
  rw [List.all_eq_true] at hgo
  rw [localTyped_iff_D P m hD]
  have hS : ∀ p ∈ deepPts P.sig m d, (PtOps.iter (labLevel P.sig) m).le D p p := fun p hp =>
    (mem_points_iff m hD p).mp (deepPts_sub m d p hp)
  have hE : ∀ k : {p // p ∈ deepPts P.sig m d}, ∃ e,
      (NbOps.iter (labLevel P.sig) m).nbhd D k.1 = some e ∧
        (PtOps.iter (labLevel P.sig) m).good D e ∧
        ∀ q, inImg q e ↔ (PtOps.iter (labLevel P.sig) m).le D q k.1 :=
    fun k => (NbBnd.iter (labLevel P.sig) m).N D k.1 hok (hS k.1 k.2)
  choose e he hg himg using hE
  have hT : ∀ k : {p // p ∈ deepPts P.sig m d}, PointTypedD P m D k.1 := fun k => by
    have := (pointOK_iff P m d k.1).mp ((pointOKF_eq P m d k.1).symm.trans (hgo k.1 k.2))
    unfold PointTyped at this
    unfold PointTypedD
    rw [← labelAt_eq_labD m hD, ← sides_eq_sidesD P m hD]
    exact this
  have hR := fun k => nbRes_typed hL hK hC hok (hT k) (he k) (hg k)
  choose X hX hXT using hR
  refine (localTypedD_cover hL m hok e X hg hX ?_ ?_).mpr hXT
  · intro q hq
    have hq' := (mem_points_iff m hD q).mpr hq
    obtain ⟨p, hp, hpq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov q hq')
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [NbOps.iterC_eq, he ⟨p, hp⟩] at hpq
    exact (inImgB_iff q _).mp hpq
  · intro k c q hq hcq
    exact (nbhd_downClosed (labLevel P.sig) m hok (hS k.1 k.2) (he k)).2 c q hcq hq

end Diagram.Typing
