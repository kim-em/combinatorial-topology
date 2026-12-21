module

public import Diagram.Typing.ConeAtomic

/-!
# Diagram.Typing.PointKind — the two kinds of typed point, in every dimension

At a typed point `p` of a dense `(m+1)`-diagram, the label `c` is positive, and the restricted
neighbourhood `N` of `p` falls into one of two cases (`point_dichotomy`):

* the generator of `c` has dimension `m + 1`, and `N` normalises to the decoding of its atomic
  cone; or
* the generator has dimension at most `m`, and `N` normalises to an identity.

When `N` is unit-free and not an identity, and the atomic cones are their own normal forms,
the first case holds and `N` *is* the decoded atomic cone (`cone_pointN`). This is the
dimension-free form of `cone_point`, the first step of recognising atomic cones in typed
diagrams of every dimension.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {P : CheckedPres}

/-- A reference side in dimension `m` comes from a generator of dimension at most `m`. -/
theorem refSide_dim {m : Nat} {c : Cell0} {G : (LL P.sig m).Obj} (h : refSide P m c = some G) :
    c.gen.dim ≤ m := by
  unfold refSide at h
  rcases hc : coneOf P c.gen with _ | ⟨k, cg⟩
  · rw [hc] at h; cases h
  have hk : k = c.gen.dim := by
    unfold coneOf at hc
    split at hc
    · split at hc
      · rename_i hdim; obtain rfl := Option.some.inj hc; exact hdim
      · cases hc
    · cases hc
  rw [hc] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  rcases hd : decD P.sig k cg with _ | G₀
  · rw [hd] at h; cases h
  rw [hd, Option.bind_some] at h
  rw [← hk]
  exact idTo_le k m G₀ h

/-- **The two kinds of typed point.** At a typed point of an `(m+1)`-diagram, the label is
positive and either has the top dimension, with the neighbourhood normalising to the decoded
atomic cone, or has lower dimension, with the neighbourhood normalising to an identity. -/
theorem point_dichotomy {m : Nat} {D : (LL P.sig (m + 1)).Obj} {p : List Height}
    (h : PointTypedD P (m + 1) D p) :
    ∃ c N, labD P.sig (m + 1) D p = some c ∧ c.ori = .pos ∧ nbRes P (m + 1) D p = some N ∧
      ((∃ cg G, coneOf P c.gen = some ⟨m + 1, cg⟩ ∧ decD P.sig (m + 1) cg = some G ∧
          nf P.sig (m + 1) N = nf P.sig (m + 1) G) ∨
        (c.gen.dim ≤ m ∧ ∃ A : (LL P.sig m).Obj,
          nf P.sig (m + 1) N = (Zigzag.identity A : (LL P.sig (m + 1)).Obj))) := by
  obtain ⟨c, hc, hpos, G, hG, N, hN, hnf⟩ := (pointTypedD_iff P (m + 1) D p).mp h
  refine ⟨c, N, hc, hpos, hN, ?_⟩
  rcases refSide_succ_inv (m := m) hG with ⟨G₁, hG₁, rfl⟩ | ⟨cg, hcg, hd⟩
  · exact Or.inr ⟨refSide_dim hG₁, nf P.sig m G₁, by rw [hnf, nf_identity]⟩
  · exact Or.inl ⟨cg, G, hcg, hd, hnf⟩

/-- **A typed point with a unit-free neighbourhood that is not an identity** is labelled by a
positive cell of the top dimension, whose atomic cone decodes to the neighbourhood. -/
theorem cone_pointN (hL : LabelLawful P.sig) (hC : ConesNormal P) {m : Nat}
    {D : (LL P.sig (m + 1)).Obj} (hD : (LL P.sig (m + 1)).ObjOK D) {p : List Height}
    (h : PointTypedD P (m + 1) D p) {N : (LL P.sig (m + 1)).Obj}
    (hN : nbRes P (m + 1) D p = some N) (hlen : Zigzag.len (L := LL P.sig m) N ≠ 0)
    (hu : UF (labLevel P.sig) (m + 1) N) :
    ∃ c, labD P.sig (m + 1) D p = some c ∧ c.ori = .pos ∧
      ∃ a, coneOf P c.gen = some ⟨m + 1, a⟩ ∧ decD P.sig (m + 1) a = some N := by
  obtain ⟨c, N', hc, hpos, hN', hk⟩ := point_dichotomy h
  rw [hN] at hN'
  obtain rfl := Option.some.inj hN'
  have hok : (LL P.sig (m + 1)).ObjOK N := by
    unfold nbRes at hN
    obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.mp hN
    exact nbhd_restrict_ok (lawful_labLevel hL) (m + 1) hD he hr
  have hself := nf_of_uf hL (m + 1) hok hu
  refine ⟨c, hc, hpos, ?_⟩
  rcases hk with ⟨cg, G, hcg, hd, hnf⟩ | ⟨-, A, hA⟩
  · obtain ⟨-, G', hd', hG'⟩ := hC _ _ _ hcg
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    exact ⟨cg, hcg, by rw [hd, ← hG', ← hnf, hself]⟩
  · exfalso
    rw [hself] at hA
    exact hlen (congrArg (Zigzag.len (L := LL P.sig m)) hA)

end Diagram.Typing
