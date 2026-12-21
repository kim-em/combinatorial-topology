module

public import FCT.Geometry.SphereLink

/-!
# Desuspension of standard sphere pairs

Let `Lo` and `Up` be sets of vertices of a finite poset with every element of `Lo` below every
element of `Up`, so that `spanned (Lo ∪ Up)` is the join of `spanned Lo` and `spanned Up`.  If
`spanned Up` is a PL `(d - 1)`-sphere and `(spanned (Lo ∪ Up), spanned ((K ∩ Lo) ∪ Up))` is a
standard `(r, s)` sphere pair, then `d ≤ s` and `(spanned Lo, spanned (K ∩ Lo))` is a standard
`(r - d, s - d)` sphere pair (`standardSpherePair_desuspend`).

The proof is by induction on `d`.  For `d = 0` the sphere is empty, so `Up` is.  Otherwise take a
maximal `y ∈ Up`.  Its link in `spanned Up` is `spanned (Up ∩ Iio y)`, a PL `(d - 2)`-sphere, and its
link in the pair is the join of `spanned Lo` with it, a standard `(r - 1, s - 1)` pair; both by the
links of marked vertices (`standardSpherePair_link_of_standardSpherePair`).

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.SphereLink`).
-/

@[expose] public section

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

variable {P : Type*} [PartialOrder P]

/-! ### Changing the marked set -/

/-- A standard sphere pair depends on the marked set only through its points in the sphere. -/
lemma StandardSpherePair.congr_marked {X A A' : Set (OrdReal P)} {r s : ℕ}
    (h : StandardSpherePair X A r s) (hA : ∀ x ∈ X, x ∈ A ↔ x ∈ A') :
    StandardSpherePair X A' r s := by
  obtain ⟨φ, hφ, hm⟩ := h
  exact ⟨φ, hφ, fun x => (hA x x.2).symm.trans (hm x)⟩

/-- A PL sphere, with everything marked. -/
lemma StandardSpherePair.univ {X A : Set (OrdReal P)} {r s : ℕ}
    (h : StandardSpherePair X A r s) : StandardSpherePair X Set.univ r r := by
  obtain ⟨φ, hφ, -⟩ := h
  exact ⟨φ, hφ, fun x => by simp [coordinatePlane_of_le le_rfl]⟩

/-- A PL sphere, with nothing marked. -/
lemma StandardSpherePair.empty {X A : Set (OrdReal P)} {r s : ℕ}
    (h : StandardSpherePair X A r s) : StandardSpherePair X ∅ r 0 := by
  obtain ⟨φ, hφ, -⟩ := h
  refine ⟨φ, hφ, fun x => ⟨fun h => h.elim, fun h => ?_⟩⟩
  have h0 : (φ x : Fin r → ℝ) = 0 := funext fun i => h i (Nat.zero_le _)
  have h1 := mem_sphere_zero_iff_norm.1 (φ x).2
  rw [h0, norm_zero] at h1
  exact absurd h1 zero_ne_one

/-! ### Desuspension -/

variable [Fintype P] [DecidableEq P]

/-- **Desuspension.**  If every element of `Lo` lies below every element of `Up`, `spanned Up` is
a PL `(d - 1)`-sphere and `(spanned (Lo ∪ Up), spanned ((K ∩ Lo) ∪ Up))` is a standard `(r, s)`
sphere pair, then `d ≤ s` and `(spanned Lo, spanned (K ∩ Lo))` is a standard `(r - d, s - d)`
sphere pair. -/
theorem standardSpherePair_desuspend {Lo K : Set P} {d : ℕ} :
    ∀ {Up : Set P}, (∀ a ∈ Lo, ∀ b ∈ Up, a < b) → StandardSpherePair (spanned Up) ∅ d 0 →
      ∀ {r s : ℕ}, StandardSpherePair (spanned (Lo ∪ Up)) (spanned ((K ∩ Lo) ∪ Up)) r s →
        d ≤ s ∧ StandardSpherePair (spanned Lo) (spanned (K ∩ Lo)) (r - d) (s - d) := by
  induction d with
  | zero =>
    intro Up _ hup r s h
    -- the `(-1)`-sphere is empty, so `Up` is empty
    have hUp : Up = ∅ := by
      obtain ⟨φ, -, -⟩ := hup
      refine eq_empty_of_forall_notMem fun b hb => ?_
      have h1 := mem_sphere_zero_iff_norm.1 (φ ⟨_, vertex_mem_spanned (z := b) hb⟩).2
      rw [Subsingleton.elim (φ ⟨_, vertex_mem_spanned (z := b) hb⟩ : Fin 0 → ℝ) 0,
        norm_zero] at h1
      exact zero_ne_one h1
    subst hUp
    simp only [union_empty, Nat.sub_zero] at h ⊢
    exact ⟨Nat.zero_le _, h⟩
  | succ d ih =>
    intro Up hLU hup r s h
    -- a maximal element of `Up`
    have hne : Up.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      obtain ⟨φ, -, -⟩ := hup
      let v : Fin (d + 1) → ℝ := fun _ => 1
      have hv : v ∈ diskBoundary (d + 1) := by
        rw [diskBoundary, mem_sphere_zero_iff_norm]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp [v]) ?_
        simp [v]
      obtain ⟨x, hx⟩ := φ.symm ⟨v, hv⟩
      obtain ⟨p, hp⟩ : x.val.support.Nonempty :=
        ⟨leastVertex x, leastVertex_mem x⟩
      exact hx hp
    obtain ⟨y, hyU, hymax⟩ := (toFinite Up).exists_maximal hne
    have hgt {b : P} (hb : b ∈ Up) : ¬ y < b := fun hyb =>
      (hymax hb hyb.le).not_gt hyb
    have hLy {a : P} (ha : a ∈ Lo) : a < y := hLU a ha y hyU
    -- the link of `y` in the sphere `spanned Up`
    have hsph : StandardSpherePair (spanned (Up ∩ Iio y)) ∅ d 0 := by
      obtain ⟨-, h1⟩ := standardSpherePair_link_of_standardSpherePair (B := Set.univ) hyU
        hup.univ (mem_univ _) fun _ _ _ _ _ _ _ => iff_of_true (mem_univ _) (mem_univ _)
      have he : Up ∩ (Iio y ∪ Ioi y) = Up ∩ Iio y := by
        ext b
        simp only [mem_inter_iff, mem_union, mem_Iio, mem_Ioi]
        exact ⟨fun ⟨hb, h⟩ => ⟨hb, h.resolve_right (hgt hb)⟩, fun ⟨hb, h⟩ => ⟨hb, Or.inl h⟩⟩
      rw [he] at h1
      exact h1.empty
    -- the link of `y` in the pair
    have hyK : y ∈ (K ∩ Lo) ∪ Up := Or.inr hyU
    obtain ⟨hs, h1⟩ := standardSpherePair_link_of_standardSpherePair
      (B := spanned ((K ∩ Lo) ∪ Up)) (Or.inr hyU) h (vertex_mem_spanned hyK)
      fun y' hy' _ t ht ht0 ht1 => ⟨fun hc p hp => hc ((mem_support_conePt hy' ht ht0 ht1).2
        (Or.inr hp)), fun hy'K => conePt_mem_spanned _ _ hyK hy'K⟩
    have he : (Lo ∪ Up) ∩ (Iio y ∪ Ioi y) = Lo ∪ (Up ∩ Iio y) := by
      ext b
      simp only [mem_inter_iff, mem_union, mem_Iio, mem_Ioi]
      constructor
      · rintro ⟨hb | hb, h⟩
        · exact Or.inl hb
        · exact Or.inr ⟨hb, h.resolve_right (hgt hb)⟩
      · rintro (hb | ⟨hb, h⟩)
        · exact ⟨Or.inl hb, Or.inl (hLy hb)⟩
        · exact ⟨Or.inr hb, Or.inl h⟩
    rw [he] at h1
    have h2 : StandardSpherePair (spanned (Lo ∪ (Up ∩ Iio y)))
        (spanned ((K ∩ Lo) ∪ (Up ∩ Iio y))) (r - 1) (s - 1) := by
      refine h1.congr_marked fun x hx => ⟨fun hK p hp => ?_, fun hK p hp => ?_⟩
      · rcases hx hp with hp' | hp'
        · rcases hK hp with hpK | hpU
          · exact Or.inl hpK
          · exact absurd (hLU p hp' p hpU) (lt_irrefl p)
        · exact Or.inr hp'
      · rcases hK hp with hpK | hpU
        · exact Or.inl hpK
        · exact Or.inr hpU.1
    obtain ⟨hds, h3⟩ := ih (fun a ha b (hb : b ∈ Up ∩ Iio y) => hLU a ha b hb.1) hsph h2
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1 d] at h3

end FCT.Geometry
