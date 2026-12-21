module

public import Diagram.Theory.Normalize.Relative.Least

/-!
# Correctness of HRV relative normalisation in every dimension

`NormOps.Correct.zz`: correctness lifts from a lawful level `L` to `L.zz`.
By induction, starting from the rigid base, the iterated operations are correct on
`Zⁿ(L)` for every `n`.  For labels in a partial order (HRV's `ℕ`), this gives the
headline theorems about `relNorm P n T S`:

* `relNorm_deg`, `relNorm_tgt` — the output `d : N → T` is a degeneracy into `T`;
* `relNorm_factors` — every sink map factors through `d`;
* `relNorm_least` — `d` factors through every degeneracy into `T` through which
  the whole sink factors (the universal property: `d` is the least element of
  HRV's `Deg_S(T)`);
* `relNorm_unique` — any degeneracy with these two properties *is* `d`;
* `relNorm_idem` — normalising `N` relative to the factored sink is the identity;
  `absNorm_idem` — absolute normal forms are normal.

`Deg` is HRV's degeneracy class, defined recursively: identities in dimension 0
(HRV's isomorphisms, which are identities in a poset), and at a successor the
decomposed form of HRV Lemma `degeneracy-decomposition` (`NormOps.DegZ`).
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level} {O : NormOps L}

/-- **Correctness lifts along the zigzag construction.** -/
theorem NormOps.Correct.zz (hL : Lawful L) (hO : O.Correct) : O.zz.Correct where
  unit_inv f hf hu := zz_unit_inv hL hO f hf hu
  unit_of_inv u v hu hv h := zz_unit_of_inv hL hO u v hu hv h
  deg_ok _ hd := hd.ok
  deg_id X hX := zz_deg_id hL hO X hX
  deg_comp d e hd he h := zz_deg_comp hL hO d e hd he h
  deg_cancel g d hg hd h hgd := zz_deg_cancel hL hO g d hg hd h hgd
  deg_mono g₁ g₂ d h₁ h₂ hd e₁ e₂ e := zz_deg_mono hL hO g₁ g₂ d h₁ h₂ hd e₁ e₂ e
  fac_comp g d hg hd h := zz_fac_comp hL hO g d hg hd h
  norm_deg _ _ hT hS := normZ_deg hL hO hT hS
  norm_tgt _ _ hT hS := normZ_cod hL hO hT hS
  norm_factors _ _ hT hS := normZ_factors hL hO hT hS
  norm_least _ _ hT hS d' hd' hd't hfac := normZ_least hL hO hT hS d' hd' hd't hfac

/-- Correctness in every dimension. -/
theorem NormOps.Correct.iter (hL : Lawful L) (hO : O.Correct) : ∀ n, (O.iter n).Correct
  | 0 => hO
  | n + 1 => (NormOps.Correct.iter hL hO n).zz (hL.iter n)

/-- If the units of `L` are identities, so are those of `L.zz`. -/
theorem NormOps.UnitsTrivial.zz (hL : Lawful L) (hU : O.UnitsTrivial) : O.zz.UnitsTrivial := by
  intro f ⟨hf, hu⟩
  change O.isUnitZ f = true at hu
  simp only [NormOps.isUnitZ, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨⟨hlen, hs⟩, hsc⟩, hrc⟩ := hu
  exact eq_id_of_comps hL f hf hlen hs (fun j => hU _ ⟨hf.singC_ok j, hsc j⟩)
    (fun i => hU _ ⟨hf.regC_ok i, hrc i⟩)

/-- Trivial units in every dimension. -/
theorem NormOps.UnitsTrivial.iter (hL : Lawful L) (hU : O.UnitsTrivial) :
    ∀ n, (O.iter n).UnitsTrivial
  | 0 => hU
  | n + 1 => (NormOps.UnitsTrivial.iter hL hU n).zz (hL.iter n)

/-! ## Thin labels -/

section Thin

variable (P : Type) [PartialOrder P] [DecidableEq P]

theorem thin_isId_iff (f : (Level.ofPreorder P).Mor) (_ : (Level.ofPreorder P).MorOK f) :
    (thinOps P).isUnit f = true ↔ f = (Level.ofPreorder P).id ((Level.ofPreorder P).src f) := by
  rcases f with ⟨a, b⟩
  change decide (a = b) = true ↔ (a, b) = (a, a)
  simp [eq_comm]

theorem thinOps_correct : (thinOps P).Correct :=
  NormOps.rigidBase_correct (Lawful.ofPartialOrder P) _ (thin_isId_iff P)

omit [DecidableEq P] in
theorem thin_lawful (n : ℕ) : Lawful ((Level.ofPreorder P).iter n) := (Lawful.ofPartialOrder P).iter n

theorem thin_correct (n : ℕ) : ((thinOps P).iter n).Correct :=
  (thinOps_correct P).iter (Lawful.ofPartialOrder P) n

theorem thin_units (n : ℕ) : ((thinOps P).iter n).UnitsTrivial :=
  NormOps.UnitsTrivial.iter (Lawful.ofPartialOrder P)
    (fun f hf => (thin_isId_iff P f hf.1).mp hf.2) n

/-- HRV degeneracy maps of `Zⁿ(P)`. -/
def IsDeg (n : ℕ) (d : ((Level.ofPreorder P).iter n).Mor) : Prop := ((thinOps P).iter n).Deg d

variable {P} {n : ℕ} {T : NDiagram (Level.ofPreorder P) n} {S : List ((Level.ofPreorder P).iter n).Mor}

/-- (a) The relative normalisation is a degeneracy. -/
theorem relNorm_deg (hT : ((Level.ofPreorder P).iter n).ObjOK T)
    (hS : SinkOK _ T S) : IsDeg P n (relNorm P n T S) :=
  (thin_correct P n).norm_deg T S hT hS

/-- (a) … into `T`. -/
theorem relNorm_tgt (hT : ((Level.ofPreorder P).iter n).ObjOK T)
    (hS : SinkOK _ T S) : ((Level.ofPreorder P).iter n).tgt (relNorm P n T S) = T :=
  (thin_correct P n).norm_tgt T S hT hS

/-- (a) Every sink map factors through the relative normalisation, and the factor
is computed by `relFac`. -/
theorem relNorm_factors (hT : ((Level.ofPreorder P).iter n).ObjOK T)
    (hS : SinkOK _ T S) (f) (hf : f ∈ S) :
    let L := (Level.ofPreorder P).iter n
    let g := relFac P n (relNorm P n T S) f
    L.MorOK g ∧ L.tgt g = L.src (relNorm P n T S) ∧ L.comp g (relNorm P n T S) = f :=
  fac_spec (thin_lawful P n) (thin_correct P n) ((thin_correct P n).norm_deg T S hT hS)
    ((thin_correct P n).norm_factors T S hT hS f hf)

/-- (b) The universal property: the relative normalisation factors through every
degeneracy into `T` through which the sink factors. -/
theorem relNorm_least (hT : ((Level.ofPreorder P).iter n).ObjOK T)
    (hS : SinkOK _ T S) (d' : ((Level.ofPreorder P).iter n).Mor) (hd' : IsDeg P n d')
    (hd't : ((Level.ofPreorder P).iter n).tgt d' = T)
    (hfac : ∀ f ∈ S, Factors _ f d') : Factors _ (relNorm P n T S) d' :=
  (thin_correct P n).norm_least T S hT hS d' hd' hd't hfac

/-- (b) Uniqueness: a degeneracy with the factoring and leastness properties is the
relative normalisation. -/
theorem relNorm_unique (hT : ((Level.ofPreorder P).iter n).ObjOK T)
    (hS : SinkOK _ T S) {d : ((Level.ofPreorder P).iter n).Mor} (hd : IsDeg P n d)
    (hdt : ((Level.ofPreorder P).iter n).tgt d = T) (hfac : ∀ f ∈ S, Factors _ f d)
    (hleast : ∀ d', IsDeg P n d' → ((Level.ofPreorder P).iter n).tgt d' = T →
      (∀ f ∈ S, Factors _ f d') → Factors _ d d') : relNorm P n T S = d :=
  norm_unique_eq (thin_lawful P n) (thin_correct P n) (thin_units P n) hT hS hd hdt hfac hleast

/-- (c) Idempotence: normalising the normal form relative to the factored sink
returns the identity. -/
theorem relNorm_idem (hT : ((Level.ofPreorder P).iter n).ObjOK T) (hS : SinkOK _ T S) :
    let L := (Level.ofPreorder P).iter n
    relNorm P n (L.src (relNorm P n T S)) (S.map (relFac P n (relNorm P n T S))) =
      L.id (L.src (relNorm P n T S)) :=
  norm_idem_eq (thin_lawful P n) (thin_correct P n) (thin_units P n) hT hS

/-- (c) Absolute normal forms are normal. -/
theorem absNorm_idem (hT : ((Level.ofPreorder P).iter n).ObjOK T) :
    let L := (Level.ofPreorder P).iter n
    absNorm P n (L.src (absNorm P n T)) = L.id (L.src (absNorm P n T)) := by
  have := relNorm_idem (P := P) (n := n) (S := []) hT (by intro f hf; cases hf)
  exact this

/-- Relative normalisation commutes with post-composition by a degeneracy. -/
theorem relNorm_comp_deg {δ : ((Level.ofPreorder P).iter n).Mor} (hδ : IsDeg P n δ)
    {S₀ : List ((Level.ofPreorder P).iter n).Mor}
    (hS₀ : SinkOK _ (((Level.ofPreorder P).iter n).src δ) S₀) :
    let L := (Level.ofPreorder P).iter n
    relNorm P n (L.tgt δ) (S₀.map (fun s => L.comp s δ)) = L.comp (relNorm P n (L.src δ) S₀) δ :=
  norm_comp_deg_eq (thin_lawful P n) (thin_correct P n) (thin_units P n) hδ hS₀

end Thin

end Diagram.Theory.Normalize.Relative
