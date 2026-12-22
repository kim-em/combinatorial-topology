module

public import FCT.Truss.DenseTowerComparisonRec
public import FCT.Tangle.GlobularPrincipal

/-!
# Corresponding tower coarsenings preserve the order (B4, PR 6 of `wt/briefs/N-fct-tower.md`)

The factorisation order of outgoing coarsenings goes to the order of diagram's tower
coarsenings: if `R ≤ R'` and `r`, `r'` correspond to `R`, `R'` (`Corr`), then `r ≤ r'`.

In cons form (`LSTower.Out.Split`), a factorisation `h` of `R'` through `R` is a first-level
coarsening `d` with `c' = d ∘ c` and an upper coarsening over `d`; its pullback along `c`
(`STower.IsCoarseningOver.lift`) is a factorisation of the upper parts, and `retFam c' ⊆ retFam c`
(`Bundle.Hom.retFam_subset_of_comp`).

## Main declarations

* `STower.IsCoarseningOver.proj_apply`: coarsenings over a base map lie over it.
* **`LSTower.Out.Split.le_of_le`**: `R ≤ R'` gives `s.up ≤ s'.up` and `retFam c' ⊆ retFam c`, for
  any splits `s`, `s'`.
* `Corr.le_iff_zero`: at height one, correspondence turns the order into the order.
* **`Corr.le_of_le`**: at every height, `R ≤ R'` gives `r ≤ r'`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle

universe u u₁ v₁

namespace STower

/-- Coarsenings over a base map commute with the projections. -/
theorem IsCoarseningOver.proj_apply : ∀ {n : ℕ} {E E' F F' : PartOrd.{u}} {T : STower E n F}
    {T' : STower E' n F'} {m : E →o E'} {f : F →o F'}, T.IsCoarseningOver T' m f →
      ∀ e, T'.proj (f e) = m (T.proj e)
  | 0, _, _, _, _, base, base, m, f, hf, e => by
    obtain rfl : f = m := hf
    rfl
  | _ + 1, _, _, _, _, snoc T p, snoc T' p', m, f, hf, e => by
    obtain ⟨_, ha, c, hcf, _⟩ := hf
    subst hcf
    show T'.proj (p'.proj (c.toFun e)) = m (T.proj (p.proj e))
    rw [c.proj_toFun]
    exact IsCoarseningOver.proj_apply ha _

end STower

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {n : ℕ} {A : LSTower B (n + 2) C}

/-- The first-level map of a split is read off the projections. -/
lemma Out.Split.proj_map {R : Out A} (s : Out.Split R) (e : A.top) :
    R.tgt.tower.uncons.2.2.proj (R.map.toFun e) = s.c.toFun (A.tower.uncons.2.2.proj e) := by
  rw [← s.comp]
  refine (STower.proj_pullMap _ _ _).trans (congrArg s.c.toFun ?_)
  exact STower.IsCoarsening.proj_apply s.hf₁ e

/-- **Factorisations in cons form**: a factorisation of `R'` through `R` gives a factorisation of
the upper parts of any splits, and the inclusion of the first-level retained families. -/
theorem Out.Split.le_of_le {R R' : Out A} (s : Out.Split R) (s' : Out.Split R') (h : R ≤ R') :
    s.up ≤ s'.up ∧ ∀ x, s'.c.retFam x ⊆ s.c.retFam x := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨d, hdc', hd⟩ := STower.isCoarsening_cons_iff.1 (isCoarsening_iff_cons.1 h.isCoarsening)
  have hR' : ∀ e, R'.map.toFun e = h.toFun (R.map.toFun e) := fun e =>
    (congrArg (fun g : Coarsening A R'.tgt => g.toFun e) hh).symm
  -- the first-level maps compose
  have hdc : ∀ x, d.toFun (s.c.toFun x) = s'.c.toFun x := by
    intro x
    obtain ⟨e, rfl⟩ := A.tower.uncons.2.2.proj_surjective x
    rw [← s.proj_map, ← s'.proj_map, hR']
    exact (STower.IsCoarseningOver.proj_apply hd _).symm
  refine ⟨?_, fun x => Bundle.Hom.retFam_subset_of_comp (fun x => (hdc' x).1) hdc x⟩
  -- the upper parts: pull the composite back along `c'`
  have hover := (STower.isCoarseningOver_pullMap R.tgt.tower.uncons.2.2 s.c.toFun).comp hd
  obtain ⟨k, hk, hke⟩ := hover.lift s'.c.toFun OrderHom.id
    (OrderHom.ext _ _ (funext fun x => (hdc x).symm))
  have hkf : ∀ z, STower.pullMap _ s'.c.toFun (k z) =
      h.toFun (STower.pullMap R.tgt.tower.uncons.2.2 s.c.toFun z) := fun z =>
    congrArg (fun g => g z) hke
  refine ⟨⟨k, STower.isCoarseningOver_id_iff.1 hk, ?_⟩, Coarsening.ext fun e => ?_⟩
  · show k.monotone.functor ⋙ (STower.pullMap _ s'.c.toFun).monotone.functor ⋙ R'.tgt.label = _
    rw [← Functor.assoc, ← functor_comp',
      show (STower.pullMap _ s'.c.toFun).comp k =
        h.toFun.comp (STower.pullMap R.tgt.tower.uncons.2.2 s.c.toFun) from hke,
      functor_comp', Functor.assoc, h.label]
    rfl
  · refine STower.pull_ext _ _ _ _ ?_ ?_
    · refine ((STower.IsCoarsening.proj_apply (STower.isCoarseningOver_id_iff.1 hk) _).trans
        (STower.IsCoarsening.proj_apply s.hf₁ e)).trans ?_
      exact (STower.IsCoarsening.proj_apply s'.hf₁ e).symm
    · show STower.pullMap _ s'.c.toFun (k (s.f₁ e)) = STower.pullMap _ s'.c.toFun (s'.f₁ e)
      rw [hkf]
      refine (congrArg h.toFun (congrArg (fun g => g e) s.comp)).trans ?_
      exact ((hR' e).symm).trans (congrArg (fun g => g e) s'.comp).symm

end LSTower

/-! ### Correspondence preserves the order -/

open scoped IterDec

variable {C : Type} [Category.{0} C] [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]

/-- At height one, corresponding tower coarsenings are ordered as the outgoing coarsenings. -/
theorem Corr.le_iff_zero {B : PartOrd.{u}} {F : PartOrd.{u}} {p : Bundle B F} {L : F ⥤ C}
    {G : Graph} {pt : Fin G.n ≃ B} {Z : ZBundle G ((catLevel C).iter 0)} {hZ : Z.OK}
    {P : TPres 0 (.snoc .base p) L pt Z hZ} {R R' : LSTower.Out ⟨F, .snoc .base p, L⟩}
    {r r' : TC 0 Z hZ} (h : Corr 0 ⟨F, .snoc .base p, L⟩ pt Z hZ P R r)
    (h' : Corr 0 ⟨F, .snoc .base p, L⟩ pt Z hZ P R' r') : R ≤ R' ↔ r ≤ r' := by
  have hf : ∀ (R : LSTower.Out (LSTower.one p L)) (r : TC 0 Z hZ),
      Corr 0 ⟨F, .snoc .base p, L⟩ pt Z hZ P R r →
      ∀ b j, LSTower.Out.fam (Bundle.DensePres.toZPres hZ P).toPres R b j = BCoarsening.ret r b j :=
    fun R r h b j => Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (Classical.dec _)).trans (h b j).symm)
  refine (LSTower.Out.le_iff_fam (Bundle.DensePres.toZPres hZ P).toPres R R').trans ?_
  show _ ↔ ∀ b j, BCoarsening.ret r' b j = true → BCoarsening.ret r b j = true
  simp only [hf R r h, hf R' r' h']
  rfl

/-- **Correspondence preserves the order** at every height. -/
theorem Corr.le_of_le : ∀ (n : ℕ) {B : PartOrd.{u}} (A : LSTower B (n + 1) C) {G : Graph}
    (pt : Fin G.n ≃ B) (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK)
    (P : TPres n A.tower A.label pt Z hZ) {R R' : LSTower.Out A} {r r' : TC n Z hZ},
    Corr n A pt Z hZ P R r → Corr n A pt Z hZ P R' r' → R ≤ R' → r ≤ r'
  | 0, _, ⟨_, .snoc .base _, _⟩, _, _, _, _, _, _, _, _, _, h, h', hle =>
    (Corr.le_iff_zero h h').1 hle
  | n + 1, _, A, _, pt, Z, hZ, P, R, R', r, r', ⟨s, h₁, h₂⟩, ⟨s', h₁', h₂'⟩, hle => by
    obtain ⟨hup, hsub⟩ := s.le_of_le s' hle
    refine (TC.le_succ_iff _ _).2 ⟨Corr.le_of_le n A.upper _ _ _ P.upper h₁ h₁' hup, fun b j hj => ?_⟩
    exact (h₂ b j).2 (hsub _ ((h₂' b j).1 hj))

end FCT.Truss
