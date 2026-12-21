module

public import Diagram.Theory.Normalize.Relative.Ops

/-!
# The specification of a relative normaliser, and its generic consequences

`NormOps.Correct O` states, for the operations on one level, the HRV lemma chain
used by the recursion (degeneracies are valid, contain identities, compose, are
left-cancellable — HRV `lemma:degeneracy-closure` — and monic — HRV
`lemma:degeneracy-monomorphism`), the factoring operation, and the **relative
normalisation property** (HRV Prop `lemma:normalisation-correctness`):

* `norm_deg`, `norm_tgt`: `d = norm T S` is a degeneracy into `T`;
* `norm_factors`: every sink map factors through `d`;
* `norm_least`: `d` factors through every degeneracy into `T` through which the
  whole sink factors — `d` is the least element of `Deg_S(T)`.

From these (and `deg_rigid`: mutually inverse degeneracies are identities) we derive, generically: uniqueness of the least element,
idempotence, and that normalisation commutes with post-composition by a degeneracy.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level}

/-- A valid sink into `T`. -/
def SinkOK (L : Level) (T : L.Obj) (S : List L.Mor) : Prop := ∀ f ∈ S, L.MorOK f ∧ L.tgt f = T

/-- `f` factors through `d` by a valid map. -/
def Factors (L : Level) (f d : L.Mor) : Prop :=
  ∃ g, L.MorOK g ∧ L.tgt g = L.src d ∧ L.comp g d = f

/-- Correctness of relative normalisation operations on one level. -/
structure NormOps.Correct (O : NormOps L) : Prop where
  isId_iff : ∀ f, L.MorOK f → (O.isId f = true ↔ f = L.id (L.src f))
  deg_ok : ∀ d, O.Deg d → L.MorOK d
  deg_id : ∀ a, L.ObjOK a → O.Deg (L.id a)
  deg_comp : ∀ d e, O.Deg d → O.Deg e → L.tgt d = L.src e → O.Deg (L.comp d e)
  deg_cancel : ∀ g d, L.MorOK g → O.Deg d → L.tgt g = L.src d → O.Deg (L.comp g d) → O.Deg g
  deg_rigid : ∀ u v, O.Deg u → O.Deg v → L.tgt u = L.src v → L.tgt v = L.src u →
    L.comp u v = L.id (L.src u) → L.comp v u = L.id (L.src v) → u = L.id (L.src u)
  deg_mono : ∀ g₁ g₂ d, L.MorOK g₁ → L.MorOK g₂ → O.Deg d → L.tgt g₁ = L.src d →
    L.tgt g₂ = L.src d → L.comp g₁ d = L.comp g₂ d → g₁ = g₂
  fac_comp : ∀ g d, L.MorOK g → O.Deg d → L.tgt g = L.src d → O.fac d (L.comp g d) = g
  norm_deg : ∀ T S, L.ObjOK T → SinkOK L T S → O.Deg (O.norm T S)
  norm_tgt : ∀ T S, L.ObjOK T → SinkOK L T S → L.tgt (O.norm T S) = T
  norm_factors : ∀ T S, L.ObjOK T → SinkOK L T S → ∀ f ∈ S, Factors L f (O.norm T S)
  norm_least : ∀ T S, L.ObjOK T → SinkOK L T S → ∀ d', O.Deg d' → L.tgt d' = T →
    (∀ f ∈ S, Factors L f d') → Factors L (O.norm T S) d'

/-! ## The rigid base -/

theorem comp_of_isid (hL : Lawful L) {g d : L.Mor} (hg : L.MorOK g) (hd : d = L.id (L.src d))
    (h : L.tgt g = L.src d) : L.comp g d = g := by
  rw [hd, ← h, hL.comp_id _ hg]

theorem tgt_of_isid (hL : Lawful L) {d : L.Mor} (hd : d = L.id (L.src d)) : L.tgt d = L.src d := by
  rw [hd, hL.tgt_id, hL.src_id]

theorem NormOps.rigidBase_correct (hL : Lawful L) (isId : L.Mor → Bool)
    (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f))) :
    (NormOps.rigidBase L isId).Correct where
  isId_iff := hid
  deg_ok _ h := h.1
  deg_id a ha := ⟨hL.id_ok a ha, by rw [hL.src_id]⟩
  deg_comp d e hd he h := by
    obtain ⟨hdo, hd⟩ := hd
    have hde : d = L.id (L.src e) := by rw [← h, tgt_of_isid hL hd]; exact hd
    rw [hde, hL.id_comp e he.1]; exact he
  deg_cancel g d hg hd h hgd := by
    rw [comp_of_isid hL hg hd.2 h] at hgd; exact hgd
  deg_rigid _ _ hu _ _ _ _ _ := hu.2
  deg_mono g₁ g₂ d h₁ h₂ hd e₁ e₂ e := by
    rwa [comp_of_isid hL h₁ hd.2 e₁, comp_of_isid hL h₂ hd.2 e₂] at e
  fac_comp g d hg hd h := comp_of_isid hL hg hd.2 h
  norm_deg T _ hT _ := ⟨hL.id_ok T hT, by show L.id T = L.id (L.src (L.id T)); rw [hL.src_id]⟩
  norm_tgt T _ _ _ := hL.tgt_id T
  norm_factors T S _ hS f hf := by
    obtain ⟨hfo, hft⟩ := hS f hf
    refine ⟨f, hfo, by change L.tgt f = L.src (L.id T); rw [hL.src_id, hft], ?_⟩
    change L.comp f (L.id T) = f
    rw [← hft, hL.comp_id _ hfo]
  norm_least T _ hT _ d' hd' hd't _ := by
    obtain ⟨_, hd⟩ := hd'
    have hs : L.src d' = T := (tgt_of_isid hL hd).symm.trans hd't
    refine ⟨L.id T, hL.id_ok T hT, by rw [hL.tgt_id, hs], ?_⟩
    exact comp_of_isid hL (hL.id_ok T hT) hd (by rw [hL.tgt_id, hs])

/-! ## Generic consequences -/

section Generic

variable {O : NormOps L} (hL : Lawful L) (hO : O.Correct)
include hL hO

set_option linter.unusedSectionVars false

theorem fac_spec {f d : L.Mor} (hd : O.Deg d) (h : Factors L f d) :
    L.MorOK (O.fac d f) ∧ L.tgt (O.fac d f) = L.src d ∧ L.comp (O.fac d f) d = f := by
  obtain ⟨g, hg, hgt, rfl⟩ := h
  rw [hO.fac_comp g d hg hd hgt]
  exact ⟨hg, hgt, rfl⟩

/-- Degeneracies factoring through each other are equal (`deg_rigid`). -/
theorem deg_antisymm {d₁ d₂ : L.Mor} (h₁ : O.Deg d₁) (h₂ : O.Deg d₂)
    (a : Factors L d₁ d₂) (b : Factors L d₂ d₁) : d₁ = d₂ := by
  obtain ⟨u, hu, hut, hud⟩ := a
  obtain ⟨v, hv, hvt, hvd⟩ := b
  have o₁ := hO.deg_ok _ h₁
  have o₂ := hO.deg_ok _ h₂
  have su : L.src d₁ = L.src u := by rw [← hud, hL.src_comp _ _ hut]
  have sv : L.src d₂ = L.src v := by rw [← hvd, hL.src_comp _ _ hvt]
  -- d₁ = (u ≫ v) ≫ d₁
  have e1 : L.comp (L.comp u v) d₁ = L.comp (L.id (L.src d₁)) d₁ := by
    rw [hL.assoc _ _ _ hu hv o₁ (by rw [hut, sv]) hvt, hvd, hud, hL.id_comp _ o₁]
  have e2 : L.comp (L.comp v u) d₂ = L.comp (L.id (L.src d₂)) d₂ := by
    rw [hL.assoc _ _ _ hv hu o₂ (by rw [hvt, su]) hut, hud, hvd, hL.id_comp _ o₂]
  have m1 := hO.deg_mono _ _ _ (hL.comp_ok _ _ hu hv (by rw [hut, sv])) (hL.id_ok _ (hL.src_ok _ o₁)) h₁
    (by rw [hL.tgt_comp _ _ (by rw [hut, sv]), hvt]) (hL.tgt_id _) e1
  have m2 := hO.deg_mono _ _ _ (hL.comp_ok _ _ hv hu (by rw [hvt, su])) (hL.id_ok _ (hL.src_ok _ o₂)) h₂
    (by rw [hL.tgt_comp _ _ (by rw [hvt, su]), hut]) (hL.tgt_id _) e2
  have Du := hO.deg_cancel u d₂ hu h₂ hut (by rw [hud]; exact h₁)
  have Dv := hO.deg_cancel v d₁ hv h₁ hvt (by rw [hvd]; exact h₂)
  have hrig := hO.deg_rigid u v Du Dv (by rw [hut, sv]) (by rw [hvt, su]) (by rw [m1, su]) (by rw [m2, sv])
  have hsu : L.src u = L.src d₂ := (tgt_of_isid hL hrig).symm.trans hut
  rw [← hud, hrig, hsu, hL.id_comp _ o₂]

/-- The least element of `Deg_S(T)` is unique: any degeneracy with the factoring
and leastness properties equals `norm T S`. -/
theorem norm_unique {T : L.Obj} {S : List L.Mor} (hT : L.ObjOK T) (hS : SinkOK L T S)
    {d : L.Mor} (hd : O.Deg d) (hdt : L.tgt d = T) (hfac : ∀ f ∈ S, Factors L f d)
    (hleast : ∀ d', O.Deg d' → L.tgt d' = T → (∀ f ∈ S, Factors L f d') → Factors L d d') :
    O.norm T S = d :=
  deg_antisymm hL hO (hO.norm_deg T S hT hS) hd
    (hO.norm_least T S hT hS d hd hdt hfac)
    (hleast _ (hO.norm_deg T S hT hS) (hO.norm_tgt T S hT hS) (hO.norm_factors T S hT hS))

omit hO in
theorem factors_self {d : L.Mor} (o : L.MorOK d) : Factors L d d := by
  exact ⟨L.id (L.src d), hL.id_ok _ (hL.src_ok _ o), hL.tgt_id _, hL.id_comp _ o⟩

/-- If a degeneracy `δ` is in the sink and the whole sink factors through it,
the relative normalisation is `δ`. -/
theorem norm_eq_self {T : L.Obj} {S : List L.Mor} (hT : L.ObjOK T) (hS : SinkOK L T S)
    {δ : L.Mor} (hδ : O.Deg δ) (hδt : L.tgt δ = T) (hmem : δ ∈ S)
    (hall : ∀ f ∈ S, Factors L f δ) : O.norm T S = δ :=
  deg_antisymm hL hO (hO.norm_deg T S hT hS) hδ
    (hO.norm_least T S hT hS δ hδ hδt hall) (hO.norm_factors T S hT hS δ hmem)

omit hO in
theorem factors_comp {f d e : L.Mor} (hd : L.MorOK d) (he : L.MorOK e) (hde : L.tgt d = L.src e)
    (h : Factors L f d) : Factors L (L.comp f e) (L.comp d e) := by
  obtain ⟨g, hg, hgt, rfl⟩ := h
  refine ⟨g, hg, by rw [hL.src_comp _ _ hde, hgt], ?_⟩
  exact (hL.assoc _ _ _ hg hd he hgt hde).symm

omit hO in
theorem factors_trans {f d e : L.Mor} (hd : L.MorOK d) (he : L.MorOK e)
    (h1 : Factors L f d) (h2 : Factors L d e) : Factors L f e := by
  obtain ⟨g, hg, hgt, rfl⟩ := h1
  obtain ⟨k, hk, hkt, rfl⟩ := h2
  refine ⟨L.comp g k, hL.comp_ok _ _ hg hk (by rw [hgt, hL.src_comp _ _ hkt]),
    by rw [hL.tgt_comp _ _ (by rw [hgt, hL.src_comp _ _ hkt]), hkt], ?_⟩
  exact hL.assoc _ _ _ hg hk he (by rw [hgt, hL.src_comp _ _ hkt]) hkt

/-- Relative normalisation commutes with post-composition by a degeneracy. -/
theorem norm_comp_deg {δ : L.Mor} (hδ : O.Deg δ) {S₀ : List L.Mor} (hS₀ : SinkOK L (L.src δ) S₀) :
    O.norm (L.tgt δ) (S₀.map (fun s => L.comp s δ)) = L.comp (O.norm (L.src δ) S₀) δ := by
  have oδ := hO.deg_ok _ hδ
  have hT : L.ObjOK (L.tgt δ) := hL.tgt_ok _ oδ
  have hN : L.ObjOK (L.src δ) := hL.src_ok _ oδ
  have hS : SinkOK L (L.tgt δ) (S₀.map (fun s => L.comp s δ)) := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
    obtain ⟨so, st⟩ := hS₀ s hs
    exact ⟨hL.comp_ok _ _ so oδ st, hL.tgt_comp _ _ st⟩
  obtain ⟨ν, hνe⟩ : ∃ ν, O.norm (L.src δ) S₀ = ν := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂e⟩ : ∃ n, O.norm (L.tgt δ) (S₀.map (fun s => L.comp s δ)) = n := ⟨_, rfl⟩
  have hν := hνe ▸ hO.norm_deg _ _ hN hS₀
  have hνt : L.tgt ν = L.src δ := hνe ▸ hO.norm_tgt _ _ hN hS₀
  have hn₂ := hn₂e ▸ hO.norm_deg _ _ hT hS
  rw [hνe, hn₂e]
  have oν := hO.deg_ok _ hν
  have on₂ := hO.deg_ok _ hn₂
  have hn₁ : O.Deg (L.comp ν δ) := hO.deg_comp _ _ hν hδ hνt
  apply deg_antisymm hL hO hn₂ hn₁
  · rw [← hn₂e]; apply hO.norm_least _ _ hT hS _ hn₁ (hL.tgt_comp _ _ hνt)
    intro f hf
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
    exact factors_comp hL oν oδ hνt (hνe ▸ hO.norm_factors _ _ hN hS₀ s hs)
  · -- n₂ factors through δ via ψ, which is a degeneracy through which S₀ factors
    have h2 : Factors L n₂ δ := by
      rw [← hn₂e]; apply hO.norm_least _ _ hT hS _ hδ rfl
      intro f hf
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
      obtain ⟨so, st⟩ := hS₀ s hs
      exact ⟨s, so, st, rfl⟩
    obtain ⟨ψ, hψ, hψt, hψd⟩ := h2
    have hψdeg : O.Deg ψ := hO.deg_cancel _ _ hψ hδ hψt (hψd ▸ hn₂)
    have h3 : ∀ s ∈ S₀, Factors L s ψ := by
      intro s hs
      obtain ⟨so, st⟩ := hS₀ s hs
      obtain ⟨g, hg, hgt, hgd⟩ := (hn₂e ▸ hO.norm_factors _ _ hT hS (L.comp s δ) (List.mem_map_of_mem hs))
      have hsψ : L.src n₂ = L.src ψ := by rw [← hψd, hL.src_comp _ _ hψt]
      refine ⟨g, hg, by rw [hgt, hsψ], ?_⟩
      apply hO.deg_mono _ _ δ (hL.comp_ok _ _ hg hψ (by rw [hgt, hsψ])) so hδ
        (by rw [hL.tgt_comp _ _ (by rw [hgt, hsψ]), hψt]) st
      rw [hL.assoc _ _ _ hg hψ oδ (by rw [hgt, hsψ]) hψt, hψd, hgd]
    have h4 := hνe ▸ hO.norm_least _ _ hN hS₀ ψ hψdeg hψt h3
    obtain ⟨χ, hχ, hχt, hχd⟩ := h4
    refine ⟨χ, hχ, by rw [hχt, ← hψd, hL.src_comp _ _ hψt], ?_⟩
    rw [← hψd, ← hL.assoc _ _ _ hχ hψ oδ hχt hψt, hχd]

/-- **Idempotence**: normalising the output relative to the factored sink returns
the identity. -/
theorem norm_idem {T : L.Obj} {S : List L.Mor} (hT : L.ObjOK T) (hS : SinkOK L T S) :
    O.norm (L.src (O.norm T S)) (S.map (O.fac (O.norm T S))) = L.id (L.src (O.norm T S)) := by
  set d := O.norm T S
  have hd := hO.norm_deg T S hT hS
  have od := hO.deg_ok _ hd
  have hdt : L.tgt d = T := hO.norm_tgt T S hT hS
  have hS' : SinkOK L (L.src d) (S.map (O.fac d)) := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, b, _⟩ := fac_spec hL hO hd (hO.norm_factors T S hT hS f hf)
    exact ⟨a, b⟩
  have key := norm_comp_deg hL hO hd hS'
  have hmap : (S.map (O.fac d)).map (fun s => L.comp s d) = S := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id S]
    apply List.map_congr_left
    intro f hf
    exact (fac_spec hL hO hd (hO.norm_factors T S hT hS f hf)).2.2
  rw [hmap, hdt] at key
  -- key : d = norm N S' ≫ d
  have hN : L.ObjOK (L.src d) := hL.src_ok _ od
  have he := hO.norm_deg _ _ hN hS'
  apply hO.deg_mono _ _ d (hO.deg_ok _ he) (hL.id_ok _ hN) hd (hO.norm_tgt _ _ hN hS') (hL.tgt_id _)
  rw [← key, hL.id_comp _ od]

end Generic

end Diagram.Theory.Normalize.Relative
