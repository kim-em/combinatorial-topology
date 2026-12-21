module

public import Diagram.Theory.Normalize.Relative.Correct

/-!
# HRV's isomorphism-normal form, and its comparison with the identity-normal form

`NormOps.isoBase L isIso inv` takes HRV's dimension-0 degeneracies: the
isomorphisms of `L`, detected by `isIso` and inverted by `inv`.  Iterating it
(`isoOps`) gives HRV's normalisation in every dimension:

* `isoOps_isUnit_iff` — the unit test one dimension up (`NormOps.isUnitZ`) detects
  exactly the isomorphisms of `Zⁿ(L)`, and `invZ` inverts them (`isoOps_inv`);
* `isoNorm_deg`, `isoNorm_tgt`, `isoNorm_factors`, `isoNorm_least` — the output is a
  degeneracy into `T` through which the sink factors, and it factors through every
  such degeneracy (leastness holds on the nose);
* `isoNorm_unique` — any degeneracy with these properties is the normal form up to
  an isomorphism (a unit) on its source;
* `isoNorm_idem` — renormalising the normal form gives an isomorphism.

The comparison (PLAN B4): with `rigidBase` (identity-normal form) and `isoBase`
(iso-normal form) over the same lawful level,

* `rigid_eq_iso` — if every isomorphism of `L` is an identity, the two normal forms
  are equal in every dimension, for every sink;
* `rigid_ne_iso` — a non-identity isomorphism `u : a → b` gives a 1-diagram
  `a →u b ←id b` whose identity-normal form keeps its cospan (length 1) while its
  iso-normal form deletes it (length 0);
* `rigid_eq_iso_iff` — hence the normal forms agree exactly when isomorphisms of
  labels are identities.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level}

set_option linter.unusedSectionVars false

/-- HRV's iso-normal operations on `Zⁿ(L)`. -/
abbrev isoOps (L : Level) (isIso : L.Mor → Bool) (inv : L.Mor → L.Mor) (n : ℕ) :
    NormOps (L.iter n) :=
  (NormOps.isoBase L isIso inv).iter n

/-- The identity-normal operations on `Zⁿ(L)`. -/
abbrev rigidOps (L : Level) (isId : L.Mor → Bool) (n : ℕ) : NormOps (L.iter n) :=
  (NormOps.rigidBase L isId).iter n

section Iso

variable (hL : Lawful L) {isIso : L.Mor → Bool} {inv : L.Mor → L.Mor}
  (hiso : ∀ f, L.MorOK f → (isIso f = true ↔ ∃ g, InvPair L f g))
  (hinv : ∀ f, L.MorOK f → isIso f = true → InvPair L f (inv f))
include hL hiso hinv

theorem isoOps_correct (n : ℕ) : (isoOps L isIso inv n).Correct :=
  (NormOps.isoBase_correct hL isIso inv hiso hinv).iter hL n

/-- **The isomorphism test one dimension up**: in every dimension the unit test
detects exactly the isomorphisms. -/
theorem isoOps_isUnit_iff : ∀ (n : ℕ) (f : (L.iter n).Mor), (L.iter n).MorOK f →
    ((isoOps L isIso inv n).isUnit f = true ↔ ∃ g, InvPair (L.iter n) f g)
  | 0, f, hf => hiso f hf
  | n + 1, f, hf => by
    have hO := isoOps_correct hL hiso hinv n
    have hLn := hL.iter n
    constructor
    · intro hu
      exact ⟨_, (hO.zz hLn).unit_inv f hf hu |>.2.2⟩
    · rintro ⟨g, p⟩
      obtain ⟨hlen, hs, hsc, hrc⟩ := zz_inv_of hLn (fun _ => True)
        (fun x => (isoOps L isIso inv n).isUnit x = true)
        (fun x y _ _ q => (isoOps_isUnit_iff n x q.okf).mpr ⟨y, q⟩) f g p.okf p.okg
        ⟨fun _ => trivial, fun _ => trivial⟩ ⟨fun _ => trivial, fun _ => trivial⟩ p.tf p.tg p.fg p.gf
      change NormOps.isUnitZ _ f = true
      simp only [NormOps.isUnitZ, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hlen, hs⟩, hsc⟩, hrc⟩

/-- **Computable inverses**: `inv` (`invZ` above dimension 0) inverts every
isomorphism. -/
theorem isoOps_inv (n : ℕ) (f : (L.iter n).Mor) (hf : (L.iter n).MorOK f)
    (h : ∃ g, InvPair (L.iter n) f g) : InvPair (L.iter n) f ((isoOps L isIso inv n).inv f) :=
  ((isoOps_correct hL hiso hinv n).unit_inv f hf ((isoOps_isUnit_iff hL hiso hinv n f hf).mpr h)).2.2

variable {n : ℕ} {T : (L.iter n).Obj} {S : List (L.iter n).Mor} (hT : (L.iter n).ObjOK T)
  (hS : SinkOK _ T S)
include hT hS

/-- The iso-normal form is a degeneracy … -/
theorem isoNorm_deg : (isoOps L isIso inv n).Deg ((isoOps L isIso inv n).norm T S) :=
  (isoOps_correct hL hiso hinv n).norm_deg T S hT hS

/-- … into `T`. -/
theorem isoNorm_tgt : (L.iter n).tgt ((isoOps L isIso inv n).norm T S) = T :=
  (isoOps_correct hL hiso hinv n).norm_tgt T S hT hS

/-- Every sink map factors through the iso-normal form. -/
theorem isoNorm_factors : ∀ f ∈ S, Factors _ f ((isoOps L isIso inv n).norm T S) :=
  (isoOps_correct hL hiso hinv n).norm_factors T S hT hS

/-- **Leastness**: the iso-normal form factors through every degeneracy into `T`
through which the sink factors. -/
theorem isoNorm_least (d' : (L.iter n).Mor) (hd' : (isoOps L isIso inv n).Deg d')
    (hd't : (L.iter n).tgt d' = T) (hfac : ∀ f ∈ S, Factors _ f d') :
    Factors _ ((isoOps L isIso inv n).norm T S) d' :=
  (isoOps_correct hL hiso hinv n).norm_least T S hT hS d' hd' hd't hfac

/-- **Uniqueness up to isomorphism**: a degeneracy with the factoring and leastness
properties is the iso-normal form after an isomorphism `w` on its source. -/
theorem isoNorm_unique {d : (L.iter n).Mor} (hd : (isoOps L isIso inv n).Deg d)
    (hdt : (L.iter n).tgt d = T) (hfac : ∀ f ∈ S, Factors _ f d)
    (hleast : ∀ d', (isoOps L isIso inv n).Deg d' → (L.iter n).tgt d' = T →
      (∀ f ∈ S, Factors _ f d') → Factors _ d d') :
    ∃ w, (∃ w', InvPair (L.iter n) w w') ∧ (L.iter n).tgt w = (L.iter n).src d ∧
      (L.iter n).comp w d = (isoOps L isIso inv n).norm T S := by
  have hO := isoOps_correct hL hiso hinv n
  obtain ⟨w, hw, hwt, hwe⟩ := norm_unique (hL.iter n) hO hT hS hd hdt hfac hleast
  exact ⟨w, (isoOps_isUnit_iff hL hiso hinv n w hw.1).mp hw.2, hwt, hwe⟩

/-- **Idempotence up to isomorphism**: renormalising the normal form relative to the
factored sink gives an isomorphism. -/
theorem isoNorm_idem :
    let O := isoOps L isIso inv n
    ∃ w, InvPair (L.iter n) (O.norm ((L.iter n).src (O.norm T S)) (S.map (O.fac (O.norm T S)))) w := by
  have hO := isoOps_correct hL hiso hinv n
  have h := norm_idem (hL.iter n) hO hT hS
  exact (isoOps_isUnit_iff hL hiso hinv n _ h.1).mp h.2

end Iso

/-! ## Identity-normal versus iso-normal (PLAN B4) -/

theorem deg_iter_eq {O₁ O₂ : NormOps L} (h : O₁.Deg = O₂.Deg) :
    ∀ n, (O₁.iter n).Deg = (O₂.iter n).Deg
  | 0 => h
  | n + 1 => by
    show NormOps.DegZ (O₁.iter n).Deg = NormOps.DegZ (O₂.iter n).Deg
    rw [deg_iter_eq h n]

/-- Two correct normalisers with the same degeneracies, one with trivial units,
compute the same normal form. -/
theorem norm_eq_of_deg_eq (hL : Lawful L) {O₁ O₂ : NormOps L} (h₁ : O₁.Correct) (h₂ : O₂.Correct)
    (hU : O₁.UnitsTrivial) (hD : O₁.Deg = O₂.Deg) {T : L.Obj} {S : List L.Mor}
    (hT : L.ObjOK T) (hS : SinkOK L T S) : O₁.norm T S = O₂.norm T S := by
  have d₁ := h₁.norm_deg T S hT hS
  have d₂ := h₂.norm_deg T S hT hS
  have d₂' : O₁.Deg (O₂.norm T S) := by rw [hD]; exact d₂
  have d₁' : O₂.Deg (O₁.norm T S) := by rw [← hD]; exact d₁
  exact deg_antisymm_eq hL h₁ hU d₁ d₂'
    (h₁.norm_least T S hT hS _ d₂' (h₂.norm_tgt T S hT hS) (h₂.norm_factors T S hT hS))
    (h₂.norm_least T S hT hS _ d₁' (h₁.norm_tgt T S hT hS) (h₁.norm_factors T S hT hS))

/-- … and the same factors. -/
theorem fac_eq_of_deg_eq (hL : Lawful L) {O₁ O₂ : NormOps L} (h₁ : O₁.Correct) (h₂ : O₂.Correct)
    (hD : O₁.Deg = O₂.Deg) {d f : L.Mor} (hd : O₁.Deg d) (hf : Factors L f d) :
    O₁.fac d f = O₂.fac d f := by
  have hd' : O₂.Deg d := by rw [← hD]; exact hd
  obtain ⟨o₁, t₁, e₁⟩ := fac_spec hL h₁ hd hf
  obtain ⟨o₂, t₂, e₂⟩ := fac_spec hL h₂ hd' hf
  exact h₁.deg_mono _ _ d o₁ o₂ hd t₁ t₂ (e₁.trans e₂.symm)

section Agree

variable (hL : Lawful L) {isId : L.Mor → Bool}
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f)))
  {isIso : L.Mor → Bool} {inv : L.Mor → L.Mor}
  (hiso : ∀ f, L.MorOK f → (isIso f = true ↔ ∃ g, InvPair L f g))
  (hinv : ∀ f, L.MorOK f → isIso f = true → InvPair L f (inv f))
include hL hid hiso hinv

theorem rigid_units : (NormOps.rigidBase L isId).UnitsTrivial := fun f hf => (hid f hf.1).mp hf.2

/-- When isomorphisms are identities, the two base degeneracy classes coincide. -/
theorem base_deg_eq (hisoid : ∀ f g, InvPair L f g → f = L.id (L.src f)) :
    (NormOps.rigidBase L isId).Deg = (NormOps.isoBase L isIso inv).Deg := by
  funext f
  apply propext
  constructor
  · rintro ⟨o, e⟩
    refine ⟨o, (hiso f o).mpr ⟨f, ?_⟩⟩
    rw [e]; exact InvPair.id hL _ (hL.src_ok _ o)
  · rintro ⟨o, hi⟩
    obtain ⟨g, p⟩ := (hiso f o).mp hi
    exact ⟨o, hisoid f g p⟩

/-- **Agreement**: when isomorphisms of labels are identities, the identity-normal
and iso-normal forms (and factors) coincide in every dimension. -/
theorem rigid_eq_iso (hisoid : ∀ f g, InvPair L f g → f = L.id (L.src f)) (n : ℕ)
    {T : (L.iter n).Obj} {S : List (L.iter n).Mor} (hT : (L.iter n).ObjOK T) (hS : SinkOK _ T S) :
    (rigidOps L isId n).norm T S = (isoOps L isIso inv n).norm T S :=
  norm_eq_of_deg_eq (hL.iter n) ((NormOps.rigidBase_correct hL isId hid).iter hL n)
    (isoOps_correct hL hiso hinv n) ((rigid_units hL hid hiso hinv).iter hL n)
    (deg_iter_eq (base_deg_eq hL hid hiso hinv hisoid) n) hT hS

theorem rigid_fac_eq_iso (hisoid : ∀ f g, InvPair L f g → f = L.id (L.src f)) (n : ℕ)
    {d f : (L.iter n).Mor} (hd : (rigidOps L isId n).Deg d) (hf : Factors _ f d) :
    (rigidOps L isId n).fac d f = (isoOps L isIso inv n).fac d f :=
  fac_eq_of_deg_eq (hL.iter n) ((NormOps.rigidBase_correct hL isId hid).iter hL n)
    (isoOps_correct hL hiso hinv n) (deg_iter_eq (base_deg_eq hL hid hiso hinv hisoid) n) hd hf

omit hL hid hiso hinv in
/-- The cospan `a →u b ←id b`. -/
def isoCospan (u : L.Mor) : Zigzag L where
  len := 1
  reg i := if i.val = 0 then L.src u else L.tgt u
  sing _ := L.tgt u
  fwd _ := u
  bwd _ := L.id (L.tgt u)

omit hid hiso hinv in
theorem isoCospan_ok {u : L.Mor} (hu : L.MorOK u) : (isoCospan u).OK where
  reg_ok i := by
    change L.ObjOK (if i.val = 0 then L.src u else L.tgt u)
    split
    · exact hL.src_ok _ hu
    · exact hL.tgt_ok _ hu
  sing_ok _ := hL.tgt_ok _ hu
  fwd_ok _ := hu
  bwd_ok _ := hL.id_ok _ (hL.tgt_ok _ hu)
  fwd_src i := by
    obtain ⟨k, hk⟩ := i
    obtain rfl : k = 0 := by change k < 1 at hk; omega
    rfl
  fwd_tgt _ := rfl
  bwd_src i := by
    obtain ⟨k, hk⟩ := i
    obtain rfl : k = 0 := by change k < 1 at hk; omega
    exact hL.src_id _
  bwd_tgt _ := hL.tgt_id _

omit hL hid hiso hinv in
/-- The singular height of `isoCospan u`. -/
abbrev c0 (u : L.Mor) : Fin (isoCospan u).len := ⟨0, Nat.zero_lt_one⟩

omit hL hid hiso hinv in
theorem len_isoCospan (O : NormOps L) (u : L.Mor) :
    (O.zz.norm (isoCospan u) []).dom.len = if O.keep (isoCospan u) [] (c0 u) then 1 else 0 := by
  change (O.kept (isoCospan u) []).length = _
  unfold NormOps.kept
  rw [show List.finRange (isoCospan u).len = [c0 u] from rfl]
  cases h : O.keep (isoCospan u) [] (c0 u) <;> simp [List.filter, h]

/-- **Divergence**: a non-identity isomorphism `u` makes the identity-normal form of
`a →u b ←id b` keep its cospan while the iso-normal form deletes it. -/
theorem rigid_ne_iso {u v : L.Mor} (p : InvPair L u v) (hne : u ≠ L.id (L.src u)) :
    ((rigidOps L isId 1).norm (isoCospan u) []).dom.len = 1 ∧
      ((isoOps L isIso inv 1).norm (isoCospan u) []).dom.len = 0 := by
  have hu := p.okf
  have ha := hL.src_ok _ hu
  have hb := hL.tgt_ok _ hu
  constructor
  · show ((NormOps.rigidBase L isId).zz.norm (isoCospan u) []).dom.len = 1
    rw [len_isoCospan]
    have hk : (NormOps.rigidBase L isId).keep (isoCospan u) [] (c0 u) = true := by
      change (!(isId (L.comp (L.id (L.src u)) u) && isId (L.comp (L.id (L.tgt u)) (L.id (L.tgt u))))
        || hitBy [] 0) = true
      rw [hL.id_comp _ hu]
      cases h : isId u
      · rfl
      · exact absurd ((hid u hu).mp h) hne
    rw [hk]; rfl
  · show ((NormOps.isoBase L isIso inv).zz.norm (isoCospan u) []).dom.len = 0
    rw [len_isoCospan]
    have hO := NormOps.isoBase_correct hL isIso inv hiso hinv
    have du : (NormOps.isoBase L isIso inv).Deg u := ⟨hu, (hiso u hu).mpr ⟨v, p⟩⟩
    have dia := hO.deg_id _ ha
    have dib := hO.deg_id _ hb
    have pib := hinv _ (hL.id_ok _ hb) dib.2
    have dinv : (NormOps.isoBase L isIso inv).Deg (inv (L.id (L.tgt u))) :=
      (hO.unit_inv _ (hL.id_ok _ hb) dib.2).2.1
    have tinv : L.src (inv (L.id (L.tgt u))) = L.tgt u := by rw [← pib.tf, hL.tgt_id]
    have hk : (NormOps.isoBase L isIso inv).keep (isoCospan u) [] (c0 u) = false := by
      change (!(isIso (L.comp (L.comp (L.id (L.src u)) u) (inv (L.id (L.tgt u)))) &&
        isIso (L.comp (L.comp (L.id (L.tgt u)) (L.id (L.tgt u))) (inv (L.id (L.tgt u))))) ||
        hitBy [] 0) = false
      have d1 := hO.deg_comp _ _ (hO.deg_comp _ _ dia du (by rw [hL.tgt_id])) dinv
        (by rw [hL.tgt_comp _ _ (by rw [hL.tgt_id]), tinv])
      have d2 := hO.deg_comp _ _ (hO.deg_comp _ _ dib dib (by rw [hL.tgt_id, hL.src_id])) dinv
        (by rw [hL.tgt_comp _ _ (by rw [hL.tgt_id, hL.src_id]), hL.tgt_id, tinv])
      rw [d1.2, d2.2]; rfl
    rw [hk]; rfl

/-- **PLAN B4**: the identity-normal and iso-normal forms agree in every dimension,
for every sink, exactly when isomorphisms of labels are identities. -/
theorem rigid_eq_iso_iff :
    (∀ n (T : (L.iter n).Obj) (S : List (L.iter n).Mor), (L.iter n).ObjOK T → SinkOK _ T S →
      (rigidOps L isId n).norm T S = (isoOps L isIso inv n).norm T S) ↔
      ∀ f g, InvPair L f g → f = L.id (L.src f) := by
  constructor
  · intro h f g p
    by_contra hne
    have e := h 1 (isoCospan f) [] (isoCospan_ok hL p.okf) (fun _ hx => by cases hx)
    obtain ⟨h1, h0⟩ := rigid_ne_iso hL hid hiso hinv p hne
    rw [e, h0] at h1
    cases h1
  · intro hisoid n T S hT hS
    exact rigid_eq_iso hL hid hiso hinv hisoid n hT hS

end Agree

end Diagram.Theory.Normalize.Relative
