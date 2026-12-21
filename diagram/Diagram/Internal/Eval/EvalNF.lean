module

public import Diagram.Internal.Eval.EncodeCheck
public import Diagram.Internal.Eval.Unit5
public import Diagram.Typing.UnitDel2
public import Diagram.Typing.RegMinTyped

/-!
# Diagram.Internal.Eval.EvalNF — evaluation through the normal form (PLAN §7.1 K1, §7.2 N4)

The encoded normal form of a checked 2-code (`nfCode`) is a checked code (`check_enc2_nf`). It
is locally typed with the code (`enc2_nf_spec`). An `NFRes c` is the encoded normal form of the
cell `c` as a resolved cell. `evalNF` is its value, `evalCellH` of the encoded normal form.

* **Existence** (`Cell.nfRes?_isSome`): over a resolvable presentation, a locally typed cell
  satisfying `RegMin` (the regular points of its regular slices are 0-cells) has one. Its
  encoded normal form has no weak unit in any slice (`unitFree_enc2_nf`, from
  `UnitDel.slices_uf_of_normal`). `nfUnitFree` decides that property directly.
* **Agreement** (`evalNF_heq_evalCellH`): on a resolved cell, over a tagged presentation whose
  declared 2-boundaries contain no weak unit, `evalNF` is the value of the cell. The boundaries
  differ by weak units, which evaluate to identities. Weak units are dropped from both cells
  (`Cell.toUnitFree`), and unit-free resolved cells with equal normal forms have equal codes
  (`evalCellH_heq_of_nf_gen`).
* **Locally typed cells** (`Cell.nfRes?_isSome_typed`, `evalNFT`, `evalNFT_heq_evalCellH`,
  `evalNFT_heq_of_equivalent`): `RegMin` follows from local typing, so every locally typed cell
  over a resolvable presentation has a resolved encoded normal form and a value `evalNFT`.
* **Invariance** (`evalNF_heq_of_equivalent`): N4-equivalent cells have the same encoded normal
  form, so they have the same `evalNF` (tagged presentations; no condition on weak units).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Decide Diagram.Theory.Shape CategoryTheory

universe w v u

variable {P : CheckedPres}

/-! ## The encoded normal form -/

/-- The encoded normal form of a 2-code. -/
def nfCode (sig : Signature) (d : Diag 2) : Option (Diag 2) :=
  (decD sig 2 d).map fun X => enc2 (nf sig 2 X)

/-- The encoded normal form exists and has no weak unit in any slice. -/
def nfUnitFree (sig : Signature) (d : Diag 2) : Bool :=
  match nfCode sig d with
  | some e => unitFree sig e
  | none => false

theorem tgt_ok_of_check {sig : Signature} {d : Diag 2} (hd : d.check sig = .ok ()) :
    ∃ t, d.tgt sig = .ok t := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hd
  have hne := slicesAux_ne_nil (ops sig 1) hsl
  refine ⟨sl.getLast hne, ?_⟩
  have hsl' : d.slices sig = .ok sl := hsl
  simp only [Diag.tgt, hsl', bind, Except.bind, List.getLast?_eq_some_getLast hne, pure, Except.pure]

/-- The encoded normal form of a cell, as a resolved cell. -/
structure NFRes {s t : Diag 1} (c : Cell P 2 s t) where
  /-- Source of the encoded normal form. -/
  s₀ : Diag 1
  /-- Target of the encoded normal form. -/
  t₀ : Diag 1
  /-- The encoded normal form, as a cell. -/
  e : Cell P 2 s₀ t₀
  code : nfCode P.sig c.code = some e.code
  /-- A resolution of the encoded normal form. -/
  r : ResolutionH e

/-- Build the encoded normal form of a cell, as a resolved cell. -/
def Cell.nfRes? {s t : Diag 1} (c : Cell P 2 s t) : Option (NFRes c) :=
  match hn : nfCode P.sig c.code with
  | none => none
  | some e =>
    if hc : isOk (e.check P.sig) = true then
      match ht : e.tgt P.sig with
      | .ok t₀ =>
        let ec : Cell P 2 e.src t₀ := ⟨e, hc, by simp [Cell.hasBdry, ht]⟩
        (Cell.resolveH? ec).map fun r => ⟨e.src, t₀, ec, hn, r⟩
      | .error _ => none
    else none

/-- The normal form is idempotent on valid 2-diagrams. -/
theorem nf_nf2 {sig : Signature} (hL : LabelLawful sig) {X : Zigzag (LL sig 1)} (hX : X.OK) :
    nf sig 2 (nf sig 2 X) = nf sig 2 X := by
  have hLL := lawful_labLevel hL
  have e := Step.nfZ_eq hLL (step_nf hLL ⟨X, hX⟩)
  rw [nfZ_eq_nf hL, nfZ_eq_nf hL] at e
  have e' : (nfV hLL ⟨X, hX⟩).1 = nf sig 2 X := by
    show nfZ ⟨X, hX⟩ = _
    exact nfZ_eq_nf hL _
  rw [e'] at e
  exact e

/-! ## Normal forms have no weak unit -/

theorem mem_ilv {D : Type} {x : D} : ∀ (r s : ℕ → D) (k : ℕ), x ∈ ilv r s k →
    (∃ i, x = r i) ∨ ∃ j, x = s j
  | r, s, 0, h => by simp [ilv] at h; exact .inl ⟨0, h⟩
  | r, s, k + 1, h => by
    simp only [ilv, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl ⟨0, h⟩
    · exact .inr ⟨0, h⟩
    · rcases mem_ilv _ _ k h with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact .inl ⟨i + 1, hi⟩
      · exact .inr ⟨j + 1, hj⟩

/-- A 1-diagram without weak units encodes to a code without the cospan `⟨id, id⟩`. -/
theorem enc1_noUnit {sig : Signature} {X : Zigzag (labLevel sig)} (hX : X.OK)
    (hu : UF (labLevel sig) 1 X) :
    ∀ x ∈ (show DiagN Cell0 Rew0 from enc1 X).cospans, x ≠ ⟨.id, .id⟩ := by
  intro x hx e
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have e1 : enc0 (X.fwd j) = .id := congrArg Cospan.fwd e
  have e2 : enc0 (X.bwd j) = .id := congrArg Cospan.bwd e
  have isId : ∀ {m : LMor}, (labLevel sig).MorOK m → enc0 m = .id → m = (labLevel sig).id m.1 :=
    fun {m} hm h => by
      unfold enc0 at h
      split at h
      · rename_i he
        obtain ⟨a, l, b⟩ := m
        simp only at he; subst he
        have : l = none := ((morOK_id (sig := sig) (f := (a, l, a)) rfl).mp hm).1
        subst this; rfl
      · cases h
  refine hu.2.2 j ⟨?_, ?_⟩
  · rw [isId (hX.fwd_ok j) e1]; exact congrArg _ (hX.fwd_src j)
  · rw [isId (hX.bwd_ok j) e2]; exact congrArg _ (hX.bwd_src j)

/-- **The encoded normal form has no weak unit in any slice**, when the regular points of the
regular slices are 0-cells. -/
theorem unitFree_enc2_nf {sig : Signature} (hL : LabelLawful sig) {d : Diag 2}
    {X : Zigzag (LL sig 1)} (h : decD sig 2 d = some X) (hX : X.OK) (hR : RegMinD X) :
    unitFree sig (enc2 (nf sig 2 X)) = true := by
  have hN : (nf sig 2 X).OK := nf_objOK hL (n := 2) hX
  have hG := nf_legsGlobular hL h hX
  obtain ⟨hUr, hUs⟩ := UnitDel.slices_uf_of_normal hL hN hG (UnitDel.regMinD_nf hL hX hR)
    (nf_nf2 hL hX)
  have hsl : (enc2 (nf sig 2 X)).slices sig =
      .ok (ilv (reg2N (nf sig 2 X)) (sing2N (nf sig 2 X)) (nf sig 2 X).len) :=
    slices_enc2 hN hG
  unfold unitFree
  rw [hsl]
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro r hr
  rcases mem_ilv _ _ _ hr with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · unfold reg2N; split
    · exact enc1_noUnit (hN.reg_ok _) (hUr _)
    · exact enc1_noUnit (hN.reg_ok _) (hUr _)
  · unfold sing2N; split
    · exact enc1_noUnit (hN.sing_ok _) (hUs _)
    · exact enc1_noUnit (hN.reg_ok _) (hUr _)

/-- **Existence.** A locally typed cell over a resolvable presentation whose regular slices have
0-cells as regular points has a resolved encoded normal form. -/
theorem Cell.nfRes?_isSome (hR : Resolvable P) {s t : Diag 1} (c : Cell P 2 s t)
    (ht : LocalTyped P 2 c.code) (hM : RegMin P.sig c.code) :
    (Cell.nfRes? c).isSome := by
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  obtain ⟨X, hX, he, hT⟩ := enc2_nf_spec hR.lawful hd
  obtain ⟨-, -, hok⟩ := decD_sound hR.lawful 2 hd
  have hn : nfCode P.sig c.code = some (enc2 (nf P.sig 2 X)) := by simp [nfCode, hX]
  obtain ⟨X', hX', hok'⟩ := decD_sound hR.lawful 2 hd
  rw [hX] at hX'
  obtain rfl := Option.some.inj hX'
  have hc := check_enc2_nf hR.lawful hX hok'
  have hc' : isOk ((enc2 (nf P.sig 2 X)).check P.sig) = true := (isOk_unit_iff _).mpr hc
  obtain ⟨t₀, ht₀⟩ := tgt_ok_of_check hc
  have hUe : unitFree P.sig (enc2 (nf P.sig 2 X)) = true :=
    unitFree_enc2_nf hR.lawful hX hok' (hM X hX)
  unfold Cell.nfRes?
  split
  · rename_i h; rw [hn] at h; cases h
  rename_i e h
  rw [hn] at h
  obtain rfl := Option.some.inj h
  rw [dite_eq_left_of_eq_true (eq_true hc')]
  split
  · rename_i t₁ ht₁
    simp only [Option.isSome_map]
    exact Cell.resolveH?_isSome_of_typed hR _ (hT.mp ht) hUe
  · rename_i _ ht₁; rw [ht₀] at ht₁; cases ht₁

/-- **Existence for locally typed cells.** Over a resolvable presentation, every locally typed
cell has a resolved encoded normal form (`RegMin` from `regMin_of_localTyped`). -/
theorem Cell.nfRes?_isSome_typed (hR : Resolvable P) {s t : Diag 1} (c : Cell P 2 s t)
    (ht : LocalTyped P 2 c.code) : (Cell.nfRes? c).isSome :=
  Cell.nfRes?_isSome hR c ht (regMin_of_localTyped hR.lawful ((isOk_unit_iff _).mp c.ok) ht)

/-- The resolved encoded normal form of a locally typed cell. -/
def Cell.nfResT (hR : Resolvable P) {s t : Diag 1} (c : Cell P 2 s t)
    (ht : LocalTyped P 2 c.code) : NFRes c :=
  (Cell.nfRes? c).get (Cell.nfRes?_isSome_typed hR c ht)

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (G : Gens2 P B)

/-- **Evaluation through the normal form**: the value of the resolved encoded normal form. -/
def evalNF {s t : Diag 1} {c : Cell P 2 s t} (n : NFRes c) :=
  evalCellH G n.r

/-! ## Invariance -/

/-- Resolved cells with the same code have the same value, whatever their stated boundaries. -/
theorem evalCellH_heq_of_code (hT : Tagged P) {s t s' t' : Diag 1} {c : Cell P 2 s t}
    {c' : Cell P 2 s' t'} (r : ResolutionH c) (r' : ResolutionH c') (h : c.code = c'.code) :
    HEq (evalCellH G r) (evalCellH G r') := by
  have hb := c.bdry
  have hb' := c'.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hb hb'
  have es : s = s' := by rw [← hb.1, ← hb'.1, h]
  subst es
  have et : t = t' := by
    have := hb.2.symm.trans (h ▸ hb'.2)
    exact Except.ok.inj this
  subst et
  obtain rfl := Cell.ext_code h
  exact evalCellH_unique G hT r r'

/-- **Invariance.** N4-equivalent cells have the same evaluation through the normal form. -/
theorem evalNF_heq_of_equivalent (hT : Tagged P) (hL : LabelLawful P.sig) {s t s' t' : Diag 1}
    {c : Cell P 2 s t} {c' : Cell P 2 s' t'} (n : NFRes c) (n' : NFRes c')
    {X Y : VDiag (labLevel P.sig) 1} (hX : decV? P.sig 1 c.code = some X)
    (hY : decV? P.sig 1 c'.code = some Y) (h : Equivalent (labLevel P.sig) 1 X Y) :
    HEq (evalNF G n) (evalNF G n') := by
  have e1 := Equivalent.nfZ_eq (lawful_labLevel hL) h
  rw [nfZ_eq_nf hL, nfZ_eq_nf hL] at e1
  have hc : nfCode P.sig c.code = nfCode P.sig c'.code := by
    simp only [nfCode, decD_of_decV hX, decD_of_decV hY]
    exact congrArg (fun x => some (enc2 x)) e1
  have := n.code.symm.trans (hc.trans n'.code)
  exact evalCellH_heq_of_code G hT n.r n'.r (Option.some.inj this)

/-! ## Agreement -/

/-- Drop the weak units of a resolved cell: a unit-free resolved cell with the same value and
normal form. -/
theorem Cell.toUnitFree (hU : BdUnitFree P) (hA : AtomBdry P) (hC : AtomCone P)
    (hL : LabelLawful P.sig) : ∀ (n : Nat) {s t : Diag 1} {c : Cell P 2 s t}
    (r : ResolutionH c), s.cospans.count u0 = n →
    ∃ (s₀ t₀ : Diag 1) (c₀ : Cell P 2 s₀ t₀) (r₀ : ResolutionH c₀),
      unitFree P.sig c₀.code = true ∧ HEq (evalCellH G r) (evalCellH G r₀) ∧
      ∀ D D₀, decD P.sig 2 c.code = some D → decD P.sig 2 c₀.code = some D₀ →
        nf P.sig 2 D = nf P.sig 2 D₀
  | 0, s, t, c, r, hn =>
    ⟨s, t, c, r, unitFree_of_resolved hU hA hC r (List.count_eq_zero.mp hn), HEq.rfl,
      fun D D₀ h h₀ => by rw [Option.some.inj (h.symm.trans h₀)]⟩
  | n + 1, s, t, c, r, hn => by
    have hm : u0 ∈ s.cospans := List.count_pos_iff.mp (by omega)
    obtain ⟨a, b, hsab, -⟩ := exists_first hm
    obtain ⟨u₁, v₁, c₀, r₀, -, -, he₁, hn₁⟩ := Cell.dropUnit G hU hA hC hL r hsab
    have hcount : (withWord s (a ++ b)).cospans.count u0 = n := by
      have : (a ++ u0 :: b).count u0 = n + 1 := by rw [← hsab]; exact hn
      simp only [List.count_append, List.count_cons_self] at this
      show (a ++ b).count u0 = n
      simp only [List.count_append]; omega
    obtain ⟨s₂, t₂, c₂, r₂, hU₂, he₂, hn₂⟩ := Cell.toUnitFree hU hA hC hL n r₀ hcount
    have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
    have hd₀ : c₀.code.check P.sig = .ok () := (isOk_unit_iff _).mp c₀.ok
    obtain ⟨D₁, hD₁, -⟩ := (sound_ops hL 2).obj _ hd₀
    refine ⟨s₂, t₂, c₂, r₂, hU₂, he₁.trans he₂, fun D D₀ hD hD₀ => ?_⟩
    exact (hn₁ D D₁ hD hD₁).trans (hn₂ D₁ D₀ hD₁ hD₀)

/-- Unit-free resolved cells with equal normal forms have the same value, whatever their stated
boundaries. -/
theorem evalCellH_heq_of_nf_unitFree_gen (hT : Tagged P) (hL : LabelLawful P.sig)
    {s t s' t' : Diag 1} {c : Cell P 2 s t} {c' : Cell P 2 s' t'} (r : ResolutionH c)
    (r' : ResolutionH c') (hU : unitFree P.sig c.code = true)
    (hU' : unitFree P.sig c'.code = true)
    (hN : ∀ D D', decD P.sig 2 c.code = some D → decD P.sig 2 c'.code = some D' →
      nf P.sig 2 D = nf P.sig 2 D') :
    HEq (evalCellH G r) (evalCellH G r') := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  obtain ⟨c₀, r₀, hI₀, hU₀, he, hn⟩ := Cell.dropLevels G hT hL _ r rfl hU
  obtain ⟨c₀', r₀', hI₀', hU₀', he', hn'⟩ := Cell.dropLevels G hT hL _ r' rfl hU'
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  have hd' : c'.code.check P.sig = .ok () := (isOk_unit_iff _).mp c'.ok
  have hd₀ : c₀.code.check P.sig = .ok () := (isOk_unit_iff _).mp c₀.ok
  have hd₀' : c₀'.code.check P.sig = .ok () := (isOk_unit_iff _).mp c₀'.ok
  obtain ⟨D, hD, -⟩ := (sound_ops hL 2).obj _ hd
  obtain ⟨D', hD', -⟩ := (sound_ops hL 2).obj _ hd'
  obtain ⟨D₀, hD₀, ok₀⟩ := (sound_ops hL 2).obj _ hd₀
  obtain ⟨D₀', hD₀', ok₀'⟩ := (sound_ops hL 2).obj _ hd₀'
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd₀
  obtain ⟨sl', hsl', -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd₀'
  have n₀ := nf_of_uf hL 2 ok₀
    (uf2_dec hL hd₀ hsl (unitFree_sound hU₀ hsl) (levelFree_sound hI₀) hD₀)
  have n₀' := nf_of_uf hL 2 ok₀'
    (uf2_dec hL hd₀' hsl' (unitFree_sound hU₀' hsl') (levelFree_sound hI₀') hD₀')
  have e2 : D₀ = D₀' := by
    rw [← n₀, ← n₀', ← hn _ _ hD hD₀, ← hn' _ _ hD' hD₀', hN _ _ hD hD']
  subst e2
  have hcode := (sound_ops hL 2).injO c₀.code c₀'.code D₀ hd₀ hd₀' hD₀ hD₀'
  exact he.trans ((evalCellH_heq_of_code G hT r₀ r₀' hcode).trans he'.symm)

/-- **Equal normal forms imply equal evaluation**, for resolved cells with weak units, whatever
their stated boundaries. -/
theorem evalCellH_heq_of_nf_gen (hT : Tagged P) (hL : LabelLawful P.sig) (hU : BdUnitFree P)
    (hA : AtomBdry P) (hC : AtomCone P) {s t s' t' : Diag 1} {c : Cell P 2 s t}
    {c' : Cell P 2 s' t'} (r : ResolutionH c) (r' : ResolutionH c')
    (hN : ∀ D D', decD P.sig 2 c.code = some D → decD P.sig 2 c'.code = some D' →
      nf P.sig 2 D = nf P.sig 2 D') :
    HEq (evalCellH G r) (evalCellH G r') := by
  obtain ⟨s₀, t₀, c₀, r₀, hU₀, he, hn⟩ := Cell.toUnitFree G hU hA hC hL _ r rfl
  obtain ⟨s₀', t₀', c₀', r₀', hU₀', he', hn'⟩ := Cell.toUnitFree G hU hA hC hL _ r' rfl
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  have hd' : c'.code.check P.sig = .ok () := (isOk_unit_iff _).mp c'.ok
  obtain ⟨D, hD, -⟩ := (sound_ops hL 2).obj _ hd
  obtain ⟨D', hD', -⟩ := (sound_ops hL 2).obj _ hd'
  refine he.trans ((evalCellH_heq_of_nf_unitFree_gen G hT hL r₀ r₀' hU₀ hU₀'
    fun D₀ D₀' hD₀ hD₀' => ?_).trans he'.symm)
  exact (hn D D₀ hD hD₀).symm.trans ((hN D D' hD hD').trans (hn' D' D₀' hD' hD₀'))

/-- **Agreement.** On a resolved cell, evaluation through the normal form is the value of the
cell. -/
theorem evalNF_heq_evalCellH (hT : Tagged P) (hL : LabelLawful P.sig) (hU : BdUnitFree P)
    (hA : AtomBdry P) (hC : AtomCone P) {s t : Diag 1} {c : Cell P 2 s t} (r : ResolutionH c)
    (n : NFRes c) : HEq (evalCellH G r) (evalNF G n) := by
  refine evalCellH_heq_of_nf_gen G hT hL hU hA hC r n.r fun D D' hD hD' => ?_
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  obtain ⟨X, hX, hok⟩ := decD_sound hL 2 hd
  rw [hX] at hD
  obtain rfl := Option.some.inj hD
  have hc := n.code
  simp only [nfCode, hX, Option.map_some, Option.some.injEq] at hc
  rw [← hc, decD_enc2_nf hL hX hok] at hD'
  obtain rfl := Option.some.inj hD'
  exact (nf_nf2 hL hok).symm

/-! ## Locally typed cells -/

/-- **Evaluation of a locally typed cell** through its normal form. -/
def evalNFT (hR : Resolvable P) {s t : Diag 1} (c : Cell P 2 s t) (ht : LocalTyped P 2 c.code) :=
  evalNF G (Cell.nfResT hR c ht)

/-- **Agreement for locally typed cells**: on a resolved cell, `evalNFT` is its value. -/
theorem evalNFT_heq_evalCellH (hT : Tagged P) (hR : Resolvable P) (hU : BdUnitFree P)
    {s t : Diag 1} {c : Cell P 2 s t} (r : ResolutionH c) (ht : LocalTyped P 2 c.code) :
    HEq (evalCellH G r) (evalNFT G hR c ht) :=
  evalNF_heq_evalCellH G hT hR.lawful hU hR.atomBdry hR.atomCone r _

/-- **Invariance for locally typed cells**: N4-equivalent cells have the same `evalNFT`. -/
theorem evalNFT_heq_of_equivalent (hT : Tagged P) (hR : Resolvable P) {s t s' t' : Diag 1}
    {c : Cell P 2 s t} {c' : Cell P 2 s' t'} (ht : LocalTyped P 2 c.code)
    (ht' : LocalTyped P 2 c'.code) {X Y : VDiag (labLevel P.sig) 1}
    (hX : decV? P.sig 1 c.code = some X) (hY : decV? P.sig 1 c'.code = some Y)
    (h : Equivalent (labLevel P.sig) 1 X Y) :
    HEq (evalNFT G hR c ht) (evalNFT G hR c' ht') :=
  evalNF_heq_of_equivalent G hT hR.lawful _ _ hX hY h

end Diagram.Internal.Eval
