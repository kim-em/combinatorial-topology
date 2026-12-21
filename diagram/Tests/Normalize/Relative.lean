import Diagram.Theory.Normalize.Relative

/-!
# N3 regression tests: HRV relative normalisation

Kernel-checked computations (`decide +kernel`) of `relNorm` on `ℕ`-labelled
diagrams, mirroring B0's oracle `Diagram.Theory.Comparison.RelativeSink`
(`n3T`, `n3M`, `n3B`, `n3q`, `n3p`, `norm2`): the essential-identity example and
the two-stage sink of HRV Fig. `normalisation-sink`.
-/

open Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

namespace Tests.Normalize.Relative

abbrev L0 := Level.ofPreorder ℕ
abbrev L1 := L0.zz

/-- A 1-diagram from its regular and singular labels (legs are forced). -/
def pz (regs sings : List ℕ) : Zigzag L0 where
  len := sings.length
  reg i := regs.getD i.val 0
  sing j := sings.getD j.val 0
  fwd j := (regs.getD j.val 0, sings.getD j.val 0)
  bwd j := (regs.getD (j.val + 1) 0, sings.getD j.val 0)

/-- A thin zigzag map from its singular map (slices are forced). -/
def pmap (X Y : Zigzag L0) (hY : 0 < Y.len ∨ X.len = 0) (fs : List ℕ) : ZMap L0 :=
  let s : Fin X.len → Fin Y.len := fun t => ⟨fs.getD t.val 0 % Y.len, by
    rcases hY with h | h
    · exact Nat.mod_lt _ h
    · exact absurd t.isLt (by omega)⟩
  { dom := X, cod := Y, sing := s, reg := regDual s
    singC := fun t => (X.sing t, Y.sing (s t))
    regC := fun i => (X.reg (regDual s i), Y.reg i) }

/-- Summary of a 1-diagram: regular and singular labels. -/
def sum1 (X : Zigzag L0) : List ℕ × List ℕ :=
  ((List.finRange (X.len + 1)).map X.reg, (List.finRange X.len).map X.sing)

/-- Summary of a map of 1-diagrams: singular map, regular map, and slices. -/
def msum1 (f : ZMap L0) : List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  ((List.finRange f.dom.len).map (fun t => (f.sing t).val),
   (List.finRange (f.cod.len + 1)).map (fun i => (f.reg i).val),
   (List.finRange f.dom.len).map f.singC, (List.finRange (f.cod.len + 1)).map f.regC)

/-- Summary of a 2-diagram: its regular and singular slices. -/
def sum2 (X : Zigzag L1) : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) :=
  ((List.finRange (X.len + 1)).map (fun i => sum1 (X.reg i)),
   (List.finRange X.len).map (fun j => sum1 (X.sing j)))

/-! ## Fixtures (B0's `n3T`, `n3M`, `n3B`, `n3q`, `n3p`: X = F = G = 1, Y = 0) -/

def T : Zigzag L0 := pz [1, 0, 1] [1, 1]
def M : Zigzag L0 := pz [1, 1] [1]
def B : Zigzag L0 := pz [1] []
def q : ZMap L0 := pmap T M (.inl (by decide)) [0, 0]
def p : ZMap L0 := pmap B M (.inr rfl) []

/-- The 2-diagram `T → M ← B` of HRV Fig. `normalisation-sink`. -/
def W : Zigzag L1 where
  len := 1
  reg i := if i.val = 0 then T else B
  sing _ := M
  fwd _ := q
  bwd _ := p

/-! ## Dimension 1 -/

/-- Essential identity: `M` alone normalises away (B0 `n3_naive`). -/
example : sum1 (relNorm ℕ 1 M []).dom = ([1], []) := by decide +kernel

/-- … but not relative to `{id_M}` (B0's `{id_M}`-vs-empty-sink test). -/
example : sum1 (relNorm ℕ 1 M [ZMap.id M]).dom = ([1, 1], [1]) := by decide +kernel

/-- … nor relative to the first-stage sink `{q, p}` (B0 `n3_stage2`). -/
example : sum1 (relNorm ℕ 1 M [q, p]).dom = ([1, 1], [1]) := by decide +kernel

/-- … and the degeneracy is the identity of `M`. -/
example : msum1 (relNorm ℕ 1 M [q, p]) = msum1 (ZMap.id M) := by decide +kernel

/-- `T` is already normal (B0 `n3_regular_normal`). -/
example : sum1 (relNorm ℕ 1 T []).dom = ([1, 0, 1], [1, 1]) := by decide +kernel

/-- An identity cospan is deleted; a non-identity one is kept. -/
example : sum1 (absNorm ℕ 1 (pz [0, 0, 0] [0, 1])).dom = ([0, 0], [1]) := by decide +kernel
example : (absNorm ℕ 1 (pz [0, 0, 0] [0, 1])).sing ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- A sink map landing on an identity cospan retains it (`hitBy`). -/
example : sum1 (relNorm ℕ 1 (pz [0, 0, 0] [0, 1]) [pmap (pz [0, 0] [0]) (pz [0, 0, 0] [0, 1])
    (.inl (by decide)) [0]]).dom = ([0, 0, 0], [0, 1]) := by decide +kernel

/-- Computed factorisations recompose to the sink maps. -/
example : msum1 (ZMap.comp (relFac ℕ 1 (relNorm ℕ 1 M [q, p]) q) (relNorm ℕ 1 M [q, p])) =
    msum1 q := by decide +kernel
example : msum1 (ZMap.comp (relFac ℕ 1 (relNorm ℕ 1 M [q, p]) p) (relNorm ℕ 1 M [q, p])) =
    msum1 p := by decide +kernel

/-- Idempotence on an instance: normalising the normal form is the identity. -/
example : msum1 (absNorm ℕ 1 (absNorm ℕ 1 (pz [0, 0, 0] [0, 1])).dom) =
    msum1 (ZMap.id (absNorm ℕ 1 (pz [0, 0, 0] [0, 1])).dom) := by decide +kernel

/-! ## Dimension 2: the two-stage sink -/

/-- `W` is its own normal form (B0 `n3_norm2`): the inner singular slice `M` is
kept because the first-stage sink `{q, p}` lands on it. -/
example : sum2 (relNorm ℕ 2 W []).dom = sum2 W := by decide +kernel

example : sum2 W = ([([1, 0, 1], [1, 1]), ([1], [])], [([1, 1], [1])]) := by decide +kernel

/-- The essential identity in context: a 2-diagram whose only cospan is the
identity on `M` normalises to the 0-cospan diagram on the normal form of `M`. -/
def Wid : Zigzag L1 where
  len := 1
  reg _ := M
  sing _ := M
  fwd _ := ZMap.id M
  bwd _ := ZMap.id M

example : sum2 (absNorm ℕ 2 Wid).dom = ([([1], [])], []) := by decide +kernel

/-- Relative to a sink landing on its cospan, `Wid` keeps it, and (since the sink
regular slices are identities) also keeps `M`. -/
example : sum2 (relNorm ℕ 2 Wid [ZMap.id Wid]).dom = sum2 Wid := by decide +kernel

/-! ### B3 in dimension 2: a two-cospan sink forcing an identity -/

/-- Two identity cospans on `M`. -/
def W2 : Zigzag L1 where
  len := 2
  reg _ := M
  sing _ := M
  fwd _ := ZMap.id M
  bwd _ := ZMap.id M

/-- The map `Wid → W2` onto the first cospan (all slices identities of `M`). -/
def hit0 : ZMap L1 where
  dom := Wid
  cod := W2
  sing _ := ⟨0, by decide⟩
  reg := regDual (fun _ : Fin Wid.len => (⟨0, by decide⟩ : Fin W2.len))
  singC _ := ZMap.id M
  regC _ := ZMap.id M

/-- Absolutely, both identity cospans and the identity cospan of `M` are deleted. -/
example : sum2 (absNorm ℕ 2 W2).dom = ([([1], [])], []) := by decide +kernel

/-- Relative to `{hit0}`, the hit identity cospan is forced and kept (with `M`
unnormalised inside it); the other is deleted. -/
example : sum2 (relNorm ℕ 2 W2 [hit0]).dom = sum2 Wid := by decide +kernel
example : ((relNorm ℕ 2 W2 [hit0]).sing ⟨0, by decide⟩).val = 0 := by decide +kernel

/-- The retained set `{0}` sits strictly between the least (`∅`, absolute) and the
greatest (`{0, 1}`) admissible sets: the sink raises the least admissible set,
exactly as a retention constraint on outgoing coarsenings (`isTerminalRel_iff`). -/
example : (absNorm ℕ 2 W2).dom.len = 0 ∧ (relNorm ℕ 2 W2 [hit0]).dom.len = 1 ∧
    (relNorm ℕ 2 W2 [ZMap.id W2]).dom.len = 2 := by decide +kernel

/-- Absolute normalisation is relative normalisation for the empty sink. -/
example : absNorm ℕ 2 W = relNorm ℕ 2 W [] := rfl

/-! ## Absolute normal forms (agreement with N2's `nf` is the theorem `absNorm_eq_nf`) -/


/-- Valid thin 1-diagrams (legs `reg ≤ sing`). -/
def n2Cases : List (Zigzag L0) :=
  [T, M, B, pz [0, 0, 0] [0, 1], pz [0, 1, 1, 2] [1, 1, 2], pz [2, 2, 2, 2] [2, 3, 2],
   pz [0, 0, 1, 1, 0] [0, 1, 1, 1], pz [3] [], pz [1, 1, 1, 1, 1] [1, 1, 1, 1]]

/-- Their normal forms. -/
example : n2Cases.map (fun X => sum1 (absNorm ℕ 1 X).dom) =
    [([1, 0, 1], [1, 1]), ([1], []), ([1], []), ([0, 0], [1]), ([0, 1, 2], [1, 2]),
     ([2, 2], [3]), ([0, 1, 0], [1, 1]), ([3], []), ([1], [])] := by decide +kernel

/-! ## Instantiating the correctness theorems -/

theorem M_ok : M.OK :=
  ⟨fun _ => trivial, fun _ => trivial, fwd, bwd, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
where
  fwd (i : Fin M.len) : L0.MorOK (M.fwd i) := by
    rcases i with ⟨_ | _, h⟩
    · exact le_refl 1
    · exact absurd h (by change ¬ _ + 1 < 1; omega)
  bwd (i : Fin M.len) : L0.MorOK (M.bwd i) := by
    rcases i with ⟨_ | _, h⟩
    · exact le_refl 1
    · exact absurd h (by change ¬ _ + 1 < 1; omega)

example : IsDeg ℕ 1 (relNorm ℕ 1 M []) := relNorm_deg (P := ℕ) (n := 1) M_ok (fun _ hf => by cases hf)

theorem idM_sink : SinkOK (Level.ofPreorder ℕ).zz M [ZMap.id M] := by
  intro f hf
  cases hf with
  | head => exact ⟨zz_id_ok (Lawful.ofPartialOrder ℕ) M M_ok, rfl⟩
  | tail _ h => cases h

/-- The sink map `id_M` factors through the computed degeneracy, via `relFac`. -/
example := relNorm_factors (P := ℕ) (n := 1) M_ok idM_sink _ (List.mem_singleton_self _)

example := relNorm_idem (P := ℕ) (n := 1) M_ok idM_sink

/-- Agreement with N2 (`absNorm_eq_nf`). -/
example : (absNorm ℕ 1 M).dom = Diagram.Theory.Normalize.nf M := absNorm_eq_nf ℕ M_ok

/-! ## Labels with a non-identity isomorphism: `ℤ/2` as a one-object category -/

/-- `ℤ/2` (as `Bool` under `xor`) as a one-object level: every map is an isomorphism. -/
def Z2 : Level where
  Obj := Unit
  Mor := Bool
  src _ := ()
  tgt _ := ()
  id _ := false
  comp f g := xor f g
  ObjOK _ := True
  MorOK _ := True

theorem Z2_lawful : Lawful Z2 where
  src_id _ := rfl
  tgt_id _ := rfl
  id_ok _ _ := trivial
  src_ok _ _ := trivial
  tgt_ok _ _ := trivial
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_ok _ _ _ _ _ := trivial
  id_comp f _ := by cases f <;> rfl
  comp_id f _ := by cases f <;> rfl
  assoc f g h _ _ _ _ _ := by cases f <;> cases g <;> cases h <;> rfl

/-- A `ℤ/2` label as a `Bool`, for decidable comparisons. -/
def z2b (b : Z2.Mor) : Bool := b

def z2Ops : NormOps Z2 := NormOps.rigidBase Z2 (fun f => !f)

theorem z2_correct : z2Ops.Correct :=
  NormOps.rigidBase_correct Z2_lawful _ (by intro f _; cases f <;> simp [Z2])

/-- The identity-normaliser is correct over `ℤ/2` in every dimension. -/
example (n : ℕ) : (z2Ops.iter n).Correct := z2_correct.iter Z2_lawful n

/-- One cospan with the non-identity isomorphism on both legs. -/
def X2 (b : Bool) : Zigzag Z2 := ⟨1, fun _ => (), fun _ => (), fun _ => b, fun _ => b⟩

/-- Identity legs are deleted. -/
example : (z2Ops.zz.norm (X2 false) []).dom.len = 0 := by decide +kernel

/-- Non-identity isomorphism legs are kept: this is the identity-normal form. HRV's
isomorphism-based normal form deletes this cospan (B0 `Divergence`; below). -/
example : (z2Ops.zz.norm (X2 true) []).dom.len = 1 := by decide +kernel

/-! ### HRV's iso-normal form over `ℤ/2` (N3b) -/

/-- Every map of `ℤ/2` is an isomorphism, and is its own inverse. -/
def z2Iso : NormOps Z2 := NormOps.isoBase Z2 (fun _ => true) (fun f => f)

theorem z2_pair (f : Bool) : InvPair Z2 f f where
  okf := trivial
  okg := trivial
  tf := rfl
  tg := rfl
  fg := by cases f <;> rfl
  gf := by cases f <;> rfl

theorem z2_hiso : ∀ f : Z2.Mor, Z2.MorOK f → ((fun _ => true) f = true ↔ ∃ g, InvPair Z2 f g) :=
  fun f _ => ⟨fun _ => ⟨f, z2_pair f⟩, fun _ => rfl⟩

theorem z2_hinv : ∀ f : Z2.Mor, Z2.MorOK f → (fun _ => true) f = true → InvPair Z2 f ((fun f => f) f) :=
  fun f _ _ => z2_pair f

/-- The iso-normaliser is correct over `ℤ/2` in every dimension. -/
example (n : ℕ) : (isoOps Z2 (fun _ => true) (fun f => f) n).Correct :=
  isoOps_correct Z2_lawful z2_hiso z2_hinv n

/-- A cospan `a → b ← c` in `ℤ/2`. -/
def C2 (a b : Bool) : Zigzag Z2 := ⟨1, fun _ => (), fun _ => (), fun _ => a, fun _ => b⟩

/-- Iso legs are deleted by the iso-normal form, … -/
example : (z2Iso.zz.norm (X2 true) []).dom.len = 0 := by decide +kernel
example : (z2Iso.zz.norm (C2 true false) []).dom.len = 0 := by decide +kernel
/-- … and kept by the identity-normal form. -/
example : (z2Ops.zz.norm (C2 true false) []).dom.len = 1 := by decide +kernel

/-- The re-insertion map has non-identity components: across the deleted cospan
`true, false`, the regular component at height 1 is `true ≫ false⁻¹ = true`. -/
example : z2b ((z2Iso.zz.norm (C2 true false) []).regC ⟨1, by decide⟩) = true := by decide +kernel
example : z2b ((z2Iso.zz.norm (C2 true false) []).regC ⟨0, by decide⟩) = false := by decide +kernel

/-- A sink hitting the cospan keeps it. -/
example : (z2Iso.zz.norm (X2 true) [ZMap.id (X2 true)]).dom.len = 1 := by decide +kernel

/-- The unit test one dimension up: identities are units; the collapse of a cospan is
not; and `invZ` inverts a unit. -/
example : z2Iso.zz.isUnit (ZMap.id (X2 true)) = true := by decide +kernel
example : z2Iso.zz.isUnit (z2Iso.zz.norm (X2 true) []) = false := by decide +kernel
/-- A non-identity automorphism of `C2 true true` (all components `true`). -/
def flip2 : ZMap Z2 := ⟨C2 true true, C2 true true, id, id, fun _ => true, fun _ => true⟩
example : z2Iso.zz.isUnit flip2 = true := by decide +kernel
example : z2Ops.zz.isUnit flip2 = false := by decide +kernel
example : z2b ((z2Iso.zz.inv flip2).regC ⟨0, by decide⟩) = true := by decide +kernel
example : z2b ((ZMap.comp flip2 (z2Iso.zz.inv flip2)).regC ⟨1, by decide⟩) = false ∧
    z2b ((ZMap.comp flip2 (z2Iso.zz.inv flip2)).singC ⟨0, by decide⟩) = false := by decide +kernel

/-- PLAN B4 over `ℤ/2`: the two normal forms differ on `true, id`. -/
example : ((rigidOps Z2 (fun f => !f) 1).norm (isoCospan (L := Z2) true) []).dom.len = 1 ∧
    ((isoOps Z2 (fun _ => true) (fun f => f) 1).norm (isoCospan (L := Z2) true) []).dom.len = 0 :=
  rigid_ne_iso Z2_lawful (by intro f _; cases f <;> simp [Z2]) z2_hiso z2_hinv (z2_pair true) (by simp [Z2])

end Tests.Normalize.Relative

namespace Tests.Normalize.Relative

/-! ### The walking isomorphism -/

/-- The walking isomorphism `0 ≅ 1`: two objects, one map between any two. -/
def WI : Level where
  Obj := Bool
  Mor := Bool × Bool
  src f := f.1
  tgt f := f.2
  id a := (a, a)
  comp f g := (f.1, g.2)
  ObjOK _ := True
  MorOK _ := True

theorem WI_lawful : Lawful WI where
  src_id _ := rfl
  tgt_id _ := rfl
  id_ok _ _ := trivial
  src_ok _ _ := trivial
  tgt_ok _ _ := trivial
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_ok _ _ _ _ _ := trivial
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ _ _ _ _ := rfl

theorem WI_pair (f : WI.Mor) : InvPair WI f (f.2, f.1) where
  okf := trivial
  okg := trivial
  tf := rfl
  tg := rfl
  fg := rfl
  gf := rfl

theorem WI_hid : ∀ f : WI.Mor, WI.MorOK f →
    ((fun f : WI.Mor => decide (f.1 = f.2)) f = true ↔ f = WI.id (WI.src f)) := by
  rintro ⟨a, b⟩ _
  change decide (a = b) = true ↔ (a, b) = (a, a)
  simp [eq_comm]

theorem WI_hiso : ∀ f : WI.Mor, WI.MorOK f → ((fun _ => true) f = true ↔ ∃ g, InvPair WI f g) :=
  fun f _ => ⟨fun _ => ⟨_, WI_pair f⟩, fun _ => rfl⟩

/-- PLAN B4 on the walking isomorphism: the cospan `0 →≅ 1 ←id 1` is identity-normal
but not iso-normal. -/
example : ((rigidOps WI (fun f => decide (f.1 = f.2)) 1).norm (isoCospan (L := WI) (false, true)) []).dom.len = 1 ∧
    ((isoOps WI (fun _ => true) (fun f => (f.2, f.1)) 1).norm (isoCospan (L := WI) (false, true)) []).dom.len = 0 :=
  rigid_ne_iso WI_lawful WI_hid WI_hiso (fun f _ _ => WI_pair f) (WI_pair (false, true)) (by simp [WI])

example : ((rigidOps WI (fun f => decide (f.1 = f.2)) 1).norm (isoCospan (L := WI) (false, true)) []).dom.len = 1 := by
  decide +kernel
example : ((isoOps WI (fun _ => true) (fun f => (f.2, f.1)) 1).norm (isoCospan (L := WI) (false, true)) []).dom.len = 0 := by
  decide +kernel

end Tests.Normalize.Relative

namespace Tests.Normalize.Relative

/-! ### Iso-normal globularity over `ℤ/2` -/

theorem C2_ok (a b : Bool) : (C2 a b).OK where
  reg_ok _ := trivial
  sing_ok _ := trivial
  fwd_ok _ := trivial
  bwd_ok _ := trivial
  fwd_src _ := rfl
  fwd_tgt _ := rfl
  bwd_src _ := rfl
  bwd_tgt _ := rfl

/-- HRV Proposition `normalisation-globular` for the iso-normal form, in every
dimension over `ℤ/2`. -/
example (n : ℕ) (T : (Z2.iter n).Obj) (hT : (Z2.iter n).ObjOK T)
    (hTG : (isoGlob Z2 (fun _ => true) (fun f => f) n).GObj T) :
    (isoGlob Z2 (fun _ => true) (fun f => f) n).GObj
        ((Z2.iter n).src ((isoOps Z2 (fun _ => true) (fun f => f) n).norm T [])) ∧
      (isoGlob Z2 (fun _ => true) (fun f => f) n).RN ((isoOps Z2 (fun _ => true) (fun f => f) n).norm T []) :=
  isoAbsNorm_globular Z2_lawful z2_hiso z2_hinv hT hTG

/-- The normalising degeneracy of `true, false` is regularly normalising: each
regular slice is an isomorphism followed by the normal form of its target … -/
example : (isoGlob Z2 (fun _ => true) (fun f => f) 1).RN (z2Iso.zz.norm (C2 true false) []) :=
  (isoAbsNorm_globular (n := 1) Z2_lawful z2_hiso z2_hinv (C2_ok true false)
    ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, trivial⟩⟩).2

/-- … but only up to that isomorphism: the slice at height 1 is `true`, while the
normal form of its target is the identity `false`, so the identity-based predicate
of `Glob.lean` fails here. -/
example : z2b ((z2Iso.zz.norm (C2 true false) []).regC ⟨1, by decide⟩) = true ∧
    z2b (z2Iso.norm () []) = false := by decide +kernel

/-! ### B3 in every dimension: the dimension-2 tests as instances -/

theorem W2_ok : W2.OK where
  reg_ok _ := M_ok
  sing_ok _ := M_ok
  fwd_ok _ := zz_id_ok (Lawful.ofPartialOrder ℕ) M M_ok
  bwd_ok _ := zz_id_ok (Lawful.ofPartialOrder ℕ) M M_ok
  fwd_src _ := rfl
  fwd_tgt _ := rfl
  bwd_src _ := rfl
  bwd_tgt _ := rfl

theorem W2_sink : ZSinkOK W2 [ZMap.id W2] := by
  intro f hf
  cases hf with
  | head => exact ⟨zz_id_ok (Lawful.ofPartialOrder ℕ).zz W2 W2_ok, rfl⟩
  | tail _ h => cases h

open Diagram.Theory.Normalize Classical in
/-- The dimension-2 normal forms of `W2` are N2's retention-constrained terminal
coarsenings of the zigzag of dimension-1 normal forms of its slices
(`relNorm_succ_eq`), for the empty sink … -/
example : ((relNorm ℕ 2 W2 [] : ZMap L1)).dom =
    (normalizeRel (LInt.ofZigzag (((thinOps ℕ).iter 1).P W2 [])) (fun h => hitBy ([] : List (ZMap L1)) h.val)).tgt.toZigzag :=
  relNorm_succ_eq ℕ 1 W2_ok (fun _ hf => by cases hf)

open Diagram.Theory.Normalize Classical in
/-- … and for the identity sink. -/
example : ((relNorm ℕ 2 W2 [ZMap.id W2] : ZMap L1)).dom =
    (normalizeRel (LInt.ofZigzag (((thinOps ℕ).iter 1).P W2 [ZMap.id W2]))
      (fun h => hitBy [ZMap.id W2] h.val)).tgt.toZigzag :=
  relNorm_succ_eq ℕ 1 W2_ok W2_sink

/-! ### HRV's parallel stage versus N2's dense stage 1 (`Relative/DenseCmp.lean`) -/

open Diagram.Theory.Normalize Diagram.Theory.Normalize.Dense

/-- On the separating witness, the singular slice agrees: HRV keeps its singular
relative to the leg composites, exactly as N2's unpinned closure does … -/
example : (thinOps ℕ).keep (singZ sepD ⟨0, by decide⟩) (sSinkZ (fun f : L0.Mor => decide (f.1 = f.2)) sepD ⟨0, by decide⟩)
      ⟨0, by decide⟩ =
    (toTower2 sepD (Typed.of_ok sepD_ok)).bundle.closureFam (toTower2 sepD (Typed.of_ok sepD_ok)).X
      (sPos (⟨0, by decide⟩ : Fin sepD.len)) ⟨0, by decide⟩ :=
  hrv_sing_keep (Lawful.ofPartialOrder ℕ) _ (thin_isId_iff ℕ) sepD_ok ⟨0, by decide⟩ _ _ rfl

/-- … and both retain it. -/
example : (thinOps ℕ).keep (singZ sepD ⟨0, by decide⟩) (sSinkZ (fun f : L0.Mor => decide (f.1 = f.2)) sepD ⟨0, by decide⟩)
    ⟨0, by decide⟩ = true := by decide +kernel

/-- The regular slice separates: HRV deletes, N2 keeps (a pin). -/
example : (thinOps ℕ).keep (regZ sepD ⟨0, by decide⟩) [] ⟨0, by decide⟩ = false ∧
    (normalizeD sepD (Typed.of_ok sepD_ok)).ret (rPos 0) ⟨0, by decide⟩ = true :=
  ⟨hrv_ne_normalizeD.1, hrv_ne_normalizeD.2.2⟩

/-! ### HRV equals N2's lawful dense normal form (`Relative/DenseAgree.lean`) -/

/-- Lawful stage 1 deletes the singular the pinned stage 1 keeps, as HRV does. -/
example : (normalizeDL sepD (Typed.of_ok sepD_ok)).ret (rPos 0) ⟨0, by decide⟩ = false ∧
    (normalizeD sepD (Typed.of_ok sepD_ok)).ret (rPos 0) ⟨0, by decide⟩ = true :=
  ⟨normalizeDL_sepD, hrv_ne_normalizeD.2.2⟩

/-- HRV's parallel stage on `sepD` is the coarsening by lawful stage 1 … -/
example : (thinOps ℕ).zz.P sepD [] = nfOf (normalizeDL sepD (Typed.of_ok sepD_ok)) :=
  hrvP_eq_nfOf (Lawful.ofPartialOrder ℕ) _ (thin_isId_iff ℕ) sepD_ok

/-- … and the absolute HRV normal form is N2's lawful dense normal form. -/
example : ((absNorm ℕ 2 sepD : ZMap L1)).dom = nfFullL sepD (Typed.of_ok sepD_ok) :=
  absNorm_two_eq_nfFullL ℕ sepD_ok

/-- The common normal form keeps the one cospan (its legs `0 → 1` are not identities)
and shrinks the regular slices to length 0. -/
example : ((absNorm ℕ 2 sepD : ZMap L1)).dom.len = 1 ∧
    (((absNorm ℕ 2 sepD : ZMap L1)).dom.reg 0).len = 0 := by decide +kernel

end Tests.Normalize.Relative
