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
isomorphism-based normal form would delete this cospan (B0 `Divergence`). -/
example : (z2Ops.zz.norm (X2 true) []).dom.len = 1 := by decide +kernel

end Tests.Normalize.Relative
