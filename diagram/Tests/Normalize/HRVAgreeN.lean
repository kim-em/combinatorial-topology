import Diagram.Theory.Normalize.ZDiagram
import Tests.Normalize.Relative
import Tests.Normalize.ZTotal

/-!
# Tests.Normalize.HRVAgreeN — HRV normalisation agrees with `normalizeZ` above height 2

Kernel-checked instances (`decide +kernel`) of the conjectured agreement
`(absNorm P (n + 1) X).dom = normalizeZ n X hX` for valid dense `(n + 1)`-diagrams labelled in a
thin poset, at heights 3 and 4.  The height-2 case is the theorem `absNorm_two_eq_nfFullL`
(with `normalizeZ_one_eq_nfFullL`).

The diagrams are single cospans `A → S ← B` of 2-diagrams built from the fixtures of
`Tests.Normalize.Relative` (`W`, `Wid`, `W2`, `hit0`, `T`, `M`, `B`, `q`, `p`), including
* collapsing legs (`coll`, `g`, `gK`: two cospans onto one), where a singular slice deleted
  at level 2 carries nontrivial level-1 content into the target (`X8`–`X11`);
* legs that are HRV degeneracies (`X12`–`X14`), and cross arrows between 1-diagrams that are
  not identities (`X6`, `X7`, `X8`–`X11`);
* the `Bool`-labelled 3-diagram `D3` of `Tests.Normalize.ZTotal`;
* a 4-diagram `Y1` whose legs are the HRV normalisation of `X8`.
-/

namespace Tests.Normalize.HRVAgreeN

open scoped Diagram.Theory.Normalize.IterDec
set_option synthInstance.maxSize 4096
set_option maxRecDepth 100000

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.Relative
open Tests.Normalize.Relative

abbrev L2 := L1.zz

def hit1 : ZMap L1 where
  dom := Wid
  cod := W2
  sing _ := ⟨1, by decide⟩
  reg := regDual (fun _ : Fin Wid.len => (⟨1, by decide⟩ : Fin W2.len))
  singC _ := ZMap.id M
  regC _ := ZMap.id M

def coll : ZMap L1 where
  dom := W2
  cod := Wid
  sing _ := ⟨0, by decide⟩
  reg := regDual (fun _ : Fin W2.len => (⟨0, by decide⟩ : Fin Wid.len))
  singC _ := ZMap.id M
  regC _ := ZMap.id M

def cosp (A S B : Zigzag L1) (f g : ZMap L1) : Zigzag L2 :=
  ⟨1, fun i => if i.val = 0 then A else B, fun _ => S, fun _ => f, fun _ => g⟩

def X1 := cosp Wid W2 Wid hit0 hit1
def X2 := cosp W2 Wid W2 coll coll
def X3 := cosp W2 Wid Wid coll (ZMap.id Wid)
def X4 := cosp Wid W2 W2 hit0 (ZMap.id W2)
def X5 := cosp W W W (ZMap.id W) (ZMap.id W)

-- 0-cospan 2-diagrams
def pt (A : Zigzag L0) : Zigzag L1 := Zigzag.identity A
def ptm (f : ZMap L0) : ZMap L1 :=
  ⟨pt f.dom, pt f.cod, Fin.elim0, fun _ => 0, Fin.elim0, fun _ => f⟩
def X6 := cosp (pt T) (pt M) (pt B) (ptm q) (ptm p)
def X7 := cosp (pt T) (pt M) (pt T) (ptm q) (ptm q)


def K : Zigzag L0 := pz [0, 0] [1]
def K1 : Zigzag L0 := pz [0, 0] [2]
def kk1 : ZMap L0 := pmap K K1 (.inl (by decide)) [0]
def km : ZMap L0 := pmap K M (.inl (by decide)) [0]
def A : Zigzag L1 := ⟨2, fun i => if i.val = 2 then K1 else K, fun j => if j.val = 0 then K else K1,
  fun j => if j.val = 0 then ZMap.id K else kk1, fun j => if j.val = 0 then ZMap.id K else ZMap.id K1⟩
def S : Zigzag L1 := ⟨1, fun i => if i.val = 0 then K else K1, fun _ => K1, fun _ => kk1, fun _ => ZMap.id K1⟩
def g : ZMap L1 := ⟨A, S, fun _ => ⟨0, by decide⟩, regDual (fun _ : Fin 2 => (⟨0, by decide⟩ : Fin 1)),
  fun j => if j.val = 0 then kk1 else ZMap.id K1, fun i => if i.val = 0 then ZMap.id K else ZMap.id K1⟩
def AK : Zigzag L1 := ⟨2, fun _ => K, fun _ => K, fun _ => ZMap.id K, fun _ => ZMap.id K⟩
def gK : ZMap L1 := ⟨AK, Wid, fun _ => ⟨0, by decide⟩, regDual (fun _ : Fin 2 => (⟨0, by decide⟩ : Fin 1)), fun _ => km, fun _ => km⟩
def X8 := cosp A S A g g
def X9 := cosp A S S g (ZMap.id S)
def X10 := cosp AK Wid AK gK gK
def X11 := cosp AK Wid Wid gK (ZMap.id Wid)
def dW2 := absNorm ℕ 2 W2
def dA := absNorm ℕ 2 A
def X12 := cosp dW2.dom W2 W2 dW2 (ZMap.id W2)
def X13 := cosp dA.dom A dA.dom dA dA
def dH := relNorm ℕ 2 W2 [hit0]
def X14 := cosp dH.dom W2 Wid dH hit0

/-- Equality of 3-diagrams is decidable. -/
instance : DecidableEq (Zigzag (L0.iter 2)) := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3

theorem X1_ok : X1.OK := by decide +kernel
theorem X2_ok : X2.OK := by decide +kernel
theorem X3_ok : X3.OK := by decide +kernel
theorem X4_ok : X4.OK := by decide +kernel
theorem X5_ok : X5.OK := by decide +kernel
theorem X6_ok : X6.OK := by decide +kernel
theorem X7_ok : X7.OK := by decide +kernel

theorem e1 : (absNorm ℕ 3 X1).dom = normalizeZ 2 X1 X1_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem e2 : (absNorm ℕ 3 X2).dom = normalizeZ 2 X2 X2_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem e3 : (absNorm ℕ 3 X3).dom = normalizeZ 2 X3 X3_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem e4 : (absNorm ℕ 3 X4).dom = normalizeZ 2 X4 X4_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem e5 : (absNorm ℕ 3 X5).dom = normalizeZ 2 X5 X5_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem e6 : (absNorm ℕ 3 X6).dom = normalizeZ 2 X6 X6_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem e7 : (absNorm ℕ 3 X7).dom = normalizeZ 2 X7 X7_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)

theorem X8_ok : X8.OK := by decide +kernel
theorem e8 : (absNorm ℕ 3 X8).dom = normalizeZ 2 X8 X8_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem X9_ok : X9.OK := by decide +kernel
theorem e9 : (absNorm ℕ 3 X9).dom = normalizeZ 2 X9 X9_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem X10_ok : X10.OK := by decide +kernel
theorem e10 : (absNorm ℕ 3 X10).dom = normalizeZ 2 X10 X10_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem X11_ok : X11.OK := by decide +kernel
theorem e11 : (absNorm ℕ 3 X11).dom = normalizeZ 2 X11 X11_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem X12_ok : X12.OK := by decide +kernel
theorem e12 : (absNorm ℕ 3 X12).dom = normalizeZ 2 X12 X12_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem X13_ok : X13.OK := by decide +kernel
theorem e13 : (absNorm ℕ 3 X13).dom = normalizeZ 2 X13 X13_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)
theorem X14_ok : X14.OK := by decide +kernel
theorem e14 : (absNorm ℕ 3 X14).dom = normalizeZ 2 X14 X14_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 3 _ _) (by decide +kernel)


open Tests.Normalize.ZTotal in
theorem eD3 : (absNorm Bool 3 D3).dom = normalizeZ 2 D3 (E3_ok.fib_ok 0) :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := PB) 3 _ _) (by decide +kernel)

def d8 := absNorm ℕ 3 X8
def Y1 : Zigzag L2.zz := ⟨1, fun _ => d8.dom, fun _ => X8, fun _ => d8, fun _ => d8⟩
theorem Y1_ok : Y1.OK := by decide +kernel
theorem eY1 : (absNorm ℕ 4 Y1).dom = normalizeZ 3 Y1 Y1_ok :=
  of_decide_eq_true (inst := Diagram.Theory.Normalize.IterDec.instDecEqIterObj (L := L0) 4 _ _) (by decide +kernel)

end Tests.Normalize.HRVAgreeN

