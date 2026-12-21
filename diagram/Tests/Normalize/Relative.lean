import Diagram.Theory.Normalize.Relative.Ops

open Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

namespace Tests.Normalize.Relative

abbrev L0 := Level.ofPreorder ℕ
abbrev L1 := L0.zz
abbrev L2 := L1.zz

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

def sing1 (f : ZMap L0) : List ℕ := (List.finRange f.dom.len).map fun t => (f.sing t).val

-- HRV Fig `normalisation-sink` with ℕ labels (B0's fixture): X = F = G = 1, Y = 0.
def T : Zigzag L0 := pz [1, 0, 1] [1, 1]
def M : Zigzag L0 := pz [1, 1] [1]
def B : Zigzag L0 := pz [1] []
def q : ZMap L0 := pmap T M (.inl (by decide)) [0, 0]
def p : ZMap L0 := pmap B M (.inr rfl) []

def W : Zigzag L1 where
  len := 1
  reg i := if i.val = 0 then T else B
  sing _ := M
  fwd _ := q
  bwd _ := p

#eval sum1 (relNorm ℕ 1 M []).dom
#eval sum1 (relNorm ℕ 1 M [ZMap.id M]).dom
#eval sum1 (relNorm ℕ 1 M [q, p]).dom
#eval sum1 (relNorm ℕ 1 T []).dom
#eval (relNorm ℕ 2 W []).dom.len
#eval sum1 ((relNorm ℕ 2 W []).dom.sing 0)

end Tests.Normalize.Relative
