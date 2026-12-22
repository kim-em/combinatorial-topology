import Diagram.Typing.Typed
import Diagram.Typing.Cover
import Diagram.Tactic.Internal

/-!
# The syllepsis in dimension 5 (M3 benchmark)

Two 3-cells `a b : id (id x) ⇛ id (id x)` (scalars two levels down).  Everything below is a
checked code over the computed signature; no generator is added for any homotopy.

* Dimension 3: `ab3 = a ; b`, `ba3 = b ; a`, and the diagrams with both scalars in one
  3-slice: `side2` (`a` below `b` in direction 2) and `side1 l` (`a` left of `b` in
  direction 1 iff `l`).
* Dimension 4: the braids `a ; b ⇛ b ; a`, each a contraction followed by an expansion
  (as the half braid of `Tests/Internal/EckmannHilton.lean`, one level down).  `braid2`
  passes through `side2`, `braid1 l` through `side1 l`.
* Dimension 5: `K2 l` contracts `braid2` onto the one-cospan diagram `M l` (its singular
  witnesses rotate `side2` into `side1 l`, `s21 l`), and `K1 l` contracts `braid1 l` onto
  `M l`.  The **syllepsis** `syl : braid1 true ⇛ braid1 false` is
  `K1 true`, `K2 true` reversed, `K2 false`, `K1 false` reversed.  It is a checked
  5-cell (`sylCell`).

N3's absolute normaliser over the label level certifies the endpoints: the label table is
lawful, both braids are normal, and their normal forms differ.  The 5-cell itself is normal
(`syl_isNF`) and locally typed (`syl_localTyped`), through the kernel-friendly evaluation
of `Diagram.Typing` (`decDF_eq`, `nfF_eq`, `checkLocalF_eq`).  Timings and sizes:
`docs/DiagrammaticCoherence-notes.md` (M3 benchmark).
-/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K1SyllepsisTest

set_option maxRecDepth 100000

/-- Two scalars two levels down. -/
diagram_signature EH3 where
  object x
  cell a b : id (id x) => id (id x)

/-- The single port of a 3-scalar. -/
def L3 : FrameLabel := ⟨⟨.source, 2⟩, [[]]⟩
def px : Cell0 := ⟨⟨0, 0⟩, .pos⟩
def pa : Cell0 := ⟨⟨1, 3⟩, .pos⟩
def pb : Cell0 := ⟨⟨2, 3⟩, .pos⟩
def st (p : Cell0) : Rew 0 := .step px p (some L3)
/-- Insert a point into a 1-diagram at `i`. -/
def ins1 (p : Cell0) (i : Nat) : Cone (Rew 0) :=
  ⟨i, { source := [], target := ⟨st p, st p⟩, reg := [st p], sing := [] }⟩
/-- The cospan of a 2-diagram inserting points (left to right). -/
def c1 (ps : List Cell0) : Cospan (Rew 1) := ⟨Rew.mk (ps.map (ins1 · 0)), Rew.mk (ps.map (ins1 · 0))⟩
/-- Insert a cospan into a 2-diagram at `i`. -/
def ins2 (c : Cospan (Rew 1)) (i : Nat) : Cone (Rew 1) :=
  ⟨i, { source := [], target := c, reg := [c.fwd], sing := [] }⟩
def id1 : Diag 1 := Diag.identity (Diag.point px)
def id2 : Diag 2 := Diag.identity id1
def ca := c1 [pa]
def cb := c1 [pb]
/-- The 3-cospan inserting one 2-cospan. -/
def C3 (c : Cospan (Rew 1)) : Cospan (Rew 2) := ⟨Rew.mk [ins2 c 0], Rew.mk [ins2 c 0]⟩
def ab3 : Diag 3 := Diag.mk id2 [C3 ca, C3 cb]
def ba3 : Diag 3 := Diag.mk id2 [C3 cb, C3 ca]
example : diagram% EH3 (a ; b) = ab3 := by decide +kernel
/-- Beside in direction 2: one 3-cospan inserting `a` below `b`. -/
def S2 : Cospan (Rew 2) := ⟨Rew.mk [ins2 ca 0, ins2 cb 0], Rew.mk [ins2 ca 0, ins2 cb 0]⟩
/-- Beside in direction 1, `a` left (`l = true`) or right of `b`. -/
def cab (l : Bool) : Cospan (Rew 1) := if l then c1 [pa, pb] else c1 [pb, pa]
def S1 (l : Bool) : Cospan (Rew 2) := C3 (cab l)
def side2 : Diag 3 := Diag.mk id2 [S2]
def side1 (l : Bool) : Diag 3 := Diag.mk id2 [S1 l]
example : isOk (side2.check EH3.sig) = true := by decide +kernel
example : isOk ((side1 true).check EH3.sig) = true := by decide +kernel
example : isOk ((side1 false).check EH3.sig) = true := by decide +kernel
/-- Contract `a ; b` (`first`) or `b ; a` onto `side2`. -/
def con2 (first : Bool) : Rew 3 := Rew.mk
  [⟨0, { source := if first then [C3 ca, C3 cb] else [C3 cb, C3 ca], target := S2,
         sing := if first then [Rew.mk [ins2 cb 1], Rew.mk [ins2 ca 0]]
                 else [Rew.mk [ins2 ca 0], Rew.mk [ins2 cb 1]],
         reg := [S2.fwd, S2.fwd, S2.fwd] }⟩]
/-- In a 2-diagram with the single cospan of `p`, insert `q` beside it in the same cospan
(`left`: `q` to the left). -/
def besideW (p q : Cell0) (left : Bool) : Rew 2 :=
  let t := if left then c1 [q, p] else c1 [p, q]
  Rew.mk [⟨0, { source := [c1 [p]], target := t,
                sing := [Rew.mk [ins1 q (if left then 0 else 1)]], reg := [t.fwd, t.fwd] }⟩]
/-- Contract `a ; b` (`first`) or `b ; a` onto `side1 l`. -/
def con1 (l first : Bool) : Rew 3 := Rew.mk
  [⟨0, { source := if first then [C3 ca, C3 cb] else [C3 cb, C3 ca], target := S1 l,
         sing := if first then [besideW pa pb (!l), besideW pb pa l]
                 else [besideW pb pa l, besideW pa pb (!l)],
         reg := [(S1 l).fwd, (S1 l).fwd, (S1 l).fwd] }⟩]
def braid2 : Diag 4 := Diag.mk ab3 [⟨con2 true, Rew.id 3⟩, ⟨Rew.id 3, con2 false⟩]
def braid1 (l : Bool) : Diag 4 := Diag.mk ab3 [⟨con1 l true, Rew.id 3⟩, ⟨Rew.id 3, con1 l false⟩]
example : braid2.check EH3.sig = .ok () := by decide +kernel
example : braid2.tgt EH3.sig = .ok ba3 := by decide +kernel
example : (braid1 true).check EH3.sig = .ok () := by decide +kernel
example : (braid1 false).check EH3.sig = .ok () := by decide +kernel
example : (braid1 true).tgt EH3.sig = .ok ba3 := by decide +kernel
/-- In the slice of `side2` (`a` below `b`), make them beside (`a` left iff `l`). -/
def rot (l : Bool) : Rew 2 := Rew.mk
  [⟨0, { source := [ca, cb], target := cab l,
         sing := [Rew.mk [ins1 pb (if l then 1 else 0)], Rew.mk [ins1 pa (if l then 0 else 1)]],
         reg := [(cab l).fwd, (cab l).fwd, (cab l).fwd] }⟩]
def s21 (l : Bool) : Rew 3 := Rew.mk
  [⟨0, { source := [S2], target := S1 l, sing := [rot l], reg := [(S1 l).fwd, (S1 l).fwd] }⟩]
example : (Diag.mk side2 [⟨s21 true, Rew.id 3⟩] : Diag 4).check EH3.sig = .ok () := by decide +kernel
def M (l : Bool) : Diag 4 := Diag.mk ab3 [⟨con1 l true, con1 l false⟩]
example : (M true).check EH3.sig = .ok () := by decide +kernel
def tM (l : Bool) : Cospan (Rew 3) := ⟨con1 l true, con1 l false⟩
def K2 (l : Bool) : Rew 4 := Rew.mk
  [⟨0, { source := [⟨con2 true, Rew.id 3⟩, ⟨Rew.id 3, con2 false⟩], target := tM l,
         sing := [s21 l, s21 l], reg := [con1 l true, s21 l, con1 l false] }⟩]
def K1 (l : Bool) : Rew 4 := Rew.mk
  [⟨0, { source := [⟨con1 l true, Rew.id 3⟩, ⟨Rew.id 3, con1 l false⟩], target := tM l,
         sing := [Rew.id 3, Rew.id 3], reg := [con1 l true, Rew.id 3, con1 l false] }⟩]
example : (Diag.mk braid2 [⟨K2 true, Rew.id 4⟩] : Diag 5).check EH3.sig = .ok () := by decide +kernel
example : (Diag.mk (braid1 true) [⟨K1 true, Rew.id 4⟩] : Diag 5).check EH3.sig = .ok () := by decide +kernel
/-- The syllepsis: the braid passing `a` left of `b` to the braid passing it right. -/
def syl : Diag 5 := Diag.mk (braid1 true)
  [⟨K1 true, Rew.id 4⟩, ⟨Rew.id 4, K2 true⟩, ⟨K2 false, Rew.id 4⟩, ⟨Rew.id 4, K1 false⟩]
theorem syl_check : syl.check EH3.sig = .ok () := by decide +kernel
example : syl.tgt EH3.sig = .ok (braid1 false) := by decide +kernel

/-- As a checked 5-cell. -/
def sylCell : Cell EH3 5 (braid1 true) (braid1 false) := ⟨syl, by decide +kernel, by decide +kernel⟩

/-- Rotating `side2` to the wrong side of `side1` is rejected: the contraction's
commutativity squares fail with exact labels. -/
def badK : Rew 4 := Rew.mk
  [⟨0, { source := [⟨con2 true, Rew.id 3⟩, ⟨Rew.id 3, con2 false⟩], target := tM true,
         sing := [s21 false, s21 false], reg := [con1 true true, s21 false, con1 true false] }⟩]

example : isOk ((Diag.mk braid2 [⟨badK, Rew.id 4⟩] : Diag 5).check EH3.sig) = false := by
  decide +kernel

/-! ## Normal forms (N3 over the label level) -/

/-- `d` decodes and is its own absolute normal form. -/
def isNF (n : Nat) (d : Diag n) : Bool :=
  match decD EH3.sig n d with
  | some X => (eqOps EH3.sig n).eqO (nf EH3.sig n X) X
  | none => false

/-- `d` and `e` decode to diagrams with equal normal forms. -/
def sameNF (n : Nat) (d e : Diag n) : Bool :=
  match (decD EH3.sig n d).map (nf EH3.sig n), (decD EH3.sig n e).map (nf EH3.sig n) with
  | some X, some Y => (eqOps EH3.sig n).eqO X Y
  | _, _ => false

/-! The same Booleans, evaluated with the kernel-friendly decoder, normaliser and equality
(`decDF_eq`, `nfF_eq`, `eqOpsF_eq`). -/

def isNFF (n : Nat) (d : Diag n) : Bool :=
  match decDF EH3.sig n d with
  | some X => (eqOpsF EH3.sig n).eqO (nfF EH3.sig n X) X
  | none => false

def sameNFF (n : Nat) (d e : Diag n) : Bool :=
  match (decDF EH3.sig n d).map (nfF EH3.sig n), (decDF EH3.sig n e).map (nfF EH3.sig n) with
  | some X, some Y => (eqOpsF EH3.sig n).eqO X Y
  | _, _ => false

theorem isNF_eq (n : Nat) (d : Diag n) : isNF n d = isNFF n d := by
  simp only [isNF, isNFF, decDF_eq, nfF_eq, eqOpsF_eq]

theorem sameNF_eq (n : Nat) (d e : Diag n) : sameNF n d e = sameNFF n d e := by
  simp only [sameNF, sameNFF, decDF_eq, nfF_eq, eqOpsF_eq]

example : labelLawful? EH3.sig = true := by decide +kernel
example : isNF 3 ab3 = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 3 ba3 = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 3 side2 = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 3 (side1 true) = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 4 (braid1 true) = true := (isNF_eq _ _).trans (by decide +kernel)
example : isNF 4 (braid1 false) = true := (isNF_eq _ _).trans (by decide +kernel)

/-- The two endpoints of the syllepsis are different normal forms. -/
example : sameNF 4 (braid1 true) (braid1 false) = false := (sameNF_eq _ _ _).trans (by decide +kernel)

/-- Every point of a braid is locally typed (Dorn Ch. 8). -/
example : LocalTyped EH3 4 (braid1 true) := by decide +kernel

/-! ## The 5-cell itself -/

/-- The syllepsis is its own normal form. -/
theorem syl_isNF : isNF 5 syl = true := (isNF_eq _ _).trans (by decide +kernel)

/-- Every point of the syllepsis is locally typed: from its 8 deepest points, whose
neighbourhoods cover all 375 points (`localTyped_of_checkCover`). -/
theorem syl_localTyped : LocalTyped EH3 5 syl := localTyped_of_checkCover syl_check (by decide +kernel)

end K1SyllepsisTest
