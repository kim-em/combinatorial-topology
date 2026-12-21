module

public import Diagram.Typing.Tensor

/-!
# Diagram.Typing.Attach — attaching a cell at the target

`attachTarget d g emb` appends the cospan of the one-cospan diagram `g`, shifted by `emb`, to
`d`. It is the composite of `d` with the one-cospan diagram `Diag.mk T [c']` over the target `T`
of `d` (`attachTarget_eq`), so it is typed iff `d` and that diagram are
(`localTyped_attachTarget`).

In dimension 2 the context is a 1-diagram `T = A · src g · B`, and the one-cospan diagram is
`g` whiskered by `B` on the right and by `A` on the left (`attachTarget_eq_whisker`), so the
attached diagram is typed iff `d` and `g` are (`localTyped_attachTarget2`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-- The cospan of `g`, shifted by `emb`. -/
def attachCospan {n : Nat} (emb : List Nat) (c : Cospan (Rew n)) : Cospan (Rew n) :=
  ⟨Rew.shift n emb c.fwd, Rew.shift n emb c.bwd⟩

/-- **Attaching is composing** with the one-cospan diagram over any `T`. -/
theorem attachTarget_eq {n : Nat} {d g a : Diag (n + 1)} {emb : List Nat}
    (h : attachTarget d g emb = .ok a) : ∃ c, g.cospans = [c] ∧
      ∀ T : Diag n, a = Diag.comp d (Diag.mk T [attachCospan emb c]) := by
  unfold attachTarget at h
  split at h
  · rename_i c hc
    exact ⟨c, hc, fun T => (Except.ok.inj h).symm⟩
  · cases h

variable {sig : Signature}

/-- **Attaching at the target**, in every dimension: the attached diagram is typed iff `d` and
the attached one-cospan diagram over `tgt d` are. -/
theorem localTyped_attachTarget {P : CheckedPres} (hL : LabelLawful P.sig) {n : Nat}
    {d g a : Diag (n + 1)} {emb : List Nat} (h : attachTarget d g emb = .ok a)
    (hd : d.check P.sig = .ok ()) {T : Diag n} (hT : d.tgt P.sig = .ok T) {c : Cospan (Rew n)}
    (hc : g.cospans = [c]) (hW : (Diag.mk T [attachCospan emb c]).check P.sig = .ok ()) :
    LocalTyped P (n + 1) a ↔
      LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) (Diag.mk T [attachCospan emb c]) := by
  obtain ⟨c', hc', ha⟩ := attachTarget_eq h
  rw [hc] at hc'
  obtain rfl := (List.cons.inj hc').1
  obtain rfl := ha T
  obtain ⟨X, hX, -⟩ := decD_sound hL (n + 1) hd
  obtain ⟨Y, hY, -⟩ := decD_sound hL (n + 1) hW
  exact localTyped_comp hX hY hT

/-! ## Dimension 2 -/

/-- In dimension 2, the attached one-cospan diagram is `g` whiskered into its context. -/
theorem attachCospan_whisker (A B : Diag 1) {g : Diag 2} {c : Cospan (Rew 1)}
    (hc : g.cospans = [c]) :
    Diag.whiskerLeft0 A 1 (Diag.whiskerRight0 B 1 g) =
      Diag.mk (Diag.mk A.src (A.cospans ++ g.src.cospans ++ B.cospans))
        [attachCospan [A.cospans.length] c] := by
  show Diag.mk (Diag.mk A.src (A.cospans ++ (g.src.cospans ++ B.cospans)))
    (g.cospans.map (Cospan.shift 1 (innerOffset A.cospans.length 0))) = _
  rw [hc, List.append_assoc]
  rfl

/-- **Attaching in dimension 2.** If the target of `d` is `A · src g · B` and `g` is attached at
`|A|`, the attached diagram is typed iff `d` and `g` are (given `A`, `B` typed, and the
whiskered codes checked). -/
theorem localTyped_attachTarget2 {P : CheckedPres} (hL : LabelLawful P.sig) {d g a : Diag 2}
    {A B : Diag 1} (h : attachTarget d g [A.cospans.length] = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ())
    (hT : d.tgt P.sig = .ok (Diag.mk A.src (A.cospans ++ g.src.cospans ++ B.cospans)))
    (hA : A.check P.sig = .ok ()) (hAt : LocalTyped P 1 A)
    (hB : B.check P.sig = .ok ()) (hBt : LocalTyped P 1 B)
    (hjA : A.tgt P.sig = .ok g.src.src) (hjB : g.src.tgt P.sig = .ok B.src)
    (hR : (Diag.whiskerRight0 B 1 g).check P.sig = .ok ())
    (hLR : (Diag.whiskerLeft0 A 1 (Diag.whiskerRight0 B 1 g)).check P.sig = .ok ()) :
    LocalTyped P 2 a ↔ LocalTyped P 2 d ∧ LocalTyped P 2 g := by
  obtain ⟨c, hc, -⟩ := attachTarget_eq h
  have e := attachCospan_whisker A B hc
  rw [localTyped_attachTarget hL h hd hT hc (by rw [← e]; exact hLR), ← e,
    localTyped_whiskerLeft0 hL hA hAt 1 hR hLR hjA,
    localTyped_whiskerRight0 hL hB hBt 1 hg hR hjB]

end Diagram.Typing
