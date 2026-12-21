module

public import Diagram.Typing.Boundary
public import Diagram.Typing.Attach

/-!
# Diagram.Typing.AttachTyped — attaching and tensoring in dimension 2, from checks alone

The formation rules of dimension 2 with their natural hypotheses only. The whiskered codes are
checked (`CheckWhisker`), the context of an attached cell is read off the embedding
(`split_of_embeddings1`), and the whiskering 1-diagrams are typed because boundaries of typed
diagrams are (`localTyped_src`, `localTyped_tgt`, under `ConesNondeg`).

* `localTyped_attach2`: attaching a checked one-cospan 2-diagram `g` at the target of a checked
  2-diagram `d`, along an embedding of `src g` in `tgt d`, gives a typed diagram iff `d` and `g`
  are typed.
* `localTyped_tensor2_of_check`: the horizontal composite of checked 2-diagrams is typed iff
  both are.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

variable {P : CheckedPres}

theorem tgt_comp1 {A S : Diag 1} {t : Diag 0} (hA : A.tgt P.sig = .ok S.src)
    (hS : S.tgt P.sig = .ok t) : (Diag.comp A S).tgt P.sig = .ok t := by
  rw [Diag.tgt_eq_walkEnd] at hA hS ⊢
  show walkEnd _ A.src (A.cospans ++ S.cospans) = _
  rw [walkEnd_append, hA]
  exact hS

/-- **A checked 1-diagram `A · S · B`** is typed iff its three parts are. -/
theorem localTyped_three (hL : LabelLawful P.sig) {A S B : Diag 1}
    (h : (Diag.mk A.src (A.cospans ++ S.cospans ++ B.cospans)).check P.sig = .ok ())
    (hjA : A.tgt P.sig = .ok S.src) (hjB : S.tgt P.sig = .ok B.src) :
    LocalTyped P 1 (Diag.mk A.src (A.cospans ++ S.cospans ++ B.cospans)) ↔
      LocalTyped P 1 A ∧ LocalTyped P 1 S ∧ LocalTyped P 1 B := by
  have e : Diag.mk A.src (A.cospans ++ S.cospans ++ B.cospans) = Diag.comp (Diag.comp A S) B :=
    rfl
  rw [e] at h ⊢
  rw [localTyped_comp_check hL h (tgt_comp1 hjA hjB),
    localTyped_comp_check hL
      (check_prefix (r := A.src) (a := A.cospans ++ S.cospans) (b := B.cospans) h) hjA, and_assoc]

/-- **Attaching in dimension 2**, from checks: if `emb` is an embedding of `src g` in `tgt d`,
attaching the one-cospan diagram `g` at the target of `d` along `emb` gives a typed diagram iff
`d` and `g` are typed. -/
theorem localTyped_attach2 (hL : LabelLawful P.sig) (hN : ConesNondeg P) {d g a : Diag 2}
    {emb : List Nat} (h : attachTarget d g emb = .ok a) (hd : d.check P.sig = .ok ())
    (hg : g.check P.sig = .ok ()) {T : Diag 1} (hT : d.tgt P.sig = .ok T)
    {es : List (List Nat)} (hes : embeddings P.sig 1 g.src T = .ok es) (hm : emb ∈ es) :
    LocalTyped P 2 a ↔ LocalTyped P 2 d ∧ LocalTyped P 2 g := by
  obtain ⟨A, B, rfl, rfl, hjA, hjB⟩ := split_of_embeddings1 hes hm
  have hTc := check_tgt hd hT
  have hA : A.check P.sig = .ok () :=
    check_prefix (a := A.cospans) (b := g.src.cospans ++ B.cospans)
      (by rw [← List.append_assoc]; exact hTc)
  have hB : B.check P.sig = .ok () := check_suffix hTc (tgt_comp1 hjA hjB)
  have hR := check_whiskerRight0_one hB hg hjB
  have hLR := check_whiskerLeft0_one hA hR hjA
  have key : LocalTyped P 2 d → (LocalTyped P 2 a ↔ LocalTyped P 2 d ∧ LocalTyped P 2 g) :=
    fun hdt => by
      obtain ⟨hAt, -, hBt⟩ := (localTyped_three hL hTc hjA hjB).mp (localTyped_tgt hL hN hd hT hdt)
      exact localTyped_attachTarget2 hL h hd hg hT hA hAt hB hBt hjA hjB hR hLR
  obtain ⟨c, hc, -⟩ := attachTarget_eq h
  have hdec := localTyped_attachTarget hL h hd hT hc
    (by rw [← attachCospan_whisker A B hc]; exact hLR)
  exact ⟨fun ha => (key (hdec.mp ha).1).mp ha, fun hdg => (key hdg.1).mpr hdg⟩

/-- **The horizontal composite of checked 2-diagrams** is typed iff both are. -/
theorem localTyped_tensor2_of_check (hL : LabelLawful P.sig) (hN : ConesNondeg P)
    {d e : Diag 2} (hd : d.check P.sig = .ok ()) (he : e.check P.sig = .ok ()) {t : Diag 1}
    (ht : d.tgt P.sig = .ok t) (hj : d.src.tgt P.sig = .ok e.src.src) {de : Diag 2}
    (hde : Diag.tensor2 P.sig d e = .ok de) :
    LocalTyped P 2 de ↔ LocalTyped P 2 d ∧ LocalTyped P 2 e := by
  have hEsc := check_src he
  have htc := check_tgt hd ht
  have hA := check_whiskerRight0_one hEsc hd hj
  have hjL : t.tgt P.sig = .ok e.src.src := by rw [(tgt_glob hd ht).2]; exact hj
  have hB := check_whiskerLeft0_one htc he hjL
  have key := fun h1 h2 => localTyped_tensor2 hL hd he ht hj h1 h2 hA hB hde
  refine ⟨fun hdet => ?_, fun ⟨hdt, het⟩ => (key (localTyped_src hL hN he het)
    (localTyped_tgt hL hN hd ht hdt)).mpr ⟨hdt, het⟩⟩
  -- the two whiskered parts are typed, so are their sources, so are `src e` and `t`
  rw [tensor2_eq ht] at hde
  obtain rfl := (Except.ok.inj hde).symm
  obtain ⟨W, hW, -⟩ := decD_sound hL 1 hEsc
  obtain ⟨X, hX, -⟩ := decD_sound hL 2 hA
  obtain ⟨Y, hY, -⟩ := decD_sound hL 2 hB
  obtain ⟨hRt, hLt⟩ := (localTyped_comp hX hY (tgt_whiskerRight0_one hL hW ht)).mp hdet
  have h1 := (localTyped_comp_check hL (check_src hA) hj).mp (localTyped_src hL hN hA hRt)
  have h2 := (localTyped_comp_check hL (check_src hB) hjL).mp (localTyped_src hL hN hB hLt)
  exact (key h1.2 h2.1).mp hdet

end Diagram.Typing
