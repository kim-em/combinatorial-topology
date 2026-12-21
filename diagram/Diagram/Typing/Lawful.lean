module

public import Diagram.Typing.ConeApex
public import Diagram.Typing.ConesTyped
public import Diagram.Typing.AttachSource
public import Diagram.Typing.AttachTyped
public import Diagram.Typing.ConeAtomic
public import Diagram.Typing.Words

/-!
# Diagram.Typing.Lawful — the typing theorems without the non-degeneracy hypothesis

Atomic cones are never degenerate when labels are lawful (`conesNondeg_of_lawful`). Each
theorem below is the theorem of the same name without the suffix, with its `ConesNondeg P`
hypothesis discharged that way. The originals are unchanged.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {P : CheckedPres}

/-! ## Boundaries -/

theorem localTypedD_reg_lawful (hL : LabelLawful P.sig) {m : Nat} {Z : Zigzag (LL P.sig m)}
    (hZ : LocalTypedD P (m + 1) Z) (i : Fin (Z.len + 1)) : LocalTypedD P m (Z.reg i) :=
  localTypedD_reg (conesNondeg_of_lawful hL) hZ i

theorem localTyped_src_lawful (hL : LabelLawful P.sig) {n : Nat} {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) (hdt : LocalTyped P (n + 1) d) : LocalTyped P n d.src :=
  localTyped_src hL (conesNondeg_of_lawful hL) hd hdt

theorem localTyped_tgt_lawful (hL : LabelLawful P.sig) {n : Nat} {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) {t : Diag n} (ht : d.tgt P.sig = .ok t)
    (hdt : LocalTyped P (n + 1) d) : LocalTyped P n t :=
  localTyped_tgt hL (conesNondeg_of_lawful hL) hd ht hdt

theorem localTypedD_iff_parts_lawful (hL : LabelLawful P.sig) {m : Nat}
    {Z : Zigzag (LL P.sig m)} :
    LocalTypedD P (m + 1) Z ↔ (∀ i, LocalTypedD P m (Z.reg i)) ∧
      ∀ (j : Fin Z.len) q, (PtOps.iter (labLevel P.sig) m).le (Z.sing j) q q →
        PointTypedD P (m + 1) Z (.singular j.val :: q) :=
  localTypedD_iff_parts (conesNondeg_of_lawful hL)

/-! ## Attaching and tensoring -/

theorem localTyped_attach2_lawful (hL : LabelLawful P.sig) {d g a : Diag 2}
    {emb : List Nat} (h : attachTarget d g emb = .ok a) (hd : d.check P.sig = .ok ())
    (hg : g.check P.sig = .ok ()) {T : Diag 1} (hT : d.tgt P.sig = .ok T)
    {es : List (List Nat)} (hes : embeddings P.sig 1 g.src T = .ok es) (hm : emb ∈ es) :
    LocalTyped P 2 a ↔ LocalTyped P 2 d ∧ LocalTyped P 2 g :=
  localTyped_attach2 hL (conesNondeg_of_lawful hL) h hd hg hT hes hm

theorem localTyped_tensor2_of_check_lawful (hL : LabelLawful P.sig)
    {d e : Diag 2} (hd : d.check P.sig = .ok ()) (he : e.check P.sig = .ok ()) {t : Diag 1}
    (ht : d.tgt P.sig = .ok t) (hj : d.src.tgt P.sig = .ok e.src.src) {de : Diag 2}
    (hde : Diag.tensor2 P.sig d e = .ok de) :
    LocalTyped P 2 de ↔ LocalTyped P 2 d ∧ LocalTyped P 2 e :=
  localTyped_tensor2_of_check hL (conesNondeg_of_lawful hL) hd he ht hj hde

theorem localTyped_attach'_lawful (hL : LabelLawful P.sig)
    {n : Nat} {d g a : Diag (n + 1)} {emb : List Nat} (h : attachTarget d g emb = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {T : Diag n}
    (hT : d.tgt P.sig = .ok T) {es : List (List Nat)} (hes : embeddings P.sig n g.src T = .ok es)
    (hm : emb ∈ es) :
    LocalTyped P (n + 1) a ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) g :=
  localTyped_attach' hL (conesNondeg_of_lawful hL) h hd hg hT hes hm

theorem localTyped_attachSource_lawful (hL : LabelLawful P.sig) {n : Nat}
    {d g a : Diag (n + 1)} {emb : List Nat} (h : attachSource P.sig d g emb = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {G : Diag n}
    (hG : g.tgt P.sig = .ok G) {es : List (List Nat)} (hes : embeddings P.sig n G d.src = .ok es)
    (hm : emb ∈ es) :
    LocalTyped P (n + 1) a ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) g :=
  localTyped_attachSource hL (conesNondeg_of_lawful hL) h hd hg hG hes hm

/-- **Attaching along either boundary**, from the checks and lawful labels alone. -/
theorem localTyped_attachAt_lawful (hL : LabelLawful P.sig) {n : Nat}
    {d g a : Diag (n + 1)} {b : Boundary} {emb : List Nat} (h : attach P.sig d g b emb = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {es : List (List Nat)}
    (hes : attachEmbeddings P.sig d g b = .ok es) (hm : emb ∈ es) :
    LocalTyped P (n + 1) a ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) g :=
  localTyped_attachAt hL (conesNondeg_of_lawful hL) h hd hg hes hm

/-! ## Words and atomic cones in dimension 2 -/

theorem reg1_typed_lawful (hL : LabelLawful P.sig) {R : Zigzag (labLevel P.sig)}
    (hT : LocalTypedD P 1 R) (i : Nat) (h : i < R.len + 1) :
    (R.reg ⟨i, h⟩).ori = .pos ∧ (R.reg ⟨i, h⟩).gen.dim = 0 :=
  reg1_typed (conesNondeg_of_lawful hL) hT i h

theorem word1_lawful (hL : LabelLawful P.sig) (hC : ConesNormal P) {r : DiagN Cell0 Rew0}
    (hr : Diag.check (n := 1) P.sig r = .ok ()) (ht : LocalTyped P 1 r) {c : Cospan Rew0}
    (hc : c ∈ r.cospans) :
    c = ⟨.id, .id⟩ ∨ ∃ x y g sp tp, c = ⟨.step x g sp, .step y g tp⟩ ∧ x.ori = .pos ∧
      y.ori = .pos ∧ g.ori = .pos ∧ ∃ e, coneOf P g.gen = some ⟨1, e⟩ ∧
        DiagN.cospans (D := Cell0) (R := Rew0) e = [c] :=
  word1 hL (conesNondeg_of_lawful hL) hC hr ht hc

theorem slice_word_lawful (hL : LabelLawful P.sig) (hC : ConesNormal P)
    {d : Diag 2} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 2 d) {sl : List (Diag 1)}
    (hsl : d.slices P.sig = .ok sl) {i : Nat} {r : Diag 1} (hr : sl[2 * i]? = some r)
    {c : Cospan Rew0} (hc : c ∈ (show DiagN Cell0 Rew0 from r).cospans) :
    c = ⟨.id, .id⟩ ∨ ∃ x y g sp tp, c = ⟨.step x g sp, .step y g tp⟩ ∧ x.ori = .pos ∧
      y.ori = .pos ∧ g.ori = .pos ∧ ∃ e, coneOf P g.gen = some ⟨1, e⟩ ∧
        (show DiagN Cell0 Rew0 from e).cospans = [c] :=
  slice_word hL (conesNondeg_of_lawful hL) hC hd ht hsl hr hc

theorem cone_atomic_lawful (hL : LabelLawful P.sig) (hC : ConesNormal P)
    {d : Diag 2} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 2 d)
    {sl : List (Diag 1)} (hsl : d.slices P.sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    {j q : Nat} {c : Cospan (Rew 1)} (hc : d.cospans[j]? = some c) {k : Cone Rew0}
    (hk : (show List (Cone Rew0) from c.fwd)[q]? = some k) :
    ∃ x g l, ∃ (a : Diag 2) (kb : Cone Rew0), k.body.target.fwd = .step x g l ∧
      coneOf P g.gen = some ⟨2, a⟩ ∧
      (show List (Cone Rew0) from c.bwd)[q]? = some kb ∧ a.src.cospans = k.body.source ∧
      a.cospans = [⟨Rew.mk [{ k with index := 0 }], Rew.mk [{ kb with index := 0 }]⟩] :=
  cone_atomic hL (conesNondeg_of_lawful hL) hC hd ht hsl hU hc hk

theorem cone_count_lawful (hL : LabelLawful P.sig) (hC : ConesNormal P)
    {d : Diag 2} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 2 d)
    {sl : List (Diag 1)} (hsl : d.slices P.sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    {j : Nat} {c : Cospan (Rew 1)} (hc : d.cospans[j]? = some c) :
    (show List (Cone Rew0) from c.bwd).length = (show List (Cone Rew0) from c.fwd).length :=
  cone_count hL (conesNondeg_of_lawful hL) hC hd ht hsl hU hc

end Diagram.Typing
