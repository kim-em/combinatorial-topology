module

public import Diagram.Typing.SubEmb
public import Diagram.Typing.DegInv

/-!
# Diagram.Typing.SubTyped — local typing read off sub-diagrams

Dorn's argument (`anc.tex:9392`, `anc.tex:7747`): by minimality, the neighbourhood of a point
lies in any sub-diagram whose image is downward closed and contains the point, so the local
data at the point is that of the sub-diagram (`nbhd_sub`, `labD_sub`, `pointTypedD_sub`).
Hence a diagram covered by such sub-diagrams is typed iff they all are
(`localTypedD_cover`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-- **Neighbourhoods inside a sub-diagram.** If the down-set of `ptMap e q` lies in the image
of `e`, the neighbourhood of `ptMap e q` is `e ∘ (nbhd X q)`, and it restricts as in `X`. -/
theorem nbhd_sub {L : Level} (hL : Lawful L) (n : Nat) {Y : (L.iter n).Obj}
    (hY : (L.iter n).ObjOK Y) {e : Emb} (hg : (PtOps.iter L n).good Y e) {X : (L.iter n).Obj}
    (hr : (NbOps.iter L n).restrict Y e = some X) {q : List Height}
    (hq : (PtOps.iter L n).le X q q)
    (hdown : ∀ c, (PtOps.iter L n).le Y c (e.ptMap q) → inImg c e) :
    ∃ e', (NbOps.iter L n).nbhd X q = some e' ∧
      (NbOps.iter L n).nbhd Y (e.ptMap q) = some (e.comp e') ∧
      (NbOps.iter L n).restrict Y (e.comp e') = (NbOps.iter L n).restrict X e' := by
  have hN := NbBnd.iter L n
  have hB := PbBnd.iter hL n
  have hS := SubBnd.iter hL n
  have hX := hB.RV Y e X hY hg hr
  obtain ⟨e', he', hge', him'⟩ := hN.N X q hX hq
  have hpt := (hS.le Y e X hY hg hr q q hq hq).1 hq
  obtain ⟨E, hE, hgE, himE⟩ := hN.N Y (e.ptMap q) hY hpt
  have hgc := hS.cgood Y e X e' hY hg hr hge'
  have hEq : E = e.comp e' := hB.uniq Y E _ hgE hgc (fun c => by
    rw [himE c, hS.cimg Y e X e' hY hg hr hge' c]
    constructor
    · intro hc
      obtain ⟨a, ha, rfl⟩ := (hS.img Y e X hY hg hr c).1 (hdown c hc)
      exact ⟨a, (him' a).2 ((hS.le Y e X hY hg hr a q ha hq).2 hc), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hpa := hS.pts X e' a hge' ha
      exact (hS.le Y e X hY hg hr a q hpa hq).1 ((him' a).1 ha))
  subst hEq
  exact ⟨e', he', hE, hS.cres Y e X e' hY hg hr hge'⟩

variable {sig : Signature}

/-- Labels are read off a sub-diagram. -/
theorem labD_sub (hL : LabelLawful sig) : ∀ (n : Nat) {Y : (LL sig n).Obj}
    (_ : (LL sig n).ObjOK Y) {e : Emb} (_ : (PtOps.iter (labLevel sig) n).good Y e)
    {X : (LL sig n).Obj} (_ : (NbOps.iter (labLevel sig) n).restrict Y e = some X) {q : List Height}
    (_ : (PtOps.iter (labLevel sig) n).le X q q), labD sig n Y (e.ptMap q) = labD sig n X q
  | 0, Y, _, e, hg, X, hr, q, hq => by
    change e = .pt at hg
    subst hg
    obtain rfl : Y = X := Option.some.inj hr

    rw [Emb.ptMap_pt]
  | n + 1, Y, hY, e, hg, X, hr, q, hq => by
    have hN := NbBnd.iter (labLevel sig) n
    have hB := PbBnd.iter (lawful_labLevel hL) n
    rcases e with _ | ⟨lo, hi, ss⟩
    · exact hg.elim
    rcases q with _ | ⟨_ | j, q₀⟩
    · exact hq.elim
    · rename_i i
      obtain ⟨-, hi, hq₀⟩ := hq
      obtain ⟨hx, e₀, he₀, hg₀, hr₀⟩ := win_reg hN hB hY hg hr i hi
      rw [Emb.ptMap_cons]
      simp only [Height.toNat]
      rw [getD_of_get he₀]
      have h1 := labD_reg_eq (sig := sig) (Y : Zigzag (LL sig n)) ⟨lo + i, hx⟩ (e₀.ptMap q₀)
      have h2 := labD_reg_eq (sig := sig) (X : Zigzag (LL sig n)) ⟨i, hi⟩ q₀
      simp only at h1 h2
      rw [show hShift (.regular i) lo = .regular (lo + i) from rfl, h1, h2]
      exact labD_sub hL n (hY.reg_ok _) hg₀ hr₀ hq₀
    · obtain ⟨-, hj, hq₀⟩ := hq
      obtain ⟨hx, e₀, -, -, he₀, -, -, hg₀, hr₀, -⟩ := win_sing hN hB hY hg hr j hj
      rw [Emb.ptMap_cons]
      simp only [Height.toNat]
      rw [getD_of_get he₀]
      have h1 := labD_sing_eq (sig := sig) (Y : Zigzag (LL sig n)) ⟨lo + j, hx⟩ (e₀.ptMap q₀)
      have h2 := labD_sing_eq (sig := sig) (X : Zigzag (LL sig n)) ⟨j, hj⟩ q₀
      simp only at h1 h2
      rw [show hShift (.singular j) lo = .singular (lo + j) from rfl, h1, h2]
      exact labD_sub hL n (hY.sing_ok _) hg₀ hr₀ hq₀

variable {P : CheckedPres}

/-- **A point is typed as in a sub-diagram** containing its down-set. -/
theorem pointTypedD_sub (hL : LabelLawful P.sig) (n : Nat) {Y : (LL P.sig n).Obj}
    (hY : (LL P.sig n).ObjOK Y) {e : Emb} (hg : (PtOps.iter (labLevel P.sig) n).good Y e)
    {X : (LL P.sig n).Obj} (hr : (NbOps.iter (labLevel P.sig) n).restrict Y e = some X)
    {q : List Height} (hq : (PtOps.iter (labLevel P.sig) n).le X q q)
    (hdown : ∀ c, (PtOps.iter (labLevel P.sig) n).le Y c (e.ptMap q) → inImg c e) :
    PointTypedD P n Y (e.ptMap q) ↔ PointTypedD P n X q := by
  obtain ⟨e', he', hE, hres⟩ := nbhd_sub (lawful_labLevel hL) n hY hg hr hq hdown
  refine pointTypedD_eq P (labD_sub hL n hY hg hr hq) ?_
  simp only [nbRes, hE, he', Option.bind_some, hres]

/-- **A diagram covered by sub-diagrams with downward closed images is typed iff they all
are.** -/
theorem localTypedD_cover (hL : LabelLawful P.sig) (n : Nat) {Y : (LL P.sig n).Obj}
    (hY : (LL P.sig n).ObjOK Y) {ι : Type} (e : ι → Emb) (X : ι → (LL P.sig n).Obj)
    (hg : ∀ k, (PtOps.iter (labLevel P.sig) n).good Y (e k))
    (hr : ∀ k, (NbOps.iter (labLevel P.sig) n).restrict Y (e k) = some (X k))
    (hcover : ∀ p, (PtOps.iter (labLevel P.sig) n).le Y p p → ∃ k, inImg p (e k))
    (hdown : ∀ k c p, inImg p (e k) → (PtOps.iter (labLevel P.sig) n).le Y c p → inImg c (e k)) :
    LocalTypedD P n Y ↔ ∀ k, LocalTypedD P n (X k) := by
  have hS := SubBnd.iter (lawful_labLevel hL) n
  constructor
  · intro hT k q hq
    have hp := (hS.le Y (e k) (X k) hY (hg k) (hr k) q q hq hq).1 hq
    have hin : inImg ((e k).ptMap q) (e k) :=
      (hS.img Y (e k) (X k) hY (hg k) (hr k) _).2 ⟨q, hq, rfl⟩
    exact (pointTypedD_sub hL n hY (hg k) (hr k) hq (fun c hc => hdown k c _ hin hc)).1 (hT _ hp)
  · intro hT p hp
    obtain ⟨k, hk⟩ := hcover p hp
    obtain ⟨q, hq, rfl⟩ := (hS.img Y (e k) (X k) hY (hg k) (hr k) p).1 hk
    exact (pointTypedD_sub hL n hY (hg k) (hr k) hq (fun c hc => hdown k c _ hk hc)).2 (hT k q hq)

end Diagram.Typing
