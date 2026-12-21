module

public import Diagram.Typing.ColWin
public import Diagram.Typing.ColCovTyped
public import Diagram.Typing.ConeAtomic3

/-!
# Diagram.Typing.ColDense — from dense window parts to codes (K2, MergeCover)

Tools for reading the column of a cone of a typed 3-code as an item of a merge cone:

* `same_dec`: two checked 1-rewrites out of checked codes with one decoding are equal, with
  their sources.
* `winPart_unpack`: a window part, with its segment list fixed: the window code is checked and
  decodes to the part, whose source is as wide as the window and whose target has `m` heights.
* `keepAt_of_winC_nil`, `lt_of_not_keepAt`: keeps of a 1-rewrite at a column do not depend on
  the number of source heights.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- **Two checked 1-rewrites with one decoding** out of checked codes are equal, and so are
their sources. -/
theorem same_dec (hL : LabelLawful sig) {X X' Z Z' : DiagN Cell0 Rew0}
    {r r' : List (Cone Rew0)} {G : ZMap (labLevel sig)}
    (c1 : Diag.check (n := 1) sig X = .ok ()) (c2 : (ops sig 1).checkR r X = .ok X')
    (c3 : decR sig 1 X r = some G)
    (d1 : Diag.check (n := 1) sig Z = .ok ()) (d2 : (ops sig 1).checkR r' Z = .ok Z')
    (d3 : decR sig 1 Z r' = some G) : X = Z ∧ r = r' := by
  obtain ⟨G1, hG1, -, hd1, -⟩ := decR_sound hL 1 c1 c2
  obtain ⟨G2, hG2, -, hd2, -⟩ := decR_sound hL 1 d1 d2
  rw [c3] at hG1; rw [d3] at hG2
  obtain rfl := Option.some.inj hG1
  obtain rfl := Option.some.inj hG2
  have e := (sound_ops hL 1).injO _ _ _ c1 d1 hd1 hd2
  subst e
  exact ⟨rfl, (sound_ops hL 1).injM _ _ _ _ _ _ c1 c2 d2 c3 d3⟩

/-- **A window part, unpacked** at its segment list. -/
theorem winPart_unpack {x : DiagN Cell0 Rew0} {r : List (Cone Rew0)} {c m : Nat}
    {G : ZMap (labLevel sig)} (h : WinPart sig x r c m G) {fs : List (Seg Rew0)}
    (hfs : segsOf 0 x.cospans.length r = some fs) {sl : List (Diag 0)}
    (hsl : slicesAux (ops sig 0) x.source x.cospans = .ok sl) :
    ∃ X', Diag.check (n := 1) sig (winD x sl fs c m) = .ok () ∧
      (ops sig 1).checkR (winC fs c m) (winD x sl fs c m) = .ok X' ∧
      decR sig 1 (winD x sl fs c m) (winC fs c m) = some G ∧ c + m ≤ fs.length ∧
      segStart fs c + winW fs c m ≤ x.cospans.length ∧
      (winD x sl fs c m).cospans.length = winW fs c m ∧
      G.dom.len = winW fs c m ∧ G.cod.len = m := by
  obtain ⟨fs', sl', X', hfs', hcm, hsl', hck, hcr, hdr, hle⟩ := h
  rw [hfs] at hfs'; obtain rfl := Option.some.inj hfs'
  rw [hsl] at hsl'; obtain rfl := Except.ok.inj hsl'
  have hlen : (winD x sl fs c m).cospans.length = winW fs c m := by
    simp only [winD, List.length_take, List.length_drop]; omega
  obtain ⟨-, fs0, -, hfs0, -, -, -, -, hl0, hw0, -⟩ := decRS_facts (n := 0) hcr hdr
  have e0 : segsOf 0 (winD x sl fs c m).cospans.length (winC fs c m) =
      some ((fs.drop c).take m) := by
    rw [hlen]
    have := segsOf_conesOf (R := Rew0) 0 ((fs.drop c).take m)
    simpa [winW, winC] using this
  obtain rfl := Option.some.inj (hfs0.symm.trans e0)
  refine ⟨X', hck, hcr, hdr, hcm, hle, hlen, ?_, ?_⟩
  · rw [← hw0]; rfl
  · rw [← hl0]
    show ((fs.drop c).take m).length = m
    rw [List.length_take, List.length_drop]; omega

theorem getD_of_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

variable {R : Type}

/-- A 1-rewrite whose window at a column has no cones keeps the column. -/
theorem keepAt_of_winC_nil {r : List (Cone R)} {n : Nat} {fs : List (Seg R)}
    (h : segsOf 0 n r = some fs) {v : Nat} (hv : v < fs.length) (hw : winC fs v 1 = []) :
    KeepAt v r := by
  have hk : fs[v] = .keep := by
    have e : (fs.drop v).take 1 = [fs[v]] := by
      rw [List.drop_eq_getElem_cons hv]; rfl
    unfold winC at hw
    rw [e] at hw
    rcases hfv : fs[v] with _ | b
    · rfl
    · rw [hfv] at hw; simp [conesOf] at hw
  intro n' fs' h' hv'
  obtain ⟨pre, a, a', rfl, rfl⟩ := segsOf_pre r 0 n n' fs fs' h h'
  by_cases hp : v < pre.length
  · rw [List.getElem_append_left hp] at hk ⊢; exact hk
  · rw [List.getElem_append_right (by omega)]; simp

/-- A 1-rewrite that does not keep a column has the column among its target heights. -/
theorem lt_of_not_keepAt {r : List (Cone R)} {v : Nat} (h : ¬ KeepAt v r) {n : Nat}
    {fs : List (Seg R)} (hfs : segsOf 0 n r = some fs) : v < fs.length := by
  by_contra hv
  apply h
  intro n' fs' h' hv'
  obtain ⟨pre, a, a', rfl, rfl⟩ := segsOf_pre r 0 n n' fs fs' hfs h'
  simp only [List.length_append] at hv
  rw [List.getElem_append_right (by omega)]; simp

end Diagram.Typing

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- The composite of two dense maps that match. -/
theorem comp_dom_cod {L : Level} {f g : ZMap L} (h : f.cod = g.dom) :
    (ZMap.comp f g).dom = f.dom ∧ (ZMap.comp f g).cod = g.cod := by
  have hl : f.cod.len = g.dom.len := by rw [h]
  simp [ZMap.comp, hl]

/-- A top degeneracy out of an identity zigzag has identity legs. -/
theorem topDeg_nil_legs {L : Level} {γ : ZMap L} (hγ : TopDeg γ) (h0 : γ.dom.len = 0) :
    ∀ Z, γ.cod = Z → ∀ i : Fin Z.len,
      Z.fwd i = L.id (Z.reg i.castSucc) ∧ Z.bwd i = L.id (Z.reg i.succ) := by
  rintro Z rfl i
  have hu : ∀ k : Fin γ.dom.len, γ.sing k ≠ i := fun k => absurd k.isLt (by omega)
  exact ⟨hγ.unhitF i hu, hγ.unhitB i hu⟩

/-- A window part decoding to an identity has no cones, so the 1-rewrite keeps the column. -/
theorem keepAt_of_winPart_id (hL : LabelLawful sig) {x : DiagN Cell0 Rew0}
    {r : List (Cone Rew0)} {v : Nat} {Y : Zigzag (labLevel sig)}
    (h : WinPart sig x r v 1 (ZMap.id Y)) : KeepAt v r := by
  obtain ⟨fs, sl, X', hfs, hcm, hsl, hck, hcr, hdr, -⟩ := h
  exact keepAt_of_winC_nil hfs (by omega) (id_code hL hck hcr hdr)

end Diagram.Typing

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- A top degeneracy at a hit height, read in a zigzag equal to its codomain. -/
theorem topDeg_hit {L : Level} (hL : Lawful L) {α : ZMap L} (hα : TopDeg α) {Z : Zigzag L}
    (e : α.cod = Z) (i : Fin α.dom.len) (k : Fin Z.len) (hk : k.val = (α.sing i).val) :
    Z.fwd k = α.dom.fwd i ∧ Z.bwd k = α.dom.bwd i ∧ Z.sing k = α.dom.sing i := by
  subst e
  obtain rfl : k = α.sing i := Fin.ext hk
  exact ⟨hα.fwd_eq hL i, hα.bwd_eq hL i, hα.sing_eq hL i⟩

/-- A top degeneracy at an unhit height, read in a zigzag equal to its codomain. -/
theorem topDeg_unhit {L : Level} {α : ZMap L} (hα : TopDeg α) {Z : Zigzag L}
    (e : α.cod = Z) (k : Fin Z.len) (hk : ∀ i, (α.sing i).val ≠ k.val) :
    Z.fwd k = L.id (Z.reg k.castSucc) ∧ Z.bwd k = L.id (Z.reg k.succ) := by
  subst e
  exact ⟨hα.unhitF k (fun i h => hk i (congrArg Fin.val h)),
    hα.unhitB k (fun i h => hk i (congrArg Fin.val h))⟩

/-- **The outer regular slices of a cone** of a checked 2-rewrite are regular slices of its
source. -/
theorem cone_ends (hL : LabelLawful sig) {A S : Diag 2} {cones : Rew 2}
    (hA : (ops sig 2).checkD A = .ok ()) (hcR : (ops sig 2).checkR cones A = .ok S)
    {F : ZMap (LL sig 1)} (hF : decR sig 2 A cones = some F) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from cones) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body))
    {sA : List (Diag 1)}
    (hsA : slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
      (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sA)
    {slS : List (Diag 1)}
    (hslS : slicesAux (ops sig 1) (show DiagN (Diag 1) (Rew 1) from S).source
      (show DiagN (Diag 1) (Rew 1) from S).cospans = .ok slS) :
    slS.getD (2 * t) (instInhabitedDiag 1).default =
        sA.getD (2 * segStart fs t) (instInhabitedDiag 1).default ∧
      slS.getD (2 * (t + 1)) (instInhabitedDiag 1).default =
        sA.getD (2 * (segStart fs t + body.source.length)) (instInhabitedDiag 1).default := by
  let _ := instInhabitedDiag 1
  obtain ⟨sl, fs', hsl, hfs', -, -, hdA, hdS, hlen, -, hreg, -, -, hrc⟩ :=
    decRS_facts (n := 1) hcR hF
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl)
  obtain rfl := Option.some.inj (hfs.symm.trans hfs')
  obtain ⟨G, hG, hGok, -, -⟩ := decR_sound hL 2 hA hcR
  rw [hF] at hG; obtain rfl := Option.some.inj hG
  have hL1 := (lawful_labLevel hL).iter 1
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp htb
  have hsS : (ops sig 2).checkD S = .ok () := codOK_ops sig 2 _ _ _ hA hcR
  obtain ⟨slS', hslS', hokS⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hsS
  obtain rfl := Except.ok.inj (hslS.symm.trans hslS')
  obtain ⟨slA', hslA', hokA⟩ := checkD_slices (o := ops sig 1) (fwdSound_ops sig 1) hA
  obtain rfl := Except.ok.inj (hsA.symm.trans hslA')
  obtain ⟨slS'', hslS'', hkS, hregS, -⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from S)) hdS
  obtain rfl := Except.ok.inj (hslS.symm.trans hslS'')
  obtain ⟨slA'', hslA'', hkA, hregA, -⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from A)) hdA
  obtain rfl := Except.ok.inj (hsA.symm.trans hslA'')
  have key : ∀ (i : Nat) (hi : i < F.cod.len + 1),
      slS.getD (2 * i) default = sA.getD (2 * segStart fs i) default := by
    intro i hi
    have e1 : F.cod.reg ⟨i, hi⟩ = F.dom.reg (F.reg ⟨i, hi⟩) := by
      rw [← hGok.regC_tgt, hrc, hL1.tgt_id]
    have d1 := hregS ⟨i, hi⟩
    have d2 := hregA (F.reg ⟨i, hi⟩)
    rw [hreg i hi] at d2
    rw [e1] at d1
    have c1 := hokS.reg_ok i ((Nat.le_of_lt_succ hi).trans_eq hkS)
    have h1 := (F.reg ⟨i, hi⟩).isLt
    rw [hreg i hi] at h1
    have c2 := hokA.reg_ok (segStart fs i) ((Nat.le_of_lt_succ h1).trans_eq hkA)
    exact (sound_ops hL 1).injO _ _ _ c1 c2 d1 d2
  have ht1 : t < F.cod.len + 1 := by omega
  have ht2 : t + 1 < F.cod.len + 1 := by omega
  refine ⟨key t ht1, ?_⟩
  rw [key (t + 1) ht2, segStart_succ fs t htl, hft]; rfl

end Diagram.Typing

namespace Diagram.Typing

open Diagram.Theory.Shape

/-- Equal zigzags have equal parts at equal heights. -/
theorem zz_parts {L : Level} {X Y : Zigzag L} (e : X = Y) (i : Fin X.len) (k : Fin Y.len)
    (hk : i.val = k.val) : X.fwd i = Y.fwd k ∧ X.bwd i = Y.bwd k ∧ X.sing i = Y.sing k := by
  subst e
  obtain rfl : i = k := Fin.ext hk
  exact ⟨rfl, rfl, rfl⟩

end Diagram.Typing
