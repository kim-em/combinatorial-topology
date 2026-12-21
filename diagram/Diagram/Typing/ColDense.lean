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
