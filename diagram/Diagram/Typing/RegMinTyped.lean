module

public import Diagram.Typing.RegMin
public import Diagram.Typing.ConeApex
public import Diagram.Typing.ConesTyped
public import Diagram.Typing.Formation

/-!
# Diagram.Typing.RegMinTyped — typed 2-diagrams satisfy `RegMin`

`regMin_of_localTyped`: in a typed 2-diagram over a presentation with lawful labels, every
regular point of every regular slice is a 0-cell. The neighbourhood of a point at a regular
height in both directions is the twice iterated identity on its label (`nbRes_reg2`), which is
its own normal form. A generator `g` of dimension `k ≥ 1` has reference side the `(2 - k)`-fold
identity on its atomic cone, and the normal form of that cone is not an identity
(`conesNondeg_of_lawful`). So the two sides differ, unless `k = 0`. For `k > 2` there is no
reference side.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

variable {P : CheckedPres}

/-- The restricted neighbourhood of a point at a regular height in both directions of a
2-diagram: the twice iterated identity on its label. -/
theorem nbRes_reg2 (X : Zigzag (LL P.sig 1)) (i : Fin (X.len + 1))
    (h : Fin ((X.reg i).len + 1)) :
    nbRes P 2 X [.regular i.val, .regular h.val] =
      some (Zigzag.identity (Zigzag.identity ((X.reg i).reg h) : (LL P.sig 1).Obj) :
        (LL P.sig 2).Obj) := by
  rw [nbRes_reg' X i]
  have e : ((NbOps.iter (labLevel P.sig) 1).nbhd (X.reg i) [.regular h.val]).bind
      ((NbOps.iter (labLevel P.sig) 1).restrict (X.reg i)) =
      resReg (NbOps.iter (labLevel P.sig) 0) ((X.reg i).reg h) [] :=
    nbRes_reg _ (X.reg i) h.val h.isLt []
  unfold resReg
  have hm : ∀ {α β : Type} (x : Option α) (f : α → Option β) (g : β → (LL P.sig 2).Obj),
      x.bind (fun e => (f e).map g) = (x.bind f).map g := by
    intro α β x f g; cases x <;> rfl
  erw [hm, e]
  rfl

theorem zigzag_identity_inj {L : Level} {A B : L.Obj}
    (h : (Zigzag.identity A : Zigzag L) = Zigzag.identity B) : A = B :=
  congrArg (fun Z : Zigzag L => Z.reg 0) h

/-- **Typed 2-diagrams satisfy `RegMin`**: every regular point of every regular slice is a
0-cell. -/
theorem regMin_of_localTyped (hL : LabelLawful P.sig) {d : Diag 2}
    (_hd : d.check P.sig = .ok ()) (ht : LocalTyped P 2 d) : RegMin P.sig d := by
  intro X hX i h
  have hle : (PtOps.iter (labLevel P.sig) 2).le X [.regular i.val, .regular h.val]
      [.regular i.val, .regular h.val] :=
    (le_reg_iff X i.val _).mpr ⟨i.isLt, (le_reg_iff (n := 0) (X.reg i) h.val []).mpr
      ⟨h.isLt, (⟨rfl, rfl⟩ : [] = ([] : List Height) ∧ [] = ([] : List Height))⟩⟩
  have hp := (localTyped_iff_D P 2 hX).mp ht _ hle
  obtain ⟨c, hc, -, G, hG, N, hN, hnf⟩ := (pointTypedD_iff P 2 X _).mp hp
  have hc' : c = (X.reg i).reg h := by
    rw [labD_reg' X i, labD_reg' (n := 0) (X.reg i) h] at hc
    exact (Option.some.inj hc).symm
  subst hc'
  rw [nbRes_reg2 X i h] at hN
  obtain rfl := Option.some.inj hN
  have e1 := nf_identity (sig := P.sig) 1 (Zigzag.identity ((X.reg i).reg h))
  have e2 := nf_identity (sig := P.sig) 0 ((X.reg i).reg h)
  erw [e1, e2] at hnf
  have hN0 := conesNondeg_of_lawful hL
  unfold refSide at hG
  rcases hco : coneOf P ((X.reg i).reg h).gen with _ | ⟨k, cg⟩
  · simp [hco] at hG
  have hk : k = ((X.reg i).reg h).gen.dim := by
    unfold coneOf at hco
    split at hco
    · split at hco
      · rename_i hdim; obtain rfl := Option.some.inj hco; exact hdim
      · cases hco
    · cases hco
  simp only [hco, Option.bind_eq_bind, Option.bind_some] at hG
  rcases hdc : decD P.sig k cg with _ | G0
  · simp [hdc] at hG
  rw [hdc, Option.bind_some] at hG
  rcases k with _ | _ | _ | k
  · exact hk.symm
  · -- a 1-cell: the reference is the identity on its cone
    simp only [idTo, Nat.reduceEqDiff, ↓reduceDIte] at hG
    obtain rfl := Option.some.inj hG
    rw [nf_identity] at hnf
    exact absurd (zigzag_identity_inj hnf).symm (hN0 _ 0 cg G0 hco hdc _)
  · -- a 2-cell: the reference is its cone
    simp only [idTo, ↓reduceDIte] at hG
    obtain rfl := Option.some.inj hG
    exact absurd hnf.symm (hN0 _ 1 cg _ hco hdc _)
  · -- no reference side above dimension 2
    simp [idTo, Option.map] at hG

end Diagram.Typing
