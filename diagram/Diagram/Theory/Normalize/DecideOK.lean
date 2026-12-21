module

public import Diagram.Theory.Normalize.DenseNF

/-!
# Diagram.Theory.Normalize.DecideOK — kernel-decidable validity

Validity of zigzags (`Zigzag.OK`) and dense zigzag maps (`ZMap.OK`) is decidable when
equality of objects and morphisms and validity of the level are.  The instances unfold
to bounded quantifiers over `Fin`, so `decide +kernel` checks validity of concrete
diagrams at any height (`Level.zz`, `Level.ofPreorder`).
-/

@[expose] public section

namespace Diagram.Theory.Shape

variable {L : Level}

/-- `Zigzag.OK` as bounded quantifiers. -/
abbrev Zigzag.OKP (X : Zigzag L) : Prop :=
  (∀ i, L.ObjOK (X.reg i)) ∧ (∀ i, L.ObjOK (X.sing i)) ∧ (∀ i, L.MorOK (X.fwd i)) ∧
    (∀ i, L.MorOK (X.bwd i)) ∧ (∀ i, L.src (X.fwd i) = X.reg i.castSucc) ∧
    (∀ i, L.tgt (X.fwd i) = X.sing i) ∧ (∀ i, L.src (X.bwd i) = X.reg i.succ) ∧
    ∀ i, L.tgt (X.bwd i) = X.sing i

theorem Zigzag.ok_iff (X : Zigzag L) : X.OK ↔ X.OKP :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- `ZMap.OK` as bounded quantifiers. -/
abbrev ZMap.OKP (f : ZMap L) : Prop :=
  f.dom.OK ∧ f.cod.OK ∧ (∀ a b : Fin f.dom.len, a ≤ b → f.sing a ≤ f.sing b) ∧
    (∀ i, f.reg i = regDual f.sing i) ∧ (∀ j, L.MorOK (f.singC j)) ∧
    (∀ i, L.MorOK (f.regC i)) ∧ (∀ j, L.src (f.singC j) = f.dom.sing j) ∧
    (∀ j, L.tgt (f.singC j) = f.cod.sing (f.sing j)) ∧
    (∀ i, L.src (f.regC i) = f.dom.reg (f.reg i)) ∧ (∀ i, L.tgt (f.regC i) = f.cod.reg i) ∧
    (∀ (i : Fin f.cod.len) (j : Fin f.dom.len), f.reg i.castSucc = j.castSucc →
      f.sing j = i → L.comp (f.dom.fwd j) (f.singC j) = L.comp (f.regC i.castSucc) (f.cod.fwd i)) ∧
    (∀ (i : Fin f.cod.len) (j : Fin f.dom.len), f.reg i.succ = j.succ →
      f.sing j = i → L.comp (f.dom.bwd j) (f.singC j) = L.comp (f.regC i.succ) (f.cod.bwd i)) ∧
    (∀ j j' : Fin f.dom.len, j'.val = j.val + 1 → f.sing j = f.sing j' →
      L.comp (f.dom.bwd j) (f.singC j) = L.comp (f.dom.fwd j') (f.singC j')) ∧
    ∀ i : Fin f.cod.len, f.reg i.castSucc = f.reg i.succ →
      L.comp (f.regC i.castSucc) (f.cod.fwd i) = L.comp (f.regC i.succ) (f.cod.bwd i)

theorem ZMap.ok_iff (f : ZMap L) : f.OK ↔ f.OKP :=
  ⟨fun h => ⟨h.dom_ok, h.cod_ok, fun _ _ hab => h.mono hab, fun i => congrFun h.reg_eq i,
      h.singC_ok, h.regC_ok, h.singC_src, h.singC_tgt, h.regC_src, h.regC_tgt, h.left, h.right,
      h.inner, h.empty⟩,
    fun ⟨a, b, c, d, e, f', g, h, i, j, k, l, m, n⟩ =>
      ⟨a, b, fun _ _ hab => c _ _ hab, funext d, e, f', g, h, i, j, k, l, m, n⟩⟩

variable [DecidableEq L.Obj] [DecidableEq L.Mor] [DecidablePred L.ObjOK] [DecidablePred L.MorOK]

instance Zigzag.decOK (X : Zigzag L) : Decidable X.OK :=
  decidable_of_iff _ (Zigzag.ok_iff X).symm

instance ZMap.decOK (f : ZMap L) : Decidable f.OK :=
  decidable_of_iff _ (ZMap.ok_iff f).symm

instance : DecidablePred (Level.zz L).ObjOK := fun X => Zigzag.decOK (L := L) X
instance : DecidablePred (Level.zz L).MorOK := fun f => ZMap.decOK (L := L) f

instance (P : Type) [Preorder P] : DecidablePred (Level.ofPreorder P).ObjOK :=
  fun _ => inferInstanceAs (Decidable True)
instance (P : Type) [Preorder P] [DecidableRel (α := P) (· ≤ ·)] :
    DecidablePred (Level.ofPreorder P).MorOK :=
  fun f => inferInstanceAs (Decidable (f.1 ≤ f.2))

end Diagram.Theory.Shape
