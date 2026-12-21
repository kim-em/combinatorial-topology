module

public import Diagram.Typing.WhiskerOp

/-!
# Diagram.Typing.ConstDeg — constant lifts are degenerate

The `W` part of a whiskered diagram is `W` lifted constantly along the shape of the factor
(`constUp`): every slice at the first level is `W`, and every map there is the identity. It is
the target of a degeneracy out of the iterated identity on `W` (`degUp`, `degUp_deg`), so it is
typed when `W` is.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {B : Level}

theorem identity_ok {L : Level} {a : L.Obj} (ha : L.ObjOK a) : (Zigzag.identity a).OK where
  reg_ok _ := ha
  sing_ok j := j.elim0
  fwd_ok j := j.elim0
  bwd_ok j := j.elim0
  fwd_src j := j.elim0
  fwd_tgt j := j.elim0
  bwd_src j := j.elim0
  bwd_tgt j := j.elim0

/-- The iterated identity on `W`, at level `k + 1`. -/
def idUp (W : Zigzag B) : (k : Nat) → (B.iter (k + 1)).Obj
  | 0 => W
  | k + 1 => Zigzag.identity (idUp W k)

/-- `W` lifted constantly, at level `k + 1`. -/
def constUp (W : Zigzag B) : (k : Nat) → LOp (B.iter (k + 1))
  | 0 => opConst W
  | k + 1 => (constUp W k).zz

/-- The degeneracy from the iterated identity on `W` to its constant lift along `X`. -/
def degUp (W : Zigzag B) : (k : Nat) → (B.iter (k + 1)).Obj → (B.iter (k + 1)).Mor
  | 0 => fun _ => ZMap.id W
  | k + 1 => fun X => (⟨Zigzag.identity (idUp W k), liftZ (constUp W k) X, Fin.elim0,
      regDual Fin.elim0, Fin.elim0, fun i => degUp W k (X.reg i)⟩ : ZMap (B.iter (k + 1)))

theorem degUp_src (W : Zigzag B) : ∀ k X, (B.iter (k + 1)).src (degUp W k X) = idUp W k
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem degUp_tgt (W : Zigzag B) : ∀ k X, (B.iter (k + 1)).tgt (degUp W k X) = (constUp W k).o X
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem idUp_ok (hL : Lawful B) {W : Zigzag B} (hW : W.OK) : ∀ k, (B.iter (k + 1)).ObjOK (idUp W k)
  | 0 => hW
  | k + 1 => identity_ok (idUp_ok hL hW k)

/-- **The degeneracies are natural**: `δ_X ≫ const f = δ_Y`. -/
theorem degUp_comp (hL : Lawful B) {W : Zigzag B} (hW : W.OK) :
    ∀ k (f : (B.iter (k + 1)).Mor), (B.iter (k + 1)).MorOK f →
      (B.iter (k + 1)).comp (degUp W k ((B.iter (k + 1)).src f)) ((constUp W k).m f) =
        degUp W k ((B.iter (k + 1)).tgt f)
  | 0, _, _ => by
    show ZMap.comp (ZMap.id W) (ZMap.id W) = ZMap.id W
    exact hL.zz.id_comp (ZMap.id W) (hL.zz.id_ok W hW)
  | k + 1, f, hf => by
    have hf' : f.OK := hf
    show ZMap.comp (degUp W (k + 1) f.dom) (liftZM (constUp W k) f) = degUp W (k + 1) f.cod
    have hl : (degUp W (k + 1) f.dom).cod.len = (liftZM (constUp W k) f).dom.len := rfl
    rw [comp_eq _ _ hl]
    simp only [compOf, degUp]
    congr 1
    all_goals funext i
    all_goals first
    | exact i.elim0
    | have := degUp_comp hL hW k (f.regC i) (hf'.regC_ok i)
      refine (congrArg (fun x => (B.iter (k + 1)).comp (degUp W k x) _) ?_).trans
        (this.trans (congrArg (degUp W k) (hf'.regC_tgt i)))
      exact (hf'.regC_src i).symm

/-- Side conditions for the degeneracy: valid, with valid constant lift, all the way down. -/
def CV (W : Zigzag B) : (k : Nat) → (B.iter (k + 1)).Obj → Prop
  | 0 => fun _ => True
  | k + 1 => fun X => X.OK ∧ (liftZ (constUp W k) X).OK ∧ (∀ i, CV W k (X.reg i)) ∧
      (∀ j, CV W k (X.sing j))

/-- **The constant lift is degenerate.** -/
theorem degUp_deg (hL : Lawful B) {W : Zigzag B} (hW : W.OK) (O : NormOps B)
    (hD0 : ∀ x, B.ObjOK x → O.Deg (B.id x)) :
    ∀ k X, CV W k X → (O.iter (k + 1)).Deg (degUp W k X)
  | 0, _, _ => by
    show NormOps.DegZ O.Deg (ZMap.id W)
    exact { ok := hL.zz.id_ok W hW
            strict := fun _ _ h => h
            singC := fun j => hD0 _ (hW.sing_ok j)
            regC := fun i => hD0 _ (hW.reg_ok i)
            unhit := fun h hh => (hh h rfl).elim }
  | k + 1, X, hX => by
    obtain ⟨hXo, hCo, hR, hS⟩ := hX
    have hc : ∀ j, (B.iter (k + 1)).comp (degUp W k (X.reg j.castSucc))
        ((constUp W k).m (X.fwd j)) = degUp W k (X.sing j) := fun j => by
      have := degUp_comp hL hW k (X.fwd j) (hXo.fwd_ok j)
      rw [hXo.fwd_src, hXo.fwd_tgt] at this; exact this
    have hc' : ∀ j, (B.iter (k + 1)).comp (degUp W k (X.reg j.succ))
        ((constUp W k).m (X.bwd j)) = degUp W k (X.sing j) := fun j => by
      have := degUp_comp hL hW k (X.bwd j) (hXo.bwd_ok j)
      rw [hXo.bwd_src, hXo.bwd_tgt] at this; exact this
    have hok : ZMap.OK (degUp W (k + 1) X) :=
      { dom_ok := identity_ok (idUp_ok hL hW k)
        cod_ok := hCo
        mono := fun a => a.elim0
        reg_eq := rfl
        singC_ok := fun j => j.elim0
        regC_ok := fun i => (degUp_deg hL hW O hD0 k (X.reg i) (hR i)).ok
        singC_src := fun j => j.elim0
        singC_tgt := fun j => j.elim0
        regC_src := fun i => degUp_src W k _
        regC_tgt := fun i => degUp_tgt W k _
        left := fun _ j => j.elim0
        right := fun _ j => j.elim0
        inner := fun j => j.elim0
        empty := fun i _ => (hc i).trans (hc' i).symm }
    exact { ok := hok
            strict := fun a => a.elim0
            singC := fun j => j.elim0
            regC := fun i => degUp_deg hL hW O hD0 k (X.reg i) (hR i)
            unhit := fun h _ => by
              show (O.iter (k + 1)).Deg ((B.iter (k + 1)).comp (degUp W k (X.reg h.castSucc))
                ((constUp W k).m (X.fwd h)))
              have := degUp_deg hL hW O hD0 k (X.sing h) (hS h)
              rwa [← hc h] at this }

end Diagram.Typing
