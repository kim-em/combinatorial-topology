module

public import Diagram.Typing.WhiskerOpE
public import Diagram.Typing.WhiskerL

/-!
# Diagram.Typing.WhiskerAt — whiskering along the `m`-boundary, dense

Whiskering an `n`-diagram by an `(m+1)`-diagram `W` along the `m`-boundary is `opL W`
(or `opR W`) over the level `LL m`, at level `m + 1`, lifted slice by slice to every level above
(`upOp`). Its parts are the full windows of the factor and of `W` (`partLE_X`, `partLE_W`, with
the identity embeddings `idE` of `LL m`), lifted in the same way. The `W` part restricts to `W`
lifted constantly (`constK`), which is the target of a degeneracy out of the iterated identity
on `W` (`degK_deg`). So whiskering by a valid typed `W` preserves and reflects local typing
(`localTypedD_whiskerL_at`, `localTypedD_whiskerR_at`).

Levels are indexed by `m + 1 + k`, so `L.iter (m + 1 + (k + 1))` is `(L.iter (m + 1 + k)).zz`
by definition, and the towers by the absolute level `n`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Lifting from level `m + 1` -/

section Up

variable {L : Level} (m : Nat)

/-- An operation at level `m + 1`, lifted slice by slice to every level above. -/
def upOp (G : LOp (L.iter (m + 1))) : (n : Nat) → LOp (L.iter n)
  | 0 => opId _
  | n + 1 => if h : n = m then h ▸ G else (upOp G n).zz

/-- Side conditions at level `m + 1`, lifted. -/
def upV (G : LOp (L.iter (m + 1)))
    (V : ((L.iter (m + 1)).Obj → Prop) × ((L.iter (m + 1)).Mor → Prop)) :
    (n : Nat) → ((L.iter n).Obj → Prop) × ((L.iter n).Mor → Prop)
  | 0 => (fun _ => True, fun _ => True)
  | n + 1 => if h : n = m then h ▸ V else
      (VOz (upOp m G n) (upV G V n).1 (upV G V n).2, VMz (upOp m G n) (upV G V n).1 (upV G V n).2)

/-- Part embeddings at level `m + 1`, lifted. -/
def upE (e : (L.iter (m + 1)).Obj → Emb) : (n : Nat) → (L.iter n).Obj → Emb
  | 0 => fun _ => .pt
  | n + 1 => if h : n = m then h ▸ e else peZ (upE e n)

theorem upOp_base (G : LOp (L.iter (m + 1))) : upOp m G (m + 1) = G := by simp [upOp]

theorem upOp_succ (G : LOp (L.iter (m + 1))) {n : Nat} (hn : m + 1 ≤ n) :
    upOp m G (n + 1) = (upOp m G n).zz := by
  simp [upOp, show n ≠ m by omega]; rfl

theorem upV_base (G : LOp (L.iter (m + 1))) (V) : upV m G V (m + 1) = V := by simp [upV]

theorem upV_succ (G : LOp (L.iter (m + 1))) (V) {n : Nat} (hn : m + 1 ≤ n) :
    upV m G V (n + 1) =
      (VOz (upOp m G n) (upV m G V n).1 (upV m G V n).2,
        VMz (upOp m G n) (upV m G V n).1 (upV m G V n).2) := by
  simp [upV, show n ≠ m by omega]; rfl

theorem upE_base (e : (L.iter (m + 1)).Obj → Emb) : upE m e (m + 1) = e := by simp [upE]

theorem upE_succ (e : (L.iter (m + 1)).Obj → Emb) {n : Nat} (hn : m + 1 ≤ n) :
    upE m e (n + 1) = peZ (upE m e n) := by
  simp [upE, show n ≠ m by omega]; rfl

theorem upOp_id : ∀ n, upOp m (opId (L.iter (m + 1))) n = opId (L.iter n)
  | 0 => rfl
  | n + 1 => by
    by_cases h : n = m
    · subst h; exact upOp_base n _
    · simp only [upOp, h, ↓reduceDIte, upOp_id n]; rfl

/-- The tower of a lifted operation. -/
def upTower (G : LOp (L.iter (m + 1)))
    (V : ((L.iter (m + 1)).Obj → Prop) × ((L.iter (m + 1)).Mor → Prop)) : Tower L (m + 1) where
  F := upOp m G
  VO n := (upV m G V n).1
  VM n := (upV m G V n).2
  hF _ hn := upOp_succ m G hn
  hVO _ hn := by rw [upV_succ m G V hn]
  hVM _ hn := by rw [upV_succ m G V hn]

/-- A part of a lifted operation. -/
def upPart (G : LOp (L.iter (m + 1))) (V) (R : LOp (L.iter (m + 1)))
    (e : (L.iter (m + 1)).Obj → Emb) : TPart (upTower m G V) where
  R := upOp m R
  pe := upE m e
  hR _ hn := upOp_succ m R hn
  hpe _ hn := upE_succ m e hn

theorem upPart_base (G : LOp (L.iter (m + 1))) (V) (R : LOp (L.iter (m + 1)))
    (e : (L.iter (m + 1)).Obj → Emb)
    (hp : PartOK (NbOps.iter L (m + 1)) (PtOps.iter L (m + 1)) G R e V.1 V.2) :
    PartOK (NbOps.iter L (m + 1)) (PtOps.iter L (m + 1)) ((upTower m G V).F (m + 1))
      ((upPart m G V R e).R (m + 1)) ((upPart m G V R e).pe (m + 1))
      ((upTower m G V).VO (m + 1)) ((upTower m G V).VM (m + 1)) := by
  show PartOK _ _ (upOp m G (m + 1)) (upOp m R (m + 1)) (upE m e (m + 1))
    (upV m G V (m + 1)).1 (upV m G V (m + 1)).2
  rw [upOp_base, upOp_base, upE_base, upV_base]
  exact hp

end Up

/-! ## Constant lifts above level `m + 1` are degenerate -/

section Const

variable {L : Level} (m : Nat)

/-- The iterated identity on `W`, at level `k + 1`. -/
def idK (W : Zigzag (L.iter m)) : (k : Nat) → (L.iter (m + k + 1)).Obj
  | 0 => W
  | k + 1 => Zigzag.identity (idK W k)

/-- `W` lifted constantly, at level `k + 1`. -/
def constK (W : Zigzag (L.iter m)) : (k : Nat) → LOp (L.iter (m + k + 1))
  | 0 => opConst W
  | k + 1 => (constK W k).zz

/-- The degeneracy from the iterated identity on `W` to its constant lift along `X`. -/
def degK (W : Zigzag (L.iter m)) : (k : Nat) → (L.iter (m + k + 1)).Obj → (L.iter (m + k + 1)).Mor
  | 0 => fun _ => ZMap.id W
  | k + 1 => fun X => (⟨Zigzag.identity (idK m W k), liftZ (constK m W k) X, Fin.elim0,
      regDual Fin.elim0, Fin.elim0, fun i => degK W k (X.reg i)⟩ : ZMap (L.iter (m + k + 1)))

theorem degK_src (W : Zigzag (L.iter m)) : ∀ k X, (L.iter (m + k + 1)).src (degK m W k X) = idK m W k
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem degK_tgt (W : Zigzag (L.iter m)) : ∀ k X, (L.iter (m + k + 1)).tgt (degK m W k X) = (constK m W k).o X
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem idK_ok (hL : Lawful (L.iter m)) {W : Zigzag (L.iter m)} (hW : W.OK) : ∀ k, (L.iter (m + k + 1)).ObjOK (idK m W k)
  | 0 => hW
  | k + 1 => identity_ok (idK_ok hL hW k)

/-- **The degeneracies are natural**: `δ_X ≫ const f = δ_Y`. -/
theorem degK_comp (hL : Lawful (L.iter m)) {W : Zigzag (L.iter m)} (hW : W.OK) :
    ∀ k (f : (L.iter (m + k + 1)).Mor), (L.iter (m + k + 1)).MorOK f →
      (L.iter (m + k + 1)).comp (degK m W k ((L.iter (m + k + 1)).src f)) ((constK m W k).m f) =
        degK m W k ((L.iter (m + k + 1)).tgt f)
  | 0, _, _ => by
    show ZMap.comp (ZMap.id W) (ZMap.id W) = ZMap.id W
    exact hL.zz.id_comp (ZMap.id W) (hL.zz.id_ok W hW)
  | k + 1, f, hf => by
    have hf' : f.OK := hf
    show ZMap.comp (degK m W (k + 1) f.dom) (liftZM (constK m W k) f) = degK m W (k + 1) f.cod
    have hl : (degK m W (k + 1) f.dom).cod.len = (liftZM (constK m W k) f).dom.len := rfl
    rw [comp_eq _ _ hl]
    simp only [compOf, degK]
    congr 1
    all_goals funext i
    all_goals first
    | exact i.elim0
    | have := degK_comp hL hW k (f.regC i) (hf'.regC_ok i)
      refine (congrArg (fun x => (L.iter (m + k + 1)).comp (degK m W k x) _) ?_).trans
        (this.trans (congrArg (degK m W k) (hf'.regC_tgt i)))
      exact (hf'.regC_src i).symm

/-- Side conditions for the degeneracy: valid, with valid constant lift, all the way down. -/
def CVK (W : Zigzag (L.iter m)) : (k : Nat) → (L.iter (m + k + 1)).Obj → Prop
  | 0 => fun _ => True
  | k + 1 => fun X => X.OK ∧ (liftZ (constK m W k) X).OK ∧ (∀ i, CVK W k (X.reg i)) ∧
      (∀ j, CVK W k (X.sing j))

/-- **The constant lift is degenerate.** -/
theorem degK_deg (hL : Lawful (L.iter m)) {W : Zigzag (L.iter m)} (hW : W.OK) (O : NormOps L)
    (hD0 : ∀ x, (L.iter m).ObjOK x → (O.iter m).Deg ((L.iter m).id x)) :
    ∀ k X, CVK m W k X → (O.iter (m + k + 1)).Deg (degK m W k X)
  | 0, _, _ => by
    show NormOps.DegZ (O.iter m).Deg (ZMap.id W)
    exact { ok := hL.zz.id_ok W hW
            strict := fun _ _ h => h
            singC := fun j => hD0 _ (hW.sing_ok j)
            regC := fun i => hD0 _ (hW.reg_ok i)
            unhit := fun h hh => (hh h rfl).elim }
  | k + 1, X, hX => by
    obtain ⟨hXo, hCo, hR, hS⟩ := hX
    have hc : ∀ j, (L.iter (m + k + 1)).comp (degK m W k (X.reg j.castSucc))
        ((constK m W k).m (X.fwd j)) = degK m W k (X.sing j) := fun j => by
      have := degK_comp m hL hW k (X.fwd j) (hXo.fwd_ok j)
      have h1 : (L.iter (m + k + 1)).src (X.fwd j) = X.reg j.castSucc := hXo.fwd_src j
      have h2 : (L.iter (m + k + 1)).tgt (X.fwd j) = X.sing j := hXo.fwd_tgt j
      rw [h1, h2] at this; exact this
    have hc' : ∀ j, (L.iter (m + k + 1)).comp (degK m W k (X.reg j.succ))
        ((constK m W k).m (X.bwd j)) = degK m W k (X.sing j) := fun j => by
      have := degK_comp m hL hW k (X.bwd j) (hXo.bwd_ok j)
      have h1 : (L.iter (m + k + 1)).src (X.bwd j) = X.reg j.succ := hXo.bwd_src j
      have h2 : (L.iter (m + k + 1)).tgt (X.bwd j) = X.sing j := hXo.bwd_tgt j
      rw [h1, h2] at this; exact this
    have hok : ZMap.OK (degK m W (k + 1) X) :=
      { dom_ok := identity_ok (idK_ok m hL hW k)
        cod_ok := hCo
        mono := fun a => a.elim0
        reg_eq := rfl
        singC_ok := fun j => j.elim0
        regC_ok := fun i => (degK_deg hL hW O hD0 k (X.reg i) (hR i)).ok
        singC_src := fun j => j.elim0
        singC_tgt := fun j => j.elim0
        regC_src := fun i => degK_src m W k _
        regC_tgt := fun i => degK_tgt m W k _
        left := fun _ j => j.elim0
        right := fun _ j => j.elim0
        inner := fun j => j.elim0
        empty := fun i _ => (hc i).trans (hc' i).symm }
    exact { ok := hok
            strict := fun a => a.elim0
            singC := fun j => j.elim0
            regC := fun i => degK_deg hL hW O hD0 k (X.reg i) (hR i)
            unhit := fun h _ => by
              show (O.iter (m + k + 1)).Deg ((L.iter (m + k + 1)).comp (degK m W k (X.reg h.castSucc))
                ((constK m W k).m (X.fwd h)))
              have := degK_deg hL hW O hD0 k (X.sing h) (hS h)
              rwa [← hc h] at this }


theorem upOp_const (W : Zigzag (L.iter m)) : ∀ k, upOp m (opConst W) (m + k + 1) = constK m W k
  | 0 => upOp_base m _
  | k + 1 => by
    have h := upOp_succ m (opConst W) (n := m + k + 1) (by omega)
    rw [upOp_const W k] at h
    exact h

end Const

/-! ## The side conditions of the degeneracy -/

theorem cvK_of_up {L : Level} (hl : Lawful L) (m : Nat) (W : Zigzag (L.iter m))
    (G : LOp (L.iter (m + 1))) (V : ((L.iter (m + 1)).Obj → Prop) × ((L.iter (m + 1)).Mor → Prop))
    (eW : (L.iter (m + 1)).Obj → Emb)
    (hp : PartOK (NbOps.iter L (m + 1)) (PtOps.iter L (m + 1)) G (opConst W) eW V.1 V.2) :
    ∀ k X, (upV m G V (m + k + 1)).1 X → CVK m W k X
  | 0, _, _ => trivial
  | k + 1, X, hX => by
    have hT := (upPart m G V (opConst W) eW).ok hl (upPart_base m G V _ eW hp)
      (m + (k + 1) + 1) (by omega)
    have hX' := hX
    change (upV m G V ((m + k + 1) + 1)).1 X at hX'
    rw [upV_succ m G V (by omega)] at hX'
    obtain ⟨hXo, -, hR, hS, -, -⟩ := hX'
    refine ⟨hXo, ?_, fun i => cvK_of_up hl m W G V eW hp k _ (hR i),
      fun j => cvK_of_up hl m W G V eW hp k _ (hS j)⟩
    have hv := (PbBnd.iter hl (m + (k + 1) + 1)).RV _ _ _ (hT.okO X hX) (hT.good X hX)
      (hT.res X hX)
    have e := upOp_const m W (k + 1)
    simp only [upTower, upPart] at hv
    rw [e] at hv
    exact hv

/-! ## Local typing of whiskered diagrams -/

section Typed

variable {Q : CheckedPres}

theorem localTypedD_idK (m : Nat) {W : Zigzag (LL Q.sig m)} (hWt : LocalTypedD Q (m + 1) W) :
    ∀ k, LocalTypedD Q (m + k + 1) (idK m W k)
  | 0 => hWt
  | k + 1 => localTypedD_identity (localTypedD_idK m hWt k)

/-- **Typing of a lifted operation, read off its parts.** -/
theorem localTypedD_up (hL : LabelLawful Q.sig) (m : Nat) (G : LOp (LL Q.sig (m + 1)))
    (V : ((LL Q.sig (m + 1)).Obj → Prop) × ((LL Q.sig (m + 1)).Mor → Prop))
    {ι : Type} [Nonempty ι] (R : ι → LOp (LL Q.sig (m + 1))) (e : ι → (LL Q.sig (m + 1)).Obj → Emb)
    (hp : ∀ i, PartOK (NbOps.iter (labLevel Q.sig) (m + 1)) (PtOps.iter (labLevel Q.sig) (m + 1))
      G (R i) (e i) V.1 V.2)
    (hc : ∀ X, V.1 X → ∀ p, (PtOps.iter (labLevel Q.sig) (m + 1)).le (G.o X) p p →
      ∃ i, inImg p (e i X))
    (n : Nat) (hn : m + 1 ≤ n) {X : (LL Q.sig n).Obj} (hX : (upV m G V n).1 X) :
    LocalTypedD Q n ((upOp m G n).o X) ↔ ∀ i, LocalTypedD Q n ((upOp m (R i) n).o X) :=
  localTypedD_parts hL (upTower m G V) (fun i => upPart m G V (R i) (e i))
    (fun i => upPart_base m G V (R i) (e i) (hp i))
    (fun X hX p hp => by
      change (upV m G V (m + 1)).1 X at hX
      change (PtOps.iter (labLevel Q.sig) (m + 1)).le ((upOp m G (m + 1)).o X) p p at hp
      change ∃ i, inImg p (upE m (e i) (m + 1) X)
      rw [upV_base] at hX
      rw [upOp_base] at hp
      simp only [upE_base]
      exact hc X hX p hp)
    n hn hX

/-- **Whiskering in a context, dense**: an operation with a factor part (restricting to the
factor) and a `W` part (restricting to `W`, constantly) preserves and reflects local typing,
when `W` is valid and typed. -/
theorem localTypedD_whisker_gen (hL : LabelLawful Q.sig) (m : Nat) {W : Zigzag (LL Q.sig m)}
    (hW : W.OK) (hWt : LocalTypedD Q (m + 1) W) (G : LOp (LL Q.sig (m + 1)))
    (V : ((LL Q.sig (m + 1)).Obj → Prop) × ((LL Q.sig (m + 1)).Mor → Prop))
    (eX eW : (LL Q.sig (m + 1)).Obj → Emb)
    (hpX : PartOK (NbOps.iter (labLevel Q.sig) (m + 1)) (PtOps.iter (labLevel Q.sig) (m + 1))
      G (opId _) eX V.1 V.2)
    (hpW : PartOK (NbOps.iter (labLevel Q.sig) (m + 1)) (PtOps.iter (labLevel Q.sig) (m + 1))
      G (opConst W) eW V.1 V.2)
    (hc : ∀ X, V.1 X → ∀ p, (PtOps.iter (labLevel Q.sig) (m + 1)).le (G.o X) p p →
      ∃ b : Bool, inImg p (if b then eX X else eW X))
    (n : Nat) (hn : m + 1 ≤ n) {X : (LL Q.sig n).Obj} (hX : (upV m G V n).1 X) :
    LocalTypedD Q n ((upOp m G n).o X) ↔ LocalTypedD Q n X := by
  have hl := lawful_labLevel hL
  have h := localTypedD_up hL m G V (fun b : Bool => if b then opId _ else opConst W)
    (fun b : Bool => if b then eX else eW) (fun b => by cases b; exact hpW; exact hpX)
    (fun X hX p hp => by
      obtain ⟨b, hb⟩ := hc X hX p hp
      exact ⟨b, by cases b <;> exact hb⟩) n hn hX
  rw [Bool.forall_bool] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [upOp_id] at h
  refine h.trans ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
  rw [upOp_const] at h ⊢
  have hd := localTypedD_deg Q hL (m + k + 1)
    (degK_deg m (hl.iter m) hW (labOps Q.sig) (fun x hx => (labOps_correct hL m).deg_id x hx) k X
      (cvK_of_up hl m W G V eW hpW k X hX))
  rw [degK_tgt, degK_src] at hd
  exact and_iff_right (hd.2 (localTypedD_idK m hWt k))

/-- **Left whiskering along the `m`-boundary, dense.** -/
theorem localTypedD_whiskerL_at (hL : LabelLawful Q.sig) (m : Nat) {W : Zigzag (LL Q.sig m)}
    (hW : W.OK) (hWt : LocalTypedD Q (m + 1) W) (n : Nat) (hn : m + 1 ≤ n)
    {X : (LL Q.sig n).Obj} (hX : (upV m (opL W) (VOL W, VML W) n).1 X) :
    LocalTypedD Q n ((upOp m (opL W) n).o X) ↔ LocalTypedD Q n X := by
  have hl := lawful_labLevel hL
  exact localTypedD_whisker_gen hL m hW hWt (opL W) (VOL W, VML W)
    (fun X => fullE (idE _ m) (zappend W X) W.len (W.len + X.len))
    (fun X => fullE (idE _ m) (zappend W X) 0 W.len)
    (partLE_X (NbBnd.iter _ m) (idOK_iter hl m) (PtBnd.iter _ m) (PbBnd.iter hl m) (hl.iter m) W)
    (partLE_W (NbBnd.iter _ m) (idOK_iter hl m) (PtBnd.iter _ m) (PbBnd.iter hl m) (hl.iter m) W)
    (fun X hX p hp => coverLE (idOK_iter hl m) W hX p hp) n hn hX

/-- **Right whiskering along the `m`-boundary, dense.** -/
theorem localTypedD_whiskerR_at (hL : LabelLawful Q.sig) (m : Nat) {W : Zigzag (LL Q.sig m)}
    (hW : W.OK) (hWt : LocalTypedD Q (m + 1) W) (n : Nat) (hn : m + 1 ≤ n)
    {X : (LL Q.sig n).Obj} (hX : (upV m (opR W) (VOR W, VMR W) n).1 X) :
    LocalTypedD Q n ((upOp m (opR W) n).o X) ↔ LocalTypedD Q n X := by
  have hl := lawful_labLevel hL
  exact localTypedD_whisker_gen hL m hW hWt (opR W) (VOR W, VMR W)
    (fun X => fullE (idE _ m) (zappend X W) 0 X.len)
    (fun X => fullE (idE _ m) (zappend X W) X.len (X.len + W.len))
    (partRE_X (NbBnd.iter _ m) (idOK_iter hl m) (PtBnd.iter _ m) (PbBnd.iter hl m) (hl.iter m) W)
    (partRE_W (NbBnd.iter _ m) (idOK_iter hl m) (PtBnd.iter _ m) (PbBnd.iter hl m) (hl.iter m) W)
    (fun X hX p hp => coverRE (idOK_iter hl m) W hX p hp) n hn hX

end Typed

end Diagram.Typing
