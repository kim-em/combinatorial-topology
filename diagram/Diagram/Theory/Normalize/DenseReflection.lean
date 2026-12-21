module

public import Diagram.Theory.Normalize.DenseNF
public import Diagram.Theory.Normalize.Canonical
public import Diagram.Theory.Reflection

/-!
# Diagram.Theory.Normalize.DenseReflection — terminality of the dense normal form

The dense analogue of `TowerReflection`.  A **dense tower coarsening** (`DenseC D hD`)
of a dense 2-diagram is a pin-respecting coarsening `top` of the top bundle over the
fixed base, followed by a labelled coarsening `base` of the base interval
reclassified by it (`reclassD top`, labels in `Level.zz L` with components).  The
preorder is "retains less at both levels", as for `TowerC`.

* `normalizeD_le`: every pin-respecting top coarsening retains the stage-1 family.
* `CompatTop D hD` is the dense compatibility Lemma 2.42: a base singular that is
  trivially labelled by *some* pin-respecting top coarsening is trivially labelled
  by the stage-1 normal form.
* `denseGI hC : GaloisInsertion (densePhi hC) denseLam` (Prop. 2.44) under `hC`.
* **`isTop_nfFullC_iff`**: `nfFull` (as the dense tower coarsening
  `nfFullC = ⟨normalizeD, stage2⟩`) is terminal **iff** `CompatTop` holds, and
  **`exists_isTop_iff_compat`**: a terminal dense tower coarsening exists at all
  iff `CompatTop` holds.
* **Compatibility fails for the pinned encoding** (`Example`): over the one-object level with
  morphisms `Bool` under `xor`, the valid dense 2-diagram `Example.D`
  (`Example.D_ok`) with all fibres the weak unit, all legs identities except
  `fwd₁`, which has the non-identity component `true`.  The pin at `r₁` forces
  `s₀` (through `bwd₀`) but not `r₀`, so stage 1 deletes the singular of `r₀` and
  keeps the base singular `0`.  The coarsening that keeps every top singular
  makes base singular `0` trivial, so it can be deleted.  Hence
  `Example.no_isTop`: **no terminal pin-respecting dense tower coarsening exists**,
  in particular `nfFull` is not one.  The obstruction is the pin itself: the level
  is lawful, and over a lawful level the deleted component is determined by the
  laws, so the pin is spurious.  `Diagram.Theory.Normalize.DenseLawful` drops the
  pins and proves the lawful normal form terminal (`Dense.nfFullLC_isTop`); on this
  example see `Tests.Normalize.DenseLawful`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

variable {L : Level}

namespace Dense

/-! ## Reclassification by an arbitrary top coarsening -/

section
variable {D : D2 L} {hD : Typed D}

/-- The coarse fibre of a top coarsening. -/
def czOf (c : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X) (p : Pos D.len) : Zigzag L :=
  (c.fib p).tgt.toZigzag

/-- The coarse leg of a top coarsening (as `coarseMap`, for any `c`). -/
def coarseMapOf (c : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X) (a : Fin (2 * D.len)) :
    ZMap L where
  dom := czOf c (arrSrc a)
  cod := czOf c (arrTgt a)
  sing := c.coarseSing a
  reg := regDual (c.coarseSing a)
  singC j' := (arrMap D a).singC
    (Fin.cast (congrArg Zigzag.len (arrMap_dom hD a)).symm (c.back _ j'))
  regC i' := (arrMap D a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hD a)).symm
    ⟨(sec (c.fib (arrTgt a)).map (rPos i')).val / 2, by
      have := (sec (c.fib (arrTgt a)).map (rPos i')).isLt
      have e : (toTower2 D hD).bundle.len (arrTgt a) = (fib D (arrTgt a)).len := rfl
      omega⟩)

/-- The coarsened dense 2-diagram of a top coarsening. -/
def nfOf (c : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X) : D2 L where
  len := D.len
  reg i := czOf c (rPos i)
  sing i := czOf c (sPos i)
  fwd i := coarseMapOf c ⟨2 * i.val, by omega⟩
  bwd i := coarseMapOf c ⟨2 * i.val + 1, by omega⟩

/-- **Reclassification** of the base by a top coarsening, labels in `Level.zz L`. -/
def reclassD (c : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X) : LInt (Level.zz L) D.len :=
  ofZigzag (nfOf c)

end

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

theorem nfOf_normalizeD (D : D2 L) (hD : Typed D) : nfOf (normalizeD D hD) = nfD D hD := rfl

theorem reclassD_normalizeD (D : D2 L) (hD : Typed D) : reclassD (normalizeD D hD) = base D hD := rfl

/-- Pin-respecting top coarsenings. -/
def Respects {D : D2 L} {hD : Typed D} (c : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X) :
    Prop :=
  ∀ p j, pin D p j.val = true → c.ret p j = true

/-- Every pin-respecting top coarsening retains the stage-1 family. -/
theorem normalizeD_le {D : D2 L} {hD : Typed D} {r : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X}
    (hr : Respects r) (p : Pos D.len) (j : Fin ((toTower2 D hD).bundle.len p))
    (h : (normalizeD D hD).ret p j = true) : r.ret p j = true := by
  have h := (congrFun (congrFun (ret_normalizeD D hD) p) j).symm.trans h
  refine OBundle.closureFam_least _ _ r.ret r.closed (fun p j hj => ?_) p j h
  rcases (nonTriv_pinned D hD p j).mp hj with h1 | h1
  · exact (r.fib p).nonTriv_le j h1
  · exact hr p j h1

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
/-- A singular deleted by a labelled coarsening is trivially labelled. -/
theorem triv_of_del {M : Level} {k : ℕ} {Y : LInt M k} (e : LCoarsening Y) {J : Fin k}
    (hJ : ret e.map J = false) : Y.Triv J := by
  have := triv_pull e.isCoarsening e.tgt hJ
  rwa [e.pull_eq] at this

/-! ## Dense tower coarsenings -/

variable (D : D2 L) (hD : Typed D)

/-- A **dense tower coarsening**: a pin-respecting coarsening of the top bundle over
the fixed base, then a labelled coarsening of the base reclassified by it. -/
structure DenseC where
  top : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X
  pins : Respects top
  base : LCoarsening (reclassD top)

/-- `R ≤ R'` iff `R'` retains less at both levels. -/
instance : Preorder (DenseC D hD) where
  le R R' := (∀ p j, R'.top.ret p j = true → R.top.ret p j = true) ∧
    (∀ i, ret R'.base.map i = true → ret R.base.map i = true)
  le_refl _ := ⟨fun _ _ h => h, fun _ h => h⟩
  le_trans _ _ _ h h' := ⟨fun p j x => h.1 p j (h'.1 p j x), fun i x => h.2 i (h'.2 i x)⟩

/-- The full normal form as a dense tower coarsening. -/
def nfFullC : DenseC D hD := ⟨normalizeD D hD, fun p j h => normalizeD_pins D hD p j h, stage2 D hD⟩

/-- **Lower coarsenings**: of the base labelled by the stage-1 classifier. -/
structure DLower where
  c : LCoarsening (base D hD)

instance : PartialOrder (DLower D hD) where
  le J J' := ∀ i, ret J'.c.map i = true → ret J.c.map i = true
  le_refl _ _ h := h
  le_trans _ _ _ h h' i x := h i (h' i x)
  le_antisymm J J' h h' := by
    obtain ⟨c⟩ := J
    obtain ⟨c'⟩ := J'
    congr 1
    apply LCoarsening.eq_of_ret
    funext i
    exact Bool.eq_iff_iff.mpr ⟨h' i, h i⟩

/-- **Dense compatibility (Lemma 2.42)**: a base singular trivially labelled by some
pin-respecting top coarsening is trivially labelled by the stage-1 normal form. -/
def CompatTop : Prop :=
  ∀ (r : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X), Respects r →
    ∀ J, (reclassD r).Triv J → (base D hD).Triv J

variable {D hD}

/-- `Φ`: the base part, transported to the stage-1 classifier. -/
def densePhi (hC : CompatTop D hD) (R : DenseC D hD) : DLower D hD :=
  ⟨LCoarsening.ofFamily (base D hD) (ret R.base.map) fun i h => by
    by_contra hr
    simp only [Bool.not_eq_true] at hr
    exact (nonTriv_eq_true.mp h) (hC R.top R.pins i (triv_of_del R.base hr))⟩

/-- `Λ`: stage 1 on top. -/
def denseLam (J : DLower D hD) : DenseC D hD :=
  ⟨normalizeD D hD, fun p j h => normalizeD_pins D hD p j h, J.c⟩

theorem ret_densePhi (hC : CompatTop D hD) (R : DenseC D hD) :
    ret (densePhi hC R).c.map = ret R.base.map := ret_ofBits _

/-- **Prop. 2.44, dense**: under compatibility, `Φ ⊣ Λ` with `Φ ∘ Λ = id`. -/
def denseGI (hC : CompatTop D hD) : GaloisInsertion (densePhi hC) denseLam :=
  GaloisConnection.toGaloisInsertion
    (fun R J => ⟨fun h => ⟨fun p j x => normalizeD_le R.pins p j x, fun i x => by
        have := h i x; rwa [ret_densePhi] at this⟩,
      fun h i x => by rw [ret_densePhi]; exact h.2 i x⟩)
    (fun J i x => by rw [ret_densePhi] at x; exact x)

/-- **Thm. 2.45, dense**: under compatibility, a dense tower coarsening is terminal
iff its base part is terminal and its top is stage 1. -/
theorem denseC_isTop_iff (hC : CompatTop D hD) (R : DenseC D hD) :
    IsTop R ↔ IsTop (densePhi hC R) ∧ denseLam (densePhi hC R) ≤ R :=
  Reflection.isTop_iff (denseGI hC)

theorem stage2_isTop_lower : IsTop (⟨stage2 D hD⟩ : DLower D hD) := by
  intro J i h
  have : nonTriv (base D hD) i = true := (congrFun (ret_normalize (base D hD)) i).symm.trans h
  exact J.c.nonTriv_le i this

/-- Under compatibility, `nfFull` is terminal. -/
theorem nfFullC_isTop (hC : CompatTop D hD) : IsTop (nfFullC D hD) :=
  (Reflection.isTop_u_iff (denseGI hC) (J := ⟨stage2 D hD⟩)).2 stage2_isTop_lower

/-- The dense tower coarsening with top `r` deleting exactly the base singular `J`. -/
def delOne {r : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X} (hr : Respects r) (J : Fin D.len)
    (hJ : (reclassD r).Triv J) : DenseC D hD :=
  ⟨r, hr, LCoarsening.ofFamily (reclassD r) (fun i => !decide (i = J)) fun i h => by
    by_cases e : i = J
    · subst e; exact absurd hJ (nonTriv_eq_true.mp h)
    · simp [e]⟩

theorem ret_delOne {r : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X} (hr : Respects r)
    (J : Fin D.len) (hJ : (reclassD r).Triv J) : ret (delOne hr J hJ).base.map J = false := by
  simp [delOne, LCoarsening.ofFamily, ret_ofBits]

/-- **`nfFull` is terminal iff dense compatibility holds.** -/
theorem isTop_nfFullC_iff : IsTop (nfFullC D hD) ↔ CompatTop D hD := by
  refine ⟨fun hT r hr J hJ => ?_, nfFullC_isTop⟩
  have h2 := (hT (delOne hr J hJ)).2 J
  have hd : ret (stage2 D hD).map J = false := by
    cases e : ret (stage2 D hD).map J
    · rfl
    · have := h2 e; rw [ret_delOne] at this; cases this
  exact triv_of_del (stage2 D hD) hd

/-- **A terminal dense tower coarsening exists iff dense compatibility holds** (and
then `nfFull` is one). -/
theorem exists_isTop_iff_compat : (∃ T : DenseC D hD, IsTop T) ↔ CompatTop D hD := by
  refine ⟨fun ⟨T, hT⟩ r hr J hJ => ?_, fun hC => ⟨_, nfFullC_isTop hC⟩⟩
  have e : T.top = normalizeD D hD := by
    apply BCoarsening.eq_of_ret
    funext p j
    exact Bool.eq_iff_iff.mpr ⟨(hT (nfFullC D hD)).1 p j, normalizeD_le T.pins p j⟩
  have h2 := (hT (delOne hr J hJ)).2 J
  have hd : ret T.base.map J = false := by
    cases e' : ret T.base.map J
    · rfl
    · have := h2 e'; rw [ret_delOne] at this; cases this
  have := triv_of_del T.base hd
  obtain ⟨top, pins, b⟩ := T
  simp only at e this
  subst e
  exact this

end

end Dense

/-! ## The counterexample -/

namespace Dense.Example

/-- One object, morphisms `Bool` under `xor` (the group `ℤ/2`). -/
def X2 : Level where
  Obj := Unit
  Mor := Bool
  src _ := ()
  tgt _ := ()
  id _ := false
  comp := xor
  ObjOK _ := True
  MorOK _ := True

instance : DecidableEq X2.Obj := inferInstanceAs (DecidableEq Unit)
instance : DecidableEq X2.Mor := inferInstanceAs (DecidableEq Bool)

/-- The weak unit on the object. -/
abbrev W : Zigzag X2 := Zigzag.weakUnit (L := X2) ()

/-- The identity map of `W` with all components `c` (the identity for `c = false`). -/
def leg (c : Bool) : ZMap X2 where
  dom := W
  cod := W
  sing j := j
  reg i := i
  singC _ := c
  regC _ := c

/-- `r₀ → s₀ ← r₁ → s₁ ← r₂`, all fibres `W`, all legs identities except `fwd₁`,
whose components are `true`. -/
def D : D2 X2 where
  len := 2
  reg _ := W
  sing _ := W
  fwd i := leg (decide (i.val = 1))
  bwd _ := leg false

theorem typed : Typed D := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem W_ok : W.OK := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial,
  fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem leg_ok (c : Bool) : (leg c).OK where
  dom_ok := W_ok
  cod_ok := W_ok
  mono _ _ h := h
  reg_eq := (regDual_id 1).symm
  singC_ok _ := trivial
  regC_ok _ := trivial
  singC_src _ := rfl
  singC_tgt _ := rfl
  regC_src _ := rfl
  regC_tgt _ := rfl
  left _ _ _ _ := by cases c <;> rfl
  right _ _ _ _ := by cases c <;> rfl
  inner j j' h _ := by have := j.isLt; have := j'.isLt; simp [leg, W, Zigzag.weakUnit] at *
  empty i h := absurd (congrArg Fin.val h) (by
    show ¬ (i.castSucc).val = (i.succ).val
    rw [Fin.val_castSucc, Fin.val_succ]; omega)

/-- The example is a valid dense 2-diagram. -/
theorem D_ok : D.OK := ⟨fun _ => W_ok, fun _ => W_ok, fun _ => leg_ok _, fun _ => leg_ok _,
  fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The top coarsening retaining every singular. -/
def all : BCoarsening (toTower2 D typed).bundle (toTower2 D typed).X where
  fib b := LCoarsening.ofFamily _ (fun _ => true) fun _ _ => rfl
  closed _ _ _ := by simp [LCoarsening.ofFamily, ret_ofBits]

theorem all_respects : Respects all := fun _ _ _ => by
  simp [all, BCoarsening.ret, LCoarsening.ofFamily, ret_ofBits]

/-- With every top singular retained, base singular `0` is trivially labelled. -/
theorem triv_all : (reclassD all).Triv ⟨0, by decide⟩ := by decide

/-- Stage 1 deletes the singular of `r₀` but keeps that of `s₀`, so base singular `0`
is not trivially labelled by the stage-1 classifier. -/
theorem not_triv_base : ¬ (base D typed).Triv ⟨0, by decide⟩ := by decide

theorem not_compat : ¬ CompatTop D typed := fun h => not_triv_base (h all all_respects _ triv_all)

/-- **No terminal pin-respecting dense tower coarsening exists** for the valid dense
2-diagram `D`; in particular `nfFull` is not terminal. -/
theorem no_isTop : ¬ ∃ T : DenseC D typed, IsTop T :=
  fun h => not_compat (exists_isTop_iff_compat.mp h)

theorem not_isTop_nfFullC : ¬ IsTop (nfFullC D typed) :=
  fun h => not_compat (isTop_nfFullC_iff.mp h)

end Dense.Example

end Diagram.Theory.Normalize

end
