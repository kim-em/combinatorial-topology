module

public import Diagram.Theory.Normalize.Tower
public import Diagram.Theory.Normalize.Canonical

/-!
# Diagram.Theory.Normalize.Dense — adapter to K0 dense 2-diagrams

A K0 **dense 2-diagram** is a `Zigzag (Level.zz L)`: regular and singular
objects are zigzags in `L`, legs are dense HRV maps (`ZMap`) with a singular map,
its dual regular map, and **components** `singC`, `regC` in `L`.  This file
normalises the top bundle of such a diagram over its fixed base interval (stage 1
of `Tower`), keeping the components.

* `toTower2 D hD`: the singular-function data (fibres `fib D p`, singular maps of
  the legs), under the typing hypothesis `Typed D` (implied by `D.OK`).
* **Pins.** Strict normalisation may only delete a singular whose cross-fibre
  data is recoverable without the laws of `L`.  `pin D p j` marks singular `j`
  of fibre `p` when:
  - some leg out of `p` has a non-identity singular component there
    (`srcPin`);
  - or some leg into `p` has different regular components on the two sides
    of `j` (`tgtPin`).  Regular indices need no pin: the output recomputes them as
    the Wraith dual of the coarse singular map.

  Pins are added as a flag in the level `PinL L` (`pinX`, `triv_pinX`), so
  `normalizeB` handles them with no new closure algorithm.
* `normalizeD D hD`: the stage-1 coarsening of the top bundle.
  - `normalizeD_pins`: it retains every pin.
  - `normalizeD_universal`: every pin-retaining labelled coarsening factors
    uniquely through it.
  - `dropped_redundant`: a deleted singular is trivially labelled, and all
    cross data at it is the identity or constant.
* `nfD D hD : Zigzag (Level.zz L)`: the normalised dense 2-diagram.  Its coarse
  legs have the coarse singular maps (`coarseSing`), their Wraith duals, and the
  original components restricted to retained singulars and representative
  regulars.  `typed_nfD`: it is typed.  `singC_nfD`: the components at
  retained singulars are the original ones.

Not here: validity (`ZMap.OK`) of the output legs, which needs the category laws of
`L`; stage 2 (normalising the base with these components as labels).
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

variable {L : Level}

/-! ## Pinned labels -/

/-- `L` with a pin flag on morphisms; identities are unpinned. -/
abbrev PinL (L : Level) : Level where
  Obj := L.Obj
  Mor := L.Mor × Bool
  src f := L.src f.1
  tgt f := L.tgt f.1
  id a := (L.id a, false)
  comp f g := (L.comp f.1 g.1, f.2 || g.2)
  ObjOK := L.ObjOK
  MorOK f := L.MorOK f.1

instance [DecidableEq L.Obj] : DecidableEq (PinL L).Obj := inferInstanceAs (DecidableEq L.Obj)
instance [DecidableEq L.Mor] : DecidableEq (PinL L).Mor :=
  inferInstanceAs (DecidableEq (L.Mor × Bool))

namespace LInt

variable {k m : ℕ}

/-- Flag the forward legs of the singulars in `P`. -/
def pinX (X : LInt L k) (P : Fin k → Bool) : LInt (PinL L) k where
  obj := X.obj
  fwd j := (X.fwd j, P j)
  bwd j := (X.bwd j, false)

/-- Forget the flags. -/
def strip (Y : LInt (PinL L) k) : LInt L k where
  obj := Y.obj
  fwd j := (Y.fwd j).1
  bwd j := (Y.bwd j).1

theorem strip_pinX (X : LInt L k) (P : Fin k → Bool) : strip (pinX X P) = X := rfl

theorem strip_pull (c : Pos k → Pos m) (Y : LInt (PinL L) m) :
    strip (pull c Y) = pull c (strip Y) := by
  ext j
  · rfl
  · simp only [strip, pull]; split <;> rfl
  · simp only [strip, pull]; split <;> rfl

theorem triv_pinX (X : LInt L k) (P : Fin k → Bool) (j : Fin k) :
    (pinX X P).Triv j ↔ X.Triv j ∧ P j = false := by
  show (_ ∧ _ ∧ (X.fwd j, P j) = (L.id _, false) ∧ (X.bwd j, false) = (L.id _, false)) ↔ _
  simp only [Prod.mk.injEq, and_true, Triv]
  tauto

end LInt

/-- Strip the flags of a coarsening of pinned labels. -/
def stripC {B : OBundle} {X : B.Labels L} {P : ∀ b, Fin (B.len b) → Bool}
    (q : BCoarsening B (fun b => pinX (X b) (P b))) : BCoarsening B X where
  fib b :=
    { m := (q.fib b).m
      map := (q.fib b).map
      tgt := strip (q.fib b).tgt
      isCoarsening := (q.fib b).isCoarsening
      pull_eq := by rw [← strip_pull, (q.fib b).pull_eq, strip_pinX] }
  closed := q.closed

theorem ret_stripC {B : OBundle} {X : B.Labels L} {P : ∀ b, Fin (B.len b) → Bool}
    (q : BCoarsening B (fun b => pinX (X b) (P b))) : (stripC q).ret = q.ret := rfl

/-! ## Dense 2-diagrams -/

namespace Dense

/-- A dense 2-diagram labelled in `L`. -/
abbrev D2 (L : Level) := Zigzag (Level.zz L)

/-- Typing of the legs: `rᵢ → sᵢ ← rᵢ₊₁`. -/
structure Typed (D : D2 L) : Prop where
  fwd_src : ∀ i, (D.fwd i).dom = D.reg i.castSucc
  fwd_tgt : ∀ i, (D.fwd i).cod = D.sing i
  bwd_src : ∀ i, (D.bwd i).dom = D.reg i.succ
  bwd_tgt : ∀ i, (D.bwd i).cod = D.sing i

theorem Typed.of_ok {D : D2 L} (h : D.OK) : Typed D :=
  ⟨h.fwd_src, h.fwd_tgt, h.bwd_src, h.bwd_tgt⟩

/-- The fibre over a base position. -/
def fib (D : D2 L) (p : Pos D.len) : Zigzag L :=
  if h : p.val % 2 = 0 then D.reg ⟨p.val / 2, by omega⟩ else D.sing ⟨p.val / 2, by omega⟩

/-- The leg over a base incidence (`2i ↦ fwd i`, `2i+1 ↦ bwd i`). -/
def arrMap (D : D2 L) (a : Fin (2 * D.len)) : ZMap L :=
  if a.val % 2 = 0 then D.fwd ⟨a.val / 2, by omega⟩ else D.bwd ⟨a.val / 2, by omega⟩

theorem arrMap_dom {D : D2 L} (hD : Typed D) (a : Fin (2 * D.len)) :
    (arrMap D a).dom = fib D (arrSrc a) := by
  unfold arrMap fib
  have hs : (arrSrc a).val = 2 * ((a.val + 1) / 2) := rfl
  by_cases h : a.val % 2 = 0
  · have h2 : (arrSrc a).val % 2 = 0 := by omega
    simp only [h, h2, ↓reduceIte, ↓reduceDIte]; rw [hD.fwd_src]
    congr 1; ext; simp only [Fin.val_castSucc]; omega
  · have h2 : (arrSrc a).val % 2 = 0 := by omega
    simp only [h, h2, ↓reduceIte, ↓reduceDIte]; rw [hD.bwd_src]
    congr 1; ext; simp only [Fin.val_succ]; omega

theorem arrMap_cod {D : D2 L} (hD : Typed D) (a : Fin (2 * D.len)) :
    (arrMap D a).cod = fib D (arrTgt a) := by
  unfold arrMap fib
  have hs : (arrTgt a).val = 2 * (a.val / 2) + 1 := rfl
  have h2 : ¬ (arrTgt a).val % 2 = 0 := by omega
  by_cases h : a.val % 2 = 0
  · simp only [h, h2, ↓reduceIte, ↓reduceDIte]; rw [hD.fwd_tgt]
    congr 1; ext; simp only; omega
  · simp only [h, h2, ↓reduceIte, ↓reduceDIte]; rw [hD.bwd_tgt]
    congr 1; ext; simp only; omega

/-- The singular-function data of a dense 2-diagram. -/
def toTower2 (D : D2 L) (hD : Typed D) : Tower2 L where
  K := D.len
  len p := (fib D p).len
  sing a j := Fin.cast (congrArg Zigzag.len (arrMap_cod hD a))
    ((arrMap D a).sing (Fin.cast (congrArg Zigzag.len (arrMap_dom hD a)).symm j))
  X p := ofZigzag (fib D p)

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- A singular of the source of a leg with a non-identity component. -/
def srcPin (f : ZMap L) (j : ℕ) : Bool :=
  if h : j < f.dom.len then !decide (f.singC ⟨j, h⟩ = L.id (f.dom.sing ⟨j, h⟩)) else false

/-- A singular of the target of a leg whose two sides carry different regular
components.  (Regular indices need no pin: the coarse leg recomputes them as the
Wraith dual of the coarse singular map, as `ZMap.OK.reg_eq` requires.) -/
def tgtPin (f : ZMap L) (j : ℕ) : Bool :=
  if h : j < f.cod.len then !decide (f.regC ⟨j, by omega⟩ = f.regC ⟨j + 1, by omega⟩)
  else false

/-- **Pins**: singulars whose deletion would lose component data. -/
def pin (D : D2 L) (p : Pos D.len) (j : ℕ) : Bool :=
  (List.finRange (2 * D.len)).any fun a =>
    (decide (arrSrc a = p) && srcPin (arrMap D a) j) ||
      (decide (arrTgt a = p) && tgtPin (arrMap D a) j)

/-- The pinned labelling of the top bundle. -/
def pinned (D : D2 L) (hD : Typed D) : (toTower2 D hD).bundle.Labels (PinL L) :=
  fun p => pinX ((toTower2 D hD).X p) fun j => pin D p j.val

/-- **Stage-1 normaliser of a dense 2-diagram.** -/
def normalizeD (D : D2 L) (hD : Typed D) :
    BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X :=
  stripC (P := fun p j => pin D p j.val) (normalizeB (toTower2 D hD).bundle (pinned D hD))

theorem ret_normalizeD (D : D2 L) (hD : Typed D) :
    (normalizeD D hD).ret = (toTower2 D hD).bundle.closureFam (pinned D hD) := by
  exact (ret_stripC _).trans (ret_normalizeB _ _)

theorem nonTriv_pinned (D : D2 L) (hD : Typed D) (p : Pos D.len) (j : Fin ((toTower2 D hD).bundle.len p)) :
    nonTriv (pinned D hD p) j = true ↔
      nonTriv ((toTower2 D hD).X p) j = true ∨ pin D p j.val = true := by
  have h1 : nonTriv (pinned D hD p) j = true ↔ ¬ (pinned D hD p).Triv j := nonTriv_eq_true
  have h2 : nonTriv ((toTower2 D hD).X p) j = true ↔ ¬ ((toTower2 D hD).X p).Triv j := nonTriv_eq_true
  have h3 : (pinned D hD p).Triv j ↔ ((toTower2 D hD).X p).Triv j ∧ pin D p j.val = false :=
    triv_pinX _ _ j
  rw [h1, h2, h3]
  cases pin D p j.val <;> simp

/-- The normaliser retains every pin. -/
theorem normalizeD_pins (D : D2 L) (hD : Typed D) (p : Pos D.len) (j : Fin ((toTower2 D hD).bundle.len p))
    (h : pin D p j.val = true) : (normalizeD D hD).ret p j = true := by
  have := OBundle.nonTriv_le_closureFam (toTower2 D hD).bundle (pinned D hD) p j
    ((nonTriv_pinned D hD p j).mpr (Or.inr h))
  exact (congrFun (congrFun (ret_normalizeD D hD) p) j).trans this

/-- **Universal property**: every labelled coarsening of the top bundle that
retains the pins factors uniquely through `normalizeD`. -/
theorem normalizeD_universal (D : D2 L) (hD : Typed D)
    (r : BCoarsening (toTower2 D hD).bundle (toTower2 D hD).X)
    (hr : ∀ p j, pin D p j.val = true → r.ret p j = true) :
    ∃! h, BFactor r (normalizeD D hD) h := by
  apply r.existsUnique_factor
  intro p j h
  have h := (congrFun (congrFun (ret_normalizeD D hD) p) j).symm.trans h
  refine OBundle.closureFam_least _ _ r.ret r.closed (fun p j hj => ?_) p j h
  rcases (nonTriv_pinned D hD p j).mp hj with h1 | h1
  · exact (r.fib p).nonTriv_le j h1
  · exact hr p j h1

omit [DecidableEq L.Obj] in
theorem srcPin_eq_false {f : ZMap L} {j : ℕ} (h : srcPin f j = false) (hj : j < f.dom.len) :
    f.singC ⟨j, hj⟩ = L.id (f.dom.sing ⟨j, hj⟩) := by
  simpa [srcPin, hj] using h

omit [DecidableEq L.Obj] in
theorem tgtPin_eq_false {f : ZMap L} {j : ℕ} (h : tgtPin f j = false) (hj : j < f.cod.len) :
    f.regC ⟨j, by omega⟩ = f.regC ⟨j + 1, by omega⟩ := by
  simpa [tgtPin, hj] using h

/-- **Deleted singulars carry no information**: they are trivially labelled in
their fibre; every leg out of the fibre has an identity component there; every
leg into it has equal regular components on both sides. -/
theorem dropped_redundant (D : D2 L) (hD : Typed D) (p : Pos D.len) (j : Fin ((toTower2 D hD).bundle.len p))
    (hj : (normalizeD D hD).ret p j = false) :
    ((toTower2 D hD).X p).Triv j ∧
      (∀ a, arrSrc a = p → ∀ h : j.val < (arrMap D a).dom.len,
        (arrMap D a).singC ⟨j.val, h⟩ = L.id ((arrMap D a).dom.sing ⟨j.val, h⟩)) ∧
      (∀ a, arrTgt a = p → ∀ h : j.val < (arrMap D a).cod.len,
        (arrMap D a).regC ⟨j.val, by omega⟩ = (arrMap D a).regC ⟨j.val + 1, by omega⟩) := by
  have hp : pin D p j.val = false := by
    cases h : pin D p j.val
    · rfl
    · exact absurd (normalizeD_pins D hD p j h) (by simp [hj])
  have hall : ∀ a, ((decide (arrSrc a = p) && srcPin (arrMap D a) j.val) ||
      (decide (arrTgt a = p) && tgtPin (arrMap D a) j.val)) = false := by
    intro a
    have := List.any_eq_false.mp hp a (List.mem_finRange a)
    simpa using this
  refine ⟨?_, fun a ha h => ?_, fun a ha h => ?_⟩
  · have := triv_pull ((normalizeD D hD).fib p).isCoarsening ((normalizeD D hD).fib p).tgt hj
    rwa [((normalizeD D hD).fib p).pull_eq] at this
  · have := hall a
    simp only [ha, decide_true, Bool.true_and, Bool.or_eq_false_iff] at this
    exact srcPin_eq_false this.1 h
  · have := hall a
    simp only [ha, decide_true, Bool.true_and, Bool.or_eq_false_iff] at this
    exact tgtPin_eq_false this.2 h

/-! ## The normalised dense 2-diagram -/

/-- The coarse fibre over a base position. -/
def cz (D : D2 L) (hD : Typed D) (p : Pos D.len) : Zigzag L :=
  ((normalizeD D hD).fib p).tgt.toZigzag

/-- The coarse leg over a base incidence: coarse singular map, its Wraith dual,
original components at retained singulars and representative regulars. -/
def coarseMap (D : D2 L) (hD : Typed D) (a : Fin (2 * D.len)) : ZMap L where
  dom := cz D hD (arrSrc a)
  cod := cz D hD (arrTgt a)
  sing := (normalizeD D hD).coarseSing a
  reg := regDual ((normalizeD D hD).coarseSing a)
  singC j' := (arrMap D a).singC
    (Fin.cast (congrArg Zigzag.len (arrMap_dom hD a)).symm ((normalizeD D hD).back _ j'))
  regC i' := (arrMap D a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (arrMap_cod hD a)).symm
    ⟨(sec ((normalizeD D hD).fib (arrTgt a)).map (rPos i')).val / 2, by
      have := (sec ((normalizeD D hD).fib (arrTgt a)).map (rPos i')).isLt
      have e : (toTower2 D hD).bundle.len (arrTgt a) = (fib D (arrTgt a)).len := rfl
      omega⟩)

theorem arrSrc_fwd' {K : ℕ} (i : Fin K) : arrSrc (⟨2 * i.val, by omega⟩ : Fin (2 * K)) = rPos i.castSucc :=
  Fin.ext (by simp only [arrSrc, rPos_val, Fin.val_castSucc]; omega)
theorem arrTgt_fwd' {K : ℕ} (i : Fin K) : arrTgt (⟨2 * i.val, by omega⟩ : Fin (2 * K)) = sPos i :=
  Fin.ext (by simp only [arrTgt, sPos_val]; omega)
theorem arrSrc_bwd' {K : ℕ} (i : Fin K) :
    arrSrc (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K)) = rPos i.succ :=
  Fin.ext (by simp only [arrSrc, rPos_val, Fin.val_succ]; omega)
theorem arrTgt_bwd' {K : ℕ} (i : Fin K) :
    arrTgt (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K)) = sPos i :=
  Fin.ext (by simp only [arrTgt, sPos_val]; omega)

/-- **The normalised dense 2-diagram** (stage 1: top bundle over the fixed base). -/
def nfD (D : D2 L) (hD : Typed D) : D2 L where
  len := D.len
  reg i := cz D hD (rPos i)
  sing i := cz D hD (sPos i)
  fwd i := coarseMap D hD ⟨2 * i.val, by omega⟩
  bwd i := coarseMap D hD ⟨2 * i.val + 1, by omega⟩

/-- The normalised diagram is typed. -/
theorem typed_nfD (D : D2 L) (hD : Typed D) : Typed (nfD D hD) where
  fwd_src i := congrArg (cz D hD) (arrSrc_fwd' i)
  fwd_tgt i := congrArg (cz D hD) (arrTgt_fwd' i)
  bwd_src i := congrArg (cz D hD) (arrSrc_bwd' i)
  bwd_tgt i := congrArg (cz D hD) (arrTgt_bwd' i)

/-- **Components are preserved** at retained singulars. -/
theorem singC_nfD (D : D2 L) (hD : Typed D) (a : Fin (2 * D.len))
    (j : Fin ((fib D (arrSrc a)).len)) (hj : ret ((normalizeD D hD).fib (arrSrc a)).map j = true) :
    (coarseMap D hD a).singC (rIdx _ j hj) =
      (arrMap D a).singC (Fin.cast (congrArg Zigzag.len (arrMap_dom hD a)).symm j) := by
  show (arrMap D a).singC (Fin.cast _ ((normalizeD D hD).back _ (rIdx _ j hj))) = _
  erw [(normalizeD D hD).back_rIdx _ j hj]
  rfl

/-- The coarse singular maps are the descended ones. -/
theorem sing_nfD (D : D2 L) (hD : Typed D) (a : Fin (2 * D.len))
    (j : Fin ((fib D (arrSrc a)).len)) (hj : ret ((normalizeD D hD).fib (arrSrc a)).map j = true) :
    (coarseMap D hD a).sing (rIdx _ j hj) =
      rIdx _ ((toTower2 D hD).sing a j) ((normalizeD D hD).closed a j hj) :=
  (normalizeD D hD).coarseSing_rIdx a j hj

end

end Dense

end Diagram.Theory.Normalize
