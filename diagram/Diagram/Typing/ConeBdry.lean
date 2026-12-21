module

public import Diagram.Typing.Lawful
public import Diagram.Typing.WhiskerAt

/-!
# Diagram.Typing.ConeBdry — atomic cones are typed

Dorn's argument (`anc.tex`, construction "Adjoining a generating `k`-morphism"). Let `p` be a
point of an atomic cone other than its apex, and let `j ≥ 1` be the depth of its first regular
height. Then `p` lies in the part of the cone that is constant over the `j`-fold boundary `∂ʲ`
of its source or target: at every depth below `j` the whole zigzag, and at depth `j` the end
regular height (`endE`). Its image is downward closed, and it restricts to `∂ʲ` lifted
constantly, which is the target of a degeneracy out of `Id^j ∂ʲ`. So `p` is typed when `∂ʲ` is.

* `Glob`: regular components of maps are identities at every depth. Decoded diagrams and maps
  are globular (`glob_dec`).
* `partEnd`: the end regular height, with the identity embedding of its slice, is a part of the
  identity operation that restricts to the identity zigzag on that slice (`PartOK`).
* `bdE`: the iterated boundary of a valid globular diagram, at the first regular height of every
  depth except the last, where it is the first or last (`endH`). Every valid globular diagram
  satisfies the lifted side conditions of the part over its own boundary (`vEnd_glob`).
* `pointTypedD_end`: a point in the lifted part is typed when the boundary is.
* **`conesTyped_of_boundaries`**: with lawful labels and typed declared boundaries, every
  atomic cone is typed.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Decoded diagrams are globular -/

/-- **Globularity**: the regular components of maps are identities, at every depth. -/
def Glob (sig : Signature) : (n : Nat) → ((LL sig n).Obj → Prop) × ((LL sig n).Mor → Prop)
  | 0 => (fun _ => True, fun _ => True)
  | n + 1 => (POz (Glob sig n).1 (Glob sig n).2, PMz (Glob sig n).1 (Glob sig n).2)

/-- **Decoded diagrams and maps are globular.** -/
theorem glob_dec (sig : Signature) : ∀ n : Nat,
    (∀ d X, decD sig n d = some X → (Glob sig n).1 X) ∧
      ∀ d r f, decR sig n d r = some f → (Glob sig n).2 f
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  | n + 1 => by
    have ih := glob_dec sig n
    let _ := instInhabitedDiag n
    have hO : ∀ d X, decD sig (n + 1) d = some X → (Glob sig (n + 1)).1 X := by
      intro d X h
      obtain ⟨sl, -, hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some (o := ops sig n) (L := LL sig n)
        (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) h
      exact ⟨fun i => ih.1 _ _ (hreg i), fun j => ih.1 _ _ (hsing j),
        fun j => ih.2 _ _ _ (hfwd j), fun j => ih.2 _ _ _ (hbwd j)⟩
    refine ⟨hO, fun d r f h => ?_⟩
    obtain ⟨sl, cs', bs, -, -, -, hdom, hcod, -, -, hsc, hrc⟩ := decZM_some (o := ops sig n)
      (L := LL sig n) (dO := (dec sig n).1) (dM := (dec sig n).2)
      (d := (show DiagN (Diag n) (Rew n) from d)) (cones := (show List (Cone (Rew n)) from r)) h
    exact ⟨hO _ _ hdom, hO _ _ hcod, fun j => ih.2 _ _ _ (hsc j), hrc⟩

/-- Identities are globular. -/
theorem glob_id (sig : Signature) : ∀ (n : Nat) (Y : (LL sig n).Obj), (Glob sig n).1 Y →
    (Glob sig n).2 ((LL sig n).id Y)
  | 0, _, _ => trivial
  | n + 1, _, hY => ⟨hY, hY, fun j => glob_id sig n _ (hY.2.1 j), fun _ => rfl⟩

/-! ## The end regular height, as a part -/

section Part

variable {B : Level} {O : NbOps B} {P : PtOps B} {ι : B.Obj → Emb}
  (hN : NbBnd O P) (hI : IdEmbOK O P ι) (hP : PtBnd P) (hB : PbBnd O P) (hL : Lawful B)

/-- The end regular height of a zigzag: the last one if `e`, the first one otherwise. -/
def endH (e : Bool) (X : Zigzag B) : Nat := if e then X.len else 0

theorem endH_le (e : Bool) (X : Zigzag B) : endH e X ≤ X.len := by
  unfold endH; split <;> omega

/-- The end regular height, as a `Fin`. -/
def endF (e : Bool) (X : Zigzag B) : Fin (X.len + 1) := ⟨endH e X, by have := endH_le e X; omega⟩

/-- A valid map sends the end regular height of its target to that of its source. -/
theorem endH_reg {f : ZMap B} (hf : f.OK) (e : Bool) (h : endH e f.cod < f.cod.len + 1) :
    (f.reg ⟨endH e f.cod, h⟩).val = endH e f.dom := by
  rw [hf.reg_eq]
  cases e
  · exact congrArg Fin.val (regDual_zero f.sing)
  · exact congrArg Fin.val (regDual_last f.sing)

theorem endF_reg {f : ZMap B} (hf : f.OK) (e : Bool) : f.reg (endF e f.cod) = endF e f.dom :=
  Fin.ext (endH_reg hf e _)

/-- Side conditions on objects: valid, with end slice `A`. -/
def VOE (A : B.Obj) (e : Bool) (X : Zigzag B) : Prop := X.OK ∧ X.reg (endF e X) = A

/-- Side conditions on maps: valid between objects with end slice `A`, with identity regular
components. -/
def VME (A : B.Obj) (e : Bool) (f : ZMap B) : Prop :=
  f.OK ∧ VOE A e f.dom ∧ VOE A e f.cod ∧ ∀ i, f.regC i = B.id (f.dom.reg (f.reg i))

/-- The end part: the end regular height, with the identity embedding of its slice. -/
def endE (ι : B.Obj → Emb) (e : Bool) (X : Zigzag B) : Emb := fullE ι X (endH e X) (endH e X)

include hN hI hL in
theorem restrict_endE {A : B.Obj} {e : Bool} {X : Zigzag B} (hX : VOE A e X) :
    restrictZ O X (endE ι e X) = some (Zigzag.identity A) :=
  restrict_fullE_eq hN hI hL hX.1 le_rfl (endH_le e X) (by simp [Zigzag.identity])
    (fun i h hx => by
      obtain rfl : i = 0 := by simp [Zigzag.identity] at h; omega
      exact hX.2)
    (fun j h _ => absurd h (by simp [Zigzag.identity]))

include hN hI hP hB hL in
/-- **The end part** of a zigzag restricts to the identity on its end slice, with identity
maps. -/
theorem partEnd (A : B.Obj) (e : Bool) :
    PartOK O.zz P.zz (opId _) (opConst (Zigzag.identity A)) (endE ι e) (VOE A e) (VME A e) where
  okO _ hX := hX.1
  okM _ hf := hf.1
  vsrc _ hf := hf.2.1
  vtgt _ hf := hf.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good X hX := goodZ_fullE hN hI hL hX.1 le_rfl (endH_le e X)
  res X hX := restrict_endE hN hI hL hX
  pb f hf := by
    obtain ⟨hfo, hdV, hcV, hrc⟩ := hf
    refine pb_fullE_eq hN hI hP hB hL hfo le_rfl (endH_le e _) (fun h => endH_reg hfo e h)
      (fun h => endH_reg hfo e h) (restrict_endE hN hI hL hdV) (restrict_endE hN hI hL hcV)
      (by simp [opConst, ZMap.id, regDual_id])
      (fun j hj _ => absurd hj (by simp [opConst, ZMap.id, Zigzag.identity])) (fun k hk hk' => ?_)
    obtain rfl : k = 0 := by simp [opConst, ZMap.id, Zigzag.identity] at hk; omega
    show f.regC ⟨endH e f.cod + 0, hk'⟩ = B.id A
    rw [hrc]
    have e1 : f.reg ⟨endH e f.cod + 0, hk'⟩ = endF e f.dom := Fin.ext (endH_reg hfo e _)
    rw [e1, hdV.2]
  down X hX c p hp hle := down_fullE hN hI hL hX.1 le_rfl (endH_le e X) c p hp hle

end Part

/-- A map with identity regular components has the same end slices at both ends. -/
theorem reg_endF {B : Level} (hL : Lawful B) {f : ZMap B} (hf : f.OK)
    (hrc : ∀ i, f.regC i = B.id (f.dom.reg (f.reg i))) (e : Bool) :
    f.cod.reg (endF e f.cod) = f.dom.reg (endF e f.dom) := by
  rw [← hf.regC_tgt, hrc, hL.tgt_id, endF_reg hf e]

theorem endF_false {B : Level} (X : Zigzag B) : endF false X = 0 := Fin.ext rfl

/-- Along the legs, a function constant on each cospan is constant on the zigzag. -/
theorem const_slices {L : Level} {β : Type _} (bd : L.Obj → β) (X : Zigzag L)
    (hf : ∀ j, bd (X.reg j.castSucc) = bd (X.sing j))
    (hb : ∀ j, bd (X.reg j.succ) = bd (X.sing j)) :
    (∀ i, bd (X.reg i) = bd (X.reg 0)) ∧ ∀ j, bd (X.sing j) = bd (X.reg 0) := by
  have h : ∀ i (h : i < X.len + 1), bd (X.reg ⟨i, h⟩) = bd (X.reg 0) := by
    intro i
    induction i with
    | zero => intro h; rfl
    | succ i ih =>
      intro h
      exact (hb ⟨i, by omega⟩).trans ((hf ⟨i, by omega⟩).symm.trans (ih (by omega)))
  exact ⟨fun i => h i.val i.isLt, fun j => (hf j).symm.trans (h j.val (by omega))⟩

/-! ## The lifted side conditions hold for globular diagrams -/

section Lift

variable (sig : Signature) (m : Nat) (e : Bool)

/-- The side conditions of the end part over `A`, lifted to every level. -/
abbrev vEnd (A : (LL sig m).Obj) (n : Nat) :=
  upV m (opId (LL sig (m + 1))) (VOE A e, VME A e) n

/-- The iterated boundary: the first regular slice at every depth, then the end slice. -/
def bdE : (k : Nat) → (LL sig (m + k + 1)).Obj → (LL sig m).Obj
  | 0, X => (show Zigzag (LL sig m) from X).reg (endF e X)
  | k + 1, X => bdE k ((show Zigzag (LL sig (m + k + 1)) from X).reg 0)

/-- **Valid globular diagrams satisfy the lifted side conditions over their own boundary.** -/
theorem vEnd_glob (hL : LabelLawful sig) : ∀ k : Nat,
    (∀ X : (LL sig (m + k + 1)).Obj, (LL sig (m + k + 1)).ObjOK X →
      (Glob sig (m + k + 1)).1 X → (vEnd sig m e (bdE sig m e k X) (m + k + 1)).1 X) ∧
    (∀ f : (LL sig (m + k + 1)).Mor, (LL sig (m + k + 1)).MorOK f → (Glob sig (m + k + 1)).2 f →
      bdE sig m e k ((LL sig (m + k + 1)).src f) = bdE sig m e k ((LL sig (m + k + 1)).tgt f) ∧
        (vEnd sig m e (bdE sig m e k ((LL sig (m + k + 1)).src f)) (m + k + 1)).2 f)
  | 0 => by
    have hl := (lawful_labLevel hL).iter m
    refine ⟨fun X hX _ => ?_, fun f hf hg => ?_⟩
    · show (upV m _ _ (m + 1)).1 X
      rw [upV_base]
      exact ⟨hX, rfl⟩
    · have hf' : ZMap.OK f := hf
      have he := reg_endF hl hf' hg.2.2.2 e
      refine ⟨he.symm, ?_⟩
      show (upV m _ _ (m + 1)).2 f
      rw [upV_base]
      exact ⟨hf', ⟨hf'.dom_ok, rfl⟩, ⟨hf'.cod_ok, he⟩, hg.2.2.2⟩
  | k + 1 => by
    have ih := vEnd_glob hL k
    have hl := (lawful_labLevel hL).iter (m + k + 1)
    have hn : m + 1 ≤ m + k + 1 := by omega
    -- the boundary is constant on the slices
    have hsl : ∀ X : Zigzag (LL sig (m + k + 1)), X.OK → (Glob sig (m + k + 1 + 1)).1 X →
        (∀ i, bdE sig m e k (X.reg i) = bdE sig m e (k + 1) X) ∧
          ∀ j, bdE sig m e k (X.sing j) = bdE sig m e (k + 1) X := fun X hX hg =>
      const_slices (bdE sig m e k) X
        (fun j => by
          have := (ih.2 (X.fwd j) (hX.fwd_ok j) (hg.2.2.1 j)).1
          rwa [hX.fwd_src, hX.fwd_tgt] at this)
        (fun j => by
          have := (ih.2 (X.bwd j) (hX.bwd_ok j) (hg.2.2.2 j)).1
          rwa [hX.bwd_src, hX.bwd_tgt] at this)
    have hobj : ∀ X : Zigzag (LL sig (m + k + 1)), X.OK → (Glob sig (m + k + 1 + 1)).1 X →
        (vEnd sig m e (bdE sig m e (k + 1) X) (m + k + 1 + 1)).1 X := by
      intro X hX hg
      obtain ⟨hr, hs⟩ := hsl X hX hg
      show (upV m _ _ (m + k + 1 + 1)).1 X
      rw [upV_succ m _ _ hn, upOp_id]
      refine ⟨hX, hX, fun i => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
      · rw [← hr i]; exact ih.1 _ (hX.reg_ok i) (hg.1 i)
      · rw [← hs j]; exact ih.1 _ (hX.sing_ok j) (hg.2.1 j)
      · have := (ih.2 (X.fwd j) (hX.fwd_ok j) (hg.2.2.1 j)).2
        rwa [hX.fwd_src, hr] at this
      · have := (ih.2 (X.bwd j) (hX.bwd_ok j) (hg.2.2.2 j)).2
        rwa [hX.bwd_src, hr] at this
    refine ⟨hobj, fun f hf hg => ?_⟩
    have hf' : ZMap.OK f := hf
    have he : bdE sig m e (k + 1) f.dom = bdE sig m e (k + 1) f.cod := by
      show bdE sig m e k (f.dom.reg 0) = bdE sig m e k (f.cod.reg 0)
      have := reg_endF hl hf' hg.2.2.2 false
      rw [endF_false, endF_false] at this
      rw [this]
    refine ⟨he, ?_⟩
    obtain ⟨hr, hs⟩ := hsl f.dom hf'.dom_ok hg.1
    show (upV m _ _ (m + k + 1 + 1)).2 f
    rw [upV_succ m _ _ hn, upOp_id]
    have hd := hobj f.dom hf'.dom_ok hg.1
    have hc := hobj f.cod hf'.cod_ok hg.2.1
    rw [← he] at hc
    change (upV m _ _ (m + k + 1 + 1)).1 f.dom at hd
    change (upV m _ _ (m + k + 1 + 1)).1 f.cod at hc
    rw [upV_succ m _ _ hn, upOp_id] at hd hc
    refine ⟨hf', hf', hd, hc, fun j => ?_, fun i => ?_⟩
    · have := (ih.2 (f.singC j) (hf'.singC_ok j) (hg.2.2.1 j)).2
      have e1 : bdE sig m e k ((LL sig (m + k + 1)).src (f.singC j)) = bdE sig m e (k + 1) f.dom :=
        (congrArg _ (hf'.singC_src j)).trans (hs j)
      rw [e1] at this
      exact this
    · rw [hg.2.2.2 i]
      have := (ih.2 _ (hl.id_ok _ (hf'.dom_ok.reg_ok (f.reg i)))
        (glob_id sig _ _ (hg.1.1 (f.reg i)))).2
      have e1 : bdE sig m e k ((LL sig (m + k + 1)).src ((LL sig (m + k + 1)).id
          (f.dom.reg (f.reg i)))) = bdE sig m e (k + 1) f.dom :=
        (congrArg _ (hl.src_id _)).trans (hr _)
      rw [e1] at this
      exact this

end Lift

/-! ## Points of the end part are typed -/

section Typed

variable {Q : CheckedPres}

/-- **A point in the lifted end part is typed when the end slice is.** The part has downward
closed image and restricts to the end slice lifted constantly, which is degenerate. -/
theorem pointTypedD_end (hL : LabelLawful Q.sig) (m : Nat) {A : (LL Q.sig m).Obj}
    (hA : (LL Q.sig m).ObjOK A) (hAt : LocalTypedD Q m A) (e : Bool) (n : Nat) (hn : m + 1 ≤ n)
    {X : (LL Q.sig n).Obj} (hX : (vEnd Q.sig m e A n).1 X) {p : List Height}
    (hp : inImg p (upE m (endE (idE _ m) e) n X)) : PointTypedD Q n X p := by
  have hl := lawful_labLevel hL
  have hW : (Zigzag.identity A).OK := identity_ok hA
  have hWt : LocalTypedD Q (m + 1) (Zigzag.identity A : (LL Q.sig (m + 1)).Obj) :=
    localTypedD_identity hAt
  have hpW := partEnd (NbBnd.iter _ m) (idOK_iter hl m) (PtBnd.iter _ m) (PbBnd.iter hl m)
    (hl.iter m) A e
  have hT := (upPart m (opId (LL Q.sig (m + 1))) (VOE A e, VME A e) (opConst (Zigzag.identity A))
    (endE (idE _ m) e)).ok hl (upPart_base m _ _ _ _ hpW) n hn
  have hF : (upTower m (opId (LL Q.sig (m + 1))) (VOE A e, VME A e)).F n = opId _ := upOp_id m n
  rw [hF] at hT
  have hY : (LL Q.sig n).ObjOK X := hT.okO X hX
  have hg := hT.good X hX
  have hr := hT.res X hX
  obtain ⟨a, ha, rfl⟩ := ((SubBnd.iter hl n).img X _ _ hY hg hr p).1 hp
  refine (pointTypedD_sub hL n hY hg hr ha (fun c hc => hT.down X hX c _ hp hc)).2 ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
  have hd := localTypedD_deg Q hL (m + k + 1)
    (degK_deg m (hl.iter m) hW (labOps Q.sig) (fun x hx => (labOps_correct hL m).deg_id x hx) k X
      (cvK_of_up hl m (Zigzag.identity A) (opId _) (VOE A e, VME A e) (endE (idE _ m) e) hpW k X
        hX))
  rw [degK_tgt, degK_src] at hd
  have := hd.2 (localTypedD_idK m hWt k)
  change PointTypedD Q (m + k + 1) ((upOp m (opConst (Zigzag.identity A)) (m + k + 1)).o X) a
  have hc := upOp_const m (Zigzag.identity A) k
  change (PtOps.iter (labLevel Q.sig) (m + k + 1)).le
    ((upOp m (opConst (Zigzag.identity A)) (m + k + 1)).o X) a a at ha
  rw [hc] at ha ⊢
  exact this a ha

end Typed

/-! ## The points of an atomic cone -/

section Cone

variable {Q : CheckedPres}

/-- **The points of a diagram with the apex shape**: the centre, or a run of `S0`s followed by a
regular height. -/
theorem apex_points : ∀ (N : Nat) (X : (LL Q.sig N).Obj), ApexShape Q.sig N X →
    ∀ p, (PtOps.iter (labLevel Q.sig) N).le X p p →
      p = center N ∨ ∃ k i q, k < N ∧ p = List.replicate k (.singular 0) ++ .regular i :: q
  | 0, _, _, p, hp => Or.inl hp.1
  | N + 1, X, ⟨h1, hA⟩, p, hp => by
    match p, hp with
    | [], hp => simp [PtOps.iter, PtOps.zz, leZ] at hp
    | .regular i :: q, _ => exact Or.inr ⟨0, i, q, by omega, rfl⟩
    | .singular j :: q, hp =>
      obtain ⟨hj, hq⟩ := (le_sing_iff (show Zigzag (LL Q.sig N) from X) j q).mp hp
      obtain rfl : j = 0 := by omega
      rcases apex_points N _ hA q hq with rfl | ⟨k, i, q', hk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k + 1, i, q', by omega, rfl⟩

/-- **A point of the apex shape off the centre lies in the end part** at the depth of its first
regular height. -/
theorem inImg_end (hL : LabelLawful Q.sig) (m : Nat) : ∀ (k : Nat) (X : (LL Q.sig (m + k + 1)).Obj),
    (LL Q.sig (m + k + 1)).ObjOK X → ApexShape Q.sig (m + k + 1) X → ∀ i q,
      (PtOps.iter (labLevel Q.sig) (m + k + 1)).le X
        (List.replicate k (.singular 0) ++ .regular i :: q)
        (List.replicate k (.singular 0) ++ .regular i :: q) →
      inImg (List.replicate k (.singular 0) ++ .regular i :: q)
        (upE m (endE (idE _ m) (i == 1)) (m + k + 1) X)
  | 0, X, hX, ⟨h1, _⟩, i, q, hp => by
    have hX' : Zigzag.OK (show Zigzag (LL Q.sig m) from X) := hX
    obtain ⟨hi, hq⟩ := (le_reg_iff (show Zigzag (LL Q.sig m) from X) i q).mp hp
    show inImg (.regular i :: q) (upE m _ (m + 1) X)
    have e1 : upE m (endE (idE _ m) (i == 1)) (m + 1) X = endE (idE _ m) (i == 1) X :=
      congrFun (upE_base m _) X
    rw [e1]
    have hall := (idOK_iter (lawful_labLevel hL) m).all _ (hX'.reg_ok ⟨i, hi⟩) q hq
    have h1' : (show Zigzag (LL Q.sig m) from X).len = 1 := h1
    refine (inImg_fullE_reg (le_refl _) (endH_le _ _) i q).2 ⟨?_, ?_, hi, hall⟩ <;>
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [endH, h1']
  | k + 1, X, hX, ⟨h1, hA⟩, i, q, hp => by
    have hX' : Zigzag.OK (show Zigzag (LL Q.sig (m + k + 1)) from X) := hX
    show inImg (.singular 0 :: (List.replicate k (.singular 0) ++ .regular i :: q))
      (upE m _ (m + k + 1 + 1) X)
    have e1 : upE m (endE (idE _ m) (i == 1)) (m + k + 1 + 1) X =
        peZ (upE m (endE (idE _ m) (i == 1)) (m + k + 1)) X :=
      congrFun (upE_succ m _ (by omega)) X
    rw [e1]
    obtain ⟨hj, hq⟩ := (le_sing_iff (show Zigzag (LL Q.sig (m + k + 1)) from X) 0 _).mp hp
    exact (inImg_peZ_sing _ _ 0 _).2
      ⟨hj, inImg_end hL m k _ (hX'.sing_ok _) hA i q hq⟩

/-- The iterated boundary of a typed diagram is typed. -/
theorem bdE_typed (hL : LabelLawful Q.sig) (m : Nat) (e : Bool) : ∀ (k : Nat)
    (X : (LL Q.sig (m + k + 1)).Obj), LocalTypedD Q (m + k + 1) X →
      LocalTypedD Q m (bdE Q.sig m e k X)
  | 0, _, h => localTypedD_reg_lawful hL h _
  | k + 1, _, h => bdE_typed hL m e k _ (localTypedD_reg_lawful hL h 0)

/-- The iterated boundary of a valid diagram is valid. -/
theorem bdE_ok (m : Nat) (e : Bool) : ∀ (k : Nat) (X : (LL Q.sig (m + k + 1)).Obj),
    (LL Q.sig (m + k + 1)).ObjOK X → (LL Q.sig m).ObjOK (bdE Q.sig m e k X)
  | 0, _, h => Zigzag.OK.reg_ok h _
  | k + 1, _, h => bdE_ok m e k _ (Zigzag.OK.reg_ok h 0)

end Cone

/-! ## The theorem -/

section Main

variable {P : CheckedPres}

/-- The cone of a positive-dimensional generator comes from a declaration of the presentation,
whose boundary is the cone's source and target. -/
theorem coneOf_bdry {g : Gen} {n : Nat} {cg : Diag (n + 1)} (h : coneOf P g = some ⟨n + 1, cg⟩) :
    ∃ decl ∈ P.pres.gens, ∃ s t : Diag n, decl.bdry = some ⟨n, s, t⟩ ∧ cg.src = s ∧
      cg.tgt P.sig = .ok t := by
  unfold coneOf at h
  split at h
  · rename_i c hgc
    split at h
    · obtain rfl := Option.some.inj h
      obtain ⟨decl, s₀, s₁, hdecl, hd, -⟩ := cones_spec P hgc
      rcases compileDecl_inv hd with ⟨-, -, -, h0⟩ | ⟨-, -, h0⟩ |
          ⟨n', s, t, e, rows, d, hb, -, hc, -, h0⟩
      · simp at h0
      · cases h0
      · obtain ⟨hn, h1⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h0)
        obtain rfl : n = n' := by omega
        obtain rfl := eq_of_heq h1
        obtain ⟨-, ⟨ls, lt, fwd, bwd, -, -, rfl⟩, -, ht, -⟩ := compileCell_inv hc
        exact ⟨decl, List.mem_of_getElem? hdecl, s, t, hb, rfl, (tgt_sig _ _ _).trans ht⟩
    · cases h
  · cases h

/-- The cone of a point is the point itself. -/
theorem coneOf_zero {g : Gen} {cg : Diag 0} (h : coneOf P g = some ⟨0, cg⟩) :
    cg = Diag.point ⟨g, .pos⟩ := by
  unfold coneOf at h
  split at h
  · rename_i c hgc
    split at h
    · rename_i hdim
      obtain rfl := Option.some.inj h
      obtain ⟨decl, s₀, s₁, -, hd, -⟩ := cones_spec P hgc
      rcases compileDecl_inv hd with ⟨-, -, -, h0⟩ | ⟨-, -, h0⟩ |
          ⟨n', s, t, e, rows, d, -, -, -, -, h0⟩
      · obtain ⟨-, h1⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h0)
        obtain rfl := eq_of_heq h1
        have hg : (⟨g.id, 0⟩ : Gen) = g := by cases g; simp_all
        rw [hg]
      · cases h0
      · simp at h0
    · cases h
  · cases h

/-- **Atomic cones are typed**, for every presentation with lawful labels whose declared
boundaries are typed. Points at regular heights lie over the source or target. The apex is
typed (`apex_typed`). Every other point lies in the part over an iterated boundary of the source
or target, which is degenerate (`pointTypedD_end`). -/
theorem conesTyped_of_boundaries (hL : LabelLawful P.sig) (hB : BoundariesTyped P) :
    ConesTyped P := by
  intro g k cg hc
  cases k with
  | zero =>
    obtain rfl := coneOf_zero hc
    have hd : decD P.sig 0 (Diag.point ⟨g, .pos⟩) = some (Diag.point ⟨g, .pos⟩) := rfl
    rw [localTyped_iff_D P 0 hd]
    intro p hp
    obtain ⟨rfl, -⟩ := hp
    refine (pointTypedD_iff P 0 _ []).mpr ⟨⟨g, .pos⟩, rfl, rfl, ⟨g, .pos⟩, ?_, ⟨g, .pos⟩, rfl, rfl⟩
    unfold refSide
    rw [hc]
    simp only [decD, dec, idTo, Option.bind_eq_bind, Option.bind_some, ↓reduceDIte]
    rfl
  | succ n =>
    obtain ⟨G, hG, hok⟩ := decD_sound hL (n + 1) (coneOf_check hc)
    rw [localTyped_iff_D P _ hG]
    obtain ⟨decl, hdecl, s, t, hb, hs, ht⟩ := coneOf_bdry hc
    obtain ⟨hst, htt⟩ := hB decl hdecl _ hb
    have hS0 : LocalTypedD P n ((show Zigzag (LL P.sig n) from G).reg 0) := by
      have := decD_src hG
      rw [hs] at this
      exact (localTyped_iff_D P n this).mp hst
    have hT0 : LocalTypedD P n ((show Zigzag (LL P.sig n) from G).reg (Fin.last _)) :=
      (localTyped_iff_D P n (decD_tgt hG ht)).mp htt
    obtain ⟨⟨s', t', ls, lt, fwd, bwd, sig₀, hf, -, hcg⟩, -⟩ := coneOf_shape hc
    have hS := (apex_dense P.sig g (n + 1) _ G
      (hcg ▸ coneOver_apex sig₀ P.sig g n s' ls [] fwd bwd hf) hG).1
    have hglob := (glob_dec P.sig (n + 1)).1 _ _ hG
    intro p hp
    rcases apex_points (n + 1) G hS p hp with rfl | ⟨k, i, q, hk, rfl⟩
    · exact apex_typed hL hc hG
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    have hX := (vEnd_glob P.sig m (i == 1) hL k).1 G hok hglob
    refine pointTypedD_end hL m (bdE_ok m _ k G hok) ?_ (i == 1) (m + k + 1) (by omega) hX
      (inImg_end hL m k G hok hS i q hp)
    -- the boundary is typed
    cases k with
    | zero =>
      have h1 : (show Zigzag (LL P.sig m) from G).len = 1 := hS.1
      show LocalTypedD P m ((show Zigzag (LL P.sig m) from G).reg (endF (i == 1) _))
      by_cases hi : i = 1
      · have e1 : endF (i == 1) (show Zigzag (LL P.sig m) from G) = Fin.last _ :=
          Fin.ext (by simp [endF, endH, hi])
        rw [e1]; exact hT0
      · have e1 : endF (i == 1) (show Zigzag (LL P.sig m) from G) = 0 :=
          Fin.ext (by simp [endF, endH, hi])
        rw [e1]; exact hS0
    | succ k => exact bdE_typed hL m _ k _ hS0

end Main

end Diagram.Typing
