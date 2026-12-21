module

public import Diagram.Typing.PointDec
public import Diagram.Theory.Normalize.Relative.DegZ

/-!
# Diagram.Typing.Degen — local typing is invariant under degeneracies

The permitted degeneracies are N3's: `((labOps sig).iter n).Deg`. They insert identity levels
(weak units) at every depth, since the units of the rigid label level are identities.

* `labOps_correct`, `labOps_units`: N3's correctness and trivial units for the label level.
* `nf_deg`: the normal form is invariant under a degeneracy, `nf (tgt δ) = nf (src δ)`.
* `sidesD`, `LocalTypedD`: the typing predicate on a dense diagram, and `localTyped_iff_D`:
  for a code that decodes to `D`, `LocalTyped P m d ↔ LocalTypedD P m D`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-! ## The normal form is invariant under degeneracies -/

theorem labOps_isId (f : (labLevel sig).Mor) (hf : (labLevel sig).MorOK f) :
    decide ((f : LMor).1 = (f : LMor).2.2) = true ↔ f = (labLevel sig).id ((labLevel sig).src f) := by
  obtain ⟨a, l, b⟩ := f
  simp only [decide_eq_true_eq]
  constructor
  · rintro rfl
    have : l = none := ((morOK_id (sig := sig) (f := (a, l, a)) rfl).mp hf).1
    subst this; rfl
  · intro h; cases h; rfl

theorem labOps_correct (hL : LabelLawful sig) (n : Nat) : ((labOps sig).iter n).Correct :=
  NormOps.Correct.iter (lawful_labLevel hL)
    (NormOps.rigidBase_correct (lawful_labLevel hL) _ labOps_isId) n

theorem labOps_units (hL : LabelLawful sig) (n : Nat) : ((labOps sig).iter n).UnitsTrivial :=
  NormOps.UnitsTrivial.iter (lawful_labLevel hL)
    (rigidBase_units _ labOps_isId) n

/-- **The normal form is invariant under a degeneracy.** -/
theorem nf_deg (hL : LabelLawful sig) (n : Nat) {δ : (LL sig n).Mor}
    (hδ : ((labOps sig).iter n).Deg δ) :
    nf sig n ((LL sig n).tgt δ) = nf sig n ((LL sig n).src δ) := by
  have hLL := (lawful_labLevel hL).iter n
  have hO := labOps_correct hL n
  have e := norm_comp_deg_eq hLL hO (labOps_units hL n) hδ (S₀ := []) (by intro f hf; cases hf)
  simp only [List.map_nil] at e
  have hN : (LL sig n).ObjOK ((LL sig n).src δ) := hLL.src_ok _ (hO.deg_ok _ hδ)
  unfold nf
  rw [e, hLL.src_comp _ _ (hO.norm_tgt _ _ hN (by intro f hf; cases hf))]

/-- Normal forms agree along a zigzag of degeneracies: the relation they generate. -/
theorem nf_deg' (hL : LabelLawful sig) (n : Nat) {δ : (LL sig n).Mor}
    (hδ : ((labOps sig).iter n).Deg δ) {X Y : (LL sig n).Obj} (hX : (LL sig n).src δ = X)
    (hY : (LL sig n).tgt δ = Y) : nf sig n X = nf sig n Y := by
  subst hX hY; exact (nf_deg hL n hδ).symm

/-! ## The predicate on dense diagrams -/

/-- The two sides compared at a point of a dense diagram. -/
def sidesD (P : CheckedPres) (m : Nat) (D : (LL P.sig m).Obj) (p : List Height) :
    Option ((LL P.sig m).Obj × (LL P.sig m).Obj) := do
  let c ← labD P.sig m D p
  let ⟨k, cg⟩ ← coneOf P c.gen
  let G ← decD P.sig k cg
  let G' ← idTo P.sig k m G
  let e ← (NbOps.iter (labLevel P.sig) m).nbhd D p
  let N ← (NbOps.iter (labLevel P.sig) m).restrict D e
  pure (N, G')

/-- The local typing condition at a point of a dense diagram. -/
def PointTypedD (P : CheckedPres) (m : Nat) (D : (LL P.sig m).Obj) (p : List Height) : Prop :=
  (∃ c, labD P.sig m D p = some c ∧ c.ori = .pos) ∧
  ∃ N G, sidesD P m D p = some (N, G) ∧ nf P.sig m N = nf P.sig m G

/-- Local typing of a dense diagram: every point of `𝒢ᵐ(D)` is typed. -/
def LocalTypedD (P : CheckedPres) (m : Nat) (D : (LL P.sig m).Obj) : Prop :=
  ∀ p, (PtOps.iter (labLevel P.sig) m).le D p p → PointTypedD P m D p

theorem sides_eq_sidesD (P : CheckedPres) (m : Nat) {d : Diag m} {D : (LL P.sig m).Obj}
    (hD : decD P.sig m d = some D) (p : List Height) : sides P m d p = sidesD P m D p := by
  unfold sides sidesD
  rw [labelAt_eq_labD m hD, hD]
  rfl

/-- **The code predicate is the dense predicate of the decoding.** -/
theorem localTyped_iff_D (P : CheckedPres) (m : Nat) {d : Diag m} {D : (LL P.sig m).Obj}
    (hD : decD P.sig m d = some D) : LocalTyped P m d ↔ LocalTypedD P m D := by
  rw [localTyped_iff_dense P m hD]
  unfold LocalTypedD PointTypedD
  simp only [sides_eq_sidesD P m hD]

/-! ## What a restriction records, and pullback along identities -/

theorem mapM_range_inv {α : Type} {g : Nat → Option α} :
    ∀ n {l : List α}, (List.range n).mapM g = some l →
      l.length = n ∧ ∀ i (hi : i < l.length), g i = some l[i]
  | 0, l, h => by
    simp only [List.range_zero, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, l, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, List.mapM_cons, List.mapM_nil,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨l₁, h₁, l₂, ⟨y, hy, a, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hlen, hget⟩ := mapM_range_inv n h₁
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    rw [List.getElem_append]
    split
    · exact hget i _
    · simp only [List.length_append, List.length_singleton] at hi
      obtain rfl : i = n := by omega
      simpa [hlen] using hy

theorem mapM_range_map {α : Type} {g : Nat → Option α} {F : Nat → α} {n : Nat}
    (h : ∀ i, i < n → g i = some (F i)) : (List.range n).mapM g = some ((List.range n).map F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, ih (fun i hi => h i (by omega)), List.map_append]
    simp [h n (by omega)]

variable {L : Level} (O : NbOps L)

theorem restrictZ_spec {X : Zigzag L} {lo hi : Nat} {ss : List Emb} {N : Zigzag L}
    (h : restrictZ O X (.win lo hi ss) = some N) :
    lo ≤ hi ∧ hi ≤ X.len ∧ ss.length = 2 * (hi - lo) + 1 ∧ ∃ _ : N.len = hi - lo,
      (∀ i (hi' : i < N.len + 1), ∃ (hx : lo + i < X.len + 1) (e : Emb), ss[2 * i]? = some e ∧
        O.restrict (X.reg ⟨lo + i, hx⟩) e = some (N.reg ⟨i, hi'⟩)) ∧
      (∀ j (hj : j < N.len), ∃ (hx : lo + j < X.len) (e : Emb), ss[2 * j + 1]? = some e ∧
        O.restrict (X.sing ⟨lo + j, hx⟩) e = some (N.sing ⟨j, hj⟩) ∧
        (∃ e', O.pullback (X.fwd ⟨lo + j, hx⟩) e = some (e', N.fwd ⟨j, hj⟩)) ∧
        (∃ e', O.pullback (X.bwd ⟨lo + j, hx⟩) e = some (e', N.bwd ⟨j, hj⟩))) := by
  unfold restrictZ at h
  dsimp only at h
  by_cases hg : hi < lo ∨ X.len < hi ∨ ss.length ≠ 2 * (hi - lo) + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨regs, hregs, sings, hsings, fwds, hfwds, bwds, hbwds, h⟩ := h
  split at h
  · rename_i hl
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨lr, gr⟩ := mapM_range_inv _ hregs
    obtain ⟨ls, gs⟩ := mapM_range_inv _ hsings
    obtain ⟨lf, gf⟩ := mapM_range_inv _ hfwds
    obtain ⟨lb, gb⟩ := mapM_range_inv _ hbwds
    refine ⟨by omega, by omega, by omega, rfl, fun i hi' => ?_, fun j hj => ?_⟩
    · simp only at hi'
      have e := gr i (by omega)
      split at e
      · rename_i hx
        simp only [Option.bind_some, Option.bind_eq_some_iff, nthO] at e
        obtain ⟨e', he', hr⟩ := e
        exact ⟨hx, e', he', hr⟩
      · simp at e
    · simp only at hj
      have e1 := gs j (by omega)
      have e2 := gf j (by omega)
      have e3 := gb j (by omega)
      split at e1
      · rename_i hx
        simp only [hx, dite_true, Option.bind_some, Option.bind_eq_some_iff, nthO] at e1 e2 e3
        obtain ⟨x1, hx1, hr⟩ := e1
        obtain ⟨x2, hx2, r2, hr2, hr2'⟩ := e2
        obtain ⟨x3, hx3, r3, hr3, hr3'⟩ := e3
        rw [hx1] at hx2 hx3
        cases hx2; cases hx3
        simp only [pure, Option.some.injEq] at hr2' hr3'
        refine ⟨hx, x1, hx1, hr, ⟨r2.1, ?_⟩, ⟨r3.1, ?_⟩⟩
        · rw [hr2, Option.some.injEq]
          exact Prod.ext rfl (by simp [hr2'])
        · rw [hr3, Option.some.injEq]
          exact Prod.ext rfl (by simp [hr3'])
      · simp at e1
  · cases h

theorem dite_some_beq {c : Prop} [Decidable c] (hc : c) (a b : Nat) :
    ((if _ : c then some a else none) == some b) = true ↔ a = b := by
  simp [hc]

theorem eq_some_of_exists {α : Type} {x : Option α} {a : α} (h : ∃ r, x = some r ∧ r = a) :
    x = some a := by
  obtain ⟨r, hr, rfl⟩ := h; exact hr

theorem range_filter_eq (m i : Nat) (hi : i < m) (p : Nat → Bool)
    (hp : ∀ k, k < m → (p k = true ↔ k = i)) : (List.range m).filter p = [i] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append]
    by_cases him : i = m
    · subst him
      have : (List.range i).filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        have := List.mem_range.mp hk
        simp [(hp k (by omega)).not.mpr (by omega)]
      simp [this, (hp i (by omega)).mpr rfl]
    · rw [ih (by omega) (fun k hk => hp k (by omega))]
      simp [(hp m (by omega)).not.mpr (Ne.symm him)]

/-- **Pullback along an identity** is the identity on the restriction, one level up. -/
theorem pullbackZ_id
    (hO : ∀ A e N, O.restrict A e = some N → O.pullback (L.id A) e = some (e, L.id N))
    (X : Zigzag L) (E : Emb) (N : Zigzag L) (h : restrictZ O X E = some N) :
    pullbackZ O (ZMap.id X) E = some (E, ZMap.id N) := by
  cases E with
  | pt => simp [restrictZ] at h
  | win lo hi ss =>
  obtain ⟨hlh, hhi, hlen, hN, hR, hS⟩ := restrictZ_spec O h
  unfold pullbackZ
  dsimp only
  have hlo : lo < (ZMap.id X).cod.len + 1 := by simp only [ZMap.id]; omega
  have hhi' : hi < (ZMap.id X).cod.len + 1 := by simp only [ZMap.id]; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [ZMap.id]; omega))]
  simp only [hlo, hhi', ↓reduceDIte, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [ZMap.id]; omega))]
  dsimp only [ZMap.id]
  apply eq_some_of_exists
  refine mapM_bind_some (Q := fun j y => ∃ e, ∃ hj : j < N.len, ss[2 * j + 1]? = some e ∧
    y = (j, e, L.id (N.sing ⟨j, hj⟩))) (S := (· = _)) ?_ ?_
  · intro j hj
    obtain ⟨hx, e, he, hr, -⟩ := hS j (by omega)
    refine ⟨_, ?_, e, by omega, he, rfl⟩
    simp only [hx, ↓reduceDIte, show ¬ (lo + j < lo ∨ hi ≤ lo + j) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, nthO, he, Option.bind_some, hO _ _ _ hr]
    rfl
  intro SP hSPlen hSP
  refine mapM_bind_some (Q := fun i y => ss[2 * i]? = some y) (S := (· = _)) ?_ ?_
  · intro i hi2
    rw [range_filter_eq _ i (by omega) _ (fun k hk => by
      exact (dite_some_beq (by omega) _ _).trans (by omega))]
    obtain ⟨hx, e, he, hr⟩ := hR i (by omega)
    refine ⟨e, ?_, he⟩
    simp only [hx, ↓reduceDIte, nthO, he, Option.bind_some, hO _ _ _ hr]
    rfl
  intro RE hRElen hRE
  refine mapM_bind_some (Q := fun k y => ∃ hk : k < N.len + 1, y = L.id (N.reg ⟨k, hk⟩))
    (S := (· = _)) ?_ ?_
  · intro k hk
    obtain ⟨hx, e, he, hr⟩ := hR k (by omega)
    refine ⟨_, ?_, by omega, rfl⟩
    simp only [hx, ↓reduceDIte, nthO, he, Option.bind_some, hO _ _ _ hr]
    rfl
  intro RC hRClen hRC
  obtain ⟨l1, l2, l3⟩ := interleave_spec RE SP (hi - lo) (by omega) (by omega)
  have hD : (List.range (2 * (hi - lo) + 1)).filterMap (fun x =>
      if x % 2 = 0 then nthO RE (x / 2) else Option.map (fun x => x.2.1) (nthO SP (x / 2))) = ss := by
    apply List.ext_getElem?
    intro x
    by_cases hx : x < 2 * (hi - lo) + 1
    · obtain ⟨i, rfl | rfl⟩ : ∃ i, x = 2 * i ∨ x = 2 * i + 1 := ⟨x / 2, by omega⟩
      · rw [l2 i (by omega)]; exact (hRE i (by omega)).symm
      · rw [l3 i (by omega)]
        obtain ⟨e, hj, he, hy⟩ := hSP i (by omega)
        rw [he, hy]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  simp only [hD, h, Option.bind_some]
  have hfst : ∀ j : Fin SP.length, (SP.get j).1 = j.val := by
    intro j
    obtain ⟨e, hj, he, hy⟩ := hSP j.val j.isLt
    simp [List.get_eq_getElem, hy]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hN, hN, by omega, by omega, fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := hfst ⟨j, hj⟩
    simp only [List.get_eq_getElem] at this
    omega⟩)]
  refine ⟨_, rfl, Prod.ext rfl ?_⟩
  dsimp only
  refine zmap_ext rfl rfl (fun j => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_)
  · have hj := j.isLt
    simp only at hj
    have := hfst ⟨j.val, by omega⟩
    simpa using this
  · have hj := j.isLt
    simp only at hj
    obtain ⟨e, hj', he, hy⟩ := hSP j.val (by omega)
    simp [List.get_eq_getElem, hy]
  · simp only [hfst, Fin.val_cast, Fin.eta, Fin.cast_eq_self]
    rw [regDual_self]
  · have hi3 := i.isLt
    simp only at hi3
    obtain ⟨hk, hy⟩ := hRC i.val (by omega)
    simp [List.get_eq_getElem, hy]

omit O in
/-- Pullback along an identity is the identity on the restriction, in every dimension. -/
theorem pullback_id_iter (L : Level) : ∀ (n : Nat) (A : (L.iter n).Obj) (e : Emb)
    (N : (L.iter n).Obj), (NbOps.iter L n).restrict A e = some N →
      (NbOps.iter L n).pullback ((L.iter n).id A) e = some (e, (L.iter n).id N)
  | 0, A, e, N, h => by
    cases e with
    | pt => simp only [NbOps.iter, NbOps.base] at h ⊢; cases h; rfl
    | win => simp [NbOps.iter, NbOps.base] at h
  | n + 1, A, e, N, h => pullbackZ_id _ (pullback_id_iter L n) A e N h

/-! ## Neighbourhood restrictions, read off locally -/

/-- The restricted neighbourhood of a point at a regular height, from its slice. -/
def resReg (A : L.Obj) (q : List Height) : Option (Zigzag L) :=
  (O.nbhd A q).bind fun e => (O.restrict A e).map Zigzag.identity

/-- The restricted neighbourhood of a point at a singular height, from its cospan. -/
def resSing (A S B : L.Obj) (fA fB : L.Mor) (q : List Height) : Option (Zigzag L) :=
  (O.nbhd S q).bind fun e =>
    (O.pullback fA e).bind fun pA => (O.pullback fB e).bind fun pB =>
      (O.restrict A pA.1).bind fun RA => (O.restrict S e).bind fun SS =>
        (O.restrict B pB.1).map fun RB =>
          { len := 1, reg := fun i => if i.val = 0 then RA else RB, sing := fun _ => SS,
            fwd := fun _ => pA.2, bwd := fun _ => pB.2 }

theorem nbRes_reg (Z : Zigzag L) (i : Nat) (h : i < Z.len + 1) (q : List Height) :
    (nbhdZ O Z (.regular i :: q)).bind (restrictZ O Z) = resReg O (Z.reg ⟨i, h⟩) q := by
  simp only [nbhdZ, h, ↓reduceDIte, resReg, Option.bind_eq_bind]
  rcases O.nbhd (Z.reg ⟨i, h⟩) q with _ | e
  · rfl
  simp only [Option.bind_some]
  unfold restrictZ
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
  simp only [Nat.sub_self, Nat.zero_add, List.range_one, List.range_zero, List.mapM_cons,
    List.mapM_nil, Nat.add_zero, Nat.mul_zero, nthO, List.getElem?_cons_zero, h, ↓reduceDIte,
    Option.bind_some, Option.bind_eq_bind, Option.pure_def]
  rcases O.restrict (Z.reg ⟨i, h⟩) e with _ | N
  · rfl
  simp only [Option.bind_some, Option.map_some, List.length_singleton, List.length_nil, and_self,
    ↓reduceDIte, Option.some.injEq]
  have h0 : i - i = 0 := Nat.sub_self i
  exact zigzag_ext (by simp [Zigzag.identity]) (fun j => by simp [Zigzag.identity])
    (fun j => absurd j.isLt (by simp)) (fun j => absurd j.isLt (by simp))
    (fun j => absurd j.isLt (by simp))

theorem nbRes_sing (Z : Zigzag L) (j : Nat) (h : j < Z.len) (q : List Height) :
    (nbhdZ O Z (.singular j :: q)).bind (restrictZ O Z) =
      resSing O (Z.reg ⟨j, by omega⟩) (Z.sing ⟨j, h⟩) (Z.reg ⟨j + 1, by omega⟩) (Z.fwd ⟨j, h⟩)
        (Z.bwd ⟨j, h⟩) q := by
  simp only [nbhdZ, h, ↓reduceDIte, resSing, Option.bind_eq_bind]
  rcases O.nbhd (Z.sing ⟨j, h⟩) q with _ | e
  · rfl
  simp only [Option.bind_some]
  rcases hA : O.pullback (Z.fwd ⟨j, h⟩) e with _ | ⟨eA, fA⟩
  · rfl
  rcases hB : O.pullback (Z.bwd ⟨j, h⟩) e with _ | ⟨eB, fB⟩
  · rfl
  simp only [Option.bind_some]
  unfold restrictZ
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
  have h1 : j + 1 - j = 1 := by omega
  simp only [h1, Nat.zero_add, List.range_succ, List.range_zero, List.nil_append, List.mapM_append,
    List.mapM_cons, List.mapM_nil, Nat.add_zero, Nat.mul_zero, Nat.mul_one, nthO,
    show j < Z.len + 1 by omega, show j + 1 < Z.len + 1 by omega, h, ↓reduceDIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hA, hB, Option.bind_some, Option.bind_eq_bind,
    Option.pure_def, show (2 : Nat) = 0 + 1 + 1 from rfl]
  rcases O.restrict (Z.reg ⟨j, by omega⟩) eA with _ | RA
  · rfl
  rcases O.restrict (Z.sing ⟨j, h⟩) e with _ | SS
  · simp
  rcases O.restrict (Z.reg ⟨j + 1, by omega⟩) eB with _ | RB
  · simp
  simp only [Option.bind_some, Option.map_some, List.length_append, List.length_singleton]
  rw [dite_eq_left_of_eq_true (eq_true (by simp))]
  congr 1
  refine zigzag_ext (by simp) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · obtain ⟨i, hi⟩ := i
    dsimp only at hi
    rcases i with _ | _ | i
    · rfl
    · rfl
    · omega
  all_goals (obtain ⟨i, hi⟩ := i; dsimp only at hi; obtain rfl : i = 0 := (by omega); rfl)

/-! ## A weak unit normalises like an identity -/

/-- The degeneracy of the identity zigzag on `N` into the weak unit on `N`. -/
def unitDeg {L : Level} (N : L.Obj) : ZMap L where
  dom := Zigzag.identity N
  cod := Zigzag.weakUnit N
  sing := Fin.elim0
  reg := regDual Fin.elim0
  singC := Fin.elim0
  regC := fun _ => L.id N

theorem unitDeg_deg {L : Level} (hL : Lawful L) {O : NormOps L} (hO : O.Correct) {N : L.Obj}
    (hN : L.ObjOK N) : NormOps.DegZ O.Deg (unitDeg N) where
  ok :=
    { dom_ok := ⟨fun _ => hN, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      cod_ok := ⟨fun _ => hN, fun _ => hN, fun _ => hL.id_ok _ hN, fun _ => hL.id_ok _ hN,
        fun _ => hL.src_id _, fun _ => hL.tgt_id _, fun _ => hL.src_id _, fun _ => hL.tgt_id _⟩
      mono := fun j => j.elim0
      reg_eq := rfl
      singC_ok := fun j => j.elim0
      regC_ok := fun _ => hL.id_ok _ hN
      singC_src := fun j => j.elim0
      singC_tgt := fun j => j.elim0
      regC_src := fun _ => hL.src_id _
      regC_tgt := fun _ => hL.tgt_id _
      left := fun _ j => j.elim0
      right := fun _ j => j.elim0
      inner := fun j => j.elim0
      empty := fun _ _ => rfl }
  strict := fun j => j.elim0
  singC := fun j => j.elim0
  regC := fun _ => hO.deg_id _ hN
  unhit := fun _ _ => by
    change O.Deg (L.comp (L.id N) (L.id N))
    rw [show L.comp (L.id N) (L.id N) = L.id N by
      have := hL.id_comp (L.id N) (hL.id_ok _ hN); rwa [hL.src_id] at this]
    exact hO.deg_id _ hN

/-- **A weak unit has the normal form of the identity.** -/
theorem nf_weakUnit (hL : LabelLawful sig) (n : Nat) {N : (LL sig n).Obj}
    (hN : (LL sig n).ObjOK N) :
    nf sig (n + 1) (Zigzag.weakUnit N) = nf sig (n + 1) (Zigzag.identity N) :=
  nf_deg hL (n + 1) (δ := unitDeg N)
    (unitDeg_deg ((lawful_labLevel hL).iter n) (labOps_correct hL n) hN)

/-! ## Invariance under inserting identity levels at the top -/

/-- A degeneracy that inserts identity levels at the top level only: the components are
identities, and every singular height of the codomain that is not hit is an identity level. -/
structure TopDeg {L : Level} (δ : ZMap L) : Prop where
  ok : δ.OK
  strict : StrictMono δ.sing
  singC : ∀ j, δ.singC j = L.id (δ.dom.sing j)
  regC : ∀ i, δ.regC i = L.id (δ.dom.reg (δ.reg i))
  unhitF : ∀ t, (∀ k, δ.sing k ≠ t) → δ.cod.fwd t = L.id (δ.cod.reg t.castSucc)
  unhitB : ∀ t, (∀ k, δ.sing k ≠ t) → δ.cod.bwd t = L.id (δ.cod.reg t.succ)

section TopDeg

variable {L : Level} (hL : Lawful L) {δ : ZMap L} (hδ : TopDeg δ)
include hL hδ

theorem TopDeg.reg_eq (i : Fin (δ.cod.len + 1)) : δ.cod.reg i = δ.dom.reg (δ.reg i) := by
  rw [← hδ.ok.regC_tgt i, hδ.regC i, hL.tgt_id]

omit hL in
theorem TopDeg.reg_castSucc (k : Fin δ.dom.len) : δ.reg (δ.sing k).castSucc = k.castSucc := by
  rw [hδ.ok.reg_eq]; exact regDual_castSucc_hit hδ.strict k

omit hL in
theorem TopDeg.reg_succ (k : Fin δ.dom.len) : δ.reg (δ.sing k).succ = k.succ := by
  rw [hδ.ok.reg_eq]; exact regDual_succ_hit hδ.strict k

theorem TopDeg.sing_eq (k : Fin δ.dom.len) : δ.cod.sing (δ.sing k) = δ.dom.sing k := by
  rw [← hδ.ok.singC_tgt k, hδ.singC k, hL.tgt_id]

theorem TopDeg.fwd_eq (k : Fin δ.dom.len) : δ.cod.fwd (δ.sing k) = δ.dom.fwd k := by
  have e := hδ.ok.left _ k (hδ.reg_castSucc k) rfl
  rw [hδ.singC k, hδ.regC, hδ.reg_castSucc k] at e
  have h1 := hL.comp_id _ (hδ.ok.dom_ok.fwd_ok k)
  rw [hδ.ok.dom_ok.fwd_tgt] at h1
  have h2 := hL.id_comp _ (hδ.ok.cod_ok.fwd_ok (δ.sing k))
  rw [hδ.ok.cod_ok.fwd_src, hδ.reg_eq hL, hδ.reg_castSucc k] at h2
  rw [← h1, e, h2]

theorem TopDeg.bwd_eq (k : Fin δ.dom.len) : δ.cod.bwd (δ.sing k) = δ.dom.bwd k := by
  have e := hδ.ok.right _ k (hδ.reg_succ k) rfl
  rw [hδ.singC k, hδ.regC, hδ.reg_succ k] at e
  have h1 := hL.comp_id _ (hδ.ok.dom_ok.bwd_ok k)
  rw [hδ.ok.dom_ok.bwd_tgt] at h1
  have h2 := hL.id_comp _ (hδ.ok.cod_ok.bwd_ok (δ.sing k))
  rw [hδ.ok.cod_ok.bwd_src, hδ.reg_eq hL, hδ.reg_succ k] at h2
  rw [← h1, e, h2]

theorem TopDeg.unhit_sing (t : Fin δ.cod.len) (ht : ∀ k, δ.sing k ≠ t) :
    δ.cod.sing t = δ.cod.reg t.castSucc ∧ δ.cod.reg t.succ = δ.cod.reg t.castSucc := by
  have a := hδ.ok.cod_ok.fwd_tgt t
  have b := hδ.ok.cod_ok.bwd_tgt t
  rw [hδ.unhitF t ht, hL.tgt_id] at a
  rw [hδ.unhitB t ht, hL.tgt_id] at b
  exact ⟨a.symm, b.trans a.symm⟩

end TopDeg

/-- A top-level degeneracy is one of N3's degeneracies. -/
theorem TopDeg.degZ {L : Level} (hL : Lawful L) {O : NormOps L} (hO : O.Correct) {δ : ZMap L}
    (hδ : TopDeg δ) : NormOps.DegZ O.Deg δ where
  ok := hδ.ok
  strict := hδ.strict
  singC j := by rw [hδ.singC j]; exact hO.deg_id _ (hδ.ok.dom_ok.sing_ok j)
  regC i := by rw [hδ.regC i]; exact hO.deg_id _ (hδ.ok.dom_ok.reg_ok _)
  unhit t ht := by
    rw [hδ.regC, hδ.unhitF t ht, ← hδ.reg_eq hL]
    have := hL.id_comp _ (hL.id_ok _ (hδ.ok.cod_ok.reg_ok t.castSucc))
    rw [hL.src_id] at this
    rw [this]
    exact hO.deg_id _ (hδ.ok.cod_ok.reg_ok _)

/-- `resSing` on an identity level is the weak unit on the restriction. -/
theorem resSing_id (L : Level) (n : Nat) (A : (L.iter n).Obj) (q : List Height) :
    resSing (NbOps.iter L n) A A A ((L.iter n).id A) ((L.iter n).id A) q =
      ((NbOps.iter L n).nbhd A q).bind fun e =>
        ((NbOps.iter L n).restrict A e).map Zigzag.weakUnit := by
  unfold resSing
  rcases (NbOps.iter L n).nbhd A q with _ | e
  · rfl
  simp only [Option.bind_some]
  rcases hr : (NbOps.iter L n).restrict A e with _ | N
  · rcases (NbOps.iter L n).pullback ((L.iter n).id A) e with _ | ⟨eA, fA⟩
    · rfl
    simp only [Option.bind_some]
    rcases (NbOps.iter L n).restrict A eA <;> simp
  · simp only [pullback_id_iter L n A e N hr, Option.bind_some, hr, Option.map_some]
    congr 1
    refine zigzag_ext rfl (fun i => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    by_cases h : i.val = 0 <;> simp [h, Zigzag.weakUnit]

/-! ### The comparison of two points -/

variable (P : CheckedPres)

/-- The restricted neighbourhood of a point. -/
def nbRes (m : Nat) (D : (LL P.sig m).Obj) (p : List Height) : Option (LL P.sig m).Obj :=
  ((NbOps.iter (labLevel P.sig) m).nbhd D p).bind ((NbOps.iter (labLevel P.sig) m).restrict D)

/-- The reference side at a label. -/
def refSide (m : Nat) (c : Cell0) : Option (LL P.sig m).Obj := do
  let ⟨k, cg⟩ ← coneOf P c.gen
  let G ← decD P.sig k cg
  idTo P.sig k m G

theorem pointTypedD_iff (m : Nat) (D : (LL P.sig m).Obj) (p : List Height) :
    PointTypedD P m D p ↔ ∃ c, labD P.sig m D p = some c ∧ c.ori = .pos ∧
      ∃ G, refSide P m c = some G ∧ ∃ N, nbRes P m D p = some N ∧ nf P.sig m N = nf P.sig m G := by
  unfold PointTypedD sidesD refSide nbRes
  rcases labD P.sig m D p with _ | c
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left']
  rcases coneOf P c.gen with _ | ⟨k, cg⟩
  · simp
  simp only [Option.bind_some]
  rcases decD P.sig k cg with _ | G
  · simp
  simp only [Option.bind_some]
  rcases idTo P.sig k m G with _ | G'
  · simp
  simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
  rcases (NbOps.iter (labLevel P.sig) m).nbhd D p with _ | e
  · simp
  simp only [Option.bind_some]
  rcases (NbOps.iter (labLevel P.sig) m).restrict D e with _ | N
  · simp
  simp

/-- Two points are equally typed when they carry the same label and their restricted
neighbourhoods have the same normal form. -/
theorem pointTypedD_congr {m : Nat} {D D' : (LL P.sig m).Obj} {p p' : List Height}
    (hl : labD P.sig m D p = labD P.sig m D' p')
    (hn : ∀ G, (∃ N, nbRes P m D p = some N ∧ nf P.sig m N = G) ↔
      (∃ N, nbRes P m D' p' = some N ∧ nf P.sig m N = G)) :
    PointTypedD P m D p ↔ PointTypedD P m D' p' := by
  rw [pointTypedD_iff, pointTypedD_iff, hl]
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun G => and_congr_right fun _ => hn _

theorem pointTypedD_eq {m : Nat} {D D' : (LL P.sig m).Obj} {p p' : List Height}
    (hl : labD P.sig m D p = labD P.sig m D' p') (hn : nbRes P m D p = nbRes P m D' p') :
    PointTypedD P m D p ↔ PointTypedD P m D' p' :=
  pointTypedD_congr P hl (fun _ => by rw [hn])

/-! ### The theorem -/

/-- Restrictions of a valid diagram to its minimal neighbourhoods are valid (at one level).
This is the one input the top-level theorem takes about the slices; it is a consequence of
the map-level pullback theory, which is not yet proved here. -/
def NbhdValid (n : Nat) : Prop :=
  ∀ (A : (LL P.sig n).Obj) q e N, (LL P.sig n).ObjOK A →
    (NbOps.iter (labLevel P.sig) n).nbhd A q = some e →
      (NbOps.iter (labLevel P.sig) n).restrict A e = some N → (LL P.sig n).ObjOK N

variable {P}

theorem le_reg_iff {n : Nat} (Z : Zigzag (LL P.sig n)) (i : Nat) (q : List Height) :
    (PtOps.iter (labLevel P.sig) (n + 1)).le Z (.regular i :: q) (.regular i :: q) ↔
      ∃ h : i < Z.len + 1, (PtOps.iter (labLevel P.sig) n).le (Z.reg ⟨i, h⟩) q q := by
  simp [PtOps.iter, PtOps.zz, leZ]

theorem le_sing_iff {n : Nat} (Z : Zigzag (LL P.sig n)) (j : Nat) (q : List Height) :
    (PtOps.iter (labLevel P.sig) (n + 1)).le Z (.singular j :: q) (.singular j :: q) ↔
      ∃ h : j < Z.len, (PtOps.iter (labLevel P.sig) n).le (Z.sing ⟨j, h⟩) q q := by
  simp [PtOps.iter, PtOps.zz, leZ]

theorem nbRes_reg' {n : Nat} (Z : Zigzag (LL P.sig n)) (i : Fin (Z.len + 1)) (q : List Height) :
    nbRes P (n + 1) Z (.regular i.val :: q) =
      resReg (NbOps.iter (labLevel P.sig) n) (Z.reg i) q :=
  nbRes_reg _ Z i.val i.isLt q

theorem nbRes_sing' {n : Nat} (Z : Zigzag (LL P.sig n)) (j : Fin Z.len) (q : List Height) :
    nbRes P (n + 1) Z (.singular j.val :: q) =
      resSing (NbOps.iter (labLevel P.sig) n) (Z.reg j.castSucc) (Z.sing j) (Z.reg j.succ)
        (Z.fwd j) (Z.bwd j) q :=
  nbRes_sing _ Z j.val j.isLt q

theorem labD_reg' {n : Nat} (Z : Zigzag (LL P.sig n)) (i : Fin (Z.len + 1)) (q : List Height) :
    labD P.sig (n + 1) Z (.regular i.val :: q) = labD P.sig n (Z.reg i) q := by
  simp [labD]

theorem labD_sing' {n : Nat} (Z : Zigzag (LL P.sig n)) (j : Fin Z.len) (q : List Height) :
    labD P.sig (n + 1) Z (.singular j.val :: q) = labD P.sig n (Z.sing j) q := by
  simp [labD]

/-- **Local typing is invariant under inserting identity levels at the top level.** -/
theorem localTypedD_topDeg (hL : LabelLawful P.sig) (n : Nat) (hV : NbhdValid P n)
    {δ : ZMap (LL P.sig n)} (hδ : TopDeg δ) :
    LocalTypedD P (n + 1) δ.cod ↔ LocalTypedD P (n + 1) δ.dom := by
  have hLw := (lawful_labLevel hL).iter n
  -- regular heights
  have hreg : ∀ (i : Fin (δ.cod.len + 1)) q,
      PointTypedD P (n + 1) δ.cod (.regular i.val :: q) ↔
        PointTypedD P (n + 1) δ.dom (.regular (δ.reg i).val :: q) := fun i q =>
    pointTypedD_eq P (by rw [labD_reg', labD_reg', hδ.reg_eq hLw])
      (by rw [nbRes_reg', nbRes_reg', hδ.reg_eq hLw])
  -- hit singular heights
  have hsing : ∀ (k : Fin δ.dom.len) q,
      PointTypedD P (n + 1) δ.cod (.singular (δ.sing k).val :: q) ↔
        PointTypedD P (n + 1) δ.dom (.singular k.val :: q) := fun k q =>
    pointTypedD_eq P (by rw [labD_sing', labD_sing', hδ.sing_eq hLw])
      (by rw [nbRes_sing', nbRes_sing', hδ.reg_eq hLw, hδ.reg_eq hLw, hδ.reg_castSucc,
        hδ.reg_succ, hδ.sing_eq hLw, hδ.fwd_eq hLw, hδ.bwd_eq hLw])
  -- unhit singular heights are identity levels
  have hun : ∀ (t : Fin δ.cod.len), (∀ k, δ.sing k ≠ t) → ∀ q,
      PointTypedD P (n + 1) δ.cod (.singular t.val :: q) ↔
        PointTypedD P (n + 1) δ.cod (.regular t.castSucc.val :: q) := by
    intro t ht q
    obtain ⟨hs, hr⟩ := hδ.unhit_sing hLw t ht
    have hR := hδ.ok.cod_ok.reg_ok t.castSucc
    refine pointTypedD_congr P (by rw [labD_sing', labD_reg', hs]) (fun G => ?_)
    rw [nbRes_sing', nbRes_reg', hδ.unhitF t ht, hδ.unhitB t ht, hs, hr, resSing_id]
    unfold resReg
    rcases he : (NbOps.iter (labLevel P.sig) n).nbhd (δ.cod.reg t.castSucc) q with _ | e
    · simp
    rcases hN : (NbOps.iter (labLevel P.sig) n).restrict (δ.cod.reg t.castSucc) e with _ | N
    · simp [hN]
    simp only [hN, Option.bind_some, Option.map_some]
    have hw := nf_weakUnit hL n (hV _ q e N hR he hN)
    constructor
    · rintro ⟨N', hN', rfl⟩; cases hN'; exact ⟨_, rfl, hw.symm⟩
    · rintro ⟨N', hN', rfl⟩; cases hN'; exact ⟨_, rfl, hw⟩
  constructor
  · intro hY p hp
    match p, hp with
    | .regular k :: q, hp =>
      obtain ⟨hk, hq⟩ := (le_reg_iff _ _ _).mp hp
      obtain ⟨i, hi⟩ := regDual_surj hδ.strict ⟨k, hk⟩
      rw [← hδ.ok.reg_eq] at hi
      have h1 := hreg i q
      rw [hi] at h1
      refine h1.mp (hY _ ((le_reg_iff _ _ _).mpr ⟨i.isLt, ?_⟩))
      rw [show (⟨i.val, i.isLt⟩ : Fin _) = i from rfl, hδ.reg_eq hLw, hi]
      exact hq
    | .singular k :: q, hp =>
      obtain ⟨hk, hq⟩ := (le_sing_iff _ _ _).mp hp
      refine (hsing ⟨k, hk⟩ q).mp (hY _ ((le_sing_iff _ _ _).mpr ⟨(δ.sing _).isLt, ?_⟩))
      rw [show (⟨(δ.sing ⟨k, hk⟩).val, (δ.sing _).isLt⟩ : Fin _) = δ.sing ⟨k, hk⟩ from rfl,
        hδ.sing_eq hLw]
      exact hq
  · intro hX p hp
    match p, hp with
    | .regular i :: q, hp =>
      obtain ⟨hi, hq⟩ := (le_reg_iff _ _ _).mp hp
      refine (hreg ⟨i, hi⟩ q).mpr (hX _ ((le_reg_iff _ _ _).mpr ⟨(δ.reg _).isLt, ?_⟩))
      rw [show (⟨(δ.reg ⟨i, hi⟩).val, (δ.reg _).isLt⟩ : Fin _) = δ.reg ⟨i, hi⟩ from rfl,
        ← hδ.reg_eq hLw]
      exact hq
    | .singular t :: q, hp =>
      obtain ⟨ht, hq⟩ := (le_sing_iff _ _ _).mp hp
      by_cases hhit : ∃ k, δ.sing k = ⟨t, ht⟩
      · obtain ⟨k, hk⟩ := hhit
        have h1 := hsing k q
        rw [hk] at h1
        refine h1.mpr (hX _ ((le_sing_iff _ _ _).mpr ⟨k.isLt, ?_⟩))
        rw [show (⟨k.val, k.isLt⟩ : Fin _) = k from rfl, ← hδ.sing_eq hLw, hk]
        exact hq
      · push Not at hhit
        obtain ⟨hs, -⟩ := hδ.unhit_sing hLw ⟨t, ht⟩ hhit
        refine (hun ⟨t, ht⟩ hhit q).mpr ((hreg _ q).mpr (hX _ ((le_reg_iff _ _ _).mpr
          ⟨(δ.reg _).isLt, ?_⟩)))
        rw [show (⟨(δ.reg (Fin.castSucc ⟨t, ht⟩)).val, (δ.reg _).isLt⟩ : Fin _) =
          δ.reg (Fin.castSucc ⟨t, ht⟩) from rfl, ← hδ.reg_eq hLw, ← hs]
        exact hq

/-- **For codes**: if `d` and `d'` decode to the two ends of a top-level degeneracy, they are
typed together. -/
theorem localTyped_topDeg (hL : LabelLawful P.sig) (n : Nat) (hV : NbhdValid P n)
    {δ : ZMap (LL P.sig n)} (hδ : TopDeg δ) {d d' : Diag (n + 1)}
    (hd : decD P.sig (n + 1) d = some δ.cod) (hd' : decD P.sig (n + 1) d' = some δ.dom) :
    LocalTyped P (n + 1) d ↔ LocalTyped P (n + 1) d' := by
  rw [localTyped_iff_D P _ hd, localTyped_iff_D P _ hd']
  exact localTypedD_topDeg hL n hV hδ

end Diagram.Typing
