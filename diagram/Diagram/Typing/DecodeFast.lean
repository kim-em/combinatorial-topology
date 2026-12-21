module

public import Diagram.Typing.SoundMor

/-!
# Diagram.Typing.DecodeFast — a kernel-friendly decoder, equal to `decD`

`decD` (`Diagram.Typing.Decode`) is the specification.  In the kernel it is slow because a
decoded rewrite decodes its own domain and codomain again (`decZM` calls `decZ` twice), and a
dense map's singular components decode their codomains once more.  The kernel evaluates
lazily and memoises only syntactically equal terms, so these repeated decodes of the same
slice through different terms multiply in every dimension: the decoded 5-cell of the
syllepsis took 28 s just to check that it decodes.

`decDF` decodes every slice once.  The legs of a zigzag are decoded against the slices that
were already decoded (`decZF`), and the components of a dense map against the slices of its
domain and codomain (`decZMF`):

* the codomain of a forward leg is the singular slice by definition of `slicesAux`;
* the codomain of a backward leg is the singular slice because splicing forward undoes
  splicing backward (`spliceFwd_spliceBwd`);
* the codomain of a singular component is compared with the candidate slice of the
  codomain (`compF`), and only on a mismatch (an unchecked code) is it decoded again.

Values are tabulated through lists (`optFnL`) so that every index reaches the same stored
value.  `decDF_eq : decDF sig n = decD sig n` holds for every code, checked or not, so every
theorem about `decD` applies.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

/-! ## Tabulated `optFn` -/

/-- `Option.map` over a list, stopping at the first `none`. -/
def mapO {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l =>
    match f a with
    | some b => (mapO f l).map (b :: ·)
    | none => none

theorem mapO_eq_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {l : List β}, mapO f xs = some l ↔
      ∃ h : l.length = xs.length, ∀ k (hk : k < xs.length), f xs[k] = some (l[k]'(h ▸ hk))
  | [], l => by
    cases l <;> simp [mapO]
  | a :: xs, l => by
    simp only [mapO]
    cases hfa : f a with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists]
      intro _ h
      have := h 0 (by simp)
      simp [hfa] at this
    | some b =>
      cases l with
      | nil =>
        simp only [List.length_nil, List.length_cons]
        constructor
        · intro h; cases hm : mapO f xs <;> simp [hm] at h
        · rintro ⟨h, -⟩; omega
      | cons c l =>
        constructor
        · intro h
          cases hm : mapO f xs with
          | none => simp [hm] at h
          | some l' =>
            simp only [hm, Option.map_some, Option.some.injEq, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hl, hk⟩ := mapO_eq_some.mp hm
            refine ⟨by simp [hl], fun k hk' => ?_⟩
            cases k with
            | zero => simpa using hfa
            | succ k => simpa using hk k (by simpa using hk')
        · rintro ⟨hl, hk⟩
          have h0 := hk 0 (by simp)
          simp only [List.getElem_cons_zero, hfa, Option.some.injEq] at h0
          subst h0
          have : mapO f xs = some l := mapO_eq_some.mpr
            ⟨by simpa using hl, fun k hk' => by
              have := hk (k + 1) (by simp; omega)
              simpa only [List.getElem_cons_succ] using this⟩
          simp [this]

/-- `optFn` through the list of values in index order: each value is computed once and
every index reaches the same stored value. -/
def optFnL {α : Type} (n : Nat) (f : Fin n → Option α) : Option (Fin n → α) :=
  match mapO f (List.finRange n) with
  | some l => if h : l.length = n then some (fun i => l.get (Fin.cast h.symm i)) else none
  | none => none

theorem optFnL_eq {α : Type} (n : Nat) (f : Fin n → Option α) : optFnL n f = optFn f := by
  unfold optFnL
  cases hm : mapO f (List.finRange n) with
  | some l =>
    obtain ⟨hl, hk⟩ := mapO_eq_some.mp hm
    simp only [List.length_finRange] at hl hk
    simp only [hl, dite_true]
    refine (optFn_eq_some.mpr fun i => ?_).symm
    simpa using hk i.val i.isLt
  | none =>
    cases ho : optFn f with
    | none => rfl
    | some g =>
      have hg := optFn_eq_some.mp ho
      have : mapO f (List.finRange n) = some (List.ofFn g) :=
        mapO_eq_some.mpr ⟨by simp, fun k hk => by simpa using hg ⟨k, by simpa using hk⟩⟩
      rw [hm] at this
      cases this

/-! ## Splicing forward undoes splicing backward -/

section Splice

variable {D R : Type} (o : LevelOps D R)

theorem spliceFwd_spliceBwd {pos : Nat} {cones : List (Cone R)} {cs cs' : List (Cospan R)}
    (h : spliceBwd o pos cones cs = .ok cs') : spliceFwd o pos cones cs' = .ok cs := by
  induction cones generalizing pos cs cs' with
  | nil => simp [spliceBwd] at h; subst h; rfl
  | cons c cones ih =>
    simp only [spliceBwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ite_false] at h
    cases hd : cs.drop (c.index - pos) with
    | nil => simp [hd, raise] at h
    | cons t rest =>
      simp only [hd] at h
      by_cases h2 : cs.length < c.index - pos + 1 ∨ t ≠ c.body.target
      · simp [h2, raise] at h
      simp only [h2, ite_false] at h
      obtain ⟨tail, htail, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have ht : t = c.body.target := by
        by_contra hne; exact h2 (Or.inr hne)
      subst ht
      have hA : (cs.take (c.index - pos)).length = c.index - pos := by simp; omega
      simp only [spliceFwd, h1, ite_false]
      have hlen : ¬ (cs.take (c.index - pos) ++ c.body.source ++ tail).length <
          c.index - pos + c.body.source.length := by simp; omega
      have hdrop : (cs.take (c.index - pos) ++ c.body.source ++ tail).drop (c.index - pos) =
          c.body.source ++ tail := by
        rw [List.append_assoc, List.drop_left' hA]
      have htake : (cs.take (c.index - pos) ++ c.body.source ++ tail).take (c.index - pos) =
          cs.take (c.index - pos) := by
        rw [List.append_assoc, List.take_left' hA]
      simp only [hlen, ite_false, hdrop, List.take_left' rfl, ne_eq, not_true_eq_false,
        List.drop_left' rfl, ih htail, bind, Except.bind, pure, Except.pure, htake]
      rw [← hd, List.take_append_drop]

end Splice

/-! ## One level of the fast decoder -/

section Lift

variable {D R : Type} [Inhabited D] (o : LevelOps D R) (L : Level)
  (dO : D → Option L.Obj) (dM : D → R → Option L.Mor)
  (dMX : D → L.Obj → D → L.Obj → R → Option L.Mor)

/-- A singular component: decoded against the candidate codomain slice `yc` (decoded `Y`)
when the witness lands on it, otherwise by the reference decoder `dM`. -/
def compF (x : D) (X : L.Obj) (yc : D) (Y : L.Obj) (w : R) : Option L.Mor :=
  letI := o.decD
  match o.fwd w x with
  | .ok t => if t = yc then dMX x X yc Y w else dM x w
  | .error _ => dM x w

/-- Decode a diagram of the next level, decoding each leg against the decoded slices. -/
def decZF (d : DiagN D R) : Option (Zigzag L) :=
  match slicesAux o d.source d.cospans with
  | .error _ => none
  | .ok sl => do
    let k := d.cospans.length
    let reg ← optFnL (k + 1) fun i => dO (sl.getD (2 * i.val) default)
    let sing ← optFnL k fun j => dO (sl.getD (2 * j.val + 1) default)
    let fwd ← optFnL k fun j => dMX (sl.getD (2 * j.val) default) (reg j.castSucc)
      (sl.getD (2 * j.val + 1) default) (sing j) d.cospans[j].fwd
    let bwd ← optFnL k fun j => dMX (sl.getD (2 * (j.val + 1)) default) (reg j.succ)
      (sl.getD (2 * j.val + 1) default) (sing j) d.cospans[j].bwd
    pure { len := k, reg, sing, fwd, bwd }

/-- Decode a sparse rewrite of the next level out of `d` (decoded `X`) whose codomain is
decoded `Y`. -/
def decZMF (d : DiagN D R) (X Y : Zigzag L) (cones : List (Cone R)) : Option (ZMap L) :=
  match spliceFwd o 0 cones d.cospans, slicesAux o d.source d.cospans,
      sparseToDense o.idR d.cospans cones with
  | .ok cs', .ok sl, some bs =>
    match slicesAux o d.source cs' with
    | .ok slY =>
      if h : (bs.flatMap ConeBody.source).length = X.len ∧ bs.length = Y.len then do
        let sm : Fin X.len → Fin Y.len := fun j => Fin.cast h.2 (denseMap bs (Fin.cast h.1.symm j))
        let singC ← optFnL X.len fun j =>
          compF o L dM dMX (sl.getD (2 * j.val + 1) default) (X.sing j)
            (slY.getD (2 * (sm j).val + 1) default) (Y.sing (sm j))
            ((bs.flatMap ConeBody.sing).getD j.val o.idR)
        pure { dom := X, cod := Y, sing := sm, reg := regDual sm, singC,
               regC := fun i => L.id (X.reg (regDual sm i)) }
      else none
    | .error _ => none
  | _, _, _ => none

/-- The fast map decoder agrees with the reference one on a rewrite `r` out of `d` (decoded
`X`) into `yc` (decoded `Y`), whenever `r` goes from `d` to `yc` either way. -/
def MorF : Prop :=
  ∀ d X yc Y r, dO d = some X → dO yc = some Y → (o.fwd r d = .ok yc ∨ o.bwd r yc = .ok d) →
    dMX d X yc Y r = dM d r

variable {o L dO dM dMX}

theorem decZF_eq (hM : MorF o L dO dM dMX) (d : DiagN D R) :
    decZF o L dO dMX d = decZ o L dO dM d := by
  unfold decZF decZ
  cases hsl : slicesAux o d.source d.cospans with
  | error => rfl
  | ok sl =>
  dsimp only
  obtain ⟨-, hsp⟩ := slicesAux_spec hsl
  simp only [optFnL_eq, bind, Option.bind]
  cases hreg : optFn fun i : Fin (d.cospans.length + 1) => dO (sl.getD (2 * i.val) default) with
  | none => rfl
  | some reg =>
    cases hsing : optFn fun j : Fin d.cospans.length => dO (sl.getD (2 * j.val + 1) default) with
    | none => rfl
    | some sing =>
      have hr := optFn_eq_some.mp hreg
      have hs := optFn_eq_some.mp hsing
      dsimp only
      have hf : (fun j : Fin d.cospans.length => dMX (sl.getD (2 * j.val) default) (reg j.castSucc)
          (sl.getD (2 * j.val + 1) default) (sing j) d.cospans[j].fwd) =
          fun j => dM (sl.getD (2 * j.val) default) d.cospans[j].fwd := by
        funext j
        exact hM _ _ _ _ _ (hr j.castSucc) (hs j) (Or.inl (hsp j.val j.isLt).1)
      have hb : (fun j : Fin d.cospans.length => dMX (sl.getD (2 * (j.val + 1)) default)
          (reg j.succ) (sl.getD (2 * j.val + 1) default) (sing j) d.cospans[j].bwd) =
          fun j => dM (sl.getD (2 * (j.val + 1)) default) d.cospans[j].bwd := by
        funext j
        exact hM _ _ _ _ _ (hr j.succ) (hs j) (Or.inr (hsp j.val j.isLt).2)
      rw [hf, hb]

theorem decZMF_eq (hM : MorF o L dO dM dMX) :
    MorF (succOps o) L.zz (decZ o L dO dM) (decZM o L dO dM)
      (fun d X _ Y r => decZMF o L dM dMX d X Y r) := by
  intro d X yc Y cones hX hY hdir
  -- the codomain code is `d` spliced forward
  have hyc : spliceFwd o 0 cones d.cospans = .ok yc.cospans ∧ yc.source = d.source := by
    rcases hdir with h | h
    · simp only [succOps] at h
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨hcs, rfl⟩
    · simp only [succOps] at h
      obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨spliceFwd_spliceBwd o hcs, rfl⟩
  obtain ⟨hcs, hsrc⟩ := hyc
  have hyc' : yc = ⟨d.source, yc.cospans⟩ := by cases yc; simp_all
  obtain ⟨slY, hslY, hkY, -, hsY, -, -⟩ := decZ_some hY
  obtain ⟨sl, hsl, hkX, -, hsX, -, -⟩ := decZ_some hX
  rw [hsrc] at hslY
  dsimp only
  unfold decZMF decZM
  rw [hX, hcs, hsl]
  cases hbs : sparseToDense o.idR d.cospans cones with
  | none => rfl
  | some bs =>
    dsimp only
    rw [← hyc', hY, hslY]
    dsimp only
    split
    · rename_i h
      simp only [optFnL_eq]
      congr 2
      funext j
      unfold compF
      split
      · rename_i t ht
        split
        · rename_i e
          subst e
          exact hM _ _ _ _ _ (hsX j) (hsY _) (Or.inl ht)
        · rfl
      · rfl
    · rfl

end Lift

/-! ## The fast decoder in every dimension -/

variable (sig : Signature)

/-- Fast decoders: diagrams, and rewrites out of a decoded domain into a decoded codomain
(the codomain code is only a candidate, used to share singular components). -/
def decF : (n : Nat) →
    (Diag n → Option (LL sig n).Obj) ×
      (Diag n → (LL sig n).Obj → Diag n → (LL sig n).Obj → Rew n → Option (LL sig n).Mor)
  | 0 => (fun c => some (show Cell0 from c),
      fun c _ _ _ r => dec0M (show Cell0 from c) (show Rew0 from r))
  | n + 1 =>
    letI := Diagram.Internal.instInhabitedDiag n
    (fun d => decZF (ops sig n) (LL sig n) (decF n).1 (decF n).2 (show DiagN (Diag n) (Rew n) from d),
     fun d X _ Y r => decZMF (ops sig n) (LL sig n) (dec sig n).2 (decF n).2
       (show DiagN (Diag n) (Rew n) from d) X Y (show List (Cone (Rew n)) from r))

theorem decF_eq : ∀ n, (decF sig n).1 = (dec sig n).1 ∧
    MorF (ops sig n) (LL sig n) (dec sig n).1 (dec sig n).2 (decF sig n).2
  | 0 => ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := decF_eq n
    let _ := Diagram.Internal.instInhabitedDiag n
    refine ⟨?_, ?_⟩
    · funext d
      change decZF (ops sig n) (LL sig n) (decF sig n).1 (decF sig n).2 d =
        decZ (ops sig n) (LL sig n) (dec sig n).1 (dec sig n).2 d
      rw [h1]
      exact decZF_eq h2 d
    · exact decZMF_eq h2

/-- The fast decoder of diagrams. -/
def decDF (n : Nat) (d : Diag n) : Option (LL sig n).Obj := (decF sig n).1 d

/-- **The fast decoder is the decoder.** -/
theorem decDF_eq (n : Nat) : decDF sig n = decD sig n := (decF_eq sig n).1

end Diagram.Typing
