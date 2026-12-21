module

public import Diagram.Internal.Cod

/-!
# Diagram.Internal.ConeMap — the cone checker against `ZMap.OK`

A sparse cone `c` over the slices `sl` of a diagram determines a dense zigzag map
`coneZMap o sl c ts` from its source window (the zigzag of `c.body.source`) to the one-cospan
zigzag `r₀ → ts ← rₘ` of its target: all source heights go to the one target height, the
regular map is the Wraith dual, the singular components are the cone's singular witnesses
and the regular components are identities.

`coneZMap_ok`: if `checkCone` accepts `c` and the window is valid, the map satisfies
`ZMap.OK`, in particular HRV's `left`, `right`, `inner` and `empty` conditions:

* `left`/`right`: the first (last) cone equation `r₀ → s₀ → ts = target.fwd`
  (`rₘ → s_{m-1} → ts = target.bwd`), against `reg.head?`/`reg.getLast?`;
* `inner`: adjacent singular witnesses agree on the regular slice between them, both being
  the regular witness `regⱼ₊₁` checked by `coneSteps`;
* `empty`: for an insertion (source length 0) the two target legs coincide.

The level must satisfy `CodOK`, `IdOK` (identity rewrites check) and `LeftUnit`
(`idR ≫ r = r` for checked `r`); `idOK_leftUnit_ops` proves the last two at every level of
`ops sig`, the successor case by showing that `compS` rebuilds a checked rewrite under
identity segments (`mergeSegs_spliceFwd`).  `checkR_coneZMap_ok` lifts the statement to
every cone of a checked rewrite (windows from `spliceFwd_window`, validity from
`sliceOK_window`), and `ops_checkR_coneZMap_ok` instantiates it at every level of `ops sig`.
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core Diagram.Theory.Shape

variable {D R : Type} {o : LevelOps D R}

theorem checkWitness_ok [Inhabited D] {sl : List D} {ci pos : Nat} {w : R} {ts : D}
    (h : checkWitness o sl ci pos w ts = .ok ()) :
    o.checkR w (sl.getD pos default) = .ok ts := by
  unfold checkWitness at h
  rcases h1 : nthE (o.dim + 1) sl pos with e | dom <;> simp only [h1, bind, Except.bind] at h
  · cases h
  rcases h2 : o.checkR w dom with e | cod <;> simp only [h2] at h
  · cases h
  rw [nthE_getD h1, h2]
  by_cases h3 : cod = ts
  · rw [h3]
  · let _ := o.decD
    simp [h3, raise] at h

theorem nthE_ok {α : Type} {d : Nat} {l : List α} {i : Nat} {x : α} (h : nthE d l i = .ok x) :
    nth? l i = some x := by
  simp only [nthE] at h
  split at h
  · rename_i a ha; simp at h; subst h; exact ha
  · simp [raise] at h

theorem nthE_of_isSome {α : Type} {d : Nat} {l : List α} {i : Nat} (h : (nth? l i).isSome) :
    ∃ x, nth? l i = some x ∧ nthE d l i = .ok x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact ⟨x, hx, by simp [nthE, hx]⟩

theorem coneSteps_ok [Inhabited D] {sl : List D} {ci base : Nat} {ts : D} :
    ∀ {j : Nat} {cs : List (Cospan R)} {ss rs : List R},
    coneSteps o sl ci base ts j cs ss rs = .ok () →
    ss.length = cs.length ∧ rs.length = cs.length + 1 ∧
    (∀ k r, rs[k]? = some r → o.checkR r (sl.getD (2 * (base + j + k)) default) = .ok ts) ∧
    (∀ k s, ss[k]? = some s → o.checkR s (sl.getD (2 * (base + j + k) + 1) default) = .ok ts) ∧
    (∀ k c s r r', cs[k]? = some c → ss[k]? = some s → rs[k]? = some r → rs[k + 1]? = some r' →
      o.comp (sl.getD (2 * (base + j + k)) default) c.fwd s = .ok r ∧
      o.comp (sl.getD (2 * (base + j + k + 1)) default) c.bwd s = .ok r') ∧
    (∀ k, k < cs.length → (nth? sl (2 * (base + j + k))).isSome ∧
      (nth? sl (2 * (base + j + k + 1))).isSome) := by
  intro j cs
  induction cs generalizing j with
  | nil =>
    intro ss rs h
    match ss, rs, h with
    | [], [r], h =>
      simp only [coneSteps] at h
      refine ⟨rfl, rfl, ?_, by simp, by simp, by simp⟩
      intro k r' hr
      cases k with
      | zero => simp at hr; subst hr; simpa using checkWitness_ok h
      | succ k => simp at hr
    | [], [], h => simp [coneSteps, raise] at h
    | [], _ :: _ :: _, h => simp [coneSteps, raise] at h
    | _ :: _, _, h => simp [coneSteps, raise] at h
  | cons c cs ih =>
    intro ss rs h
    match ss, rs, h with
    | s :: ss, r :: r' :: rs, h =>
      let _ := o.decR
      simp only [coneSteps, bind, Except.bind] at h
      rcases h1 : checkWitness o sl ci (2 * (base + j)) r ts with e | ⟨⟩ <;> simp only [h1] at h
      · cases h
      rcases h2 : checkWitness o sl ci (2 * (base + j) + 1) s ts with e | ⟨⟩ <;> simp only [h2] at h
      · cases h
      rcases h3 : nthE (o.dim + 1) sl (2 * (base + j)) with e | rj <;> simp only [h3] at h
      · cases h
      rcases h4 : nthE (o.dim + 1) sl (2 * (base + j + 1)) with e | rj₁ <;> simp only [h4] at h
      · cases h
      rcases h5 : o.comp rj c.fwd s with e | e₁ <;> simp only [h5] at h
      · cases h
      by_cases h6 : e₁ = r
      · simp only [h6, ne_eq, not_true_eq_false, ↓reduceIte] at h
        rcases h7 : o.comp rj₁ c.bwd s with e | e₂ <;> simp only [h7] at h
        · cases h
        by_cases h8 : e₂ = r'
        · simp only [h8, not_true_eq_false, ↓reduceIte] at h
          obtain ⟨l1, l2, hr, hs, hc, hn⟩ := ih h
          refine ⟨by simp [l1], by simp [l2], ?_, ?_, ?_, ?_⟩
          · intro k x hx
            cases k with
            | zero => simp at hx; subst hx; simpa using checkWitness_ok h1
            | succ k =>
              have := hr k x (by simpa using hx)
              rw [show base + j + (k + 1) = base + (j + 1) + k by omega]; exact this
          · intro k x hx
            cases k with
            | zero => simp at hx; subst hx; simpa using checkWitness_ok h2
            | succ k =>
              have := hs k x (by simpa using hx)
              rw [show base + j + (k + 1) = base + (j + 1) + k by omega]; exact this
          · intro k c' s' x x' hc' hs' hx hx'
            cases k with
            | zero =>
              simp at hc' hs' hx hx'; subst hc' hs' hx hx'
              rw [Nat.add_zero, Nat.add_zero, nthE_getD h3, nthE_getD h4, h5, h7, h6, h8]
              exact ⟨rfl, rfl⟩
            | succ k =>
              have := hc k c' s' x x' (by simpa using hc') (by simpa using hs') (by simpa using hx)
                (by simpa using hx')
              rw [show base + j + (k + 1) = base + (j + 1) + k by omega]; exact this
          · intro k hk
            cases k with
            | zero => simp [nthE_ok h3, nthE_ok h4]
            | succ k =>
              have := hn k (by simpa using hk)
              rw [show base + j + (k + 1) = base + (j + 1) + k by omega]; exact this
        · simp [h8, raise] at h
      · simp [h6, raise] at h
    | [], _, h => simp [coneSteps, raise] at h
    | _ :: _, [], h => simp [coneSteps, raise] at h
    | _ :: _, [_], h => simp [coneSteps, raise] at h

/-- What `checkCone` establishes, with `r₀`, `rₘ` the regular slices around the source block
and `ts` the target singular slice. -/
theorem checkCone_ok [Inhabited D] {sl : List D} {c : Cone R} (h : checkCone o sl c = .ok ()) :
    ∃ ts,
    o.checkR c.body.target.fwd (sl.getD (2 * c.index) default) = .ok ts ∧
    o.checkR c.body.target.bwd (sl.getD (2 * (c.index + c.body.source.length)) default) = .ok ts ∧
    c.body.reg.head? = some c.body.target.fwd ∧
    c.body.reg.getLast? = some c.body.target.bwd ∧
    coneSteps o sl c.index c.index ts 0 c.body.source c.body.sing c.body.reg = .ok () := by
  let _ := o.decR
  let _ := o.decD
  unfold checkCone at h
  simp only [bind, Except.bind] at h
  split at h
  · simp [raise] at h
  split at h
  · simp [raise] at h
  rcases h1 : nthE (o.dim + 1) sl (2 * c.index) with e | r₀ <;> simp only [h1] at h
  · cases h
  rcases h2 : nthE (o.dim + 1) sl (2 * (c.index + c.body.source.length)) with e | rm <;>
    simp only [h2] at h
  · cases h
  rcases h3 : o.checkR c.body.target.fwd r₀ with e | ts <;> simp only [h3] at h
  · cases h
  rcases h4 : o.checkR c.body.target.bwd rm with e | ts' <;> simp only [h4] at h
  · cases h
  by_cases h5 : ts = ts'
  · subst h5
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
    by_cases h6 : c.body.reg.head? = some c.body.target.fwd
    · simp only [h6, not_true_eq_false, ↓reduceIte] at h
      by_cases h7 : c.body.reg.getLast? = some c.body.target.bwd
      · simp only [h7, not_true_eq_false, ↓reduceIte] at h
        exact ⟨ts, by rw [nthE_getD h1]; exact h3, by rw [nthE_getD h2]; exact h4, h6, h7, h⟩
      · simp [h7, raise] at h
    · simp [h6, raise] at h
  · simp [h5, raise] at h

/-- Identity rewrites check (on valid objects). -/
def IdOK (o : LevelOps D R) : Prop := ∀ a, o.checkD a = .ok () → o.checkR o.idR a = .ok a

/-- Precomposition with the identity rewrite is the identity (on checked rewrites). -/
def LeftUnit (o : LevelOps D R) : Prop :=
  ∀ a r b, o.checkD a = .ok () → o.checkR r a = .ok b → o.comp a o.idR r = .ok r

theorem regDual_const_zero (len : Nat) (i : Fin 2) :
    (regDual (fun _ : Fin len => (⟨0, Nat.zero_lt_one⟩ : Fin 1)) i).val =
      if i.val = 0 then 0 else len := by
  simp only [regDual]
  rcases i with ⟨_ | _ | i, hi⟩
  · simp
  · simp
  · omega

variable (o) in
/-- **The dense map of one cone**: from its source block (the window of the domain zigzag)
to the one-cospan target zigzag `r₀ → ts ← rₘ`.  Every source height goes to the single
target height, the regular map is its Wraith dual, the singular components are the cone's
singular witnesses and the regular components are identities (codes are globular). -/
def coneZMap [Inhabited D] (sl : List D) (c : Cone R) (ts : D) : ZMap (opsLevel o) where
  dom := denseZigzag o (sl.drop (2 * c.index)) c.body.source
  cod := denseZigzag o [sl.getD (2 * c.index) default, ts,
    sl.getD (2 * (c.index + c.body.source.length)) default] [c.body.target]
  sing := fun _ => ⟨0, Nat.zero_lt_one⟩
  reg := regDual (fun _ => ⟨0, Nat.zero_lt_one⟩)
  singC j := ((sl.drop (2 * c.index)).getD (2 * j.val + 1) default,
    (c.body.sing[j.val]?).getD o.idR, ts)
  regC i :=
    let a := (sl.drop (2 * c.index)).getD
      (2 * (regDual (fun _ : Fin c.body.source.length => (⟨0, Nat.zero_lt_one⟩ : Fin 1)) i).val)
      default
    (a, o.idR, a)

theorem opsLevel_comp (a b b' d : D) (r s : R) :
    (opsLevel o).comp (a, r, b) (b', s, d) =
      (a, (match o.comp a r s with | .ok t => t | .error _ => o.idR), d) := rfl

theorem getD_drop' {α : Type} (l : List α) (n k : Nat) (d : α) :
    (l.drop n).getD k d = l.getD (n + k) d := by
  simp [List.getD_eq_getElem?_getD]

/-- **The cone checker against `ZMap.OK`.**  If `checkCone` accepts a cone over the slices
`sl`, whose source window is a valid zigzag, then its dense map (`coneZMap`) is a valid zigzag
map: the `left`/`right` squares are the first and last cone equations against the target
legs, `inner` is the equation between adjacent singular witnesses, and `empty` (an insertion,
source length 0) is the equality of the two target legs.  The level must satisfy `CodOK`,
`IdOK` and `LeftUnit`, which hold at every level of `ops sig` (`ops_coneHyps`). -/
theorem coneZMap_ok [Inhabited D] (hcod : CodOK o) (hid : IdOK o) (hlu : LeftUnit o)
    {sl : List D} {c : Cone R}
    (hdom : (denseZigzag o (sl.drop (2 * c.index)) c.body.source).OK)
    (h : checkCone o sl c = .ok ()) :
    ∃ ts, o.checkR c.body.target.fwd (sl.getD (2 * c.index) default) = .ok ts ∧
      (coneZMap o sl c ts).OK := by
  obtain ⟨ts, hf, hb, hh, hl, hs⟩ := checkCone_ok h
  obtain ⟨ls, lr, hrw, hsw, heq, -⟩ := coneSteps_ok hs
  refine ⟨ts, hf, ?_⟩
  -- notation
  have hr0 : o.checkD (sl.getD (2 * c.index) default) = .ok () := by
    have := hdom.reg_ok ⟨0, by simp [denseZigzag]⟩
    simpa [opsLevel, denseZigzag, getD_drop'] using this
  have hrm : o.checkD (sl.getD (2 * (c.index + c.body.source.length)) default) = .ok () := by
    have := hdom.reg_ok ⟨c.body.source.length, by simp [denseZigzag]⟩
    simpa [opsLevel, denseZigzag, getD_drop', Nat.mul_add] using this
  have hreg0 : c.body.reg[0]? = some c.body.target.fwd := by
    rw [← hh]; cases c.body.reg <;> simp
  have hregm : c.body.reg[c.body.source.length]? = some c.body.target.bwd := by
    rw [← hl, List.getLast?_eq_getElem?, lr]; simp
  have hrd : ∀ i, ((coneZMap o sl c ts).reg i).val =
      if i.val = 0 then 0 else c.body.source.length := fun i => regDual_const_zero _ i
  have hlu0 := hlu _ _ _ hr0 hf
  have hlum := hlu _ _ _ hrm hb
  have hsing : ∀ j : Fin c.body.source.length,
      c.body.sing[j.val]? = some ((c.body.sing[j.val]?).getD o.idR) := by
    intro j
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hcl : (coneZMap o sl c ts).cod.len = 1 := rfl
  have hdl : (coneZMap o sl c ts).dom.len = c.body.source.length := rfl
  have hsrc : ∀ j : Fin c.body.source.length,
      c.body.source[j.val]? = some c.body.source[j] := fun j => List.getElem?_eq_getElem _
  refine
    { dom_ok := hdom
      cod_ok := zigzag_ok_of_sliceOK hcod ?_
      mono := fun _ _ _ => le_refl _
      reg_eq := rfl
      singC_ok := ?_
      regC_ok := ?_
      singC_src := fun _ => rfl
      singC_tgt := fun _ => rfl
      regC_src := fun _ => rfl
      regC_tgt := ?_
      left := ?_
      right := ?_
      inner := ?_
      empty := ?_ }
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | _ | i
      · simpa using hr0
      · simpa using hrm
      · simp at hi
    · intro i hi
      rcases i with _ | i
      · simpa using hf
      · simp at hi
    · intro i hi
      rcases i with _ | i
      · simpa using hb
      · simp at hi
  · intro j
    have := hsw j.val _ (hsing j)
    show o.checkR ((c.body.sing[j.val]?).getD o.idR)
      ((sl.drop (2 * c.index)).getD (2 * j.val + 1) default) = .ok ts
    rw [getD_drop']
    simpa [Nat.mul_add, Nat.add_assoc] using this
  · intro i
    show o.checkR o.idR _ = .ok _
    apply hid
    have := hdom.reg_ok (regDual (fun _ => ⟨0, Nat.zero_lt_one⟩) i)
    exact this
  · intro i
    show (sl.drop (2 * c.index)).getD (2 * ((coneZMap o sl c ts).reg i).val) default =
      [sl.getD (2 * c.index) default, ts,
        sl.getD (2 * (c.index + c.body.source.length)) default].getD (2 * i.val) default
    rw [getD_drop', hrd]
    rcases i with ⟨_ | _ | i, hi⟩
    · simp
    · simp [Nat.mul_add]
    · exfalso; rw [hcl] at hi; omega
  · -- left: the first source height is the left target leg
    intro i j hij _
    rcases i with ⟨_ | i, hi⟩
    swap
    · exfalso; rw [hcl] at hi; omega
    have hj : j.val = 0 := by
      have := congrArg Fin.val hij; rw [hrd] at this; simpa using this.symm
    obtain ⟨h1, _⟩ := heq j.val _ _ _ _ (hsrc j) (hsing j) (by rw [hj]; exact hreg0)
      (List.getElem?_eq_getElem (by omega))
    show (opsLevel o).comp ((sl.drop (2 * c.index)).getD (2 * j.val) default,
        c.body.source[j].fwd, _) (_, (c.body.sing[j.val]?).getD o.idR, ts) =
      (opsLevel o).comp ((sl.drop (2 * c.index)).getD
        (2 * ((coneZMap o sl c ts).reg ⟨0, by omega⟩).val) default, o.idR, _)
        (sl.getD (2 * c.index) default, c.body.target.fwd, ts)
    rw [opsLevel_comp, opsLevel_comp, hrd, getD_drop', getD_drop']
    have h1' : o.comp (sl.getD (2 * c.index + 2 * j.val) default) c.body.source[j].fwd
        ((c.body.sing[j.val]?).getD o.idR) = .ok c.body.target.fwd := by
      rw [show 2 * c.index + 2 * j.val = 2 * (c.index + 0 + j.val) by omega]; exact h1
    have hlu0' : o.comp (sl.getD (2 * c.index + 2 * j.val) default) o.idR c.body.target.fwd =
        .ok c.body.target.fwd := by
      rw [show 2 * c.index + 2 * j.val = 2 * c.index by omega]; exact hlu0
    simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero, h1', hlu0]
    rw [hj, Nat.mul_zero, Nat.add_zero]
  · -- right: the last source height is the right target leg
    intro i j hij _
    rcases i with ⟨_ | i, hi⟩
    swap
    · exfalso; rw [hcl] at hi; omega
    have hj : j.val + 1 = c.body.source.length := by
      have := congrArg Fin.val hij; rw [hrd] at this; simpa using this.symm
    obtain ⟨_, h2⟩ := heq j.val _ _ _ _ (hsrc j) (hsing j)
      (List.getElem?_eq_getElem (by omega)) (by rw [hj]; exact hregm)
    show (opsLevel o).comp ((sl.drop (2 * c.index)).getD (2 * (j.val + 1)) default,
        c.body.source[j].bwd, _) (_, (c.body.sing[j.val]?).getD o.idR, ts) =
      (opsLevel o).comp ((sl.drop (2 * c.index)).getD
        (2 * ((coneZMap o sl c ts).reg ⟨1, by omega⟩).val) default, o.idR, _)
        (sl.getD (2 * (c.index + c.body.source.length)) default, c.body.target.bwd, ts)
    rw [opsLevel_comp, opsLevel_comp, hrd, getD_drop', getD_drop']
    have h2' : o.comp (sl.getD (2 * c.index + 2 * (j.val + 1)) default) c.body.source[j].bwd
        ((c.body.sing[j.val]?).getD o.idR) = .ok c.body.target.bwd := by
      rw [show 2 * c.index + 2 * (j.val + 1) = 2 * (c.index + 0 + j.val + 1) by omega]; exact h2
    have hlum' : o.comp (sl.getD (2 * c.index + 2 * c.body.source.length) default) o.idR
        c.body.target.bwd = .ok c.body.target.bwd := by
      rw [show 2 * c.index + 2 * c.body.source.length = 2 * (c.index + c.body.source.length)
        by omega]; exact hlum
    simp only [Nat.one_ne_zero, ↓reduceIte, h2', hlum']
    rw [show 2 * c.index + 2 * (j.val + 1) = 2 * c.index + 2 * c.body.source.length by omega]
  · -- inner: adjacent singular witnesses agree on the regular slice between them
    intro j j' hjj' _
    obtain ⟨x, hx⟩ : ∃ x, c.body.reg[j.val + 1]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨_, h2⟩ := heq j.val _ _ _ _ (hsrc j) (hsing j)
      (List.getElem?_eq_getElem (by omega)) hx
    obtain ⟨h1, _⟩ := heq j'.val _ _ _ _ (hsrc j') (hsing j') (by rw [hjj']; exact hx)
      (List.getElem?_eq_getElem (by omega))
    show (opsLevel o).comp ((sl.drop (2 * c.index)).getD (2 * (j.val + 1)) default,
        c.body.source[j].bwd, _) (_, (c.body.sing[j.val]?).getD o.idR, ts) =
      (opsLevel o).comp ((sl.drop (2 * c.index)).getD (2 * j'.val) default,
        c.body.source[j'].fwd, _) (_, (c.body.sing[j'.val]?).getD o.idR, ts)
    rw [opsLevel_comp, opsLevel_comp, getD_drop', getD_drop']
    have h2' : o.comp (sl.getD (2 * c.index + 2 * (j.val + 1)) default) c.body.source[j].bwd
        ((c.body.sing[j.val]?).getD o.idR) = .ok x := by
      rw [show 2 * c.index + 2 * (j.val + 1) = 2 * (c.index + 0 + j.val + 1) by omega]; exact h2
    have h1' : o.comp (sl.getD (2 * c.index + 2 * j'.val) default) c.body.source[j'].fwd
        ((c.body.sing[j'.val]?).getD o.idR) = .ok x := by
      rw [show 2 * c.index + 2 * j'.val = 2 * (c.index + 0 + j'.val) by omega]; exact h1
    simp only [h1', h2']
    rw [show 2 * c.index + 2 * (j.val + 1) = 2 * c.index + 2 * j'.val by omega]
  · -- empty: an insertion, whose two target legs coincide
    intro i hii
    rcases i with ⟨_ | i, hi⟩
    swap
    · exfalso; rw [hcl] at hi; omega
    have h0 : c.body.source.length = 0 := by
      have := congrArg Fin.val hii; rw [hrd, hrd] at this; simpa using this.symm
    have hfb : c.body.target.fwd = c.body.target.bwd := by
      rw [h0] at hregm; rw [hreg0] at hregm; exact Option.some.inj hregm
    show (opsLevel o).comp ((sl.drop (2 * c.index)).getD
        (2 * ((coneZMap o sl c ts).reg ⟨0, by omega⟩).val) default, o.idR, _)
        (sl.getD (2 * c.index) default, c.body.target.fwd, ts) =
      (opsLevel o).comp ((sl.drop (2 * c.index)).getD
        (2 * ((coneZMap o sl c ts).reg ⟨1, by omega⟩).val) default, o.idR, _)
        (sl.getD (2 * (c.index + c.body.source.length)) default, c.body.target.bwd, ts)
    rw [opsLevel_comp, opsLevel_comp, hrd, hrd, getD_drop', getD_drop']
    simp only [h0, ↓reduceIte, Nat.one_ne_zero, Nat.mul_zero, Nat.add_zero, ← hfb]
    rfl

/-! ## Precomposition with the identity rewrite -/

theorem blockSing_keep (sl : List D) :
    ∀ (q : Nat) (ss : List R), blockSing o sl q (List.replicate ss.length .keep) ss = .ok ss
  | _, [] => rfl
  | q, s :: ss => by
    simp only [List.length_cons, List.replicate_succ, blockSing, segSing, bind, Except.bind,
      blockSing_keep sl (q + Seg.width (Seg.keep : Seg R)) ss, pure, Except.pure,
      List.singleton_append]

theorem regsOf_ok [Inhabited D] (sl : List D) (p : Nat) :
    ∀ (j : Nat) (cs : List (Cospan R)) (ss rs : List R), cs ≠ [] →
    ss.length = cs.length → rs.length = cs.length + 1 →
    (∀ k, k < cs.length → (nth? sl (2 * (p + j + k))).isSome ∧
      (nth? sl (2 * (p + j + k + 1))).isSome) →
    (∀ k c s r r', cs[k]? = some c → ss[k]? = some s → rs[k]? = some r → rs[k + 1]? = some r' →
      o.comp (sl.getD (2 * (p + j + k)) default) c.fwd s = .ok r ∧
      o.comp (sl.getD (2 * (p + j + k + 1)) default) c.bwd s = .ok r') →
    regsOf o sl p j cs ss = .ok rs := by
  intro j cs
  induction cs generalizing j with
  | nil => intro _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro ss rs _ hls hlr hn hc
    match ss, rs, hls, hlr with
    | s :: ss, r :: r' :: rs, hls, hlr =>
      obtain ⟨x, hx, ex⟩ := nthE_of_isSome (d := o.dim + 1) (hn 0 (by simp)).1
      obtain ⟨y, hy, ey⟩ := nthE_of_isSome (d := o.dim + 1) (hn 0 (by simp)).2
      obtain ⟨h1, h2⟩ := hc 0 c s r r' rfl rfl rfl rfl
      simp only [Nat.add_zero] at ex ey
      rw [Nat.add_zero, nth?_getD (by simpa using hx)] at h1
      rw [Nat.add_zero, nth?_getD (by simpa using hy)] at h2
      cases cs with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hls hlr
        have : ss = [] := List.eq_nil_of_length_eq_zero (by omega)
        have : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst_vars
        simp only [regsOf, ex, ey, h1, h2, bind, Except.bind, pure, Except.pure]
      | cons c' cs =>
        match ss, hls with
        | s' :: ss, hls =>
        have hrest : regsOf o sl p (j + 1) (c' :: cs) (s' :: ss) = .ok (r' :: rs) := by
          apply ih (j + 1) _ _ (by simp) (by simpa using hls) (by simpa using hlr)
          · intro k hk
            have := hn (k + 1) (by simp at hk ⊢; omega)
            rwa [show p + j + (k + 1) = p + (j + 1) + k by omega] at this
          · intro k c₁ s₁ r₁ r₁' e1 e2 e3 e4
            have := hc (k + 1) c₁ s₁ r₁ r₁' (by simpa using e1) (by simpa using e2)
              (by simpa using e3) (by simpa using e4)
            rwa [show p + j + (k + 1) = p + (j + 1) + k by omega] at this
        simp only [regsOf, ex, h1, hrest, bind, Except.bind, pure, Except.pure]

theorem segsWidth_keep (n : Nat) : segsWidth (List.replicate n (Seg.keep : Seg R)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, segsWidth, Seg.width, ih]; omega

theorem mergeSegs_keep (sl : List D) (cospans : List (Cospan R)) :
    ∀ (a p : Nat) (fs gs : List (Seg R)),
    mergeSegs o sl cospans p (List.replicate a .keep ++ fs) (List.replicate a .keep ++ gs) =
      (mergeSegs o sl cospans (p + a) fs gs >>= fun m => pure (List.replicate a .keep ++ m))
  | 0, p, fs, gs => by
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
    cases mergeSegs o sl cospans p fs gs <;> rfl
  | a + 1, p, fs, gs => by
    simp only [List.replicate_succ, List.cons_append, mergeSegs, Seg.width]
    rw [mergeSegs_keep sl cospans a (p + 1) fs gs, show p + 1 + a = p + (a + 1) by omega]
    cases mergeSegs o sl cospans (p + (a + 1)) fs gs <;> rfl

/-- What a checked cone needs for `mergeSegs` to rebuild it under identity segments. -/
theorem mergeSegs_cone [Inhabited D] (sl : List D) (cospans : List (Cospan R)) {n : Nat}
    {c : Cone R} {gs : List (Seg R)} (h : checkCone o sl c = .ok ())
    (hl : c.body.source.length ≤ n)
    (hsrc : (cospans.drop c.index).take c.body.source.length = c.body.source) :
    mergeSegs o sl cospans c.index (List.replicate n .keep) (.cone c.body :: gs) =
      (mergeSegs o sl cospans (c.index + c.body.source.length)
        (List.replicate (n - c.body.source.length) .keep) gs >>=
          fun m => pure (.cone c.body :: m)) := by
  obtain ⟨ts, -, -, hh, hl', hs⟩ := checkCone_ok h
  obtain ⟨ls, lr, -, -, heq, hn⟩ := coneSteps_ok hs
  have hnid : isIdentityBody o c.body = false := by
    let _ := o.decR
    let _ := o.decD
    unfold checkCone at h
    simp only [bind, Except.bind] at h
    split at h
    · simp [raise] at h
    split at h
    · simp [raise] at h
    · rename_i hni; simpa using hni
  have hreg : (if c.body.source.length = 0 then (pure [c.body.target.fwd] : Except CoreError _)
      else regsOf o sl c.index 0 c.body.source c.body.sing) = .ok c.body.reg := by
    split
    · rename_i h0
      rw [h0] at lr
      match hr : c.body.reg, lr with
      | [x], _ => rw [hr] at hh; simp at hh; subst hh; rfl
    · rename_i h0
      exact regsOf_ok sl c.index 0 _ _ _ (fun e => h0 (by rw [e]; rfl)) ls lr hn heq
  have htake : (List.replicate n (Seg.keep : Seg R)).take c.body.source.length =
      List.replicate c.body.source.length .keep := by
    rw [List.take_replicate]; congr 1; omega
  have hdrop : (List.replicate n (Seg.keep : Seg R)).drop c.body.source.length =
      List.replicate (n - c.body.source.length) .keep := by
    rw [List.drop_replicate]
  have hbs := blockSing_keep (o := o) sl c.index c.body.sing
  rw [ls] at hbs
  have hbody : ∀ r, c.body.reg = r →
      ({ source := c.body.source, target := c.body.target, reg := r, sing := c.body.sing } :
        ConeBody R) = c.body := by
    intro r e; rw [← e]
  rw [mergeSegs]
  simp only [htake, List.length_replicate, Nat.lt_irrefl, ↓reduceIte, segsWidth_keep, hbs,
    hsrc, hdrop, bind, Except.bind, pure, Except.pure]
  by_cases h0 : c.body.source.length = 0
  · simp only [h0, ↓reduceIte] at hreg ⊢
    have e : c.body.reg = [c.body.target.fwd] := (Except.ok.inj hreg).symm
    rw [hbody _ e, hnid]
    cases mergeSegs o sl cospans (c.index + 0) (List.replicate (n - 0) Seg.keep) gs <;> rfl
  · simp only [h0, ↓reduceIte] at hreg ⊢
    rw [hreg]
    simp only [hbody _ rfl, hnid]
    cases mergeSegs o sl cospans (c.index + c.body.source.length)
      (List.replicate (n - c.body.source.length) Seg.keep) gs <;> rfl

theorem mergeSegs_spliceFwd [Inhabited D] (sl : List D) (cospans : List (Cospan R)) :
    ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    cospans.drop pos = cs → spliceFwd o pos cones cs = .ok cs' →
    (∀ c ∈ cones, checkCone o sl c = .ok ()) →
    ∃ gs, segsOf pos (pos + cs.length) cones = some gs ∧
      mergeSegs o sl cospans pos (List.replicate cs.length .keep) gs = .ok gs := by
  intro cones
  induction cones with
  | nil =>
    intro pos cs cs' _ _ _
    refine ⟨List.replicate cs.length .keep, by simp [segsOf], ?_⟩
    have := mergeSegs_keep (o := o) sl cospans cs.length pos [] []
    simp only [List.append_nil] at this
    rw [this]
    simp [mergeSegs, bind, Except.bind, pure, Except.pure]
  | cons c cones ih =>
    intro pos cs cs' hcs h hck
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ite_false] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ite_false] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ite_false] at h
    have e3 := not_not.mp h3
    obtain ⟨tail, htail, -⟩ := bind_ok.mp h
    have hdrop : cospans.drop (c.index + c.body.source.length) =
        (cs.drop (c.index - pos)).drop c.body.source.length := by
      rw [← hcs, List.drop_drop, List.drop_drop]; congr 1; omega
    obtain ⟨gs, hgs, hm⟩ := ih _ _ _ hdrop htail (fun c' hc' => hck c' (by simp [hc']))
    have hlen : ((cs.drop (c.index - pos)).drop c.body.source.length).length =
        cs.length - (c.index - pos) - c.body.source.length := by simp; omega
    rw [hlen, show c.index + c.body.source.length + (cs.length - (c.index - pos) -
      c.body.source.length) = pos + cs.length by omega] at hgs
    refine ⟨List.replicate (c.index - pos) .keep ++ .cone c.body :: gs, ?_, ?_⟩
    · simp only [segsOf, show pos ≤ c.index ∧ c.index + c.body.source.length ≤ pos + cs.length
        by omega, and_self, ↓reduceIte, hgs, Option.map_some]
    · rw [show cs.length = (c.index - pos) + (cs.length - (c.index - pos)) by omega,
        ← List.replicate_append_replicate, mergeSegs_keep, show pos + (c.index - pos) = c.index by omega]
      have hsrc : (cospans.drop c.index).take c.body.source.length = c.body.source := by
        rw [show c.index = pos + (c.index - pos) by omega, ← List.drop_drop, hcs,
          show pos + (c.index - pos) - pos = c.index - pos by omega] at *
        exact e3
      rw [mergeSegs_cone sl cospans (hck c (by simp)) (by omega) hsrc]
      rw [hlen] at hm
      simp only [hm, bind, Except.bind, pure, Except.pure]

/-- **Left unit at a successor level**: `[] ≫ r = r` for a checked sparse rewrite `r`. -/
theorem leftUnit_succOps [Inhabited D] : LeftUnit (succOps o) := by
  intro a r b _ h
  change (do
      let sl ← slicesAux o a.source a.cospans
      let cs ← spliceFwd o 0 r a.cospans
      checkCones o sl 0 r
      pure { a with cospans := cs }) = Except.ok b at h
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨_, hcc, -⟩ := bind_ok.mp h
  obtain ⟨gs, hgs, hm⟩ :=
    mergeSegs_spliceFwd (o := o) sl a.cospans r 0 a.cospans cs rfl hcs (checkCones_mem hcc)
  rw [Nat.zero_add] at hgs
  change compS o a [] r = .ok r
  unfold compS
  have h0 : segsOf 0 a.cospans.length ([] : List (Cone R)) =
      some (List.replicate a.cospans.length .keep) := by simp [segsOf]
  simp only [hsl, h0, List.length_replicate, hgs, hm, bind, Except.bind, pure, Except.pure,
    conesOf_segsOf hgs]

/-- **Identity rewrites check at a successor level** (on well-formed diagrams). -/
theorem idOK_succOps (hf : FwdSound o) : IdOK (succOps o) := by
  intro d hd
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, -, hw⟩ := bind_ok.mp hd
  obtain ⟨r', hr'⟩ := walkEnd_of_walkCheck o hf hw
  obtain ⟨sl, hsl, -⟩ := slicesAux_ok_of_walkEnd o hr'
  change (do
      let sl ← slicesAux o d.source d.cospans
      let cs ← spliceFwd o 0 [] d.cospans
      checkCones o sl 0 []
      pure { d with cospans := cs }) = Except.ok d
  simp [hsl, spliceFwd, checkCones, bind, Except.bind, pure, Except.pure]

theorem leftUnit_ops0 (sig : Signature) : LeftUnit (ops0 sig) := by
  intro a r b _ _; rfl

theorem idOK_ops0 (sig : Signature) : IdOK (ops0 sig) := by
  intro a _; rfl

/-- `IdOK` and `LeftUnit` at every level of `ops sig`. -/
theorem idOK_leftUnit_ops (sig : Signature) : (n : Nat) → IdOK (ops sig n) ∧ LeftUnit (ops sig n)
  | 0 => ⟨idOK_ops0 sig, leftUnit_ops0 sig⟩
  | n + 1 =>
    letI := instInhabitedDiag n
    ⟨idOK_succOps (fwdSound_ops sig n), leftUnit_succOps⟩

/-! ## Every cone of a checked rewrite -/

/-- A window of a valid slice list is valid. -/
theorem sliceOK_window [Inhabited D] {sl : List D} {cs : List (Cospan R)} (h : SliceOK o sl cs)
    {p l : Nat} (hpl : p + l ≤ cs.length) :
    SliceOK o (sl.drop (2 * p)) ((cs.drop p).take l) := by
  have hl : ((cs.drop p).take l).length = l := by simp; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [hl] at hi
    rw [getD_drop', show 2 * p + 2 * i = 2 * (p + i) by omega]
    exact h.reg_ok (p + i) (by omega)
  · intro i hi
    have hi' : p + i < cs.length := by rw [hl] at hi; omega
    have e : ((cs.drop p).take l)[i] = cs[p + i] := by simp
    rw [e, getD_drop', getD_drop', show 2 * p + 2 * i = 2 * (p + i) by omega,
      show 2 * p + (2 * i + 1) = 2 * (p + i) + 1 by omega]
    exact h.fwd_ok (p + i) hi'
  · intro i hi
    have hi' : p + i < cs.length := by rw [hl] at hi; omega
    have e : ((cs.drop p).take l)[i] = cs[p + i] := by simp
    rw [e, getD_drop', getD_drop', show 2 * p + 2 * (i + 1) = 2 * (p + i + 1) by omega,
      show 2 * p + (2 * i + 1) = 2 * (p + i) + 1 by omega]
    exact h.bwd_ok (p + i) hi'

/-- Where `spliceFwd` finds each cone's source block. -/
theorem spliceFwd_window (cospans : List (Cospan R)) :
    ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)), pos ≤ cospans.length →
    cospans.drop pos = cs → spliceFwd o pos cones cs = .ok cs' →
    ∀ c ∈ cones, c.index + c.body.source.length ≤ cospans.length ∧
      (cospans.drop c.index).take c.body.source.length = c.body.source := by
  intro cones
  induction cones with
  | nil => intro _ _ _ _ _ _ c hc; simp at hc
  | cons c cones ih =>
    intro pos cs cs' hpos hcs h
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ite_false] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ite_false] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ite_false] at h
    have e3 := not_not.mp h3
    obtain ⟨tail, htail, -⟩ := bind_ok.mp h
    have hdrop : cospans.drop (c.index + c.body.source.length) =
        (cs.drop (c.index - pos)).drop c.body.source.length := by
      rw [← hcs, List.drop_drop, List.drop_drop]; congr 1; omega
    have hlen : cs.length = cospans.length - pos := by rw [← hcs]; simp
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · refine ⟨by omega, ?_⟩
      rw [show c'.index = pos + (c'.index - pos) by omega, ← List.drop_drop, hcs,
        show pos + (c'.index - pos) - pos = c'.index - pos by omega] at *
      exact e3
    · exact ih _ _ _ (by omega) hdrop htail c' hc'

/-- **Every cone of a checked rewrite has a valid dense map** (`ZMap.OK`) from its source
window to its target cospan, at any level satisfying `FwdSound`, `CodOK`, `IdOK`, `LeftUnit`. -/
theorem checkR_coneZMap_ok [Inhabited D] (hf : FwdSound o) (hcod : CodOK o) (hid : IdOK o)
    (hlu : LeftUnit o) {d d' : DiagN D R} {cones : List (Cone R)}
    (hd : (succOps o).checkD d = .ok ()) (h : (succOps o).checkR cones d = .ok d') :
    ∃ sl, slicesAux o d.source d.cospans = .ok sl ∧ ∀ c ∈ cones, ∃ ts,
      o.checkR c.body.target.fwd (sl.getD (2 * c.index) default) = .ok ts ∧
      (coneZMap o sl c ts).OK := by
  change (do
      let sl ← slicesAux o d.source d.cospans
      let cs ← spliceFwd o 0 cones d.cospans
      checkCones o sl 0 cones
      pure { d with cospans := cs }) = Except.ok d' at h
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨_, hcc, -⟩ := bind_ok.mp h
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  obtain ⟨sl', hsl', hok⟩ := (walk_ok_iff hf 0 d.source d.cospans).mp ⟨hu, hw⟩
  rw [hsl] at hsl'
  cases hsl'
  refine ⟨sl, hsl, fun c hc => ?_⟩
  obtain ⟨hr, hw⟩ := spliceFwd_window (o := o) d.cospans cones 0 d.cospans cs (Nat.zero_le _) rfl hcs c hc
  have hdom := zigzag_ok_of_sliceOK hcod (sliceOK_window hok hr)
  rw [hw] at hdom
  exact coneZMap_ok hcod hid hlu hdom (checkCones_mem hcc c hc)

/-- **The cone checker against `ZMap.OK`, at every level of `ops sig`**: every cone of a
checked rewrite out of a well-formed `(n+1)`-code has a valid dense map, so it satisfies the
`left`, `right`, `inner` and `empty` conditions. -/
theorem ops_checkR_coneZMap_ok (sig : Signature) (n : Nat)
    {d d' : Diag (n + 1)} {cones : Rew (n + 1)}
    (hd : (ops sig (n + 1)).checkD d = .ok ()) (h : (ops sig (n + 1)).checkR cones d = .ok d') :
    letI := instInhabitedDiag n
    ∃ sl, slicesAux (ops sig n) (Diag.src d) (Diag.cospans d) = .ok sl ∧
      ∀ c ∈ (show List (Cone (Rew n)) from cones), ∃ ts,
        (ops sig n).checkR c.body.target.fwd (sl.getD (2 * c.index) default) = .ok ts ∧
        (coneZMap (ops sig n) sl c ts).OK :=
  letI := instInhabitedDiag n
  checkR_coneZMap_ok (fwdSound_ops sig n) (codOK_ops sig n) (idOK_leftUnit_ops sig n).1
    (idOK_leftUnit_ops sig n).2 hd h

end Diagram.Internal
