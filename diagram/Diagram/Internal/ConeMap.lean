import Diagram.Internal.Cod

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

theorem coneSteps_ok [Inhabited D] {sl : List D} {ci base : Nat} {ts : D} :
    ∀ {j : Nat} {cs : List (Cospan R)} {ss rs : List R},
    coneSteps o sl ci base ts j cs ss rs = .ok () →
    ss.length = cs.length ∧ rs.length = cs.length + 1 ∧
    (∀ k r, rs[k]? = some r → o.checkR r (sl.getD (2 * (base + j + k)) default) = .ok ts) ∧
    (∀ k s, ss[k]? = some s → o.checkR s (sl.getD (2 * (base + j + k) + 1) default) = .ok ts) ∧
    (∀ k c s r r', cs[k]? = some c → ss[k]? = some s → rs[k]? = some r → rs[k + 1]? = some r' →
      o.comp (sl.getD (2 * (base + j + k)) default) c.fwd s = .ok r ∧
      o.comp (sl.getD (2 * (base + j + k + 1)) default) c.bwd s = .ok r') := by
  intro j cs
  induction cs generalizing j with
  | nil =>
    intro ss rs h
    match ss, rs, h with
    | [], [r], h =>
      simp only [coneSteps] at h
      refine ⟨rfl, rfl, ?_, by simp, by simp⟩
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
          obtain ⟨l1, l2, hr, hs, hc⟩ := ih h
          refine ⟨by simp [l1], by simp [l2], ?_, ?_, ?_⟩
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
  obtain ⟨ls, lr, hrw, hsw, heq⟩ := coneSteps_ok hs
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

end Diagram.Internal
