module

public import Diagram.Internal.ConeMap

/-!
# Diagram.Internal.CompCheck — composites of checked sparse rewrites are checked

`compOK_succOps`: if `f` is a checked rewrite out of a well-formed `d` with codomain `e`, and
`g` is a checked rewrite out of `e` with codomain `e'`, then the sparse composite
`compS o d f g` exists and is a checked rewrite out of `d` with codomain `e'`.

The lower level must satisfy `CompOK` (the same statement one level down) and `CompAssoc`
(associativity of checked composites), besides `FwdSound`, `BwdComplete` and `CodOK`.

The proof works on segments.
* `Chain` is the list form of `coneSteps`: the witnesses of a cone, step by step
  (`coneSteps_iff`, `checkCone_iff`).
* `SegsOK` is the segment form of a checked rewrite: `checkR_segsOK` reads it off a checked
  rewrite, `checkR_of_segsOK` rebuilds the check.
* `slice_keep`, `slice_cone`: the slices of the codomain at the segments of a checked
  rewrite.  Regular slices at segment boundaries are the domain's, the singular slice of a
  cone segment is the cone's target slice, that of a `keep` segment the domain's.
* `chain_post` composes a cone's chain with a lower witness (`segSing`);
  `blockSing_chain` walks the `f`-block under one `g`-cone (`blockSing`), giving the chain
  of the merged cone, from which `regsOf` recomputes its regular witnesses (`regsOf_chain`).
* `mergeSegs_ok` merges the segments, including the identity-body stripping.
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core Diagram.Theory.Shape

variable {D R : Type}

/-- Composites of checked composable rewrites exist and are checked. -/
def CompOK (o : LevelOps D R) : Prop :=
  ∀ a f b g c, o.checkD a = .ok () → o.checkR f a = .ok b → o.checkR g b = .ok c →
    ∃ h, o.comp a f g = .ok h ∧ o.checkR h a = .ok c

/-- Composition of checked rewrites is associative. -/
def CompAssoc (o : LevelOps D R) : Prop :=
  ∀ a f b g c k d fg gk, o.checkD a = .ok () → o.checkR f a = .ok b → o.checkR g b = .ok c →
    o.checkR k c = .ok d → o.comp a f g = .ok fg → o.comp b g k = .ok gk →
    o.comp a fg k = o.comp a f gk

variable {o : LevelOps D R}

/-! ## Slices -/

theorem nth?_eq_getD [Inhabited D] {l : List D} {i : Nat} (h : i < l.length) :
    nth? l i = some (l.getD i default) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [nth?] using ih (by simpa using h)

theorem lt_of_nth? {α : Type} {l : List α} {i : Nat} {x : α} (h : nth? l i = some x) :
    i < l.length := by
  induction l generalizing i with
  | nil => simp [nth?] at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih (by simpa [nth?] using h)

theorem nthE_of_lt [Inhabited D] {d : Nat} {l : List D} {i : Nat} (h : i < l.length) :
    nthE d l i = .ok (l.getD i default) := by
  simp [nthE, nth?_eq_getD h]

theorem lt_of_nthE {α : Type} {d : Nat} {l : List α} {i : Nat} {x : α} (h : nthE d l i = .ok x) :
    i < l.length := lt_of_nth? (nthE_ok h)

/-- What `slicesAux` computes: the interleaved slices, each leg applied between them. -/
theorem slicesAux_spec [Inhabited D] {r : D} {cs : List (Cospan R)} {sl : List D}
    (h : slicesAux o r cs = .ok sl) :
    sl.length = 2 * cs.length + 1 ∧ ∀ i (hi : i < cs.length),
      o.fwd cs[i].fwd (sl.getD (2 * i) default) = .ok (sl.getD (2 * i + 1) default) ∧
      o.bwd cs[i].bwd (sl.getD (2 * i + 1) default) = .ok (sl.getD (2 * (i + 1)) default) := by
  induction cs generalizing r sl with
  | nil => simp [slicesAux] at h; subst h; simp
  | cons c cs ih =>
    simp only [slicesAux] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨sl', hsl', h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hl, hi⟩ := ih hsl'
    have hhead := slicesAux_head hsl'
    refine ⟨by simp [hl]; omega, fun i hi' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero,
        Nat.reduceMul, List.getD_cons_succ]
      exact ⟨hs, by rw [hhead]; exact hr'⟩
    | succ i =>
      have := hi i (by simpa using hi')
      simp only [List.getElem_cons_succ]
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, show 2 * (i + 1 + 1) = 2 * (i + 1) + 1 + 1 by omega]
      simpa only [List.getD_cons_succ] using this

/-! ## Cone witnesses as chains -/

/-- The witnesses of a cone, step by step (the list form of `coneSteps`): starting at source
height `q` of the slices `sl`, every witness lands in `ts` and the cone commutes. -/
inductive Chain (o : LevelOps D R) [Inhabited D] (sl : List D) (ts : D) :
    Nat → List (Cospan R) → List R → List R → Prop
  | nil (q : Nat) (ρ : R) : 2 * q < sl.length →
      o.checkR ρ (sl.getD (2 * q) default) = .ok ts → Chain o sl ts q [] [] [ρ]
  | cons (q : Nat) (c : Cospan R) (cs : List (Cospan R)) (s : R) (ss : List R) (ρ ρ' : R)
      (rest : List R) : 2 * (q + 1) < sl.length →
      o.checkR ρ (sl.getD (2 * q) default) = .ok ts →
      o.checkR s (sl.getD (2 * q + 1) default) = .ok ts →
      o.comp (sl.getD (2 * q) default) c.fwd s = .ok ρ →
      o.comp (sl.getD (2 * (q + 1)) default) c.bwd s = .ok ρ' →
      Chain o sl ts (q + 1) cs ss (ρ' :: rest) → Chain o sl ts q (c :: cs) (s :: ss) (ρ :: ρ' :: rest)

section Chain

variable [Inhabited D] {sl : List D} {ts : D}

theorem Chain.lengths {q : Nat} {cs : List (Cospan R)} {ss rs : List R}
    (h : Chain o sl ts q cs ss rs) :
    ss.length = cs.length ∧ rs.length = cs.length + 1 ∧ 2 * (q + cs.length) < sl.length ∧
      2 * q < sl.length := by
  induction h with
  | nil q ρ h1 _ => simp [h1]
  | cons q c cs s ss ρ ρ' rest h1 _ _ _ _ _ ih =>
    obtain ⟨l1, l2, l3, _⟩ := ih
    simp only [List.length_cons] at l2 ⊢
    refine ⟨by omega, by omega, by rw [show q + (cs.length + 1) = q + 1 + cs.length by omega]; exact l3,
      by omega⟩

theorem Chain.head {q : Nat} {cs : List (Cospan R)} {ss rs : List R}
    (h : Chain o sl ts q cs ss rs) : ∃ ρ rest, rs = ρ :: rest ∧
      o.checkR ρ (sl.getD (2 * q) default) = .ok ts := by
  cases h with
  | nil _ ρ _ h => exact ⟨ρ, [], rfl, h⟩
  | cons _ _ _ _ _ ρ ρ' rest _ h _ _ _ _ => exact ⟨ρ, ρ' :: rest, rfl, h⟩

theorem checkWitness_iff {ci pos : Nat} {w : R} :
    checkWitness o sl ci pos w ts = .ok () ↔
      pos < sl.length ∧ o.checkR w (sl.getD pos default) = .ok ts := by
  constructor
  · intro h
    refine ⟨?_, checkWitness_ok h⟩
    unfold checkWitness at h
    rcases h1 : nthE (o.dim + 1) sl pos with e | x <;> simp only [h1, bind, Except.bind] at h
    · cases h
    · exact lt_of_nthE h1
  · rintro ⟨hl, hw⟩
    unfold checkWitness
    let _ := o.decD
    simp only [nthE_of_lt hl, bind, Except.bind, hw]
    simp; rfl

/-- `coneSteps` is `Chain`. -/
theorem coneSteps_iff {ci base : Nat} :
    ∀ {j : Nat} {cs : List (Cospan R)} {ss rs : List R},
    coneSteps o sl ci base ts j cs ss rs = .ok () ↔ Chain o sl ts (base + j) cs ss rs := by
  intro j cs
  induction cs generalizing j with
  | nil =>
    intro ss rs
    match ss, rs with
    | [], [r] =>
      simp only [coneSteps, checkWitness_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact .nil _ _ h1 h2
      · intro h; cases h with | nil _ _ h1 h2 => exact ⟨h1, h2⟩
    | [], [] => simp only [coneSteps, raise]; constructor <;> intro h <;> cases h
    | [], _ :: _ :: _ => simp only [coneSteps, raise]; constructor <;> intro h <;> cases h
    | _ :: _, _ => simp only [coneSteps, raise]; constructor <;> intro h <;> cases h
  | cons c cs ih =>
    intro ss rs
    match ss, rs with
    | s :: ss, r :: r' :: rs =>
      let _ := o.decR
      constructor
      · intro h
        simp only [coneSteps, bind, Except.bind] at h
        rcases h1 : checkWitness o sl ci (2 * (base + j)) r ts with e | ⟨⟩ <;> simp only [h1] at h
        · cases h
        rcases h2 : checkWitness o sl ci (2 * (base + j) + 1) s ts with e | ⟨⟩ <;>
          simp only [h2] at h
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
            have hrest := (ih (j := j + 1)).mp h
            rw [← Nat.add_assoc] at hrest
            rw [checkWitness_iff] at h1 h2
            rw [← nthE_getD h3] at h5
            rw [← nthE_getD h4] at h7
            exact .cons _ c cs s ss r r' rs (by have := lt_of_nthE h4; omega) h1.2 h2.2
              (by rw [h5, h6]) (by rw [h7, h8]) hrest
          · simp [h8, raise] at h
        · simp [h6, raise] at h
      · intro h
        cases h with
        | cons _ _ _ _ _ _ _ _ hl hr hs hf hb hrest =>
          have hrest' := (ih (j := j + 1)).mpr (by rw [← Nat.add_assoc]; exact hrest)
          have hl0 : 2 * (base + j) < sl.length := by omega
          simp only [coneSteps, bind, Except.bind, (checkWitness_iff).mpr ⟨hl0, hr⟩,
            (checkWitness_iff).mpr ⟨by omega, hs⟩, nthE_of_lt hl0, nthE_of_lt hl, hf] at hrest' ⊢
          rw [show 2 * (base + j + 1) = 2 * (base + (j + 1)) by omega] at hb ⊢
          simp only [hb, hrest']
          simp
    | [], _ => simp only [coneSteps, raise]; constructor <;> intro h <;> cases h
    | _ :: _, [] => simp only [coneSteps, raise]; constructor <;> intro h <;> cases h
    | _ :: _, [_] => simp only [coneSteps, raise]; constructor <;> intro h <;> cases h

/-- `checkCone` is `Chain` plus the conditions on the target cospan. -/
theorem checkCone_iff {c : Cone R} :
    checkCone o sl c = .ok () ↔ isIdentityBody o c.body = false ∧ ∃ ts,
      o.checkR c.body.target.fwd (sl.getD (2 * c.index) default) = .ok ts ∧
      o.checkR c.body.target.bwd (sl.getD (2 * (c.index + c.body.source.length)) default) =
        .ok ts ∧
      c.body.reg.head? = some c.body.target.fwd ∧ c.body.reg.getLast? = some c.body.target.bwd ∧
      Chain o sl ts c.index c.body.source c.body.sing c.body.reg := by
  let _ := o.decR
  let _ := o.decD
  constructor
  · intro h
    obtain ⟨ts, h1, h2, h3, h4, h5⟩ := checkCone_ok h
    refine ⟨?_, ts, h1, h2, h3, h4, by simpa using (coneSteps_iff (j := 0)).mp h5⟩
    unfold checkCone at h
    simp only [bind, Except.bind] at h
    split at h
    · simp [raise] at h
    split at h
    · simp [raise] at h
    · rename_i hni; simpa using hni
  · rintro ⟨hid, ts, h1, h2, h3, h4, h5⟩
    obtain ⟨l1, l2, l3, l4⟩ := h5.lengths
    have h5' := (coneSteps_iff (ci := c.index) (j := 0)).mpr (by simpa using h5)
    unfold checkCone
    simp only [bind, Except.bind, l1, l2, ne_eq, not_true_eq_false, or_self, ↓reduceIte, hid,
      Bool.false_eq_true, nthE_of_lt l4, nthE_of_lt l3, h1, h2, h3, h4, h5']

theorem Chain.append {q : Nat} {a b : List (Cospan R)} {sa sb ra rb : List R}
    (ha : Chain o sl ts q a sa ra) (hb : Chain o sl ts (q + a.length) b sb rb)
    (hl : ra.getLast? = rb.head?) : Chain o sl ts q (a ++ b) (sa ++ sb) (ra.dropLast ++ rb) := by
  induction ha with
  | nil q ρ _ _ => simpa using hb
  | cons q c cs s ss ρ ρ' rest h1 h2 h3 h4 h5 _ ih =>
    have hb' : Chain o sl ts (q + 1 + cs.length) b sb rb := by
      simpa [show q + (cs.length + 1) = q + 1 + cs.length by omega] using hb
    have ih' := ih hb' (by simpa [List.getLast?_cons_cons] using hl)
    obtain ⟨X, hX⟩ : ∃ X, (ρ' :: rest).dropLast ++ rb = ρ' :: X := by
      cases rest with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hl
        obtain ⟨X, rfl⟩ : ∃ X, rb = ρ' :: X := by
          cases rb with
          | nil => simp at hl
          | cons y ys => simp at hl; exact ⟨ys, by rw [hl]⟩
        exact ⟨X, by simp⟩
      | cons y ys => exact ⟨(y :: ys).dropLast ++ rb, by simp [List.dropLast_cons_cons]⟩
    rw [hX] at ih'
    simp only [List.dropLast_cons_cons, List.cons_append, hX]
    exact .cons q c (cs ++ b) s (ss ++ sb) ρ ρ' X h1 h2 h3 h4 h5 ih'

theorem head?_dropLast_append {ra rb : List R} (ha : ra ≠ []) (hl : ra.getLast? = rb.head?) :
    (ra.dropLast ++ rb).head? = ra.head? := by
  match ra, ha with
  | [x], _ =>
    simp only [List.getLast?_singleton] at hl
    simp [hl]
  | x :: y :: ys, _ => simp [List.dropLast_cons_cons]

theorem getLast?_dropLast_append {ra rb : List R} (hb : rb ≠ []) :
    (ra.dropLast ++ rb).getLast? = rb.getLast? := by
  rw [List.getLast?_append]
  cases h : rb.getLast? with
  | none => simp at h; exact absurd h hb
  | some x => simp

end Chain

/-! ## Segments of a checked rewrite -/

/-- The segment form of a checked rewrite out of a diagram with slices `sl` and cospans
`cospans`: from source position `p`, the segments `segs` produce the target cospans `out`. -/
inductive SegsOK (o : LevelOps D R) (sl : List D) (cospans : List (Cospan R)) :
    Nat → List (Seg R) → List (Cospan R) → Prop
  | nil (p : Nat) : SegsOK o sl cospans p [] []
  | keep (p : Nat) (c : Cospan R) (ss : List (Seg R)) (out : List (Cospan R)) :
      cospans[p]? = some c → SegsOK o sl cospans (p + 1) ss out →
      SegsOK o sl cospans p (.keep :: ss) (c :: out)
  | cone (p : Nat) (b : ConeBody R) (ss : List (Seg R)) (out : List (Cospan R)) :
      p + b.source.length ≤ cospans.length → (cospans.drop p).take b.source.length = b.source →
      checkCone o sl ⟨p, b⟩ = .ok () → SegsOK o sl cospans (p + b.source.length) ss out →
      SegsOK o sl cospans p (.cone b :: ss) (b.target :: out)

section SegsOK

variable {sl : List D} {cospans : List (Cospan R)}

theorem SegsOK.length {p : Nat} {ss : List (Seg R)} {out : List (Cospan R)}
    (h : SegsOK o sl cospans p ss out) : out.length = ss.length := by
  induction h <;> simp_all

theorem SegsOK.width_le {p : Nat} {ss : List (Seg R)} {out : List (Cospan R)}
    (h : SegsOK o sl cospans p ss out) (hp : p ≤ cospans.length) :
    p + segsWidth ss ≤ cospans.length := by
  induction h with
  | nil p => simpa [segsWidth] using hp
  | keep p c ss out hc _ ih =>
    have : p < cospans.length := by
      exact (List.getElem?_eq_some_iff.mp hc).1
    have := ih (by omega)
    simp only [segsWidth, Seg.width]; omega
  | cone p b ss out h1 _ _ _ ih =>
    have := ih h1
    simp only [segsWidth, Seg.width]; omega

theorem SegsOK.split {p : Nat} {ss : List (Seg R)} {out : List (Cospan R)}
    (h : SegsOK o sl cospans p ss out) (l : Nat) :
    SegsOK o sl cospans p (ss.take l) (out.take l) ∧
      SegsOK o sl cospans (p + segsWidth (ss.take l)) (ss.drop l) (out.drop l) := by
  induction h generalizing l with
  | nil p => simp [SegsOK.nil, segsWidth]
  | keep p c ss out hc h ih =>
    cases l with
    | zero => simpa [segsWidth] using ⟨SegsOK.nil p, SegsOK.keep p c ss out hc h⟩
    | succ l =>
      obtain ⟨h1, h2⟩ := ih l
      refine ⟨by simpa using SegsOK.keep p c _ _ hc h1, ?_⟩
      simpa [segsWidth, Seg.width, Nat.add_comm 1, Nat.add_assoc] using h2
  | cone p b ss out e1 e2 e3 h ih =>
    cases l with
    | zero => simpa [segsWidth] using ⟨SegsOK.nil p, SegsOK.cone p b ss out e1 e2 e3 h⟩
    | succ l =>
      obtain ⟨h1, h2⟩ := ih l
      refine ⟨by simpa using SegsOK.cone p b _ _ e1 e2 e3 h1, ?_⟩
      simpa [segsWidth, Seg.width, Nat.add_assoc] using h2

theorem segsOK_keeps {p : Nat} {ss : List (Seg R)} {out : List (Cospan R)}
    (h : SegsOK o sl cospans p ss out) :
    ∀ n q, q + n = p → p ≤ cospans.length →
      SegsOK o sl cospans q (List.replicate n .keep ++ ss) ((cospans.drop q).take n ++ out) := by
  intro n
  induction n with
  | zero => intro q hq _; simp at hq; subst hq; simpa using h
  | succ n ih =>
    intro q hq hp
    have h' := ih (q + 1) (by omega) hp
    have hq' : q < cospans.length := by omega
    rw [List.replicate_succ, List.cons_append]
    have e : (cospans.drop q).take (n + 1) = cospans[q] :: (cospans.drop (q + 1)).take n := by
      rw [List.drop_eq_getElem_cons hq', List.take_succ_cons]
    rw [e, List.cons_append]
    exact .keep q _ _ _ (by simp [hq']) h'

/-- Reading the segment form off a successful splice of checked cones. -/
theorem spliceFwd_segsOK :
    ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)), pos ≤ cospans.length →
    cospans.drop pos = cs → spliceFwd o pos cones cs = .ok cs' →
    (∀ c ∈ cones, checkCone o sl c = .ok ()) →
    ∃ segs, segsOf pos cospans.length cones = some segs ∧ SegsOK o sl cospans pos segs cs' := by
  intro cones
  induction cones with
  | nil =>
    intro pos cs cs' hpos hcs h _
    simp only [spliceFwd, Except.ok.injEq] at h
    subst h hcs
    refine ⟨List.replicate (cospans.length - pos) .keep, by simp [segsOf, hpos], ?_⟩
    have := segsOK_keeps (SegsOK.nil (o := o) (sl := sl) (cospans := cospans) cospans.length)
      (cospans.length - pos) pos (by omega) le_rfl
    rw [List.append_nil, List.take_of_length_le (by simp), List.append_nil] at this
    exact this
  | cons c cones ih =>
    intro pos cs cs' hpos hcs h hck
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
    obtain ⟨tail, htail, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hlen : cs.length = cospans.length - pos := by rw [← hcs]; simp
    have hdrop : cospans.drop (c.index + c.body.source.length) =
        (cs.drop (c.index - pos)).drop c.body.source.length := by
      rw [← hcs, List.drop_drop, List.drop_drop]; congr 1; omega
    obtain ⟨segs, hsegs, hok⟩ := ih _ _ _ (by omega) hdrop htail
      (fun c' hc' => hck c' (by simp [hc']))
    refine ⟨List.replicate (c.index - pos) .keep ++ .cone c.body :: segs, ?_, ?_⟩
    · simp only [segsOf, show pos ≤ c.index ∧ c.index + c.body.source.length ≤ cospans.length
        by omega, and_self, ↓reduceIte, hsegs, Option.map_some]
    · have hsrc : (cospans.drop c.index).take c.body.source.length = c.body.source := by
        rw [show c.index = pos + (c.index - pos) by omega, ← List.drop_drop, hcs]
        exact e3
      have hc : SegsOK o sl cospans c.index (.cone c.body :: segs) (c.body.target :: tail) :=
        .cone _ _ _ _ (by omega) hsrc (by cases c; exact hck _ (by simp)) hok
      have := segsOK_keeps hc (c.index - pos) pos (by omega) (by omega)
      rw [hcs] at this
      exact this

theorem checkCones_of_mem {i : Nat} {cones : List (Cone R)}
    (h : ∀ c ∈ cones, checkCone o sl c = .ok ()) : checkCones o sl i cones = .ok () := by
  induction cones generalizing i with
  | nil => rfl
  | cons c cones ih =>
    simp only [checkCones, h c (by simp), withCtx, bind, Except.bind]
    exact ih (fun c' hc' => h c' (by simp [hc']))

/-- Rebuilding the splice and the cone checks from the segment form. -/
theorem segsOK_spliceFwd {p : Nat} {segs : List (Seg R)} {out : List (Cospan R)}
    (h : SegsOK o sl cospans p segs out) :
    ∀ pos, pos ≤ p → p + segsWidth segs = cospans.length →
      spliceFwd o pos (conesOf p segs) (cospans.drop pos) =
        .ok ((cospans.drop pos).take (p - pos) ++ out) ∧
      ∀ c ∈ conesOf p segs, checkCone o sl c = .ok () := by
  induction h with
  | nil p =>
    intro pos hpos hw
    simp only [segsWidth, Nat.add_zero] at hw
    subst hw
    refine ⟨?_, by simp [conesOf]⟩
    simp only [conesOf, spliceFwd, List.append_nil]
    rw [List.take_of_length_le (by simp)]
  | keep p c ss out hc _ ih =>
    intro pos hpos hw
    obtain ⟨h1, h2⟩ := ih pos (by omega) (by simp only [segsWidth, Seg.width] at hw; omega)
    refine ⟨?_, by simpa [conesOf] using h2⟩
    have hp : p < cospans.length := by
      exact (List.getElem?_eq_some_iff.mp hc).1
    simp only [conesOf, h1]
    congr 1
    rw [show p + 1 - pos = (p - pos) + 1 by omega, List.take_add_one, List.append_assoc]
    congr 1
    have : (cospans.drop pos)[p - pos]? = some c := by
      rw [List.getElem?_drop, show pos + (p - pos) = p by omega, hc]
    simp [this]
  | cone p b ss out e1 e2 e3 _ ih =>
    intro pos hpos hw
    obtain ⟨h1, h2⟩ := ih (p + b.source.length) (by omega)
      (by simp only [segsWidth, Seg.width] at hw; omega)
    refine ⟨?_, ?_⟩
    · simp only [conesOf, spliceFwd]
      have hl : ¬ (cospans.drop pos).length < p - pos + b.source.length := by simp; omega
      have hsrc : ((cospans.drop pos).drop (p - pos)).take b.source.length = b.source := by
        rw [List.drop_drop, show pos + (p - pos) = p by omega]; exact e2
      have hdr : ((cospans.drop pos).drop (p - pos)).drop b.source.length =
          cospans.drop (p + b.source.length) := by
        rw [List.drop_drop, List.drop_drop]; congr 1; omega
      simp only [show ¬ p < pos by omega, ↓reduceIte, hl, hsrc, ne_eq, not_true_eq_false, hdr, h1,
        Nat.sub_self, List.take_zero, List.nil_append, bind, Except.bind, pure, Except.pure]
    · intro c hc
      simp only [conesOf, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact e3
      · exact h2 c hc

end SegsOK

/-- The segment form of a checked rewrite. -/
theorem checkR_segsOK {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).checkR cones d = .ok d') :
    ∃ sl segs, slicesAux o d.source d.cospans = .ok sl ∧
      segsOf 0 d.cospans.length cones = some segs ∧ SegsOK o sl d.cospans 0 segs d'.cospans ∧
      d' = { d with cospans := d'.cospans } := by
  change (do
      let sl ← slicesAux o d.source d.cospans
      let cs ← spliceFwd o 0 cones d.cospans
      checkCones o sl 0 cones
      pure { d with cospans := cs }) = Except.ok d' at h
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨_, hcc, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨segs, h1, h2⟩ := spliceFwd_segsOK (o := o) (sl := sl) cones 0 d.cospans cs
    (Nat.zero_le _) rfl hcs (checkCones_mem hcc)
  exact ⟨sl, segs, hsl, h1, h2, rfl⟩

/-- A checked rewrite from its segment form. -/
theorem checkR_of_segsOK {d : DiagN D R} {sl : List D} {segs : List (Seg R)}
    {out : List (Cospan R)} (hsl : slicesAux o d.source d.cospans = .ok sl)
    (h : SegsOK o sl d.cospans 0 segs out) (hw : segsWidth segs = d.cospans.length) :
    (succOps o).checkR (conesOf 0 segs) d = .ok { d with cospans := out } := by
  obtain ⟨h1, h2⟩ := segsOK_spliceFwd h 0 le_rfl (by omega)
  change (do
      let sl ← slicesAux o d.source d.cospans
      let cs ← spliceFwd o 0 (conesOf 0 segs) d.cospans
      checkCones o sl 0 (conesOf 0 segs)
      pure { d with cospans := cs }) = _
  simp only [List.drop_zero, Nat.sub_self, List.take_zero, List.nil_append] at h1
  simp only [hsl, h1, checkCones_of_mem h2, bind, Except.bind, pure, Except.pure]

/-! ## Slices of the codomain -/

/-- The slices `sl` of a cospan list `cs`, as computed by `slicesAux`. -/
def SlSpec (o : LevelOps D R) [Inhabited D] (sl : List D) (cs : List (Cospan R)) : Prop :=
  sl.length = 2 * cs.length + 1 ∧ ∀ i (hi : i < cs.length),
    o.fwd cs[i].fwd (sl.getD (2 * i) default) = .ok (sl.getD (2 * i + 1) default) ∧
    o.bwd cs[i].bwd (sl.getD (2 * i + 1) default) = .ok (sl.getD (2 * (i + 1)) default)

theorem take_succ_eq_cons {α : Type} {l out : List α} {j n : Nat} {c : α}
    (h : (l.drop j).take (n + 1) = c :: out) : l[j]? = some c ∧ (l.drop (j + 1)).take n = out := by
  by_cases hj : j < l.length
  · rw [List.drop_eq_getElem_cons hj, List.take_succ_cons, List.cons.injEq] at h
    exact ⟨by rw [← h.1]; simp [hj], h.2⟩
  · simp [List.drop_eq_nil_of_le (by omega : l.length ≤ j)] at h

section Slices

variable [Inhabited D] {sld sle : List D} {dcs ecs : List (Cospan R)}

theorem getElem_of_getElem? {α : Type} {l : List α} {i : Nat} {c : α} (h : l[i]? = some c) :
    ∃ hi : i < l.length, l[i] = c := List.getElem?_eq_some_iff.mp h

/-- At a `keep` segment the codomain's slices are the domain's. -/
theorem slice_keep (hsd : SlSpec o sld dcs) (hse : SlSpec o sle ecs) {p j : Nat} {c : Cospan R}
    (hp : dcs[p]? = some c) (hj : ecs[j]? = some c)
    (h0 : sle.getD (2 * j) default = sld.getD (2 * p) default) :
    sle.getD (2 * j + 1) default = sld.getD (2 * p + 1) default ∧
      sle.getD (2 * (j + 1)) default = sld.getD (2 * (p + 1)) default := by
  obtain ⟨hp', ep⟩ := getElem_of_getElem? hp
  obtain ⟨hj', ej⟩ := getElem_of_getElem? hj
  obtain ⟨d1, d2⟩ := hsd.2 p hp'
  obtain ⟨e1, e2⟩ := hse.2 j hj'
  rw [ep] at d1 d2
  rw [ej, h0, d1] at e1
  have k1 := (Except.ok.inj e1).symm
  rw [ej, k1, d2] at e2
  exact ⟨k1, (Except.ok.inj e2).symm⟩

/-- At a cone segment the codomain's singular slice is the cone's target slice, and the next
regular slice is the domain's after the cone's source block. -/
theorem slice_cone (hf : FwdSound o) (hb : BwdComplete o) (hse : SlSpec o sle ecs) {p j l : Nat}
    {t : Cospan R} {ts : D} (hj : ecs[j]? = some t)
    (h0 : sle.getD (2 * j) default = sld.getD (2 * p) default)
    (h1 : o.checkR t.fwd (sld.getD (2 * p) default) = .ok ts)
    (h2 : o.checkR t.bwd (sld.getD (2 * (p + l)) default) = .ok ts) :
    sle.getD (2 * j + 1) default = ts ∧
      sle.getD (2 * (j + 1)) default = sld.getD (2 * (p + l)) default := by
  obtain ⟨hj', ej⟩ := getElem_of_getElem? hj
  obtain ⟨e1, e2⟩ := hse.2 j hj'
  rw [ej, h0, hf _ _ _ h1] at e1
  have k1 := (Except.ok.inj e1).symm
  rw [ej, k1, hb _ _ _ h2] at e2
  exact ⟨k1, (Except.ok.inj e2).symm⟩

end Slices

/-! ## Composing a cone's witnesses with a lower witness -/

section Post

variable [Inhabited D] {sl : List D} {dcs : List (Cospan R)}

theorem sliceOK_sing (hcod : CodOK o) (hok : SliceOK o sl dcs) {q : Nat} (hq : q < dcs.length) :
    o.checkD (sl.getD (2 * q + 1) default) = .ok () :=
  hcod _ _ _ (hok.reg_ok q (by omega)) (hok.fwd_ok q hq)

/-- Postcomposing the witnesses of a cone (a chain into `ts₁`) with `gs : ts₁ → ts`, as
`segSing` does for the singular witnesses. -/
theorem chain_post (hcod : CodOK o) (hc : CompOK o) (ha : CompAssoc o) (hlen : sl.length = 2 * dcs.length + 1)
    (hok : SliceOK o sl dcs) {ts₁ ts : D} {gs : R} (hg : o.checkR gs ts₁ = .ok ts) (q : Nat) :
    ∀ (src : List (Cospan R)) (u : Nat) (sing reg : List R), Chain o sl ts₁ (q + u) src sing reg →
    (dcs.drop (q + u)).take src.length = src →
    ∃ sing' reg', segSing.go o sl q gs u sing = .ok sing' ∧ Chain o sl ts (q + u) src sing' reg' ∧
      (∃ ρ ρ', reg.head? = some ρ ∧ reg'.head? = some ρ' ∧
        o.comp (sl.getD (2 * (q + u)) default) ρ gs = .ok ρ') ∧
      (∃ ρ ρ', reg.getLast? = some ρ ∧ reg'.getLast? = some ρ' ∧
        o.comp (sl.getD (2 * (q + u + src.length)) default) ρ gs = .ok ρ') := by
  intro src
  induction src with
  | nil =>
    intro u sing reg h _
    cases h with
    | nil _ ρ hl hρ =>
      have hv := hok.reg_ok (q + u) (by omega)
      obtain ⟨ρ', e1, e2⟩ := hc _ _ _ _ _ hv hρ hg
      exact ⟨[], [ρ'], rfl, .nil _ _ hl e2, ⟨ρ, ρ', rfl, rfl, e1⟩, ⟨ρ, ρ', rfl, rfl, by simpa using e1⟩⟩
  | cons c cs ih =>
    intro u sing reg h hsrc
    cases h with
    | cons _ _ _ s ss ρ ρ₁ rest h1 h2 h3 h4 h5 hrest =>
      obtain ⟨hc', hcs⟩ := take_succ_eq_cons hsrc
      obtain ⟨hq, ec⟩ := getElem_of_getElem? hc'
      have hfw := hok.fwd_ok (q + u) hq
      have hbw := hok.bwd_ok (q + u) hq
      rw [ec] at hfw hbw
      have hx := hok.reg_ok (q + u) (by omega)
      have hy := sliceOK_sing hcod hok hq
      have hz := hok.reg_ok (q + u + 1) (by omega)
      obtain ⟨s', es1, es2⟩ := hc _ _ _ _ _ hy h3 hg
      obtain ⟨ρ', er1, er2⟩ := hc _ _ _ _ _ hx h2 hg
      have hrest' : Chain o sl ts₁ (q + (u + 1)) cs ss (ρ₁ :: rest) := by
        rw [← Nat.add_assoc]; exact hrest
      obtain ⟨sing'', reg'', hgo, hch, ⟨a, a', ha1, ha2, ha3⟩, ⟨z, z', hz1, hz2, hz3⟩⟩ :=
        ih (u + 1) ss (ρ₁ :: rest) hrest' (by rw [← Nat.add_assoc]; exact hcs)
      simp only [List.head?_cons, Option.some.injEq] at ha1
      subst ha1
      obtain ⟨X, rfl⟩ : ∃ X, reg'' = a' :: X := by
        cases reg'' with
        | nil => simp at ha2
        | cons y ys => simp at ha2; exact ⟨ys, by rw [ha2]⟩
      have hzv : o.checkD (sl.getD (2 * (q + u + 1)) default) = .ok () := hz
      have ef : o.comp (sl.getD (2 * (q + u)) default) c.fwd s' = .ok ρ' := by
        rw [← ha _ _ _ _ _ _ _ _ _ hx hfw h3 hg h4 es1, er1]
      have eb : o.comp (sl.getD (2 * (q + u + 1)) default) c.bwd s' = .ok a' := by
        rw [← ha _ _ _ _ _ _ _ _ _ hzv hbw h3 hg h5 es1]
        rw [← Nat.add_assoc] at ha3; exact ha3
      refine ⟨s' :: sing'', ρ' :: a' :: X, ?_, ?_, ⟨ρ, ρ', rfl, rfl, er1⟩, ?_⟩
      · simp only [segSing.go, nthE_of_lt (show 2 * (q + u) + 1 < sl.length by omega), es1, hgo,
          bind, Except.bind, pure, Except.pure]
      · rw [← Nat.add_assoc] at hch
        exact .cons _ c cs s' sing'' ρ' a' X h1 er2 es2 ef eb hch
      · refine ⟨z, z', by simpa [List.getLast?_cons_cons] using hz1,
          by simpa [List.getLast?_cons_cons] using hz2, ?_⟩
        simp only [List.length_cons]
        rw [show q + u + (cs.length + 1) = q + (u + 1) + cs.length by omega]; exact hz3

end Post

/-! ## The block of `f` under one cone of `g` -/

section Block

variable [Inhabited D] {sld sle : List D} {dcs ecs : List (Cospan R)}

/-- `regsOf` recomputes the regular witnesses of a chain. -/
theorem regsOf_chain {sl : List D} {ts : D} (p : Nat) :
    ∀ (src : List (Cospan R)) (j : Nat) (sing reg : List R), Chain o sl ts (p + j) src sing reg →
      src ≠ [] → regsOf o sl p j src sing = .ok reg := by
  intro src
  induction src with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons c cs ih =>
    intro j sing reg h _
    cases h with
    | cons _ _ _ s ss ρ ρ₁ rest h1 _ _ h4 h5 hrest =>
      cases cs with
      | nil =>
        cases hrest with
        | nil _ _ _ _ =>
          simp only [regsOf, nthE_of_lt (show 2 * (p + j) < sl.length by omega), h4,
            nthE_of_lt h1, h5, bind, Except.bind, pure, Except.pure]
      | cons c' cs' =>
        cases hrest with
        | cons _ _ _ s' ss' _ ρ₂ rest' h1' h2' h3' h4' h5' hrest' =>
          have := ih (j + 1) (s' :: ss') (ρ₁ :: ρ₂ :: rest')
            (by rw [← Nat.add_assoc]; exact .cons _ _ _ _ _ _ _ _ h1' h2' h3' h4' h5' hrest')
            (by simp)
          simp only [regsOf, nthE_of_lt (show 2 * (p + j) < sl.length by omega), h4, this,
            bind, Except.bind, pure, Except.pure]

/-- **The block under one `g`-cone.**  Walking the `f`-segments `block` (out of the domain, with
target the `g`-cone's source `S`) with the `g`-witnesses gives the merged cone's singular
witnesses (`blockSing`) and a chain over the domain's cospans with the same end witnesses. -/
theorem blockSing_chain (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o) (hc : CompOK o)
    (ha : CompAssoc o) (hsd : SlSpec o sld dcs) (hse : SlSpec o sle ecs) (hok : SliceOK o sld dcs)
    {ts : D} {p : Nat} {block : List (Seg R)} {S : List (Cospan R)}
    (hF : SegsOK o sld dcs p block S) :
    ∀ (j : Nat) (gsing greg : List R), (ecs.drop j).take S.length = S →
      p + segsWidth block ≤ dcs.length →
      sle.getD (2 * j) default = sld.getD (2 * p) default →
      Chain o sle ts j S gsing greg →
      ∃ sing reg, blockSing o sld p block gsing = .ok sing ∧
        Chain o sld ts p ((dcs.drop p).take (segsWidth block)) sing reg ∧
        reg.head? = greg.head? ∧ reg.getLast? = greg.getLast? ∧
        sle.getD (2 * (j + block.length)) default =
          sld.getD (2 * (p + segsWidth block)) default := by
  induction hF with
  | nil p =>
    intro j gsing greg _ hw h0 hg
    cases hg with
    | nil _ ρ _ hρ =>
      refine ⟨[], [ρ], rfl, ?_, rfl, rfl, by simpa [segsWidth] using h0⟩
      simp only [segsWidth, List.take_zero]
      exact .nil _ _ (by rw [hsd.1]; simp [segsWidth] at hw; omega) (by rw [← h0]; exact hρ)
  | keep p c ss out hc' _ ih =>
    intro j gsing greg hS hw h0 hg
    cases hg with
    | cons _ _ _ g0 gsing' ρ ρ₁ rest h1 h2 h3 h4 h5 hrest =>
      obtain ⟨hcj, hS'⟩ := take_succ_eq_cons hS
      obtain ⟨e1, e2⟩ := slice_keep hsd hse hc' hcj h0
      simp only [segsWidth, Seg.width] at hw
      obtain ⟨sing, reg, hbs, hch, hh, hl, hend⟩ :=
        ih (j + 1) gsing' (ρ₁ :: rest) hS' (by omega) e2 hrest
      obtain ⟨X, rfl⟩ : ∃ X, reg = ρ₁ :: X := by
        cases reg with
        | nil => simp at hh
        | cons y ys => simp at hh; exact ⟨ys, by rw [hh]⟩
      have hp : p < dcs.length := (getElem_of_getElem? hc').1
      refine ⟨g0 :: sing, ρ :: ρ₁ :: X, ?_, ?_, rfl, by simpa [List.getLast?_cons_cons] using hl, ?_⟩
      · simp only [blockSing, segSing, hbs, Seg.width, bind, Except.bind, pure, Except.pure,
          List.singleton_append]
      · have esrc : (dcs.drop p).take (segsWidth (Seg.keep :: ss)) =
            c :: (dcs.drop (p + 1)).take (segsWidth ss) := by
          simp only [segsWidth, Seg.width]
          rw [Nat.add_comm, List.drop_eq_getElem_cons hp, List.take_succ_cons,
            (getElem_of_getElem? hc').2]
        rw [esrc]
        refine .cons _ c _ g0 sing ρ ρ₁ X (by rw [hsd.1]; omega) (by rw [← h0]; exact h2)
          (by rw [← e1]; exact h3) (by rw [← h0]; exact h4) (by rw [← e2]; exact h5) hch
      · simpa [segsWidth, Seg.width, Nat.add_assoc, Nat.add_comm 1] using hend
  | cone p fb ss out e1 e2 e3 _ ih =>
    intro j gsing greg hS hw h0 hg
    cases hg with
    | cons _ _ _ g0 gsing' ρ ρ₁ rest h1 h2 h3 h4 h5 hrest =>
      obtain ⟨hcj, hS'⟩ := take_succ_eq_cons hS
      obtain ⟨_, ts₁, ht1, ht2, hhd, hlst, fch⟩ := checkCone_iff.mp e3
      obtain ⟨s1, s2⟩ := slice_cone hf hb hse hcj h0 ht1 ht2
      simp only [segsWidth, Seg.width] at hw
      rw [s1] at h3
      obtain ⟨sing1, reg1, hgo, ch1, ⟨a, a', ha1, ha2, ha3⟩, ⟨z, z', hz1, hz2, hz3⟩⟩ :=
        chain_post hcod hc ha hsd.1 hok h3 p fb.source 0 fb.sing fb.reg (by simpa using fch)
          (by simpa using e2)
      simp only [Nat.add_zero] at ch1 ha3 hz3 hgo
      rw [hhd, Option.some.injEq] at ha1
      rw [hlst, Option.some.injEq] at hz1
      subst ha1 hz1
      rw [← h0, h4, Except.ok.injEq] at ha3
      rw [← s2, h5, Except.ok.injEq] at hz3
      subst ha3 hz3
      obtain ⟨sing2, reg2, hbs, ch2, hh, hl, hend⟩ :=
        ih (j + 1) gsing' (ρ₁ :: rest) hS' (by omega) s2 hrest
      have hne1 : reg1 ≠ [] := by intro e; simp [e] at ha2
      have hne2 : reg2 ≠ [] := by intro e; simp [e] at hh
      refine ⟨sing1 ++ sing2, reg1.dropLast ++ reg2, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [blockSing, segSing, hgo, hbs, Seg.width, bind, Except.bind, pure, Except.pure]
      · have esrc : (dcs.drop p).take (segsWidth (Seg.cone fb :: ss)) =
            fb.source ++ (dcs.drop (p + fb.source.length)).take (segsWidth ss) := by
          simp only [segsWidth, Seg.width]
          rw [List.take_add, e2, List.drop_drop]
        rw [esrc]
        exact ch1.append (by rw [show p + fb.source.length = p + fb.source.length by rfl]; exact ch2)
          (by rw [hz2, hh]; rfl)
      · rw [head?_dropLast_append hne1 (by rw [hz2, hh]; rfl), ha2]; rfl
      · rw [getLast?_dropLast_append hne2, hl]; simp [List.getLast?_cons_cons]
      · simpa [segsWidth, Seg.width, Nat.add_assoc, Nat.add_comm 1] using hend

end Block

/-! ## Merging segments -/

section Merge

variable [Inhabited D] {sld sle : List D} {dcs ecs : List (Cospan R)}

theorem drop_eq_cons {α : Type} {l out : List α} {j : Nat} {c : α} (h : l.drop j = c :: out) :
    l[j]? = some c ∧ l.drop (j + 1) = out := by
  by_cases hj : j < l.length
  · rw [List.drop_eq_getElem_cons hj, List.cons.injEq] at h
    exact ⟨by rw [← h.1]; simp [hj], h.2⟩
  · simp [List.drop_eq_nil_of_le (by omega : l.length ≤ j)] at h

/-- **Merging the segments of checked `f` and `g`.**  `f` has segments `fs` out of the domain
(cospans `dcs`, slices `sld`) with codomain cospans `ecs` (slices `sle`), `g` has segments `gs`
out of the codomain with target `out`.  Then `mergeSegs` succeeds, and its segments are those of
a checked rewrite out of the domain with target `out`. -/
theorem mergeSegs_ok (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o) (hc : CompOK o)
    (ha : CompAssoc o) (hsd : SlSpec o sld dcs) (hse : SlSpec o sle ecs) (hok : SliceOK o sld dcs)
    {j : Nat} {gs : List (Seg R)} {out : List (Cospan R)} (hG : SegsOK o sle ecs j gs out) :
    ∀ (p : Nat) (fs : List (Seg R)), SegsOK o sld dcs p fs (ecs.drop j) →
      p + segsWidth fs = dcs.length → j + segsWidth gs = ecs.length →
      sle.getD (2 * j) default = sld.getD (2 * p) default →
      ∃ m, mergeSegs o sld dcs p fs gs = .ok m ∧ SegsOK o sld dcs p m out := by
  induction hG with
  | nil j =>
    intro p fs hF _ hwg _
    simp only [segsWidth, Nat.add_zero] at hwg
    have := hF.length
    rw [List.drop_eq_nil_of_le (by omega)] at this
    match fs, this with
    | [], _ => exact ⟨[], by simp [mergeSegs], .nil p⟩
  | keep j c gs out hcj hG ih =>
    intro p fs hF hwf hwg h0
    simp only [segsWidth, Seg.width] at hwg
    obtain ⟨hj, ec⟩ := getElem_of_getElem? hcj
    have hd : ecs.drop j = c :: ecs.drop (j + 1) := by rw [List.drop_eq_getElem_cons hj, ec]
    rw [hd] at hF
    cases hF with
    | keep _ _ fs' _ hp hF' =>
      obtain ⟨e1, e2⟩ := slice_keep hsd hse hp hcj h0
      obtain ⟨m, hm, hM⟩ := ih (p + 1) fs' hF' (by simp only [segsWidth, Seg.width] at hwf; omega)
        (by omega) e2
      refine ⟨.keep :: m, ?_, .keep _ _ _ _ hp hM⟩
      simp only [mergeSegs, Seg.width, hm, bind, Except.bind, pure, Except.pure]
    | cone _ fb fs' _ e1 e2 e3 hF' =>
      obtain ⟨_, ts₁, ht1, ht2, -, -, -⟩ := checkCone_iff.mp e3
      obtain ⟨-, s2⟩ := slice_cone hf hb hse hcj h0 ht1 ht2
      obtain ⟨m, hm, hM⟩ := ih (p + fb.source.length) fs' hF'
        (by simp only [segsWidth, Seg.width] at hwf; omega) (by omega) s2
      refine ⟨.cone fb :: m, ?_, .cone _ _ _ _ e1 e2 e3 hM⟩
      simp only [mergeSegs, Seg.width, hm, bind, Except.bind, pure, Except.pure]
  | cone j b gs out g1 g2 g3 hG ih =>
    intro p fs hF hwf hwg h0
    simp only [segsWidth, Seg.width] at hwg
    obtain ⟨hidb, ts, hT1, hT2, hhd, hlst, gch⟩ := checkCone_iff.mp g3
    set l := b.source.length with hl
    have hFl := hF.length
    simp only [List.length_drop] at hFl
    obtain ⟨hB, hR⟩ := hF.split l
    have hBsrc : (ecs.drop j).take l = b.source := g2
    rw [show List.take l (List.drop j ecs) = b.source from g2] at hB
    rw [List.drop_drop] at hR
    have hblen : (fs.take l).length = l := by simp; omega
    have hwsplit : segsWidth fs = segsWidth (fs.take l) + segsWidth (fs.drop l) := by
      rw [← segsWidth_append, List.take_append_drop]
    obtain ⟨sing, reg, hbs, hch, hh, hlr, hend⟩ :=
      blockSing_chain hf hb hcod hc ha hsd hse hok hB j b.sing b.reg (by simpa using g2)
        (by omega) h0 gch
    rw [hblen] at hend
    set w := segsWidth (fs.take l) with hw
    set src := (dcs.drop p).take w with hsrc
    have hsrclen : src.length = w := by simp [src]; omega
    obtain ⟨m, hm, hM⟩ := ih (p + w) (fs.drop l) hR (by omega)
      (by omega) hend
    have hreg : (if w = 0 then (pure [b.target.fwd] : Except CoreError (List R))
        else regsOf o sld p 0 src sing) = .ok reg := by
      split
      · rename_i h0'
        have hsrc0 : src = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hsrc0] at hch
        cases hch with
        | nil _ ρ _ _ =>
          simp only [List.head?_cons] at hh
          rw [hhd, Option.some.injEq] at hh
          rw [hh]; rfl
      · rename_i h0'
        exact regsOf_chain p src 0 sing reg (by simpa using hch)
          (by intro e; rw [e] at hsrclen; simp at hsrclen; omega)
    set body : ConeBody R := { source := src, target := b.target, reg, sing } with hbody
    have hmerge : mergeSegs o sld dcs p fs (.cone b :: gs) =
        .ok ((if isIdentityBody o body then Seg.keep else Seg.cone body) :: m) := by
      rw [mergeSegs]
      simp only [← hl, hblen, Nat.lt_irrefl, ↓reduceIte, hbs, ← hw, ← hsrc, hm, bind,
        Except.bind, pure, Except.pure, body]
      by_cases hw0 : w = 0
      · simp only [hw0, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hreg ⊢
        subst hreg; rfl
      · simp only [hw0, ↓reduceIte] at hreg ⊢
        rw [hreg]
    refine ⟨_, hmerge, ?_⟩
    by_cases hid : isIdentityBody o body = true
    · simp only [hid, ↓reduceIte]
      have hid' := hid
      simp only [isIdentityBody, isIdBody, Bool.and_eq_true, decide_eq_true_eq, body] at hid'
      have hw1 : w = 1 := by rw [← hsrclen, hid'.1]; rfl
      have hp : dcs[p]? = some b.target := by
        have := hid'.1
        rw [hsrc, hw1] at this
        exact (take_succ_eq_cons (n := 0) this).1
      rw [hw1] at hM
      exact .keep _ _ _ _ hp hM
    · simp only [hid, Bool.false_eq_true, ↓reduceIte]
      have hid0 : isIdentityBody o body = false := by simpa using hid
      have hlr' : reg.getLast? = some b.target.bwd := by rw [hlr, hlst]
      have hhd' : reg.head? = some b.target.fwd := by rw [hh, hhd]
      refine .cone _ _ _ _ (by rw [hsrclen]; omega) (by rw [hsrclen]) ?_ (by rw [hsrclen]; exact hM)
      refine checkCone_iff.mpr ⟨hid0, ts, by rw [← h0]; exact hT1, ?_, hhd', hlr', hch⟩
      show o.checkR b.target.bwd (sld.getD (2 * (p + src.length)) default) = .ok ts
      rw [hsrclen, ← hend]; exact hT2

end Merge

/-- **Composites of checked rewrites are checked**, one level up: if the level below has
checked composites (`CompOK`) and is associative on checked rewrites (`CompAssoc`), so
does the sparse composite `compS` at the next level, i.e. for `f : d → e` and `g : e → e'`
checked, `compS o d f g` succeeds and is a checked rewrite `d → e'`. -/
theorem compOK_succOps [Inhabited D] (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o)
    (hc : CompOK o) (ha : CompAssoc o) : CompOK (succOps o) := by
  intro d f e g e' hd hfc hgc
  obtain ⟨sld, fs, hsld, hfs, hF, he⟩ := checkR_segsOK hfc
  obtain ⟨sle, gs, hsle, hgs, hG, he'⟩ := checkR_segsOK hgc
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  obtain ⟨sl', hsl', hok⟩ := (walk_ok_iff hf 0 d.source d.cospans).mp ⟨hu, hw⟩
  rw [hsld] at hsl'
  cases hsl'
  have hes : e.source = d.source := by rw [he]
  have hsd := slicesAux_spec hsld
  have hse := slicesAux_spec hsle
  have h0 : sle.getD (2 * 0) default = sld.getD (2 * 0) default := by
    rw [Nat.mul_zero, slicesAux_head hsld, slicesAux_head hsle, hes]
  have hwf := segsOf_width hfs
  have hwg := segsOf_width hgs
  obtain ⟨m, hm, hM⟩ := mergeSegs_ok hf hb hcod hc ha hsd hse hok hG 0 fs
    (by simpa using hF) (by omega) (by omega) h0
  have hfl : fs.length = e.cospans.length := hF.length.symm
  refine ⟨conesOf 0 m, ?_, ?_⟩
  · change compS o d f g = _
    simp only [compS, hsld, hfs, hfl, hgs, hm, bind, Except.bind, pure, Except.pure]
  · have hwm := (mergeSegs_segMap o sld d.cospans 0 0 fs gs m (by omega) hm).2
    rw [checkR_of_segsOK hsld hM (by omega), he', he]

end Diagram.Internal
