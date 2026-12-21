module

public import Diagram.Typing.SingSlice

/-!
# Diagram.Typing.CompKeep — composites of checked rewrites, segment by segment

`compS X f g` merges the segments `fs` of `f` under the segments `gs` of `g`. Each target
height `v` of the composite comes from the segment `gs[v]` of `g`, over the block of `f`'s
segments that it consumes (`mergeSegs_at`).

* Over a `keep` of `g`, the composite's segment is `f`'s (`comp_keep_keep`).
* **`comp_keep_seg`**: if `f` keeps the whole block under `gs[v]` and the composite keeps `v`,
  then `g` keeps `v`. Otherwise the merged body would be `g`'s cone over the same cospans, so
  `g`'s cone would be an identity body, which `checkCone` rejects.

These are the code-level steps of the column argument for `PassiveCov` (`ColCov`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

section Generic

variable {D R : Type} {o : LevelOps D R}

theorem blockSing_keep_inv (sl : List D) :
    ∀ (n q : Nat) (ss sing : List R),
      blockSing o sl q (List.replicate n .keep) ss = .ok sing → sing = ss
  | 0, q, [], sing, h => by simpa [blockSing] using h.symm
  | 0, q, _ :: _, sing, h => by simp [blockSing, raise] at h
  | n + 1, q, [], sing, h => by simp [List.replicate_succ, blockSing, raise] at h
  | n + 1, q, s :: ss, sing, h => by
    simp only [List.replicate_succ, blockSing, segSing, bind, Except.bind] at h
    rcases hr : blockSing o sl (q + Seg.width (Seg.keep : Seg R)) (List.replicate n .keep) ss with
      e | rest <;> simp only [hr, pure, Except.pure] at h
    · cases h
    · rw [blockSing_keep_inv sl n _ ss rest hr] at h
      simpa using h.symm

theorem segsWidth_replicate_keep (n : Nat) :
    segsWidth (List.replicate n (Seg.keep : Seg R)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, segsWidth, Seg.width, ih]; omega

/-- **A merge, position by position.** The composite's segment at `v` comes from `gs[v]` and
the block of `fs` that starts at `segStart gs v`: under a `keep` it is `f`'s segment there; under
a cone `β` over a block of `keep`s it is the merged body of `β` over the same source cospans. -/
theorem mergeSegs_at {sl : List D} {cs : List (Cospan R)} :
    ∀ (gs fs : List (Seg R)) (p : Nat) (ms : List (Seg R)),
      mergeSegs o sl cs p fs gs = .ok ms →
      ms.length = gs.length ∧ ∀ v (hv : v < gs.length),
        (gs[v] = .keep → ms[v]? = fs[segStart gs v]?) ∧
        (∀ β, gs[v] = .cone β →
          (fs.drop (segStart gs v)).take β.source.length =
            List.replicate β.source.length .keep →
          ∃ reg, ms[v]? = some (mkSeg o
            ⟨(cs.drop (p + segStart fs (segStart gs v))).take β.source.length, β.target, reg,
              β.sing⟩))
  | [], fs, p, ms, h => by
    match fs, h with
    | [], h =>
      simp only [mergeSegs, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, fun v hv => by simp at hv⟩
    | _ :: _, h => simp [mergeSegs, raise] at h
  | .keep :: gs, fs, p, ms, h => by
    match fs, h with
    | [], h => simp [mergeSegs, raise] at h
    | f :: fs, h =>
      simp only [mergeSegs] at h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hl, ih⟩ := mergeSegs_at gs fs (p + f.width) rest hrest
      refine ⟨by simp [hl], fun v hv => ?_⟩
      cases v with
      | zero => exact ⟨fun _ => by simp [segStart, segsWidth], fun β hβ => by simp at hβ⟩
      | succ v =>
        have hv' : v < gs.length := by simpa using hv
        obtain ⟨i1, i2⟩ := ih v hv'
        have e1 : segStart (Seg.keep :: gs) (v + 1) = segStart gs v + 1 := by
          simp only [segStart, List.take_succ_cons, segsWidth, Seg.width]; omega
        refine ⟨fun hk => ?_, fun β hβ hb => ?_⟩
        · simp only [List.getElem_cons_succ] at hk
          rw [e1, List.getElem?_cons_succ, List.getElem?_cons_succ]
          exact i1 hk
        · simp only [List.getElem_cons_succ] at hβ
          rw [e1, List.drop_succ_cons] at hb
          obtain ⟨reg, hreg⟩ := i2 β hβ hb
          refine ⟨reg, ?_⟩
          rw [List.getElem?_cons_succ, hreg, e1]
          congr 5
          simp only [segStart, List.take_succ_cons, segsWidth]
          omega
  | .cone b :: gs, fs, p, ms, h => by
    obtain ⟨hlen, sing, reg, rest, hb, hreg, hr, rfl⟩ := mergeSegs_cone_iff.mp h
    obtain ⟨hl, ih⟩ := mergeSegs_at gs _ _ rest hr
    refine ⟨by simp [hl], fun v hv => ?_⟩
    cases v with
    | zero =>
      refine ⟨fun hk => by simp at hk, fun β hβ hblk => ?_⟩
      simp only [List.getElem_cons_zero, Seg.cone.injEq] at hβ
      subst hβ
      simp only [segStart, List.take_zero, segsWidth, List.drop_zero] at hblk
      have hs : sing = b.sing := by
        rw [hblk] at hb; exact blockSing_keep_inv sl _ p _ _ hb
      subst hs
      refine ⟨reg, ?_⟩
      simp only [List.getElem?_cons_zero, segStart, List.take_zero, segsWidth, Nat.add_zero, hblk,
        segsWidth_replicate_keep]
    | succ v =>
      have hv' : v < gs.length := by simpa using hv
      obtain ⟨i1, i2⟩ := ih v hv'
      have e1 : segStart (Seg.cone b :: gs) (v + 1) = b.source.length + segStart gs v := by
        simp only [segStart, List.take_succ_cons, segsWidth, Seg.width]
      refine ⟨fun hk => ?_, fun β hβ hblk => ?_⟩
      · simp only [List.getElem_cons_succ] at hk
        rw [e1, List.getElem?_cons_succ, i1 hk, List.getElem?_drop]
      · simp only [List.getElem_cons_succ] at hβ
        rw [e1, ← List.drop_drop] at hblk
        obtain ⟨reg', hreg'⟩ := i2 β hβ hblk
        refine ⟨reg', ?_⟩
        rw [List.getElem?_cons_succ, hreg', e1, segStart_add]
        congr 5
        simp only [segStart]
        omega

/-- The parts of a successful composite. -/
theorem compS_parts {X : DiagN D R} {f g h : List (Cone R)} (hc : compS o X f g = .ok h) :
    ∃ sl fs gs ms, slicesAux o X.source X.cospans = .ok sl ∧
      segsOf 0 X.cospans.length f = some fs ∧ segsOf 0 fs.length g = some gs ∧
      mergeSegs o sl X.cospans 0 fs gs = .ok ms ∧ h = conesOf 0 ms := by
  unfold compS at hc
  obtain ⟨sl, hsl, hc⟩ := bind_ok.mp hc
  dsimp only at hc
  rcases hfs : segsOf 0 X.cospans.length f with _ | fs
  · simp [hfs, raise, bind, Except.bind] at hc
  simp only [hfs, pure, Except.pure, bind, Except.bind] at hc
  rcases hgs : segsOf 0 fs.length g with _ | gs
  · simp [hgs, raise] at hc
  simp only [hgs] at hc
  rcases hms : mergeSegs o sl X.cospans 0 fs gs with e | ms
  · simp [hms] at hc
  simp only [hms, Except.ok.injEq] at hc
  exact ⟨sl, fs, gs, ms, hsl, rfl, hgs, hms, hc.symm⟩

/-! ## Segment lists over different sources -/

theorem segsOf_pre : ∀ (r : List (Cone R)) (p n n' : Nat) (fs fs' : List (Seg R)),
    segsOf p n r = some fs → segsOf p n' r = some fs' →
    ∃ pre a a', fs = pre ++ List.replicate a .keep ∧ fs' = pre ++ List.replicate a' .keep
  | [], p, n, n', fs, fs', h, h' => by
    simp only [segsOf] at h h'
    split at h
    · split at h'
      · exact ⟨[], _, _, (Option.some.inj h).symm, (Option.some.inj h').symm⟩
      · cases h'
    · cases h
  | c :: cs, p, n, n', fs, fs', h, h' => by
    simp only [segsOf] at h h'
    split at h
    · split at h'
      · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h'
        obtain ⟨pre, a, a', e, e'⟩ := segsOf_pre cs _ _ _ s s' hs hs'
        exact ⟨List.replicate (c.index - p) .keep ++ .cone c.body :: pre, a, a',
          by rw [e]; simp, by rw [e']; simp⟩
      · cases h'
    · cases h

/-- `KeepOut` does not depend on the number of source heights. -/
theorem keepOut_transfer {r : List (Cone R)} {n n' : Nat} {fs fs' : List (Seg R)}
    (h : segsOf 0 n r = some fs) (h' : segsOf 0 n' r = some fs') {c m : Nat}
    (hk : KeepOut c m fs) : KeepOut c m fs' := by
  obtain ⟨pre, a, a', rfl, rfl⟩ := segsOf_pre r 0 n n' fs fs' h h'
  intro i hi hio
  by_cases hp : i < pre.length
  · have := hk i (by simp; omega) hio
    rw [List.getElem_append_left hp] at this ⊢
    exact this
  · rw [List.getElem_append_right (by omega)]
    simp

theorem keepOutR_of {r : List (Cone R)} {n : Nat} {fs : List (Seg R)}
    (h : segsOf 0 n r = some fs) {c m : Nat} (hk : KeepOut c m fs) : KeepOutR c m r :=
  fun _ _ h' => keepOut_transfer h h' hk

/-! ## Keeps of a composite -/

/-- Under a `keep` of `g`, the composite's segment is `f`'s. -/
theorem comp_keep_keep {sl : List D} {cs : List (Cospan R)} {p : Nat} {fs gs ms : List (Seg R)}
    (hm : mergeSegs o sl cs p fs gs = .ok ms) {v : Nat} (hv : v < gs.length)
    (hg : gs[v] = .keep) : ms[v]? = fs[segStart gs v]? :=
  ((mergeSegs_at gs fs p ms hm).2 v hv).1 hg

theorem take_keeps_of {fs : List (Seg R)} {n l : Nat}
    (h : ∀ k, k < l → fs[n + k]? = some .keep) :
    (fs.drop n).take l = List.replicate l .keep := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < l
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, h k hk, List.getElem?_replicate_of_lt hk]
  · simp [hk]

theorem segStart_keeps {fs : List (Seg R)} {n l : Nat}
    (h : ∀ k, k < l → fs[n + k]? = some .keep) : segStart fs (n + l) = segStart fs n + l := by
  rw [segStart_add]
  have : (fs.drop n).take l = List.replicate l .keep := take_keeps_of h
  simp only [segStart, this, segsWidth_replicate_keep]

variable [Inhabited D]

/-- **A kept height of a composite, over a kept block of `f`, is kept by `g`.** Let `f` (with
segments `fs`, out of `X`) and `g` (with segments `gs`, out of `f`'s codomain cospans `Y`) be
checked, and let their merge `ms` keep `v`. If `f` keeps every height of the block under
`gs[v]`, then `gs[v]` is a `keep`: otherwise the merged body is `g`'s cone over the same cospans
with the same witnesses, an identity body, which `checkCone` rejects. -/
theorem comp_keep_seg {sl slY : List D} {Xcs Ycs Zcs : List (Cospan R)} {fs gs ms : List (Seg R)}
    (hm : mergeSegs o sl Xcs 0 fs gs = .ok ms) (hf : SegsOK o sl Xcs 0 fs Ycs)
    (hg : SegsOK o slY Ycs 0 gs Zcs) {v : Nat} (hv : v < gs.length)
    (hkv : ms[v]? = some .keep)
    (hblk : ∀ k, k < gs[v].width → fs[segStart gs v + k]? = some .keep) : gs[v] = .keep := by
  rcases hgv : gs[v] with _ | β
  · rfl
  exfalso
  rw [hgv] at hblk
  simp only [Seg.width] at hblk
  obtain ⟨reg, hreg⟩ := ((mergeSegs_at gs fs 0 ms hm).2 v hv).2 β hgv (take_keeps_of hblk)
  rw [hkv] at hreg
  have hid : isIdentityBody o (⟨(Xcs.drop (0 + segStart fs (segStart gs v))).take β.source.length,
      β.target, reg, β.sing⟩ : ConeBody R) = true := by
    have := Option.some.inj hreg
    unfold mkSeg at this
    split at this
    · assumption
    · cases this
  obtain ⟨hck, -, hsrc, -⟩ := ((segsOK_at hg v hv).2 β hgv)
  have hni := (checkCone_iff.mp hck).1
  -- `g`'s source cospans are `f`'s domain cospans over the kept block
  have hYX : (Ycs.drop (0 + segStart gs v)).take β.source.length =
      (Xcs.drop (0 + segStart fs (segStart gs v))).take β.source.length := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < β.source.length
    · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
        List.getElem?_drop]
      have hk' := hblk k hk
      obtain ⟨hlt, hfe⟩ := List.getElem?_eq_some_iff.mp hk'
      have := (segsOK_at hf _ hlt).1 hfe
      rw [Nat.zero_add] at this ⊢
      rw [← this, Nat.zero_add, segStart_keeps (l := k) (fun k' hk'' => hblk k' (by omega))]
    · simp [hk]
  rw [Nat.zero_add] at hsrc
  rw [Nat.zero_add] at hYX
  rw [hYX] at hsrc
  rw [hsrc] at hid
  rw [show (⟨β.source, β.target, reg, β.sing⟩ : ConeBody R) =
      { β with reg := reg } from rfl] at hid
  have : isIdentityBody o β = isIdentityBody o { β with reg := reg } := rfl
  rw [this, hid] at hni
  cases hni

end Generic

end Diagram.Typing
