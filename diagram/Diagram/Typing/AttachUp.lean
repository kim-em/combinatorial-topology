module

public import Diagram.Typing.WhiskerDecAt
public import Diagram.Typing.ShiftComp
public import Diagram.Typing.AttachTyped

/-!
# Diagram.Typing.AttachUp — attaching in every dimension

`sh j e R N d` replaces the `j`-dimensional iterated source of a code `d` by `R` and shifts every
rewrite above it by `e` at dimension `j`. The one-cospan diagram that `attachTarget` composes
with is `sh n emb T (n + 1) g` (`attachCospan_sh`).

An embedding `i :: es` of `p` into `t` splits `t` as `Pre · p' · Post`, where `p'` is `p` with
its source embedded along `es` into the slice `R` of `t` at `i` (`split_of_embeddings`). Then
`sh` along `i :: es` is whiskering by `Pre` and `Post` along the `(j-1)`-boundary after `sh`
along `es` into `R` (`sh_cons`): the shifts compose by `shift_shift`. Induction on `j`, with
`localTyped_whiskerLA`/`localTyped_whiskerRA` at each step, gives `localTyped_sh`, and so
`localTyped_attach`: attaching along any embedding in any dimension gives a typed diagram iff
both parts are typed. The whiskered codes are checked under `WhiskChecks`, the statement that
whiskering along the `m`-boundary preserves checks.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## The code operation -/

section Ops

variable (j : Nat) (e : List Nat) (R : Diag j)

/-- Replace the `j`-dimensional iterated source by `R`, shifting the rewrites above it by `e` at
dimension `j`. -/
def sh : (N : Nat) → Diag N → Diag N
  | 0, d => if h : j = 0 then (by subst h; exact R) else d
  | N + 1, d =>
    if h : j = N + 1 then (by subst h; exact R)
    else if j ≤ N then Diag.mk (sh N d.src)
      (d.cospans.map (Cospan.shift N (List.replicate (N - j) 0 ++ e)))
    else d

theorem sh_self (d : Diag j) : sh j e R j d = R := by
  cases j <;> simp [sh]

theorem sh_succ {N : Nat} (hN : j ≤ N) (d : Diag (N + 1)) :
    sh j e R (N + 1) d = Diag.mk (sh j e R N d.src)
      (d.cospans.map (Cospan.shift N (List.replicate (N - j) 0 ++ e))) := by
  simp [sh, show j ≠ N + 1 by omega, hN]

end Ops

/-- The `j`-dimensional iterated source of `d` is `p`. -/
def SrcIs (j : Nat) (p : Diag j) : (N : Nat) → Diag N → Prop
  | 0, d => if h : j = 0 then (by subst h; exact d = p) else False
  | N + 1, d => if h : j = N + 1 then (by subst h; exact d = p) else SrcIs j p N d.src

theorem srcIs_self {j : Nat} (p d : Diag j) : SrcIs j p j d ↔ d = p := by
  cases j <;> simp [SrcIs]

theorem srcIs_succ {j : Nat} (p : Diag j) {N : Nat} (hN : j ≤ N) (d : Diag (N + 1)) :
    SrcIs j p (N + 1) d ↔ SrcIs j p N d.src := by
  simp [SrcIs, show j ≠ N + 1 by omega]

@[simp] theorem Diag.src_mk {n : Nat} (s : Diag n) (cs : List (Cospan (Rew n))) :
    (Diag.mk s cs).src = s := rfl

@[simp] theorem Diag.cospans_mk {n : Nat} (s : Diag n) (cs : List (Cospan (Rew n))) :
    (Diag.mk s cs).cospans = cs := rfl

theorem Diag.mk_eta {n : Nat} (d : Diag (n + 1)) : Diag.mk d.src d.cospans = d := rfl

theorem srcIs_le {j : Nat} {p : Diag j} : ∀ {N : Nat} {d : Diag N}, SrcIs j p N d → j ≤ N
  | 0, d, h => by
    unfold SrcIs at h
    split at h
    · omega
    · exact h.elim
  | N + 1, d, h => by
    unfold SrcIs at h
    split at h
    · omega
    · have := srcIs_le h; omega

/-- The source of the iterated source. -/
theorem srcIs_down {k : Nat} {p : Diag (k + 1)} : ∀ {N : Nat} {d : Diag N}, SrcIs (k + 1) p N d →
    SrcIs k p.src N d
  | 0, d, h => by simp [SrcIs] at h
  | N + 1, d, h => by
    by_cases hN : k + 1 = N + 1
    · obtain rfl : k = N := by omega
      rw [srcIs_self] at h
      subst h
      rw [srcIs_succ _ (le_refl _), srcIs_self]
    · rw [srcIs_succ _ (by have := srcIs_le h; omega)] at h
      rw [srcIs_succ _ (by have := srcIs_le h; omega)]
      exact srcIs_down h

/-! ## Shifts by zeros, and composing offsets -/

theorem shift_zeros : ∀ (n k : Nat) (r : Rew n), Rew.shift n (List.replicate k 0) r = r
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, r => by
    show List.map _ (show List (Cone (Rew n)) from r) = r
    have e : (Rew.shift n (List.replicate k 0) : Rew n → Rew n) = fun x => x :=
      funext (shift_zeros n k)
    conv_rhs => rw [← List.map_id' (show List (Cone (Rew n)) from r)]
    congr 1
    funext c
    obtain ⟨i, ⟨s, t, rg, sg⟩⟩ := c
    simp only [e, Nat.add_zero]
    congr
    · exact List.map_id' s
    · exact List.map_id' rg
    · exact List.map_id' sg

theorem cospan_shift_zeros (n k : Nat) (c : Cospan (Rew n)) :
    Cospan.shift n (List.replicate k 0) c = c := by
  unfold Cospan.shift
  rw [shift_zeros, shift_zeros]

theorem cospan_shift_shift (n : Nat) (a b : List Nat) (c : Cospan (Rew n)) :
    Cospan.shift n a (Cospan.shift n b c) = Cospan.shift n (addOff a b) c := by
  simp [Cospan.shift, shift_shift]

theorem innerOffset_eq (k : Nat) : ∀ n, innerOffset k n = List.replicate n 0 ++ [k]
  | 0 => rfl
  | n + 1 => by rw [innerOffset, innerOffset_eq k n]; rfl

theorem addOff_zeros (i : Nat) (es : List Nat) : ∀ n,
    addOff (List.replicate n 0 ++ [i]) (List.replicate n 0 ++ 0 :: es) =
      List.replicate n 0 ++ i :: es
  | 0 => by simp [addOff]
  | n + 1 => by
    simp only [List.replicate_succ, List.cons_append, addOff, Nat.add_zero]
    rw [addOff_zeros i es n]

/-- With the empty embedding at dimension 0, `sh` replaces nothing. -/
theorem sh_zero_nil {p : Diag 0} : ∀ {N : Nat} {d : Diag N}, SrcIs 0 p N d → sh 0 [] p N d = d
  | 0, d, h => by rw [srcIs_self] at h; subst h; exact sh_self _ _ _ _
  | N + 1, d, h => by
    rw [srcIs_succ _ (Nat.zero_le _)] at h
    rw [sh_succ _ _ _ (Nat.zero_le _), sh_zero_nil h, List.append_nil]
    conv_rhs => rw [← Diag.mk_eta d]
    congr 1
    conv_rhs => rw [← List.map_id' d.cospans]
    exact List.map_congr_left fun c _ => cospan_shift_zeros _ _ c

/-! ## Splitting along an embedding -/

/-- **Decomposition of `sh`.** If `t = Pre · p' · Post`, where `p'` is `p` with its source
replaced by `R` and its cospans shifted by `es`, then `sh` along `|Pre| :: es` into `t` is `sh`
along `es` into `R`, whiskered by `Post` and then `Pre` along the `k`-boundary. -/
theorem sh_cons {k : Nat} {t Pre Post p : Diag (k + 1)} {R : Diag k} {es : List Nat}
    (ht : t = Diag.mk Pre.src (Pre.cospans ++ p.cospans.map (Cospan.shift k es) ++ Post.cospans)) :
    ∀ N, k + 1 ≤ N → ∀ {d : Diag N}, SrcIs (k + 1) p N d →
      sh (k + 1) (Pre.cospans.length :: es) t N d =
        whiskerLA k Pre N (whiskerRA k Post N (sh k es R N d)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro d hd
    rw [srcIs_self] at hd
    subst hd
    rw [sh_self, sh_succ _ _ _ (le_refl k), whiskerRA_base, whiskerLA_base, sh_self, ht]
    simp only [Diag.comp, Diag.src_mk, Diag.cospans_mk, Nat.sub_self, List.replicate_zero,
      List.nil_append, List.append_assoc]
  | succ N hN ih =>
    intro d hd
    rw [srcIs_succ _ (by omega)] at hd
    rw [sh_succ _ _ _ (by omega), sh_succ _ _ _ (by omega), whiskerRA_succ _ _ (by omega),
      whiskerLA_succ _ _ (by omega), ih hd]
    simp only [Diag.src_mk, Diag.cospans_mk, List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp, cospan_shift_shift, innerOffset_eq]
    congr 1
    obtain ⟨q, hq⟩ : ∃ q, N - k = q + 1 ∧ N - (k + 1) = q := ⟨N - (k + 1), by omega, rfl⟩
    rw [hq.1, hq.2, Nat.add_sub_cancel, List.replicate_succ', List.append_assoc]
    exact (addOff_zeros _ _ q).symm

/-! ## Embeddings in every dimension -/

section Embed

variable {sig : Signature}

theorem mem_embeddings0 {p t : Diag 0} {es : List (List Nat)} (h : embeddings sig 0 p t = .ok es)
    {emb : List Nat} (hm : emb ∈ es) : emb = [] ∧ p = t := by
  simp only [embeddings, pure, Except.pure, Except.ok.injEq] at h
  subst h
  split at hm
  · exact ⟨List.mem_singleton.mp hm, by assumption⟩
  · simp at hm

/-- **Embeddings one level up**: a position `i` with the slice `r` at `i`, an embedding `es` of
the pattern's source into `r`, and the pattern's cospans shifted by `es` from `i` on. -/
theorem mem_embeddings {n : Nat} {p t : Diag (n + 1)} {es : List (List Nat)}
    (h : embeddings sig (n + 1) p t = .ok es) {emb : List Nat} (hm : emb ∈ es) :
    ∃ i es', emb = i :: es' ∧ ∃ sl, slicesAux (ops sig n) t.src t.cospans = .ok sl ∧
      ∃ r, nthE (n + 1) sl (2 * i) = .ok r ∧ (∃ ess, embeddings sig n p.src r = .ok ess ∧ es' ∈ ess) ∧
      i + p.cospans.length ≤ t.cospans.length ∧
      (t.cospans.drop i).take p.cospans.length = p.cospans.map (Cospan.shift n es') := by
  unfold embeddings at h
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hm
  obtain ⟨i, hi, ys, hys, hm⟩ := flatMapM_mem h hm
  obtain ⟨r, hr, hys⟩ := bind_ok.mp hys
  obtain ⟨inner, hinner, hys⟩ := bind_ok.mp hys
  simp only [pure, Except.pure, Except.ok.injEq] at hys
  subst hys
  rw [List.mem_filterMap] at hm
  obtain ⟨es', hes', hm⟩ := hm
  split at hm
  · rename_i htk
    simp only [Option.some.injEq] at hm
    subst hm
    refine ⟨i, es', rfl, sl, hsl, r, hr, ⟨inner, hinner, hes'⟩, ?_, htk⟩
    simp only [List.mem_range] at hi; omega
  · simp at hm

/-- **An embedding splits its target** as `Pre · p' · Post`, where `p'` is the pattern with its
source embedded in the slice `R` of the target. -/
theorem split_of_embeddings {n : Nat} {p t : Diag (n + 1)} {es : List (List Nat)}
    (h : embeddings sig (n + 1) p t = .ok es) {emb : List Nat} (hm : emb ∈ es) :
    ∃ (Pre Post : Diag (n + 1)) (R : Diag n) (es' : List Nat),
      emb = Pre.cospans.length :: es' ∧ (∃ ess, embeddings sig n p.src R = .ok ess ∧ es' ∈ ess) ∧
      t = Diag.mk Pre.src (Pre.cospans ++ p.cospans.map (Cospan.shift n es') ++ Post.cospans) ∧
      Pre.tgt sig = .ok R ∧ (Diag.mk R (p.cospans.map (Cospan.shift n es'))).tgt sig = .ok Post.src := by
  let _ := instInhabitedDiag n
  obtain ⟨i, es', rfl, sl, hsl, r, hr, hes, hle, htk⟩ := mem_embeddings h hm
  have hlen : (p.cospans.map (Cospan.shift n es')).length = p.cospans.length := List.length_map _
  refine ⟨Diag.mk t.src (t.cospans.take i),
    Diag.mk (sl.getD (2 * (i + p.cospans.length)) default) (t.cospans.drop (i + p.cospans.length)),
    r, es', ?_, hes, ?_, ?_, ?_⟩
  · show i :: es' = (t.cospans.take i).length :: es'
    rw [List.length_take]; congr 1; omega
  · show t = Diag.mk t.src (t.cospans.take i ++ p.cospans.map (Cospan.shift n es') ++
      t.cospans.drop (i + p.cospans.length))
    have e : t.cospans = t.cospans.take i ++ p.cospans.map (Cospan.shift n es') ++
        t.cospans.drop (i + p.cospans.length) := by
      conv_lhs => rw [← List.take_append_drop i t.cospans,
        ← List.take_append_drop p.cospans.length (t.cospans.drop i)]
      rw [htk, List.drop_drop, List.append_assoc, Nat.add_comm]
    rw [← e]
    rfl
  · rw [Diag.tgt_eq_walkEnd]
    show walkEnd (ops sig n) t.src (t.cospans.take i) = _
    rw [walkEnd_take hsl i (by omega), nthE_getD hr]
  · rw [Diag.tgt_eq_walkEnd]
    show _ = Except.ok (sl.getD (2 * (i + p.cospans.length)) default)
    have e := walkEnd_take hsl (i + p.cospans.length) hle
    rw [List.take_add, walkEnd_append, walkEnd_take hsl i (by omega), nthE_getD hr, htk] at e
    simpa [bind, Except.bind] using e

end Embed

/-! ## Iterated sources and junctions -/

section Src

variable {sig : Signature} {k : Nat}

theorem srcIs_sh {p : Diag (k + 1)} {R : Diag k} {es : List Nat} : ∀ N, k + 1 ≤ N →
    ∀ {d : Diag N}, SrcIs (k + 1) p N d →
      SrcIs (k + 1) (Diag.mk R (p.cospans.map (Cospan.shift k es))) N (sh k es R N d) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro d hd
    rw [srcIs_self] at hd
    subst hd
    rw [srcIs_self, sh_succ _ _ _ (le_refl k), sh_self]
    simp
  | succ N hN ih =>
    intro d hd
    rw [srcIs_succ _ (by omega)] at hd
    rw [sh_succ _ _ _ (by omega), srcIs_succ _ (by omega)]
    exact ih hd

theorem srcIs_whiskerRA {q w : Diag (k + 1)} : ∀ N, k + 1 ≤ N → ∀ {d : Diag N},
    SrcIs (k + 1) q N d → SrcIs (k + 1) (Diag.comp q w) N (whiskerRA k w N d) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro d hd
    rw [srcIs_self] at hd
    subst hd
    rw [srcIs_self, whiskerRA_base]
  | succ N hN ih =>
    intro d hd
    rw [srcIs_succ _ (by omega)] at hd
    rw [whiskerRA_succ _ _ (by omega), srcIs_succ _ (by omega)]
    exact ih hd

theorem jla_of_srcIs {q w : Diag (k + 1)} : ∀ N, k + 1 ≤ N → ∀ {d : Diag N},
    SrcIs (k + 1) q N d → (JLA k sig w N d ↔ w.tgt sig = .ok q.src) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro d hd
    rw [srcIs_self] at hd
    subst hd
    exact JLA_base k _ _
  | succ N hN ih =>
    intro d hd
    rw [srcIs_succ _ (by omega)] at hd
    rw [JLA_succ _ _ (by omega)]
    exact ih hd

theorem jra_of_srcIs {q w : Diag (k + 1)} : ∀ N, k + 1 ≤ N → ∀ {d : Diag N},
    SrcIs (k + 1) q N d → (JRA k sig w N d ↔ q.tgt sig = .ok w.src) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro d hd
    rw [srcIs_self] at hd
    subst hd
    exact JRA_base k _ _
  | succ N hN ih =>
    intro d hd
    rw [srcIs_succ _ (by omega)] at hd
    rw [JRA_succ _ _ (by omega)]
    exact ih hd

end Src

/-! ## Three parts -/

section Three

variable {P : CheckedPres}

theorem tgt_comp {n : Nat} {A S : Diag (n + 1)} {t : Diag n} (hA : A.tgt P.sig = .ok S.src)
    (hS : S.tgt P.sig = .ok t) : (Diag.comp A S).tgt P.sig = .ok t := by
  rw [Diag.tgt_eq_walkEnd] at hA hS ⊢
  show walkEnd _ A.src (A.cospans ++ S.cospans) = _
  rw [walkEnd_append, hA]
  exact hS

/-- **A checked code `A · S · B`**, in any dimension: checked parts, and typed iff the parts
are. -/
theorem three_parts (hL : LabelLawful P.sig) {n : Nat} {A S B : Diag (n + 1)}
    (h : (Diag.mk A.src (A.cospans ++ S.cospans ++ B.cospans)).check P.sig = .ok ())
    (hjA : A.tgt P.sig = .ok S.src) (hjB : S.tgt P.sig = .ok B.src) :
    A.check P.sig = .ok () ∧ S.check P.sig = .ok () ∧ B.check P.sig = .ok () ∧
    (LocalTyped P (n + 1) (Diag.mk A.src (A.cospans ++ S.cospans ++ B.cospans)) ↔
      LocalTyped P (n + 1) A ∧ LocalTyped P (n + 1) S ∧ LocalTyped P (n + 1) B) := by
  have e : Diag.mk A.src (A.cospans ++ S.cospans ++ B.cospans) = Diag.comp (Diag.comp A S) B :=
    rfl
  rw [e] at h ⊢
  have hAS : (Diag.comp A S).check P.sig = .ok () :=
    check_prefix (r := A.src) (a := A.cospans ++ S.cospans) (b := B.cospans) h
  refine ⟨check_prefix (r := A.src) (a := A.cospans) (b := S.cospans) hAS,
    check_suffix (r := A.src) (a := A.cospans) (b := S.cospans) hAS hjA,
    check_suffix (r := A.src) (a := A.cospans ++ S.cospans) (b := B.cospans) h (tgt_comp hjA hjB),
    ?_⟩
  rw [localTyped_comp_check hL h (tgt_comp hjA hjB), localTyped_comp_check hL hAS hjA, and_assoc]

end Three

/-! ## Typing along an embedding -/

section Typed

variable {P : CheckedPres}

/-- Whiskering along the `m`-boundary preserves checks (under the junction conditions). -/
def WhiskChecks (P : CheckedPres) : Prop :=
  ∀ (m : Nat) (w : Diag (m + 1)), w.check P.sig = .ok () → ∀ N, m ≤ N → ∀ d : Diag (N + 1),
    d.check P.sig = .ok () →
      (JLA m P.sig w (N + 1) d → (whiskerLA m w (N + 1) d).check P.sig = .ok ()) ∧
      (JRA m P.sig w (N + 1) d → (whiskerRA m w (N + 1) d).check P.sig = .ok ())

/-- **Typing along an embedding.** If `emb` embeds `p` into a checked typed `t`, then for a
checked code `d` with `j`-dimensional source `p`, the code `sh j emb t (N + 1) d` is checked, and
it is typed iff `d` is. -/
theorem localTyped_sh (hL : LabelLawful P.sig) (hN : ConesNondeg P) (hW : WhiskChecks P) :
    ∀ (j : Nat) (p t : Diag j) (emb : List Nat) (ess : List (List Nat)),
      embeddings P.sig j p t = .ok ess → emb ∈ ess → t.check P.sig = .ok () →
      ∀ N, j ≤ N → ∀ d : Diag (N + 1), SrcIs j p (N + 1) d →
      d.check P.sig = .ok () →
      (sh j emb t (N + 1) d).check P.sig = .ok () ∧ (LocalTyped P j t →
        (LocalTyped P (N + 1) (sh j emb t (N + 1) d) ↔ LocalTyped P (N + 1) d))
  | 0, p, t, emb, ess, he, hm, _, N, _, d, hs, hd => by
    obtain ⟨rfl, rfl⟩ := mem_embeddings0 he hm
    rw [sh_zero_nil hs]
    exact ⟨hd, fun _ => Iff.rfl⟩
  | k + 1, p, t, emb, ess, he, hm, htc, N, hkN, d, hs, hd => by
    obtain ⟨Pre, Post, R, es', rfl, ⟨ess', he', hm'⟩, ht, hPre, hseg⟩ := split_of_embeddings he hm
    set seg := Diag.mk R (p.cospans.map (Cospan.shift k es')) with hseg_def
    have hjA : Pre.tgt P.sig = .ok seg.src := hPre
    have ht' : t = Diag.mk Pre.src (Pre.cospans ++ seg.cospans ++ Post.cospans) := ht
    rw [ht'] at htc
    obtain ⟨hPc, -, hPostc, hiff⟩ := three_parts hL htc hjA hseg
    have hRc : R.check P.sig = .ok () := check_tgt hPc hPre
    -- the inner step
    obtain ⟨hXc, hXt⟩ := localTyped_sh hL hN hW k p.src R es' ess' he' hm' hRc N (by omega) d
      (srcIs_down hs) hd
    set X := sh k es' R (N + 1) d
    have hsX : SrcIs (k + 1) seg (N + 1) X := srcIs_sh (N + 1) (by omega) hs
    have hjR : JRA k P.sig Post (N + 1) X := (jra_of_srcIs (N + 1) (by omega) hsX).mpr hseg
    have hYc := (hW k Post hPostc N (by omega) X hXc).2 hjR
    set Y := whiskerRA k Post (N + 1) X
    have hsY : SrcIs (k + 1) (Diag.comp seg Post) (N + 1) Y := srcIs_whiskerRA (N + 1) (by omega) hsX
    have hjL : JLA k P.sig Pre (N + 1) Y := (jla_of_srcIs (N + 1) (by omega) hsY).mpr hjA
    have hZc := (hW k Pre hPc N (by omega) Y hYc).1 hjL
    rw [sh_cons ht (N + 1) (by omega) hs]
    refine ⟨hZc, fun htt => ?_⟩
    rw [ht'] at htt
    obtain ⟨hPt, -, hPostt⟩ := hiff.mp htt
    have hRt : LocalTyped P k R := localTyped_tgt hL hN hPc hPre hPt
    exact (localTyped_whiskerLA k hL hPc hPt N (by omega) hYc hZc hjL).trans
      ((localTyped_whiskerRA k hL hPostc hPostt N (by omega) hXc hYc hjR).trans (hXt hRt))

end Typed

/-! ## Attaching -/

section Attach

variable {P : CheckedPres}

/-- The attached one-cospan diagram is `g` with its source embedded in the context. -/
theorem attachCospan_sh {n : Nat} {g : Diag (n + 1)} {c : Cospan (Rew n)} (hc : g.cospans = [c])
    (T : Diag n) (emb : List Nat) : Diag.mk T [attachCospan emb c] = sh n emb T (n + 1) g := by
  rw [sh_succ _ _ _ (le_refl n), sh_self, hc]
  simp [attachCospan, Cospan.shift]

/-- **Attaching at the target, in every dimension**: if `emb` embeds the source of a checked
one-cospan diagram `g` in the target of a checked `d`, attaching `g` along `emb` gives a typed
diagram iff `d` and `g` are typed. -/
theorem localTyped_attach (hL : LabelLawful P.sig) (hN : ConesNondeg P) (hW : WhiskChecks P)
    {n : Nat} {d g a : Diag (n + 1)} {emb : List Nat} (h : attachTarget d g emb = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {T : Diag n}
    (hT : d.tgt P.sig = .ok T) {es : List (List Nat)} (hes : embeddings P.sig n g.src T = .ok es)
    (hm : emb ∈ es) :
    LocalTyped P (n + 1) a ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) g := by
  obtain ⟨c, hc, -⟩ := attachTarget_eq h
  have hTc := check_tgt hd hT
  have hs : SrcIs n g.src (n + 1) g := by rw [srcIs_succ _ (le_refl n), srcIs_self]
  obtain ⟨hWc, hWt⟩ := localTyped_sh hL hN hW n g.src T emb es hes hm hTc n (le_refl n) g hs hg
  rw [localTyped_attachTarget hL h hd hT hc (by rw [attachCospan_sh hc]; exact hWc),
    attachCospan_sh hc]
  exact ⟨fun ⟨hdt, h2⟩ => ⟨hdt, (hWt (localTyped_tgt hL hN hd hT hdt)).mp h2⟩,
    fun ⟨hdt, h2⟩ => ⟨hdt, (hWt (localTyped_tgt hL hN hd hT hdt)).mpr h2⟩⟩

end Attach

end Diagram.Typing
