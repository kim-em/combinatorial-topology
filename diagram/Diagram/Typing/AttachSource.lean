module

public import Diagram.Typing.WhiskChecks

/-!
# Diagram.Typing.AttachSource — attaching at the source, in every dimension

`attachSource d g emb` puts the cospan of `g`, shifted by `emb`, in front of `d`, and computes the
new source by applying its legs backwards to `src d`. Here `emb` embeds `tgt g` in `src d`, so
`src d = Pre · G' · Post`, where `G'` is `tgt g` embedded in the slice `R` of `src d`. The
one-cospan diagram `g` whiskered into that context (`sh` along `es` into `R`, then by `Post` and
`Pre`) is checked, and its target is `src d`: whiskering commutes with applying rewrites
(`walkEnd_ctx`, `sh_fwd`, `sh_bwd`), and the target of the inner part is `G'`. By globularity the
inner part's source ends where `Post` starts. So the attached diagram is that whiskered diagram
composed with `d` (`attachSource_eq`), and it is typed iff `d` and `g` are
(`localTyped_attachSource`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

section Walk

variable {D R : Type} {o : LevelOps D R} {φ : D → D} {ρ : R → R}

/-- An operation commuting with applying rewrites forwards and backwards commutes with walks. -/
theorem walkEnd_ctx (hf : ∀ r x y, o.fwd r x = .ok y → o.fwd (ρ r) (φ x) = .ok (φ y))
    (hb : ∀ r x y, o.bwd r x = .ok y → o.bwd (ρ r) (φ x) = .ok (φ y)) :
    ∀ (cs : List (Cospan R)) (r r' : D), walkEnd o r cs = .ok r' →
      walkEnd o (φ r) (cs.map (cmap ρ)) = .ok (φ r')
  | [], r, r', h => by simp only [walkEnd, Except.ok.injEq] at h; subst h; rfl
  | c :: cs, r, r', h => by
    simp only [walkEnd] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r'', hr, h⟩ := bind_ok.mp h
    simp only [List.map_cons, walkEnd, cmap, hf _ _ _ hs, hb _ _ _ hr, bind, Except.bind]
    exact walkEnd_ctx hf hb cs r'' r' h

end Walk

variable {sig : Signature}

/-- `sh` commutes with applying rewrites forwards. -/
theorem sh_fwd {j : Nat} (e : List Nat) (R : Diag j) {N : Nat} (hN : j ≤ N)
    (r : Rew (N + 1)) (x y : Diag (N + 1)) (h : (ops sig (N + 1)).fwd r x = .ok y) :
    (ops sig (N + 1)).fwd (Rew.shift (N + 1) (0 :: (List.replicate (N - j) 0 ++ e)) r)
      (sh j e R (N + 1) x) = .ok (sh j e R (N + 1) y) := by
  change (do let cs ← spliceFwd (ops sig N) 0 r x.cospans; pure { x with cospans := cs }) = _ at h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  have hy : y = Diag.mk x.src cs := (Except.ok.inj h).symm
  subst hy
  rw [sh_succ _ _ _ hN, sh_succ _ _ _ hN, shift_zero_cons]
  have e1 : ∀ (s : Diag N) (cs : List (Cospan (Rew N))) (r : Rew (N + 1)),
      (ops sig (N + 1)).fwd r (Diag.mk s cs) =
        (do let c ← spliceFwd (ops sig N) 0 r cs; pure (Diag.mk s c)) := fun _ _ _ => rfl
  have hcs' := spliceFwd_map (ops sig N) (Rew.shift N (List.replicate (N - j) 0 ++ e)) r 0 _ _ hcs
  refine (e1 _ _ _).trans ?_
  erw [hcs']
  rfl

/-- `sh` commutes with applying rewrites backwards. -/
theorem sh_bwd {j : Nat} (e : List Nat) (R : Diag j) {N : Nat} (hN : j ≤ N)
    (r : Rew (N + 1)) (x y : Diag (N + 1)) (h : (ops sig (N + 1)).bwd r x = .ok y) :
    (ops sig (N + 1)).bwd (Rew.shift (N + 1) (0 :: (List.replicate (N - j) 0 ++ e)) r)
      (sh j e R (N + 1) x) = .ok (sh j e R (N + 1) y) := by
  change (do let cs ← spliceBwd (ops sig N) 0 r x.cospans; pure { x with cospans := cs }) = _ at h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  have hy : y = Diag.mk x.src cs := (Except.ok.inj h).symm
  subst hy
  rw [sh_succ _ _ _ hN, sh_succ _ _ _ hN, shift_zero_cons]
  have e1 : ∀ (s : Diag N) (cs : List (Cospan (Rew N))) (r : Rew (N + 1)),
      (ops sig (N + 1)).bwd r (Diag.mk s cs) =
        (do let c ← spliceBwd (ops sig N) 0 r cs; pure (Diag.mk s c)) := fun _ _ _ => rfl
  have hcs' := spliceBwd_map (ops sig N) (Rew.shift N (List.replicate (N - j) 0 ++ e)) r 0 _ _ hcs
  refine (e1 _ _ _).trans ?_
  erw [hcs']
  rfl

/-- **Attaching at the source is composing**: if a checked one-cospan diagram `Z` with the shifted
cospan of `g` ends at `src d`, then `attachSource d g emb` is `Z ; d`. -/
theorem attachSource_eq {n : Nat} {d g a Z : Diag (n + 1)} {emb : List Nat} {c : Cospan (Rew n)}
    (hc : g.cospans = [c]) (h : attachSource sig d g emb = .ok a) (hZ : Z.check sig = .ok ())
    (hZc : Z.cospans = [attachCospan emb c]) (hZt : Z.tgt sig = .ok d.src) :
    a = Diag.comp Z d := by
  let _ := instInhabitedDiag n
  unfold attachSource at h
  rw [hc] at h
  obtain ⟨sing, hsing, h⟩ := bind_ok.mp h
  obtain ⟨src', hsrc', h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨sl, hsl, hok⟩ := checkD_slices (o := ops sig n) (fwdSound_ops sig n)
    (d := (show DiagN (Diag n) (Rew n) from Z)) hZ
  have hcs : (show DiagN (Diag n) (Rew n) from Z).cospans = [attachCospan emb c] := hZc
  have h0 := hok.fwd_ok 0 (by rw [hcs]; simp)
  have h2 := hok.bwd_ok 0 (by rw [hcs]; simp)
  simp only [hcs, List.getElem_cons_zero] at h0 h2
  have hhead : sl.getD 0 default = Z.src := slicesAux_head hsl
  have hlast : sl.getD 2 default = d.src := by
    have e := walkEnd_take hsl 1 (by rw [hcs]; simp)
    rw [hcs] at e
    rw [Diag.tgt_eq_walkEnd] at hZt
    change walkEnd (ops sig n) Z.src (show DiagN (Diag n) (Rew n) from Z).cospans = _ at hZt
    rw [hcs] at hZt
    simp only [List.take_one, List.head?_cons, Option.toList_some, Nat.mul_one] at e
    exact Except.ok.inj (e.symm.trans hZt)
  rw [hlast] at h2
  rw [hhead] at h0
  have hs : sing = sl.getD 1 default := by
    have := fwdSound_ops sig n _ _ _ h2
    exact Except.ok.inj (hsing.symm.trans this)
  subst hs
  have := (bwd_cod_ops sig n).1 _ _ _ h0
  obtain rfl : src' = Z.src := Except.ok.inj (hsrc'.symm.trans this)
  show Diag.mk Z.src (attachCospan emb c :: d.cospans) = Diag.mk Z.src (Z.cospans ++ d.cospans)
  rw [hZc]
  rfl

variable {P : CheckedPres}

/-- **The attached one-cospan diagram in context**: `g` whiskered into the context of `src d` along
an embedding of `tgt g`. It is checked, it ends at `src d`, its cospan is that of `g` shifted, and,
when `d` is typed, it is typed iff `g` is. -/
theorem source_ctx (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat} {d g : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {c : Cospan (Rew n)}
    (hc : g.cospans = [c]) {G : Diag n} (hG : g.tgt P.sig = .ok G) {es : List (List Nat)}
    (hes : embeddings P.sig n G d.src = .ok es) {emb : List Nat} (hm : emb ∈ es) :
    ∃ Z : Diag (n + 1), Z.check P.sig = .ok () ∧ Z.cospans = [attachCospan emb c] ∧
      Z.tgt P.sig = .ok d.src ∧
      (LocalTyped P (n + 1) d → (LocalTyped P (n + 1) Z ↔ LocalTyped P (n + 1) g)) := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_embeddings0 hes hm
    exact ⟨g, hg, hc, hG, fun _ => Iff.rfl⟩
  | succ k =>
    let _ := instInhabitedDiag k
    obtain ⟨Pre, Post, R, es', rfl, ⟨ess', he', hm'⟩, hsrc, hPre, hsegG⟩ :=
      split_of_embeddings hes hm
    obtain ⟨hGs, hGt⟩ := tgt_glob hg hG
    rw [hGs] at he'
    set segG := Diag.mk R (G.cospans.map (Cospan.shift k es'))
    have hdsc := check_src hd
    rw [hsrc] at hdsc
    obtain ⟨hPc, -, hPostc, hiff⟩ := three_parts hL hdsc hPre hsegG
    have hRc : R.check P.sig = .ok () := check_tgt hPc hPre
    have hs1 : SrcIs (k + 1) g.src (k + 2) g := by
      rw [srcIs_succ _ (by omega), srcIs_self]
    have hs0 : SrcIs k g.src.src (k + 2) g := srcIs_down hs1
    obtain ⟨hXc, hXt⟩ := localTyped_sh hL hN (whiskChecks P) k g.src.src R es' ess' he' hm' hRc
      (k + 1) (by omega) g hs0 hg
    set X := sh k es' R (k + 2) g with hX
    set seg' := Diag.mk R (g.src.cospans.map (Cospan.shift k es')) with hseg'
    have hXs : X.src = seg' := by
      rw [hX, sh_succ _ _ _ (by omega)]
      show sh k es' R (k + 1) g.src = _
      rw [sh_succ _ _ _ (le_refl k), sh_self]
      simp [hseg']
    -- the walk of `X` is the walk of `g`, in context
    have hφ : ∀ x : Diag (k + 1), sh k es' R (k + 1) x = Diag.mk R
        (x.cospans.map (Cospan.shift k es')) := fun x => by
      rw [sh_succ _ _ _ (le_refl k), sh_self]; simp
    have hwalk := walkEnd_ctx (o := ops P.sig (k + 1)) (φ := sh k es' R (k + 1))
      (ρ := Rew.shift (k + 1) (0 :: (List.replicate (k - k) 0 ++ es')))
      (fun r x y h => sh_fwd es' R (le_refl k) r x y h)
      (fun r x y h => sh_bwd es' R (le_refl k) r x y h) g.cospans g.src G
      (by rw [← Diag.tgt_eq_walkEnd]; exact hG)
    have hXT : X.tgt P.sig = .ok segG := by
      rw [Diag.tgt_eq_walkEnd, hX, sh_succ _ _ _ (by omega)]
      simp only [Diag.src_mk, Diag.cospans_mk, Nat.sub_self, List.replicate_zero,
        List.nil_append] at hwalk ⊢
      rw [hφ G] at hwalk
      have e1 : List.map (Cospan.shift (k + 1) (List.replicate (k + 1 - k) 0 ++ es')) g.cospans =
          List.map (cmap (Rew.shift (k + 1) (0 :: es'))) g.cospans := by
        rw [show k + 1 - k = 1 by omega]; rfl
      rw [e1]
      exact hwalk
    obtain ⟨-, hglob⟩ := tgt_glob hXc hXT
    have hjseg : seg'.tgt P.sig = .ok Post.src := by
      rw [← hXs, ← hglob]; exact hsegG
    have hsX : SrcIs (k + 1) seg' (k + 2) X := srcIs_sh (k + 2) (by omega) hs1
    have hjR : JRA k P.sig Post (k + 2) X := (jra_of_srcIs (k + 2) (by omega) hsX).mpr hjseg
    have hYc := (whiskChecks P k Post hPostc (k + 1) (by omega) X hXc).2 hjR
    set Y := whiskerRA k Post (k + 2) X with hY
    have hsY : SrcIs (k + 1) (Diag.comp seg' Post) (k + 2) Y :=
      srcIs_whiskerRA (k + 2) (by omega) hsX
    have hjL : JLA k P.sig Pre (k + 2) Y := (jla_of_srcIs (k + 2) (by omega) hsY).mpr hPre
    have hZc := (whiskChecks P k Pre hPc (k + 1) (by omega) Y hYc).1 hjL
    set Z := whiskerLA k Pre (k + 2) Y with hZ
    set t' := Diag.mk Pre.src (Pre.cospans ++ g.src.cospans.map (Cospan.shift k es') ++ Post.cospans)
    have hZe : Z = Diag.mk t' [attachCospan (Pre.cospans.length :: es') c] := by
      rw [attachCospan_sh hc, sh_cons (R := R) rfl (k + 2) (by omega) hs1]
    refine ⟨Z, hZc, by rw [hZe]; rfl, ?_, fun hdt => ?_⟩
    · -- the target of `Z` is `Pre · segG · Post = src d`
      have hRA := walkEnd_ctx (o := ops P.sig (k + 1)) (φ := whiskerRA k Post (k + 1))
        (ρ := fun r => r) (ctxOK_RA k hPostc (k + 1) (by omega)).fwd
        (ctxOK_RA k hPostc (k + 1) (by omega)).bwd X.cospans X.src segG
        (by rw [← Diag.tgt_eq_walkEnd]; exact hXT)
      rw [map_cmap_id] at hRA
      have hLA := walkEnd_ctx (o := ops P.sig (k + 1)) (φ := whiskerLA k Pre (k + 1))
        (ρ := Rew.shift (k + 1) (innerOffset Pre.cospans.length (k + 1 - k - 1)))
        (ctxOK_LA k hPc (k + 1) (by omega)).fwd (ctxOK_LA k hPc (k + 1) (by omega)).bwd
        X.cospans _ _ hRA
      have e2 : whiskerLA k Pre (k + 1) (whiskerRA k Post (k + 1) segG) =
          Diag.mk Pre.src (Pre.cospans ++ G.cospans.map (Cospan.shift k es') ++ Post.cospans) := by
        rw [whiskerRA_base, whiskerLA_base]
        simp [Diag.comp, segG, List.append_assoc]
      rw [e2] at hLA
      rw [Diag.tgt_eq_walkEnd, hZ, whiskerLA_succ _ _ (by omega), hY,
        whiskerRA_succ _ _ (by omega)]
      simp only [Diag.src_mk, Diag.cospans_mk]
      rw [hsrc]
      exact hLA
    · have hsd := localTyped_src hL hN hd hdt
      rw [hsrc] at hsd
      obtain ⟨hPt, -, hPostt⟩ := hiff.mp hsd
      have hRt : LocalTyped P k R := localTyped_tgt hL hN hPc hPre hPt
      exact (localTyped_whiskerLA k hL hPc hPt (k + 1) (by omega) hYc hZc hjL).trans
        ((localTyped_whiskerRA k hL hPostc hPostt (k + 1) (by omega) hXc hYc hjR).trans
          (hXt hRt))

/-- **Attaching at the source, in every dimension**: if `emb` embeds the target of a checked
one-cospan diagram `g` in the source of a checked `d`, attaching `g` along `emb` at the source
gives a typed diagram iff `d` and `g` are typed. -/
theorem localTyped_attachSource (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat}
    {d g a : Diag (n + 1)} {emb : List Nat} (h : attachSource P.sig d g emb = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {G : Diag n}
    (hG : g.tgt P.sig = .ok G) {es : List (List Nat)} (hes : embeddings P.sig n G d.src = .ok es)
    (hm : emb ∈ es) :
    LocalTyped P (n + 1) a ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) g := by
  let _ := instInhabitedDiag n
  obtain ⟨c, hc⟩ : ∃ c, g.cospans = [c] := by
    unfold attachSource at h
    split at h
    · exact ⟨_, by assumption⟩
    · cases h
  obtain ⟨Z, hZ, hZc, hZt, hZg⟩ := source_ctx hL hN hd hg hc hG hes hm
  obtain rfl := attachSource_eq hc h hZ hZc hZt
  have hac : (Diag.comp Z d).check P.sig = .ok () := by
    have e := hZt
    rw [Diag.tgt_eq_walkEnd] at e
    exact checkD_append (o := ops P.sig n) (fwdSound_ops P.sig n) hZ e hd
  rw [localTyped_comp_check hL hac hZt]
  exact ⟨fun ⟨hz, hdt⟩ => ⟨hdt, (hZg hdt).mp hz⟩, fun ⟨hdt, hgt⟩ => ⟨(hZg hdt).mpr hgt, hdt⟩⟩

/-- **Attaching at either boundary, in every dimension**, along any embedding that
`attachEmbeddings` offers: typed iff both parts are. -/
theorem localTyped_attachAt (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat}
    {d g a : Diag (n + 1)} {b : Boundary} {emb : List Nat} (h : attach P.sig d g b emb = .ok a)
    (hd : d.check P.sig = .ok ()) (hg : g.check P.sig = .ok ()) {es : List (List Nat)}
    (hes : attachEmbeddings P.sig d g b = .ok es) (hm : emb ∈ es) :
    LocalTyped P (n + 1) a ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) g := by
  cases b with
  | target =>
    simp only [attachEmbeddings] at hes
    obtain ⟨T, hT, hes⟩ := bind_ok.mp hes
    exact localTyped_attach' hL hN h hd hg hT hes hm
  | source =>
    simp only [attachEmbeddings] at hes
    obtain ⟨G, hG, hes⟩ := bind_ok.mp hes
    exact localTyped_attachSource hL hN h hd hg hG hes hm

end Diagram.Typing
