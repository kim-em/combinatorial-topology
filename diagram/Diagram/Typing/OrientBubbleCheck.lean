module

public import Diagram.Typing.OrientRestrict
public import Diagram.Typing.CancelRows

/-!
# Diagram.Typing.OrientBubbleCheck — the bubble of an invertible generator is checked

`bubble_check`: the bubble (`bubble`) of the atomic cone of an invertible generator passes
`Diag.check`. So the bubble is typed with no further hypothesis (`bubbleTyped'`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

/-! ## Cones over slices, by index -/

section Slices

theorem sel_succ (p : Nat) (reg : Bool) :
    (((p + 1) % 2 == 0) == reg) = !((p % 2 == 0) == reg) := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> cases reg <;> simp [h, Nat.add_mod]

/-- The `u`-th cone over the regular (or singular) slices is the cone over slice `2u` (or
`2u + 1`), when starting at an even position. -/
theorem coneSlices_get {D R : Type} {co : D → List Height → Except CoreError R} :
    ∀ (xs : List D) (pre : List Height) (p : Nat) (reg : Bool) (rs : List R),
      coneSlices co xs pre p reg = .ok rs → ∀ u (hu : u < rs.length),
        ∃ h : 2 * u + (if ((p % 2 == 0) == reg) then 0 else 1) < xs.length,
          co xs[2 * u + (if ((p % 2 == 0) == reg) then 0 else 1)]
            (pre ++ [Height.ofNat (p + (2 * u + (if ((p % 2 == 0) == reg) then 0 else 1)))]) =
            .ok rs[u]
  | [], _, _, _, rs, h, u, hu => by
    simp only [coneSlices, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hu
  | x :: xs, pre, p, reg, rs, h, u, hu => by
    simp only [coneSlices] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    have ih := coneSlices_get xs pre (p + 1) reg rest hrest
    rw [sel_succ] at ih
    split at h
    · rename_i hs
      obtain ⟨r', hr', h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [hs, ↓reduceIte, Nat.add_zero]
      cases u with
      | zero => exact ⟨by simp, by simpa using hr'⟩
      | succ u =>
        have hs' : (!((p % 2 == 0) == reg)) = false := by simp [hs]
        obtain ⟨h1, h2⟩ := ih u (by simpa using hu)
        simp only [hs', Bool.false_eq_true, ↓reduceIte] at h1 h2
        refine ⟨by simp; omega, ?_⟩
        have e : 2 * (u + 1) = 2 * u + 1 + 1 := by omega
        simp only [e, List.getElem_cons_succ, List.getElem_cons_succ]
        rw [show p + (2 * u + 1 + 1) = p + 1 + (2 * u + 1) by omega]
        exact h2
    · rename_i hs
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hs' : (!((p % 2 == 0) == reg)) = true := by simpa using hs
      have hs0 : ((p % 2 == 0) == reg) = false := by simpa using hs
      obtain ⟨h1, h2⟩ := ih u hu
      simp only [hs', ↓reduceIte, Nat.add_zero] at h1 h2
      simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp; omega, ?_⟩
      simp only [List.getElem_cons_succ]
      rw [show p + (2 * u + 1) = p + 1 + 2 * u by omega]
      exact h2

theorem Chain.sing_get {D R : Type} {o : LevelOps D R} [Inhabited D] {sl : List D} {ts : D} :
    ∀ {q : Nat} {cs : List (Cospan R)} {ss rs : List R}, Chain o sl ts q cs ss rs →
      ∀ v (hv : v < ss.length), 2 * (q + v) + 1 < sl.length ∧
        o.checkR ss[v] (sl.getD (2 * (q + v) + 1) default) = .ok ts := by
  intro q cs ss rs h
  induction h with
  | nil => intro v hv; simp at hv
  | cons q c cs s ss r r' rest h1 h2 h3 h4 h5 _ ih =>
    intro v hv
    cases v with
    | zero => exact ⟨by omega, by simpa using h3⟩
    | succ v =>
      obtain ⟨a, b⟩ := ih v (by simpa using hv)
      rw [show q + 1 + v = q + (v + 1) by omega] at a b
      exact ⟨a, by simpa using b⟩

theorem segSing_go_eq {D R : Type} {o : LevelOps D R} [Inhabited D] {sl : List D} {q : Nat}
    {gs : R} {f : R → R} : ∀ (u : Nat) (ss : List R),
      (∀ v (hv : v < ss.length), 2 * (q + (u + v)) + 1 < sl.length ∧
        o.comp (sl.getD (2 * (q + (u + v)) + 1) default) ss[v] gs = .ok (f ss[v])) →
      segSing.go o sl q gs u ss = .ok (ss.map f)
  | _, [], _ => rfl
  | u, s :: ss, h => by
    obtain ⟨l0, c0⟩ := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at l0 c0
    have ih := segSing_go_eq (o := o) (sl := sl) (q := q) (gs := gs) (f := f) (u + 1) ss
      (fun v hv => by
        obtain ⟨a, b⟩ := h (v + 1) (by simp; omega)
        rw [show u + (v + 1) = u + 1 + v by omega] at a b
        exact ⟨a, by simpa using b⟩)
    simp only [segSing.go, nthE_of_lt l0, c0, ih, bind, Except.bind, pure, Except.pure,
      List.map_cons]

end Slices

/-! ## Directed identities along a cone -/

section DirId

variable {sig sig₀ : Signature} {g : Gen}

theorem findGen_of_inv (hinv : isInvertible sig g = true) : ∃ e, findGen sig g = .ok e := by
  unfold isInvertible at hinv
  rcases hf : sig.find? g with _ | e
  · rw [hf] at hinv; cases hinv
  exact ⟨e, by unfold findGen; rw [hf]⟩

theorem zeroG_ne : zeroG g ⟨g, .zero⟩ ≠ ⟨g, .zero⟩ := by
  simp [zeroG, swapPZ]

/-- **The directed identity of the apex of a cone, at level zero.** -/
theorem dirId_coneOver0 (hinv : isInvertible sig g = true) (hd : 0 < g.dim)
    (hrow : ∀ a l, checkLabel sig a g (some l) = .ok () →
      sig.compose? (some l) g none g = some (some l))
    (y : Diag 0) (lab : List Height → Except CoreError FrameLabel) (pre : List Height)
    (F : Rew 0) (a : Diag 0) (hfy : rlD (zeroG g) 0 y = y)
    (hF : coneOver g lab sig₀ 0 y pre = .ok F) (hc : (ops sig 0).checkR F y = .ok a) :
    ∃ w, dirId sig 0 a = .ok w ∧ w ≠ (ops sig 0).idR ∧
      (ops sig 0).checkR w a = .ok (rlD (zeroG g) 0 a) ∧
      (ops sig 0).comp y F w = .ok (rlR (zeroG g) 0 F) := by
  simp only [coneOver] at hF
  obtain ⟨l, -, hF⟩ := bind_ok.mp hF
  obtain rfl := Except.ok.inj hF
  change (ops0 sig).checkR (.step y ⟨g, .pos⟩ (some l)) y = .ok a at hc
  obtain ⟨-, rfl⟩ := checkR0_step_ok sig hc
  obtain ⟨-, -, -, -, -, k⟩ := checkR_step_iff'.mp hc
  have hlab : checkLabel sig y.gen g (some l) = .ok () := by
    rcases k with k | ⟨-, k⟩
    · simp [isCancel] at k
    · exact k
  have hy : zeroG g y = y := hfy
  obtain ⟨e, he⟩ := findGen_of_inv hinv
  refine ⟨(Rew0.step ⟨g, .pos⟩ ⟨g, .zero⟩ none : Rew0), rfl, fun h => Rew0.noConfusion h, ?_, ?_⟩
  · show (ops0 sig).checkR (.step ⟨g, .pos⟩ ⟨g, .zero⟩ none) ⟨g, .pos⟩ = .ok (zeroG g ⟨g, .pos⟩)
    rw [zeroG_apex]
    refine checkR_step_iff'.mpr ⟨rfl, ⟨e, he⟩, ⟨e, he⟩, by simp [oriOK], by simp [oriOK, hinv],
      Or.inl ?_⟩
    simp [isCancel, hinv, hd]
  · show (ops0 sig).comp y (.step y ⟨g, .pos⟩ (some l)) (.step ⟨g, .pos⟩ ⟨g, .zero⟩ none) =
      .ok (r0map (zeroG g) (.step y ⟨g, .pos⟩ (some l)))
    simp [ops0, hrow _ _ hlab, r0map, hy, zeroG_apex]

/-- **The directed identity of the apex of a cone** is checked onto the zero-transformed apex,
and composing the cone with it zero-transforms the cone. -/
theorem dirId_coneOver (hinv : isInvertible sig g = true)
    (hrow : ∀ a l, checkLabel sig a g (some l) = .ok () →
      sig.compose? (some l) g none g = some (some l)) :
    ∀ (m : Nat), m < g.dim → ∀ (y : Diag m) (lab : List Height → Except CoreError FrameLabel)
      (pre : List Height) (F : Rew m) (a : Diag m),
      (ops sig m).checkD y = .ok () → rlD (zeroG g) m y = y →
      coneOver g lab sig₀ m y pre = .ok F → (ops sig m).checkR F y = .ok a →
      ∃ w, dirId sig m a = .ok w ∧ w ≠ (ops sig m).idR ∧
        (ops sig m).checkR w a = .ok (rlD (zeroG g) m a) ∧
        (ops sig m).comp y F w = .ok (rlR (zeroG g) m F)
  | 0, hd, y, lab, pre, F, a, _, hfy, hF, hc => dirId_coneOver0 hinv hd hrow y lab pre F a hfy hF hc
  | m + 1, hd, y, lab, pre, F, a, hy, hfy, hF, hc => by
    let _ := instInhabitedDiag m
    have hσ : Function.Injective (zeroG g) := zeroG_inj g
    have H := ctxF_rl sig hσ m
    have hx' : phiZ (rlD (zeroG g) m) (rlR (zeroG g) m) (show DiagN (Diag m) (Rew m) from y) =
        y := hfy
    have hsrc : rlD (zeroG g) m (show DiagN (Diag m) (Rew m) from y).source =
        (show DiagN (Diag m) (Rew m) from y).source := by
      have := congrArg DiagN.source hx'; simpa [phiZ] using this
    have hcsf : (show DiagN (Diag m) (Rew m) from y).cospans.map (cmap (rlR (zeroG g) m)) =
        (show DiagN (Diag m) (Rew m) from y).cospans := by
      have := congrArg DiagN.cospans hx'; simpa [phiZ] using this
    simp only [coneOver] at hF
    obtain ⟨sl, hsl, hF⟩ := bind_ok.mp hF
    split at hF
    swap
    · simp [raise, bind, Except.bind] at hF
    rename_i last hlast
    obtain ⟨last', hl', hF⟩ := bind_ok.mp hF
    obtain rfl : last = last' := Except.ok.inj hl'
    obtain ⟨tf, htf, hF⟩ := bind_ok.mp hF
    obtain ⟨tb, htb, hF⟩ := bind_ok.mp hF
    obtain ⟨regs, hregs, hF⟩ := bind_ok.mp hF
    obtain ⟨sings, hsings, hF⟩ := bind_ok.mp hF
    obtain rfl := Except.ok.inj hF
    set X : DiagN (Diag m) (Rew m) := y with hX
    have hsl' : slicesAux (ops sig m) X.source X.cospans = .ok sl := by
      rw [slicesAux_congr (ops_fwd_bwd sig sig₀ m).2.1 (ops_fwd_bwd sig sig₀ m).2.2]; exact hsl
    -- the check of the cone
    obtain ⟨sl2, hsl2, hcsF, hcc, ha⟩ := checkR_parts (o := ops sig m) hc
    rw [hsl'] at hsl2
    obtain rfl := Except.ok.inj hsl2
    have hcone := checkCones_mem hcc _ (List.mem_singleton_self _)
    obtain ⟨hid, a', h1, h2, h3, h4, h5⟩ := checkCone_iff.mp hcone
    simp only at hid h1 h2 h3 h4 h5
    have e0 : sl.getD 0 default = X.source := slicesAux_head hsl'
    have hlen := (slicesAux_spec hsl').1
    have eL : sl.getD (2 * (0 + X.cospans.length)) default = last := by
      rw [List.getLast?_eq_getElem?] at hlast
      rw [List.getD_eq_getElem?_getD, Nat.zero_add, show 2 * X.cospans.length = sl.length - 1 by omega,
        hlast]; rfl
    rw [Nat.mul_zero, e0] at h1
    rw [eL] at h2
    have hacs : a.cospans = [⟨tf, tb⟩] := by
      have := spliceFwd_whole (ops sig m) X.cospans ⟨X.cospans, ⟨tf, tb⟩, regs, sings⟩ rfl
      exact Except.ok.inj (hcsF.symm.trans this)
    have ha2 : a = (⟨X.source, [⟨tf, tb⟩]⟩ : DiagN (Diag m) (Rew m)) := ha.trans (by rw [hacs])
    subst ha2
    -- the slices
    have hgood := slices_checked (fwdSound_ops sig m) (codOK_ops sig m) hy hsl'
    have hslf : ∀ s ∈ sl, rlD (zeroG g) m s = s := by
      have := slicesAux_mapC H _ _ _ hsl'
      rw [hsrc, hcsf, hsl'] at this
      exact fix_of_map (Except.ok.inj this).symm
    have hkz : ∀ s ∈ sl, KZ g m s := fun s hs => (kz_of_fix zeroG_ne m).2 s (hslf s hs)
    have hys : X.source ∈ sl := by
      rw [← e0]; exact getD_mem_of_lt (by omega)
    have hls : last ∈ sl := List.mem_of_getLast? hlast
    -- the induction hypothesis on the legs
    obtain ⟨w, hw, hwne, hwc, hwf⟩ := dirId_coneOver hinv hrow m (by omega) X.source lab _ tf a'
      (hgood _ hys) (hslf _ hys) htf h1
    obtain ⟨w2, hw2, -, -, hwb⟩ := dirId_coneOver hinv hrow m (by omega) last lab _ tb a'
      (hgood _ hls) (hslf _ hls) htb h2
    obtain rfl : w = w2 := Except.ok.inj (hw.symm.trans hw2)
    have eT : oriT .zero m tf = rlR (zeroG g) m tf :=
      oriAbove_coneOver sig₀ g hσ (o := .zero) (zeroG_apex g) m (by omega) m _ lab _ tf hsrc htf
    have eB : oriT .zero m tb = rlR (zeroG g) m tb :=
      oriAbove_coneOver sig₀ g hσ (o := .zero) (zeroG_apex g) m (by omega) m _ lab _ tb (hslf _ hls) htb
    have kT : (ops sig m).checkR (rlR (zeroG g) m tf) X.source = .ok (rlD (zeroG g) m a') := by
      have := zero_checkR hinv (hgood _ hys) (hkz _ hys)
        (kz_coneOver sig₀ m _ lab _ tf (hkz _ hys) htf) h1
      rwa [hsrc] at this
    have kB : (ops sig m).checkR (rlR (zeroG g) m tb) last = .ok (rlD (zeroG g) m a') := by
      have := zero_checkR hinv (hgood _ hls) (hkz _ hls)
        (kz_coneOver sig₀ m _ lab _ tb (hkz _ hls) htb) h2
      rwa [hslf _ hls] at this
    have fa : (ops sig m).fwd tf X.source = .ok a' := fwdSound_ops sig m _ _ _ h1
    have ba : (ops sig m).bwd tb a' = .ok last := bwdComplete_ops sig m _ _ _ h2
    have hslA : slicesAux (ops sig m) X.source [⟨tf, tb⟩] = .ok [X.source, a', last] := by
      simp [slicesAux, fa, ba, bind, Except.bind, pure, Except.pure]
    let bW : ConeBody (Rew m) := ⟨[⟨tf, tb⟩], ⟨rlR (zeroG g) m tf, rlR (zeroG g) m tb⟩,
      [rlR (zeroG g) m tf, rlR (zeroG g) m tb], [w]⟩
    let W : Rew (m + 1) := ([⟨0, bW⟩] : List (Cone (Rew m)))
    have hW : dirId sig (m + 1) (⟨X.source, [⟨tf, tb⟩]⟩ : DiagN (Diag m) (Rew m)) = .ok W := by
      simp [dirId, hslA, hw, List.zipIdx, eT, eB, W, bW, bind, Except.bind, pure, Except.pure]
      rfl
    refine ⟨W, hW, fun h => List.cons_ne_nil _ _ h, ?_, ?_⟩
    · -- the directed identity is checked
      have er : rlD (zeroG g) (m + 1) (⟨X.source, [⟨tf, tb⟩]⟩ : DiagN (Diag m) (Rew m)) =
          (⟨X.source, [bW.target]⟩ : DiagN (Diag m) (Rew m)) := by
        show phiZ _ _ _ = _
        simp [phiZ, cmap, hsrc, bW]
      rw [er]
      have hidW : isIdentityBody (ops sig m) bW = false := by
        simp [isIdentityBody, isIdBody, bW, hwne]
      have hch : Chain (ops sig m) [X.source, a', last] (rlD (zeroG g) m a') 0 bW.source bW.sing
          bW.reg :=
        .cons 0 ⟨tf, tb⟩ [] w [] _ _ [] (by simp) kT hwc hwf hwb (.nil 1 _ (by simp) kB)
      have hcW : checkCone (ops sig m) [X.source, a', last] ⟨0, bW⟩ = .ok () :=
        checkCone_iff.mpr ⟨hidW, _, kT, kB, rfl, rfl, hch⟩
      have hcc' : checkCones (ops sig m) [X.source, a', last] 0 [⟨0, bW⟩] = .ok () := by
        simp only [checkCones, withCtx, hcW, bind, Except.bind]
      exact checkR_of_parts hslA (spliceFwd_whole _ _ bW rfl) hcc'
    · -- composing the cone with the directed identity zero-transforms it
      let body : ConeBody (Rew m) := ⟨X.cospans, ⟨tf, tb⟩, regs, sings⟩
      -- the singular witnesses
      have hA : segSing.go (ops sig m) sl 0 w 0 sings = .ok (sings.map (rlR (zeroG g) m)) := by
        refine segSing_go_eq 0 sings fun v hv => ?_
        obtain ⟨hl, hs⟩ := Chain.sing_get h5 v hv
        simp only [Nat.zero_add] at hl hs ⊢
        obtain ⟨hb, hco⟩ := coneSlices_get _ _ _ _ _ hsings v hv
        simp only [Nat.zero_mod, beq_self_eq_true, beq_iff_eq, Bool.true_eq_false, ↓reduceIte,
          Nat.zero_add] at hco
        have hmem : sl.getD (2 * v + 1) default ∈ sl := getD_mem_of_lt hl
        have eg : sl.getD (2 * v + 1) default = sl[2 * v + 1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
        rw [← eg] at hco
        obtain ⟨w', hw', -, -, hwc'⟩ := dirId_coneOver hinv hrow m (by omega) _ lab _ _ a'
          (hgood _ hmem) (hslf _ hmem) hco hs
        obtain rfl : w = w' := Except.ok.inj (hw.symm.trans hw')
        exact ⟨hl, hwc'⟩
      -- the regular witnesses
      have hB : (if X.cospans.length = 0 then
            (pure [rlR (zeroG g) m tf] : Except CoreError (List (Rew m)))
          else regsOf (ops sig m) sl 0 0 X.cospans (sings.map (rlR (zeroG g) m))) =
          .ok (regs.map (rlR (zeroG g) m)) := by
        split
        · rename_i hk
          have hk' : X.cospans = [] := List.eq_nil_of_length_eq_zero hk
          rw [hk'] at h5
          cases h5 with
          | nil _ r _ _ =>
            simp only [List.head?_cons, Option.some.injEq] at h3
            subst h3; rfl
        · rename_i hk
          have r0 := regsOf_chain (o := ops sig m) 0 X.cospans 0 sings regs (by simpa using h5)
            (fun h => hk (by rw [h]; rfl))
          have r1 := regsOf_ext (compExtS sig g m).2 0 0 _ _ _ r0
          have hgS : GoodSl (opsS sig g m) (fun _ => True) sl :=
            fun s hs => ⟨(reflS sig g m).checkD s (hgood s hs) (hkz s hs), trivial⟩
          have r2 := regsOf_map (ctxS hinv m) hgS 0 0 _ _ _ r1
          rw [map_fix hslf, hcsf] at r2
          exact regsOf_ext (compExtS sig g m).1 0 0 _ _ _ r2
      have hC : isIdentityBody (ops sig m) (bmap (rlR (zeroG g) m) body) = false := by
        rw [isIdentityBody_map H]; exact hid
      have ebody : bmap (rlR (zeroG g) m) body = ⟨X.cospans,
          ⟨rlR (zeroG g) m tf, rlR (zeroG g) m tb⟩,
          regs.map (rlR (zeroG g) m), sings.map (rlR (zeroG g) m)⟩ := by
        simp only [bmap, body, hcsf, cmap]
      have hM : mergeSegs (ops sig m) sl X.cospans 0 [.cone body] [.cone bW] =
          .ok [.cone (bmap (rlR (zeroG g) m) body)] := by
        rw [mergeSegs.eq_3]
        simp only [bW, body, List.take, List.length_cons, List.length_nil, Nat.lt_irrefl,
          ↓reduceIte, blockSing, segSing, hA, segsWidth, Seg.width, Nat.add_zero, List.drop_zero,
          List.take_length, bind, Except.bind, pure, Except.pure, List.append_nil]
        have hrest : ∀ p, mergeSegs (ops sig m) sl X.cospans p
            (List.drop (0 + 1) [Seg.cone body]) [] = .ok [] := fun p => by
          simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero]; rw [mergeSegs.eq_1]
        have hC' := hC
        rw [ebody] at hC'
        split
        · rename_i hk
          rw [ite_eq_left hk] at hB
          have e := Except.ok.inj hB
          simp only [e, hC', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.drop_succ_cons,
            List.drop_zero, mergeSegs.eq_1]
          exact (congrArg (fun b => (Except.ok [Seg.cone b] : Except CoreError _)) ebody).symm
        · rename_i hk
          rw [ite_eq_right hk] at hB
          simp only [hB, hC', Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            List.drop_succ_cons, List.drop_zero, mergeSegs.eq_1]
          exact (congrArg (fun b => (Except.ok [Seg.cone b] : Except CoreError _)) ebody).symm
      have hfs : segsOf 0 X.cospans.length [(⟨0, body⟩ : Cone (Rew m))] = some [Seg.cone body] := by
        simp [segsOf, body]
      have hgs : segsOf 0 1 [(⟨0, bW⟩ : Cone (Rew m))] = some [Seg.cone bW] := by
        simp [segsOf, bW]
      change compS (ops sig m) X [⟨0, body⟩] [⟨0, bW⟩] =
        .ok (liftR (rlR (zeroG g) m) [⟨0, body⟩])
      unfold compS
      simp only [hsl', hfs, List.length_singleton, hgs, hM, bind, Except.bind, pure, Except.pure]
      rfl

end DirId

/-! ## Flipping commutes with zero-transforming and directed identities -/

section Flip

theorem map_map_comm {α : Type} {f g f' g' : α → α} (h : ∀ x, f (g x) = g' (f' x)) :
    ∀ l : List α, (l.map g).map f = (l.map f').map g'
  | [] => rfl
  | x :: l => by simp only [List.map_cons, h x, map_map_comm h l]

theorem map_map_eq {α : Type} {f g k : α → α} (h : ∀ x, f (g x) = k x) :
    ∀ l : List α, (l.map g).map f = l.map k
  | [] => rfl
  | x :: l => by simp only [List.map_cons, h x, map_map_eq h l]

theorem ori_mul_comm (a b : Orientation) : a * b = b * a := by cases a <;> cases b <;> rfl

theorem flipG_ori (g : Gen) (o : Orientation) (b : Cell0) :
    flipG g ⟨b.gen, b.ori * o⟩ = ⟨b.gen, (flipG g b).ori * o⟩ := by
  unfold flipG
  by_cases h : b.gen = g
  · simp only [h, ↓reduceIte, Cell0.mk.injEq, true_and]
    rw [Orientation.mul_assoc, ori_mul_comm o, ← Orientation.mul_assoc]
  · simp [h]

/-- **Flipping `g` commutes with transforming orientations.** -/
theorem oriAbove_flip (g : Gen) (o : Orientation) (d : Nat) :
    ∀ n (r : Rew n), rlR (flipG g) n (oriAbove o d n r) = oriAbove o d n (rlR (flipG g) n r)
  | 0, r => by
    change Rew0 at r
    cases r with
    | id => rfl
    | step a b l =>
      show (Rew0.step (flipG g a) (flipG g (if d < b.gen.dim then ⟨b.gen, b.ori * o⟩ else b)) l :
        Rew0) = Rew0.step (flipG g a) (if d < (flipG g b).gen.dim then
          ⟨(flipG g b).gen, (flipG g b).ori * o⟩ else flipG g b) l
      rw [flipG_gen]
      split
      · rw [flipG_ori]
      · rfl
  | n + 1, r => by
    refine map_map_comm (fun c => ?_) (show List (Cone (Rew n)) from r)
    simp [bmap, cmap, oriAbove_flip g o d n, List.map_map, Function.comp_def]

/-- **Transforming orientations twice** multiplies them. -/
theorem oriAbove_oriAbove (o o' : Orientation) (d : Nat) :
    ∀ n (r : Rew n), oriAbove o d n (oriAbove o' d n r) = oriAbove (o' * o) d n r
  | 0, r => by
    change Rew0 at r
    cases r with
    | id => rfl
    | step a b l =>
      show (Rew0.step a (if d < (if d < b.gen.dim then (⟨b.gen, b.ori * o'⟩ : Cell0) else b).gen.dim
          then ⟨(if d < b.gen.dim then (⟨b.gen, b.ori * o'⟩ : Cell0) else b).gen,
            (if d < b.gen.dim then (⟨b.gen, b.ori * o'⟩ : Cell0) else b).ori * o⟩
          else (if d < b.gen.dim then (⟨b.gen, b.ori * o'⟩ : Cell0) else b)) l : Rew0) =
        Rew0.step a (if d < b.gen.dim then ⟨b.gen, b.ori * (o' * o)⟩ else b) l
      by_cases h : d < b.gen.dim
      · simp only [h, ↓reduceIte, Orientation.mul_assoc]
      · simp only [h, ↓reduceIte]
  | n + 1, r => by
    refine map_map_eq (fun c => ?_) (show List (Cone (Rew n)) from r)
    simp [oriAbove_oriAbove o o' d n, List.map_map, Function.comp_def]

theorem mapM_map_ok {α γ β δ ε : Type} {f : α → Except ε β} {f' : γ → Except ε δ} {h : α → γ}
    {k : β → δ} : ∀ (L : List α) (out : List β),
      (∀ x ∈ L, ∀ b, f x = .ok b → f' (h x) = .ok (k b)) → L.mapM f = .ok out →
      (L.map h).mapM f' = .ok (out.map k)
  | [], out, _, hL => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hL; subst hL; rfl
  | x :: L, out, hp, hL => by
    simp only [List.mapM_cons, bind, Except.bind] at hL
    rcases hx : f x with e | b
    · rw [hx] at hL; cases hL
    rw [hx] at hL
    simp only at hL
    rcases hr : L.mapM f with e | bs
    · rw [hr] at hL; cases hL
    rw [hr] at hL
    simp only [pure, Except.pure, Except.ok.injEq] at hL
    subst hL
    simp only [List.map_cons, List.mapM_cons, hp x (List.mem_cons_self ..) b hx,
      mapM_map_ok L bs (fun y hy => hp y (List.mem_cons_of_mem _ hy)) hr, bind, Except.bind,
      pure, Except.pure]

theorem zipIdx_map' {α β : Type} (f : α → β) : ∀ (l : List α) (k : Nat),
    (l.map f).zipIdx k = (l.zipIdx k).map fun p => (f p.1, p.2)
  | [], _ => rfl
  | x :: l, k => by simp [List.zipIdx_cons, zipIdx_map' f l (k + 1)]

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.map f).getD i (f x) = f (l.getD i x) := by
  simp [List.getD_eq_getElem?_getD]

/-- One cone of a directed identity one level up. -/
def dirIdStep (sig : Signature) (n : Nat) (sl : List (Diag n)) (src : Diag n) :
    Cospan (Rew n) × Nat → Except CoreError (Cone (Rew n))
  | (cs, i) => do
    let w ← dirId sig n (sl.getD (2 * i + 1) src)
    let f0 := oriT .zero n cs.fwd
    let b0 := oriT .zero n cs.bwd
    pure (⟨i, { source := [cs], target := ⟨f0, b0⟩, reg := [f0, b0], sing := [w] }⟩ :
      Cone (Rew n))

theorem dirId_succ (sig : Signature) (n : Nat) (d : DiagN (Diag n) (Rew n)) :
    dirId sig (n + 1) d = (do
      let sl ← slicesAux (ops sig n) d.source d.cospans
      let cones ← d.cospans.zipIdx.mapM (dirIdStep sig n sl d.source)
      pure (cones : List (Cone (Rew n)))) := rfl

/-- **Flipping `g` commutes with directed identities.** -/
theorem dirId_flip (sig : Signature) (g : Gen) :
    ∀ n (d : Diag n) (w : Rew n), dirId sig n d = .ok w →
      dirId sig n (rlD (flipG g) n d) = .ok (rlR (flipG g) n w)
  | 0, d, w, h => by
    simp only [dirId, pure, Except.pure] at h
    obtain rfl := Except.ok.inj h
    show _ = Except.ok (r0map (flipG g) _)
    have e : flipG g ⟨(show Cell0 from d).gen, .zero⟩ = ⟨(show Cell0 from d).gen, .zero⟩ := by
      by_cases h : (show Cell0 from d).gen = g <;> simp [flipG, h]; rfl
    simp only [dirId, r0map, rlD_zero, e, pure, Except.pure]
    exact congrArg (fun x : Gen => (Except.ok (Rew0.step (flipG g d) ⟨x, .zero⟩ none) :
      Except CoreError Rew0)) (flipG_gen g d)
  | n + 1, d, w, h => by
    let _ := instInhabitedDiag n
    have H := ctxF_rl sig (flipG_inj g) n
    let X : DiagN (Diag n) (Rew n) := d
    rw [dirId_succ sig n (d : DiagN (Diag n) (Rew n))] at h
    obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
    have hm := h
    have hsl' := slicesAux_mapC H _ _ _ hsl
    show dirId sig (n + 1) (phiZ (rlD (flipG g) n) (rlR (flipG g) n) X) = _
    rw [dirId_succ]
    simp only [phiZ]
    rw [hsl']
    simp only [bind, Except.bind]
    rw [zipIdx_map', mapM_map_ok (k := fun c => (⟨c.index, bmap (rlR (flipG g) n) c.body⟩ :
      Cone (Rew n))) _ w ?_ hm]
    · rfl
    intro x _ b hb
    obtain ⟨cs, i⟩ := x
    simp only [dirIdStep] at hb ⊢
    obtain ⟨w', hw', hb⟩ := bind_ok.mp hb
    simp only [pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    rw [getD_map', dirId_flip sig g n _ w' hw']
    simp only [bind, Except.bind, pure, Except.pure, oriT, cmap, bmap, List.map_cons,
      List.map_nil, oriAbove_flip]

end Flip

/-! ## The bubble is checked -/

theorem succ_checkD_eq {D R : Type} (o : LevelOps D R) (d : DiagN D R) :
    (succOps o).checkD d = (do o.checkD d.source; walkCheck o 0 d.source d.cospans) := rfl

section Main

variable {P : CheckedPres}

/-- **The bubble of the atomic cone of an invertible generator is checked.** -/
theorem bubble_check {g : Gen} {n : Nat} {cg : Diag (n + 1)} (hc : coneOf P g = some ⟨n + 1, cg⟩)
    (hinv : isInvertible P.sig g = true) {b : Diag (n + 2)} (h : bubble P.sig cg = .ok b) :
    b.check P.sig = .ok () := by
  have hrow : ∀ a l, checkLabel P.sig a g (some l) = .ok () →
      P.sig.compose? (some l) g none g = some (some l) := fun a l hl => coneOf_cancelRow hc hinv hl
  have hck := coneOf_check hc
  obtain ⟨sig₀, s, t, ls, lt, F, Bw, hs0, ht0, hfr, hF, hB, rfl, htg, hdim⟩ := coneOf_fresh hc
  -- relabellings fixing the boundary
  have hfix : ∀ (ρ : Cell0 → Cell0), (∀ c, c.gen ≠ g → ρ c = c) →
      ∀ c e, sig₀.find? c.gen = some e → ρ c = c := by
    intro ρ hρ c e he
    have hm := List.mem_of_find?_eq_some he
    have hq : e.gen = c.gen := by simpa using List.find?_some he
    exact hρ c (fun hc' => hfr e hm (hq.trans hc'))
  have hzg : ∀ c, c.gen ≠ g → zeroG g c = c := fun c hc' => by simp [zeroG, hc']
  have hfg : ∀ c, c.gen ≠ g → flipG g c = c := fun c hc' => by simp [flipG, hc']
  have hσs : rlD (zeroG g) n s = s := rl_check (zeroG_gen g) (zeroG_inj g) (hfix _ hzg) hs0
  have hσt : rlD (zeroG g) n t = t := rl_check (zeroG_gen g) (zeroG_inj g) (hfix _ hzg) ht0
  have hφs : rlD (flipG g) n s = s := rl_check (flipG_gen g) (flipG_inj g) (hfix _ hfg) hs0
  have hφt : rlD (flipG g) n t = t := rl_check (flipG_gen g) (flipG_inj g) (hfix _ hfg) ht0
  have hd : n < g.dim := by omega
  have eF : oriT .zero n F = rlR (zeroG g) n F :=
    oriAbove_coneOver sig₀ g (zeroG_inj g) (o := .zero) (zeroG_apex g) n hd n s ls [] F hσs hF
  have eB : oriT .zero n Bw = rlR (zeroG g) n Bw :=
    oriAbove_coneOver sig₀ g (zeroG_inj g) (o := .zero) (zeroG_apex g) n hd n t lt [] Bw hσt hB
  have eFn : oriT .neg n F = rlR (flipG g) n F :=
    oriAbove_coneOver sig₀ g (flipG_inj g) (o := .neg) (flipG_apex g) n hd n s ls [] F hφs hF
  have eBn : oriT .neg n Bw = rlR (flipG g) n Bw :=
    oriAbove_coneOver sig₀ g (flipG_inj g) (o := .neg) (flipG_apex g) n hd n t lt [] Bw hφt hB
  -- the check of the cone
  change (do (ops P.sig n).checkD s; walkCheck (ops P.sig n) 0 s [⟨F, Bw⟩]) = .ok () at hck
  obtain ⟨⟨⟩, hcs, hw⟩ := bind_ok.mp hck
  simp only [walkCheck] at hw
  obtain ⟨S, h1, hw⟩ := bind_ok.mp hw
  obtain ⟨t', h2, hw⟩ := bind_ok.mp hw
  obtain ⟨⟨⟩, h3, hw⟩ := bind_ok.mp hw
  obtain ⟨S', h4, hw⟩ := bind_ok.mp hw
  rw [withCtx_ok] at h1 h2 h3 h4
  have hS : S' = S := by
    by_contra hne; rw [ite_eq_left hne] at hw; simp [raise, bind, Except.bind] at hw
  subst hS
  have f1 := fwdSound_ops P.sig n _ _ _ h1
  have ht' : t' = t := by
    unfold Diag.tgt Diag.slices at htg
    simp only [Diag.mk, slicesAux, f1, h2, bind, Except.bind, pure, Except.pure,
      List.getLast?_cons_cons, List.getLast?_singleton] at htg
    exact Except.ok.inj htg
  subst ht'
  have hSc : (ops P.sig n).checkD S' = .ok () := codOK_ops P.sig n _ _ _ hcs h1
  -- directed identities
  obtain ⟨w0, hw0, -, hw0c, hw0f⟩ := dirId_coneOver (sig₀ := sig₀) hinv hrow n hd s ls [] F S'
    hcs hσs hF h1
  obtain ⟨w0', hw0', -, -, hw0b⟩ := dirId_coneOver (sig₀ := sig₀) hinv hrow n hd t' lt [] Bw S'
    h3 hσt hB h4
  obtain rfl : w0 = w0' := Except.ok.inj (hw0.symm.trans hw0')
  -- zero-transformed legs
  have hkz := (kz_of_fix (g := g) zeroG_ne n).2
  have i1 : (ops P.sig n).checkR (rlR (zeroG g) n F) s = .ok (rlD (zeroG g) n S') := by
    have := zero_checkR hinv hcs (hkz s hσs) (kz_coneOver sig₀ n s ls [] F (hkz s hσs) hF) h1
    rwa [hσs] at this
  have i2 : (ops P.sig n).checkR (rlR (zeroG g) n Bw) t' = .ok (rlD (zeroG g) n S') := by
    have := zero_checkR hinv h3 (hkz t' hσt) (kz_coneOver sig₀ n t' lt [] Bw (hkz t' hσt) hB) h4
    rwa [hσt] at this
  -- flipping
  have Hφ := ctxOK_rl P.sig (flipG_gen g) (flipG_inj g) (flipG_oriOK (Or.inl hinv))
    (fun a b l _ => flipG_cancel P.sig g a b l) n
  have Hσ := ctxF_rl P.sig (zeroG_inj g) n
  have kF : rlR (flipG g) n (rlR (zeroG g) n F) = rlR (zeroG g) n F := by
    rw [← eF, oriT, oriAbove_flip, ← oriT, eFn.symm, oriT, oriT, oriAbove_oriAbove]; rfl
  have kB : rlR (flipG g) n (rlR (zeroG g) n Bw) = rlR (zeroG g) n Bw := by
    rw [← eB, oriT, oriAbove_flip, ← oriT, eBn.symm, oriT, oriT, oriAbove_oriAbove]; rfl
  have hz : rlD (flipG g) n (rlD (zeroG g) n S') = rlD (zeroG g) n S' := by
    have a1 := Hσ.fwd _ _ _ f1
    rw [hσs] at a1
    have a2 := Hφ.fwd _ _ _ a1
    rw [hφs, kF, a1] at a2
    exact (Except.ok.inj a2).symm
  have j1 : (ops P.sig n).checkR (rlR (flipG g) n w0) (rlD (flipG g) n S') =
      .ok (rlD (zeroG g) n S') := by
    have := Hφ.checkR _ _ _ hSc trivial hw0c; rwa [hz] at this
  have j2 : (ops P.sig n).comp t' (rlR (flipG g) n Bw) (rlR (flipG g) n w0) =
      .ok (rlR (zeroG g) n Bw) := by
    have := Hφ.comp _ _ _ _ h3 trivial hw0b; rwa [hφt, kB] at this
  have j3 : (ops P.sig n).comp s (rlR (flipG g) n F) (rlR (flipG g) n w0) =
      .ok (rlR (zeroG g) n F) := by
    have := Hφ.comp _ _ _ _ hcs trivial hw0f; rwa [hφs, kF] at this
  have j4 : (ops P.sig n).checkR (rlR (flipG g) n Bw) t' = .ok (rlD (flipG g) n S') := by
    have := Hφ.checkR _ _ _ h3 trivial h4; rwa [hφt] at this
  have j5 : (ops P.sig n).checkR (rlR (flipG g) n F) s = .ok (rlD (flipG g) n S') := by
    have := Hφ.checkR _ _ _ hcs trivial h1; rwa [hφs] at this
  have j6 : (ops P.sig n).bwd (rlR (flipG g) n F) (rlD (flipG g) n S') = .ok s := by
    have := Hφ.bwd _ _ _ (bwdComplete_ops P.sig n _ _ _ h1); rwa [hφs] at this
  have hw1 := dirId_flip P.sig g n _ _ hw0
  -- the bubble
  unfold bubble at h
  simp only [Diag.mk] at h
  obtain ⟨s0, hs0', h⟩ := bind_ok.mp h
  obtain ⟨s1, hs1, h⟩ := bind_ok.mp h
  obtain ⟨w0'', hw0'', h⟩ := bind_ok.mp h
  obtain ⟨w1, hw1', h⟩ := bind_ok.mp h
  obtain rfl := Except.ok.inj h
  obtain rfl : S' = s0 := Except.ok.inj (f1.symm.trans hs0')
  simp only [cospanInv, eFn, eBn] at hs1
  obtain rfl : rlD (flipG g) n S' = s1 :=
    Except.ok.inj ((fwdSound_ops P.sig n _ _ _ j5).symm.trans hs1)
  obtain rfl : w0 = w0'' := Except.ok.inj (hw0.symm.trans hw0'')
  obtain rfl : rlR (flipG g) n w0 = w1 := Except.ok.inj (hw1.symm.trans hw1')
  simp only [cospanInv, eF, eB, eFn, eBn]
  let _ := instInhabitedDiag n
  let bE : ConeBody (Rew n) := ⟨[], ⟨(rlR (zeroG g) n F), (rlR (zeroG g) n F)⟩, [(rlR (zeroG g) n F)], []⟩
  let bC : ConeBody (Rew n) := ⟨[⟨F, Bw⟩, ⟨(rlR (flipG g) n Bw), (rlR (flipG g) n F)⟩], ⟨(rlR (zeroG g) n F), (rlR (zeroG g) n F)⟩, [(rlR (zeroG g) n F), (rlR (zeroG g) n Bw), (rlR (zeroG g) n F)], [w0, (rlR (flipG g) n w0)]⟩
  let Z : DiagN (Diag n) (Rew n) := ⟨s, [⟨(rlR (zeroG g) n F), (rlR (zeroG g) n F)⟩]⟩
  let R : DiagN (Diag n) (Rew n) := ⟨s, [⟨F, Bw⟩, ⟨(rlR (flipG g) n Bw), (rlR (flipG g) n F)⟩]⟩
  -- the expansion
  have hE : (ops P.sig (n + 1)).checkR [⟨0, bE⟩] (⟨s, []⟩ : DiagN (Diag n) (Rew n)) =
      .ok Z := by
    have hsl : slicesAux (ops P.sig n) s [] = .ok [s] := rfl
    have hsp : spliceFwd (ops P.sig n) 0 [⟨0, bE⟩] [] = .ok [⟨(rlR (zeroG g) n F), (rlR (zeroG g) n F)⟩] := by
      simp [spliceFwd, bE, pure, Except.pure, bind, Except.bind]
    have hcone : checkCone (ops P.sig n) [s] ⟨0, bE⟩ = .ok () :=
      checkCone_iff.mpr ⟨by simp [isIdentityBody, isIdBody, bE], (rlD (zeroG g) n S'), i1, i1, rfl, rfl,
        .nil 0 (rlR (zeroG g) n F) (by simp) i1⟩
    exact checkR_of_parts hsl hsp (by simp only [checkCones, withCtx, hcone, bind, Except.bind])
  -- the contraction, backward
  have hbC : (ops P.sig (n + 1)).bwd [⟨0, bC⟩] Z = .ok R := by
    show (do let cs ← spliceBwd (ops P.sig n) 0 [⟨0, bC⟩] Z.cospans
             pure ({ Z with cospans := cs } : DiagN (Diag n) (Rew n))) = _
    simp [spliceBwd, bC, Z, R, bind, Except.bind, pure, Except.pure]
    rfl
  -- the composite `g ; g⁻¹` is checked
  have hR : (ops P.sig (n + 1)).checkD R = .ok () := by
    change (do (ops P.sig n).checkD s; walkCheck (ops P.sig n) 0 s R.cospans) = .ok ()
    simp only [R, walkCheck, withCtx, hcs, h1, (bwdComplete_ops P.sig n _ _ _ h4), h3, h4, j4,
      j6, j5, bind, Except.bind, ne_eq, not_true_eq_false, ↓reduceIte]
  -- the contraction
  have hslR : slicesAux (ops P.sig n) s R.cospans = .ok [s, S', t', (rlD (flipG g) n S'), s] := by
    simp only [R, slicesAux, f1, bwdComplete_ops P.sig n _ _ _ h4,
      fwdSound_ops P.sig n _ _ _ j4, j6, bind, Except.bind, pure, Except.pure]
  have hspC : spliceFwd (ops P.sig n) 0 [⟨0, bC⟩] R.cospans = .ok [⟨(rlR (zeroG g) n F), (rlR (zeroG g) n F)⟩] :=
    spliceFwd_whole _ _ bC rfl
  have hch : Chain (ops P.sig n) [s, S', t', (rlD (flipG g) n S'), s] (rlD (zeroG g) n S') 0 bC.source bC.sing bC.reg :=
    .cons 0 _ _ w0 [(rlR (flipG g) n w0)] (rlR (zeroG g) n F) (rlR (zeroG g) n Bw) [(rlR (zeroG g) n F)] (by simp) i1 hw0c hw0f hw0b
      (.cons 1 _ [] (rlR (flipG g) n w0) [] (rlR (zeroG g) n Bw) (rlR (zeroG g) n F) [] (by simp) i2 j1 j2 j3 (.nil 2 (rlR (zeroG g) n F) (by simp) i1))
  have hconeC : checkCone (ops P.sig n) [s, S', t', (rlD (flipG g) n S'), s] ⟨0, bC⟩ = .ok () :=
    checkCone_iff.mpr ⟨by simp [isIdentityBody, isIdBody, bC], (rlD (zeroG g) n S'), i1, i1, rfl, rfl, hch⟩
  have hC : (ops P.sig (n + 1)).checkR [⟨0, bC⟩] R = .ok Z :=
    checkR_of_parts hslR hspC (by simp only [checkCones, withCtx, hconeC, bind, Except.bind])
  -- the bubble
  show (succOps (ops P.sig (n + 1))).checkD (⟨⟨s, []⟩, [⟨[⟨0, bE⟩], [⟨0, bC⟩]⟩]⟩ :
    DiagN (Diag (n + 1)) (Rew (n + 1))) = .ok ()
  rw [succ_checkD_eq]
  have hI : (ops P.sig (n + 1)).checkD (⟨s, []⟩ : DiagN (Diag n) (Rew n)) = .ok () := by
    change (do (ops P.sig n).checkD s; walkCheck (ops P.sig n) 0 s []) = .ok ()
    simp only [hcs, walkCheck, bind, Except.bind]
  simp only [hI, walkCheck, withCtx, hE, hbC, hR, hC, bind, Except.bind]
  simp
  intro hne; exact absurd rfl hne

/-- **The bubble of the atomic cone of an invertible generator is typed**, for every
presentation with lawful labels whose declared boundaries are typed: `bubbleTyped` with its
check discharged by `bubble_check`. -/
theorem bubbleTyped' (hL : LabelLawful P.sig) (hB : BoundariesTyped P) {inv : Gen → Bool}
    {g : Gen} {n : Nat} {cg : Diag (n + 1)} (hc : coneOf P g = some ⟨n + 1, cg⟩)
    (hi : inv g = true) (hinv : isInvertible P.sig g = true) {b : Diag (n + 2)}
    (h : bubble P.sig cg = .ok b) : LocalTypedI P inv (n + 2) b :=
  bubbleTyped hL hB hc hi hinv h (bubble_check hc hinv h)

end Main

end Diagram.Typing
