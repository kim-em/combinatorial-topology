module

public import Diagram.Typing.OrientCone
public import Diagram.Typing.OrientAgree

/-!
# Diagram.Typing.OrientBubble — the bubble of an invertible generator is typed

`bubbleTyped`: for a presentation with lawful labels and typed declared boundaries, the bubble
(`bubble`) of the atomic cone of an invertible generator `g` is typed in the sense of
`LocalTypedI`, **provided it is checked** (`hck : b.check P.sig = .ok ()`). Discharging `hck` in
general is separate work (`docs-notes/K2-typing.md` §4); for a concrete presentation `decide`
discharges it (`Tests/Typing/OrientBubble.lean`).

* **Dense typing with invertible generators** (`PointTypedDI`, `localTypedI_iff_D`). A point at
  a regular height is typed when it is typed in its slice (`pointTypedDI_reg`), and a composite
  is typed when both factors are (`localTypedDI_append`).
* **The apex.** `zeroG g` swaps the positive and zero orientations of `g`. The legs of an atomic
  cone are cones over its boundaries, which do not mention `g`, so zero-transforming them is
  relabelling by `zeroG g` (`oriAbove_coneOver`), and applying rewrites commutes with it
  (`ctxF_rl`). So the iterated singular slice of the bubble along the centre is `g` with
  orientation `zero` (`bubble_apex`).
* **Typing.** The apex is typed: its neighbourhood is the whole bubble, which is its own
  reference (the first of `zeroRefs`). A point at depth zero lies in the source `id s`, which is
  typed, or in the target `g ; g⁻¹`, which is typed as a composite (`atomicCone` and
  `invConeTyped`). Every deeper point lies over an iterated boundary of the source
  (`pointTypedD_end`), and is positively oriented.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

variable {P : CheckedPres}

/-! ## Dense typing with invertible generators -/

section Dense

variable (P) (inv : Gen → Bool)

/-- The reference side of a reference code, lifted to dimension `m`. -/
def refSideR (m : Nat) (r : Σ n, Diag n) : Option (LL P.sig m).Obj := do
  let G ← decD P.sig r.1 r.2
  idTo P.sig r.1 m G

/-- The local typing condition with invertible generators at a point of a dense diagram. -/
def PointTypedDI (m : Nat) (D : (LL P.sig m).Obj) (p : List Height) : Prop :=
  ∃ c, labD P.sig m D p = some c ∧ ∃ r ∈ refsI P inv c, ∃ G, refSideR P m r = some G ∧
    ∃ N, nbRes P m D p = some N ∧ nf P.sig m N = nf P.sig m G

/-- Local typing with invertible generators of a dense diagram. -/
def LocalTypedDI (m : Nat) (D : (LL P.sig m).Obj) : Prop :=
  ∀ p, (PtOps.iter (labLevel P.sig) m).le D p p → PointTypedDI P inv m D p

theorem pointTypedI_iff_D (m : Nat) {d : Diag m} {D : (LL P.sig m).Obj}
    (hD : decD P.sig m d = some D) (p : List Height) :
    PointTypedI P inv m d p ↔ PointTypedDI P inv m D p := by
  unfold PointTypedI PointTypedDI
  rw [labelAt_eq_labD m hD]
  refine exists_congr fun c => and_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun _ => ?_
  unfold sidesR refSideR nbRes
  simp only [hD, Option.bind_eq_bind, Option.bind_some]
  rcases decD P.sig r.1 r.2 with _ | G₀
  · simp
  simp only [Option.bind_some]
  rcases idTo P.sig r.1 m G₀ with _ | G
  · simp
  simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
  rcases (NbOps.iter (labLevel P.sig) m).nbhd D p with _ | e
  · simp
  simp only [Option.bind_some]
  rcases (NbOps.iter (labLevel P.sig) m).restrict D e with _ | N
  · simp
  simp

/-- **The code predicate is the dense predicate of the decoding.** -/
theorem localTypedI_iff_D (m : Nat) {d : Diag m} {D : (LL P.sig m).Obj}
    (hD : decD P.sig m d = some D) : LocalTypedI P inv m d ↔ LocalTypedDI P inv m D := by
  unfold LocalTypedI LocalTypedDI
  simp only [mem_points_iff m hD, pointTypedI_iff_D P inv m hD]

variable {P inv}

/-- Two points with the same label and the same restricted neighbourhood are typed together. -/
theorem pointTypedDI_eq {m : Nat} {D D' : (LL P.sig m).Obj} {p p' : List Height}
    (hl : labD P.sig m D p = labD P.sig m D' p') (hn : nbRes P m D p = nbRes P m D' p') :
    PointTypedDI P inv m D p ↔ PointTypedDI P inv m D' p' := by
  unfold PointTypedDI; rw [hl, hn]

/-- A positively typed point is typed for every set of invertible generators. -/
theorem pointTypedDI_of_D {m : Nat} {D : (LL P.sig m).Obj} {p : List Height}
    (h : PointTypedD P m D p) : PointTypedDI P inv m D p := by
  obtain ⟨c, hc, hpos, G, hG, N, hN, hnf⟩ := (pointTypedD_iff P m D p).mp h
  unfold refSide at hG
  rcases hx : coneOf P c.gen with _ | x
  · rw [hx] at hG; cases hG
  rw [hx] at hG
  refine ⟨c, hc, x, by rw [refsI_pos P inv hpos, hx]; simp, G, hG, N, hN, hnf⟩

theorem localTypedDI_of_D {m : Nat} {D : (LL P.sig m).Obj} (h : LocalTypedD P m D) :
    LocalTypedDI P inv m D :=
  fun p hp => pointTypedDI_of_D (h p hp)

theorem refSideR_succ {m : Nat} {r : Σ n, Diag n} {G : (LL P.sig m).Obj}
    (h : refSideR P m r = some G) :
    refSideR P (m + 1) r = some ((Zigzag.identity G : (LL P.sig (m + 1)).Obj)) := by
  unfold refSideR at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  rcases hd : decD P.sig r.1 r.2 with _ | G₀
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [Option.bind_some] at h ⊢
  exact idTo_succ h

/-- **A point at a regular height is typed when it is typed in its slice**: its restricted
neighbourhood is the identity on the one in the slice. -/
theorem pointTypedDI_reg {n : Nat} (Z : Zigzag (LL P.sig n)) (i : Fin (Z.len + 1))
    {q : List Height} (h : PointTypedDI P inv n (Z.reg i) q) :
    PointTypedDI P inv (n + 1) Z (.regular i.val :: q) := by
  obtain ⟨c, hc, r, hr, G, hG, N, hN, hnf⟩ := h
  refine ⟨c, by rw [labD_reg']; exact hc, r, hr, _, refSideR_succ hG,
    (Zigzag.identity N : (LL P.sig (n + 1)).Obj), ?_, ?_⟩
  · rw [nbRes_reg' Z i q]
    unfold nbRes at hN
    unfold resReg
    rcases he : (NbOps.iter (labLevel P.sig) n).nbhd (Z.reg i) q with _ | e
    · rw [he] at hN; cases hN
    rw [he] at hN
    simp only [Option.bind_some] at hN ⊢
    rw [hN]; rfl
  · rw [nf_identity, nf_identity, hnf]

/-- **Composition.** The composite of two zigzags typed with invertible generators is typed. -/
theorem localTypedDI_append {n : Nat} {X Y : Zigzag (LL P.sig n)}
    (hXY : X.reg (Fin.last _) = Y.reg 0) (hX : LocalTypedDI P inv (n + 1) X)
    (hY : LocalTypedDI P inv (n + 1) Y) : LocalTypedDI P inv (n + 1) (zappend X Y) := by
  intro p hp
  match p, hp with
  | .regular i :: q, hp =>
    obtain ⟨hi, hq⟩ := (le_reg_iff _ _ _).mp hp
    have hlen : (zappend X Y).len = X.len + Y.len := rfl
    by_cases h : i ≤ X.len
    · have e := zappend_regL X Y i (by omega)
      refine (pointTypedDI_eq (by rw [labD_reg' (zappend X Y) ⟨i, hi⟩, labD_reg' X ⟨i, by omega⟩, e])
        (by rw [nbRes_reg' (zappend X Y) ⟨i, hi⟩, nbRes_reg' X ⟨i, by omega⟩, e])).mpr
        (hX _ ((le_reg_iff _ _ _).mpr ⟨by omega, by rw [← e]; exact hq⟩))
    · obtain ⟨k, rfl⟩ : ∃ k, i = X.len + k := ⟨i - X.len, by omega⟩
      have e := zappend_regR X Y hXY k (by omega)
      refine (pointTypedDI_eq (by rw [labD_reg' (zappend X Y) ⟨_, hi⟩, labD_reg' Y ⟨k, by omega⟩, e])
        (by rw [nbRes_reg' (zappend X Y) ⟨_, hi⟩, nbRes_reg' Y ⟨k, by omega⟩, e])).mpr
        (hY _ ((le_reg_iff _ _ _).mpr ⟨by omega, by rw [← e]; exact hq⟩))
  | .singular j :: q, hp =>
    obtain ⟨hj, hq⟩ := (le_sing_iff _ _ _).mp hp
    by_cases h : j < X.len
    · obtain ⟨hs, hf, hb⟩ := zappend_singL X Y j h
      have r0 := zappend_regL X Y j (by omega)
      have r1 := zappend_regL X Y (j + 1) (by omega)
      refine (pointTypedDI_eq (p' := .singular j :: q)
        (by rw [labD_sing' (zappend X Y) ⟨j, hj⟩, labD_sing' X ⟨j, h⟩, hs])
        (by rw [nbRes_sing' (zappend X Y) ⟨j, hj⟩, nbRes_sing' X ⟨j, h⟩]
            simp only [Fin.castSucc_mk, Fin.succ_mk]
            rw [r0, hs, r1, hf, hb])).mpr
        (hX _ ((le_sing_iff _ _ _).mpr ⟨h, by rw [← hs]; exact hq⟩))
    · obtain ⟨k, rfl⟩ : ∃ k, j = X.len + k := ⟨j - X.len, by omega⟩
      have hk : k < Y.len := by have : (zappend X Y).len = X.len + Y.len := rfl; omega
      obtain ⟨hs, hf, hb⟩ := zappend_singR X Y k hk
      have r0 := zappend_regR X Y hXY k (by omega)
      have r1 : (zappend X Y).reg ⟨X.len + k + 1, by omega⟩ = Y.reg ⟨k + 1, by omega⟩ :=
        zappend_regR X Y hXY (k + 1) (by omega)
      refine (pointTypedDI_eq (p' := .singular k :: q)
        (by rw [labD_sing' (zappend X Y) ⟨_, hj⟩, labD_sing' Y ⟨k, hk⟩, hs])
        (by rw [nbRes_sing' (zappend X Y) ⟨_, hj⟩, nbRes_sing' Y ⟨k, hk⟩]
            simp only [Fin.castSucc_mk, Fin.succ_mk]
            rw [r0, hs, r1, hf, hb])).mpr
        (hY _ ((le_sing_iff _ _ _).mpr ⟨hk, by rw [← hs]; exact hq⟩))

/-- **Composition, for codes.** -/
theorem localTypedI_comp {n : Nat} {d e : Diag (n + 1)} {X Y : Zigzag (LL P.sig n)}
    (hd : decD P.sig (n + 1) d = some X) (he : decD P.sig (n + 1) e = some Y)
    (hde : d.tgt P.sig = .ok e.src) (hx : LocalTypedI P inv (n + 1) d)
    (hy : LocalTypedI P inv (n + 1) e) : LocalTypedI P inv (n + 1) (Diag.comp d e) := by
  obtain ⟨hc, hj⟩ := decD_comp hd he hde
  rw [localTypedI_iff_D P inv _ hc]
  exact localTypedDI_append hj ((localTypedI_iff_D P inv _ hd).mp hx)
    ((localTypedI_iff_D P inv _ he).mp hy)

end Dense

/-! ## The apex of the bubble -/

section Apex

/-- Swap the positive and zero orientations. -/
def swapPZ : Orientation → Orientation
  | .pos => .zero
  | .zero => .pos
  | .neg => .neg

/-- Swap the positive and zero orientations of the labels of `g`. -/
def zeroG (g : Gen) (c : Cell0) : Cell0 := if c.gen = g then ⟨g, swapPZ c.ori⟩ else c

theorem zeroG_inj (g : Gen) : Function.Injective (zeroG g) := by
  intro a b h
  obtain ⟨ga, oa⟩ := a; obtain ⟨gb, ob⟩ := b
  unfold zeroG at h
  by_cases ha : ga = g <;> by_cases hb : gb = g <;> simp only [ha, hb, ↓reduceIte] at h
  · subst ha hb
    simp only [Cell0.mk.injEq, true_and] at h
    cases oa <;> cases ob <;> first | rfl | cases h
  · subst ha; simp only [Cell0.mk.injEq] at h; exact absurd h.1.symm hb
  · subst hb; simp only [Cell0.mk.injEq] at h; exact absurd h.1 ha
  · exact h

theorem zeroG_apex (g : Gen) : zeroG g ⟨g, .pos⟩ = ⟨g, .zero⟩ := by simp [zeroG]; rfl

/-- **The shape of the bubble** of the atomic cone `cg = s → g ← t` of an invertible generator:
its source is the identity on `s`, its target is `g ; g⁻¹`, and its iterated singular slice
along the centre is `g` with orientation `zero`. No check is needed. -/
theorem bubble_spec {g : Gen} {n : Nat} {cg : Diag (n + 1)} (h : coneOf P g = some ⟨n + 1, cg⟩)
    {b : Diag (n + 2)} (hb : bubble P.sig cg = .ok b) :
    ∃ ic, invD P.sig cg = .ok ic ∧ b.src = Diag.identity cg.src ∧
      b.tgt P.sig = .ok (Diag.comp cg ic) ∧ CodeApexC P.sig ⟨g, .zero⟩ (n + 2) b := by
  obtain ⟨sig₀, s, t, ls, lt, F, Bw, hs0, -, hfr, hF, -, rfl, htg, hdim⟩ := coneOf_fresh h
  have hfix : ∀ c e, sig₀.find? c.gen = some e → zeroG g c = c := by
    intro c e he
    have hm := List.mem_of_find?_eq_some he
    have hq : e.gen = c.gen := by simpa using List.find?_some he
    unfold zeroG
    rw [ite_eq_right_iff.mpr]
    intro hc; exact absurd (hq.trans hc) (hfr e hm)
  have hzg : ∀ c, (zeroG g c).gen = c.gen := by
    intro c; unfold zeroG; split <;> simp_all
  have hsf : rlD (zeroG g) n s = s := rl_check hzg (zeroG_inj g) hfix hs0
  have eF : oriT .zero n F = rlR (zeroG g) n F :=
    oriAbove_coneOver sig₀ g (zeroG_inj g) (o := .zero) (zeroG_apex g) n (by omega) n s ls [] F
      hsf hF
  unfold bubble at hb
  simp only [Diag.mk] at hb
  obtain ⟨s0, hs0', hb⟩ := bind_ok.mp hb
  obtain ⟨s1, hs1, hb⟩ := bind_ok.mp hb
  obtain ⟨w0, hw0, hb⟩ := bind_ok.mp hb
  obtain ⟨w1, hw1, hb⟩ := bind_ok.mp hb
  obtain rfl := Except.ok.inj hb
  obtain ⟨c, s₁, hc1, hc2, hc3⟩ := coneOver_apex sig₀ P.sig g n s ls [] F Bw hF
  obtain rfl : (⟨F, Bw⟩ : Cospan (Rew n)) = c := List.singleton_inj.mp hc1
  have hz : (ops P.sig n).fwd (rlR (zeroG g) n F) (rlD (zeroG g) n s) =
      .ok (rlD (zeroG g) n s₁) := (ctxF_rl P.sig (zeroG_inj g) n).fwd _ _ _ hc2
  rw [hsf, ← eF] at hz
  have hA := codeApex_rl P.sig (zeroG_inj g) g n s₁ hc3
  rw [zeroG_apex] at hA
  refine ⟨Diag.mk t [cospanInv ⟨F, Bw⟩], ?_, rfl, ?_, ?_⟩
  · unfold invD; rw [htg]; rfl
  · refine (Diag.tgt_eq_walkEnd _).trans ?_
    simp [walkEnd, ops, succOps, spliceFwd, spliceBwd, Diag.src, Diag.identity,
      Diag.comp, Diag.mk, bind, Except.bind, pure, Except.pure]
  · refine ⟨_, Diag.mk s [⟨oriT .zero n F, oriT .zero n F⟩], rfl, ?_,
      ⟨⟨oriT .zero n F, oriT .zero n F⟩, _, rfl, hz, hA⟩⟩
    simp [ops, succOps, spliceFwd, Diag.identity, Diag.mk, bind, Except.bind, pure, Except.pure]
    rfl

end Apex

/-! ## The theorem -/

section Main

/-- **The bubble of the atomic cone of an invertible generator is typed, once it is checked**,
for every presentation with lawful labels whose declared boundaries are typed.

The hypothesis `hck` (the bubble passes `Diag.check`) is not discharged here: it needs the
directed identities of the bubble to be checked in general, which is separate work
(`docs-notes/K2-typing.md` §4). For a concrete presentation `decide` discharges it.

The apex is `g` with orientation `zero`; its neighbourhood is the whole bubble, which is its own
reference (the first of `zeroRefs`). A point at depth zero lies in the source `id s` or in the
target `g ; g⁻¹`, both typed. Every deeper point lies in the part over an iterated boundary of
the source, which is typed (`pointTypedD_end`), and is positively oriented. -/
theorem bubbleTyped (hL : LabelLawful P.sig) (hB : BoundariesTyped P) {inv : Gen → Bool}
    {g : Gen} {n : Nat} {cg : Diag (n + 1)} (hc : coneOf P g = some ⟨n + 1, cg⟩)
    (hi : inv g = true) (hinv : isInvertible P.sig g = true) {b : Diag (n + 2)}
    (h : bubble P.sig cg = .ok b) (hck : b.check P.sig = .ok ()) :
    LocalTypedI P inv (n + 2) b := by
  obtain ⟨ic, hic, hsrc, htgt, hA⟩ := bubble_spec hc h
  obtain ⟨s, t, ic', hs, ht, hic', hick, hisrc, -, -⟩ := invD_spec hc hinv
  rw [hic] at hic'
  obtain rfl := Except.ok.inj hic'
  obtain ⟨D, hD, hok⟩ := decD_sound hL (n + 2) hck
  obtain ⟨hS, hlab⟩ := apex_denseC P.sig ⟨g, .zero⟩ (n + 2) _ D hA hD
  have hglob := (glob_dec P.sig (n + 2)).1 _ _ hD
  -- the declared boundaries
  obtain ⟨decl, hdecl, s', t', hb, hs', ht'⟩ := coneOf_bdry hc
  obtain rfl : s' = s := hs'.symm.trans hs
  obtain ⟨hst, -⟩ := hB decl hdecl _ hb
  obtain ⟨C, hC, -⟩ := decD_sound hL (n + 1) (coneOf_check hc)
  obtain ⟨IC, hIC, -⟩ := decD_sound hL (n + 1) hick
  have hsD := decD_src hC
  rw [hs] at hsD
  -- the source slice is typed
  have hS0 : LocalTyped P (n + 1) b.src := by
    rw [hsrc, hs]; exact localTyped_identity hsD hst
  have hS0D : LocalTypedD P (n + 1) ((show Zigzag (LL P.sig (n + 1)) from D).reg 0) :=
    (localTyped_iff_D P _ (decD_src hD)).mp hS0
  -- the target slice `g ; g⁻¹` is typed
  have hT : LocalTypedI P inv (n + 1) (Diag.comp cg ic) :=
    localTypedI_comp hC hIC (by rw [ht, hisrc])
      (localTypedI_of_localTyped inv (conesTyped_of_boundaries hL hB g _ cg hc))
      (invConeTyped hL hB hc hi hinv hic)
  have hT0D := (localTypedI_iff_D P inv _ (decD_tgt hD htgt)).mp hT
  intro p hp
  have hp' := (mem_points_iff (n + 2) hD p).mp hp
  rcases apex_points (n + 2) D hS p hp' with rfl | ⟨k, i, q, hk, rfl⟩
  · -- the apex
    have hI := idOK_iter (lawful_labLevel hL) (n + 2)
    refine ⟨⟨g, .zero⟩, hlab, ⟨n + 2, b⟩, ?_, D, D, ?_, rfl⟩
    · simp [refsI, hc, refsOf, hi, zeroRefs, h, withInv, Except.toOption]
    · unfold sidesR
      simp only [hD, nbhd_center hL (n + 2) D hok hS, hI.res D hok, idTo,
        Option.bind_eq_bind, Option.bind_some, ↓reduceDIte]
      rfl
  rw [pointTypedI_iff_D P inv _ hD]
  cases k with
  | zero =>
    -- a point of the source or target slice
    obtain ⟨hi', hq⟩ := (le_reg_iff _ _ _).mp hp'
    have h1 : (show Zigzag (LL P.sig (n + 1)) from D).len = 1 := hS.1
    by_cases hi1 : i = 0
    · subst hi1
      exact pointTypedDI_reg _ ⟨0, hi'⟩ (localTypedDI_of_D hS0D q hq)
    · have h2 : i < 1 + 1 := by
        have := hi'; simp only [h1] at this; exact this
      obtain rfl : i = 1 := by omega
      have e1 : (⟨1, hi'⟩ : Fin ((show Zigzag (LL P.sig (n + 1)) from D).len + 1)) = Fin.last _ :=
        Fin.ext (by simp [h1])
      have hq' := hq
      rw [e1] at hq'
      have := pointTypedDI_reg (P := P) (inv := inv) _ (Fin.last _) (hT0D q hq')
      rwa [Fin.val_last, h1] at this
  | succ k =>
    -- every deeper point is typed and positively oriented
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    have hX := (vEnd_glob P.sig m (i == 1) hL (k + 1)).1 D hok hglob
    exact pointTypedDI_of_D (pointTypedD_end hL m (bdE_ok m _ (k + 1) D hok)
      (bdE_typed hL m _ k _ hS0D) (i == 1) (m + (k + 1) + 1) (by omega) hX
      (inImg_end hL m (k + 1) D hok hS i q hp'))

end Main

end Diagram.Typing
