module

public import Diagram.Typing.CheckExt
public import Diagram.Typing.Boundary
public import Diagram.Typing.IdEmb

/-!
# Diagram.Typing.ConeApex — the apex of an atomic cone, and non-degeneracy

An atomic cone `mk s [⟨coneOver s, coneOver t⟩]` has one cospan along its centre at every depth
(`CodeApex`, `coneOver_apex`): the forward leg consumes every cospan of `s`, and its target is the
cone over the boundary of `s`. Decoded, every iterated singular slice at the centre has length 1
(`ApexShape`, `apex_dense`), so the minimal neighbourhood of the centre is the identity embedding
(`nbhd_center`). The restricted neighbourhood is then the whole cone, which is its own reference
side: **the apex is typed** (`apex_typed`).

**Atomic cones are not degenerate** for every presentation (`conesNondeg_of_lawful`). The
generator labels only the centre of its cone (`coneOf_shape`), at a singular height. If the normal form were an
identity `Id N`, the normalising degeneracy would carry that label to a point of `N`. Its regular
component `N → G.reg 0` is a degeneracy too, so the label would also sit at a point of the
cone's source slice, at a regular height, which is impossible.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Internal Diagram.Theory.Shape Diagram.Theory.Normalize.Relative
variable {P : CheckedPres} {sig : Signature}

/-- Along the centre, every iterated singular slice of the code has one cospan, and the
innermost point is `g`. -/
def CodeApex (sig : Signature) (g : Gen) : (n : Nat) → Diag n → Prop
  | 0, c => c = (⟨g, .pos⟩ : Cell0)
  | n + 1, d => ∃ c s₁, (show DiagN (Diag n) (Rew n) from d).cospans = [c] ∧
      (ops sig n).fwd c.fwd (show DiagN (Diag n) (Rew n) from d).source = .ok s₁ ∧
      CodeApex sig g n s₁

/-- A single cone at index 0 consuming every cospan splices to its target. -/
theorem spliceFwd_whole {D R : Type} (o : LevelOps D R) (cs : List (Cospan R)) (b : ConeBody R)
    (h : b.source = cs) : spliceFwd o 0 [⟨0, b⟩] cs = .ok [b.target] := by
  subst h
  simp [spliceFwd, pure, Except.pure]
  rfl

/-- **The cone over a diagram has the apex shape.** -/
theorem coneOver_apex (sig sig' : Signature) (g : Gen) :
    ∀ (n : Nat) (x : Diag n) (lab : List Height → Except CoreError FrameLabel) (pre : List Height)
      (fwd bwd : Rew n), coneOver g lab sig n x pre = .ok fwd →
      CodeApex sig' g (n + 1) (Diag.mk x [⟨fwd, bwd⟩])
  | 0, x, lab, pre, fwd, bwd, h => by
    simp only [coneOver] at h
    obtain ⟨l, -, h⟩ := bind_ok.mp h
    obtain rfl := Except.ok.inj h
    refine ⟨⟨_, bwd⟩, ⟨g, .pos⟩, rfl, ?_, rfl⟩
    show (if x = x then Except.ok _ else _) = _
    rw [ite_eq_left rfl]
    rfl
  | n + 1, x, lab, pre, fwd, bwd, h => by
    simp only [coneOver] at h
    obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
    split at h
    swap
    · simp [raise, bind, Except.bind] at h
    obtain ⟨last, -, h⟩ := bind_ok.mp h
    obtain ⟨tf, htf, h⟩ := bind_ok.mp h
    obtain ⟨tb, htb, h⟩ := bind_ok.mp h
    obtain ⟨regs, hregs, h⟩ := bind_ok.mp h
    obtain ⟨sings, hsings, h⟩ := bind_ok.mp h
    obtain rfl := Except.ok.inj h
    refine ⟨⟨_, bwd⟩, Diag.mk (show DiagN (Diag n) (Rew n) from x).source [⟨tf, tb⟩], rfl, ?_,
      coneOver_apex sig sig' g n _ lab _ tf tb htf⟩
    show (do
      let cs ← spliceFwd (ops sig' n) 0 _ (show DiagN (Diag n) (Rew n) from x).cospans
      pure ({ (show DiagN (Diag n) (Rew n) from x) with cospans := cs } : DiagN (Diag n) (Rew n))) = _
    have e := spliceFwd_whole (ops sig' n) (show DiagN (Diag n) (Rew n) from x).cospans
      ⟨(show DiagN (Diag n) (Rew n) from x).cospans, ⟨tf, tb⟩, regs, sings⟩ rfl
    erw [e]
    rfl

/-- Along the centre, every iterated singular slice has one cospan. -/
def ApexShape (sig : Signature) : (n : Nat) → (LL sig n).Obj → Prop
  | 0, _ => True
  | n + 1, Z => ∃ h : (show Zigzag (LL sig n) from Z).len = 1,
      ApexShape sig n ((show Zigzag (LL sig n) from Z).sing ⟨0, by omega⟩)

theorem center_succ (n : Nat) : center (n + 1) = .singular 0 :: center n := rfl

/-- Decoded, the apex shape has one cospan along the centre, and the centre is labelled by the
generator. -/
theorem apex_dense (sig : Signature) (g : Gen) : ∀ (n : Nat) (d : Diag n) (Z : (LL sig n).Obj),
    CodeApex sig g n d → decD sig n d = some Z →
      ApexShape sig n Z ∧ labelAt sig n d (center n) = some ⟨g, .pos⟩
  | 0, d, Z, hA, _ => ⟨trivial, by simp only [CodeApex] at hA; subst hA; rfl⟩
  | n + 1, d, Z, ⟨c, s₁, hcs, hf, hA⟩, hX => by
    let _ := instInhabitedDiag n
    obtain ⟨sl, hsl, hk, -, hsing, -, -⟩ := decZ_some (o := ops sig n) (L := LL sig n)
      (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) hX
    rw [hcs] at hsl hk
    simp only [slicesAux, hf, bind, Except.bind] at hsl
    rcases hb : (ops sig n).bwd c.bwd s₁ with e | r'
    · rw [hb] at hsl; cases hsl
    rw [hb] at hsl
    obtain rfl : [_, s₁, r'] = sl := Except.ok.inj hsl
    have h1 : (show Zigzag (LL sig n) from Z).len = 1 := hk
    have hs := hsing ⟨0, by rw [hk]; simp⟩
    simp only [Nat.mul_zero, Nat.zero_add] at hs
    obtain ⟨hA', hl⟩ := apex_dense sig g n s₁ _ hA hs
    refine ⟨⟨h1, hA'⟩, ?_⟩
    rw [center_succ]
    simp only [labelAt, sliceAt, Diag.slices]
    rw [hcs]
    simp only [slicesAux, hf, hb, bind, Except.bind, pure, Except.pure]
    exact hl

/-- **The neighbourhood of the centre is the identity embedding.** -/
theorem nbhd_center (hL : LabelLawful sig) : ∀ (n : Nat) (Z : (LL sig n).Obj),
    (LL sig n).ObjOK Z → ApexShape sig n Z →
      (NbOps.iter (labLevel sig) n).nbhd Z (center n) = some (idE (labLevel sig) n Z)
  | 0, Z, _, _ => rfl
  | n + 1, (Z : Zigzag (LL sig n)), hZ, ⟨h1, hA⟩ => by
    have hZ' : Z.OK := hZ
    have hI := idOK_iter (lawful_labLevel hL) n
    have h1' : Z.len = 1 := h1
    have j0 : 0 < Z.len := by omega
    have hn := nbhd_center hL n (Z.sing ⟨0, j0⟩) (hZ'.sing_ok _) hA
    have pf := hI.pb _ (hZ'.fwd_ok ⟨0, j0⟩)
    have pb := hI.pb _ (hZ'.bwd_ok ⟨0, j0⟩)
    rw [hZ'.fwd_tgt, hZ'.fwd_src] at pf
    rw [hZ'.bwd_tgt, hZ'.bwd_src] at pb
    show nbhdZ (NbOps.iter (labLevel sig) n) Z (.singular 0 :: center n) = some (peZ _ Z)
    simp only [nbhdZ, j0, ↓reduceDIte, hn, pf, pb, Option.bind_eq_bind, Option.bind_some]
    have hl : ilv (idE (labLevel sig) n) Z = [idE (labLevel sig) n (Z.reg (Fin.castSucc (⟨0, j0⟩ : Fin Z.len))),
        idE (labLevel sig) n (Z.sing ⟨0, j0⟩), idE (labLevel sig) n (Z.reg (Fin.succ (⟨0, j0⟩ : Fin Z.len)))] := by
      apply List.ext_getElem?
      intro i
      rcases i with _ | _ | _ | i
      · exact ilv_reg _ _ 0 (by omega)
      · exact ilv_sing _ _ 0 j0
      · exact ilv_reg _ _ 1 (by omega)
      · rw [List.getElem?_eq_none (by simp only [ilv_length, h1']; omega)]
        rfl
    simp only [peZ, hl, h1']

/-- **The apex of an atomic cone is typed.** -/
theorem apex_typed {P : CheckedPres} (hL : LabelLawful P.sig) {g : Gen} {n : Nat}
    {cg : Diag (n + 1)} (h : coneOf P g = some ⟨n + 1, cg⟩) {G : (LL P.sig (n + 1)).Obj}
    (hG : decD P.sig (n + 1) cg = some G) : PointTypedD P (n + 1) G (center (n + 1)) := by
  obtain ⟨G', hG', hok⟩ := decD_sound hL (n + 1) (coneOf_check h)
  rw [hG] at hG'
  obtain rfl := Option.some.inj hG'
  obtain ⟨⟨s, t, ls, lt, fwd, bwd, sig₀, hf, -, rfl⟩, -⟩ := coneOf_shape h
  obtain ⟨hS, hlab⟩ := apex_dense P.sig g (n + 1) _ G (coneOver_apex sig₀ P.sig g n s ls [] fwd bwd hf) hG
  have hI := idOK_iter (lawful_labLevel hL) (n + 1)
  refine (pointTypedD_iff P (n + 1) G _).mpr ⟨⟨g, .pos⟩, ?_, rfl, G, ?_, G, ?_, rfl⟩
  · rw [← labelAt_eq_labD (n + 1) hG]; exact hlab
  · unfold refSide
    simp only [h, hG, Option.bind_eq_bind, Option.bind_some, idTo, ↓reduceDIte]
  · unfold nbRes
    rw [nbhd_center hL (n + 1) G hok hS, Option.bind_some]
    exact hI.res G hok

/-- A coordinate vector with a label is a point. -/
theorem mem_points_of_labelAt (sig : Signature) : ∀ (n : Nat) (d : Diag n) (p : List Height)
    (c : Cell0), labelAt sig n d p = some c → p ∈ Diagram.Typing.points sig n d
  | 0, d, [], c, _ => List.mem_singleton_self _
  | 0, d, _ :: _, c, h => by simp [labelAt] at h
  | n + 1, d, [], c, h => by simp [labelAt] at h
  | n + 1, d, h₀ :: p, c, h => by
    simp only [labelAt, sliceAt] at h
    rcases hs : Diag.slices sig d with e | sl
    · rw [hs] at h; cases h
    rw [hs] at h
    dsimp only at h
    rcases hx : sl[h₀.toNat]? with _ | x
    · rw [hx] at h; cases h
    rw [hx, Option.bind_some] at h
    simp only [Diagram.Typing.points, hs, List.mem_flatMap, List.mem_map, Prod.exists,
      List.mem_zipIdx_iff_getElem?]
    exact ⟨x, h₀.toNat, hx, p, mem_points_of_labelAt sig n x p c h, by rw [Height.ofNat_toNat]⟩

/-- **Atomic cones are not degenerate**, for every presentation. The generator labels only the
centre of its cone, at a singular height. A degeneracy out of an identity would carry that label
back to a point of the source slice, at a regular height. -/
theorem conesNondeg_of_lawful (hL : LabelLawful P.sig) : ConesNondeg P := by
  intro g m cg G hc hG N hnf
  obtain ⟨G', hG', hok⟩ := decD_sound hL (m + 1) (coneOf_check hc)
  rw [hG] at hG'
  obtain rfl := Option.some.inj hG'
  obtain ⟨⟨s, t, ls, lt, fwd, bwd, sig₀, hf, -, rfl⟩, huniq⟩ := coneOf_shape hc
  obtain ⟨-, hlab⟩ := apex_dense P.sig g (m + 1) _ G (coneOver_apex sig₀ P.sig g m s ls [] fwd bwd hf) hG
  have hlabD : labD P.sig (m + 1) G (center (m + 1)) = some ⟨g, .pos⟩ := by
    rw [← labelAt_eq_labD (m + 1) hG]; exact hlab
  have hle := (mem_points_iff (m + 1) hG _).mp (mem_points_of_labelAt _ _ _ _ _ hlab)
  have hO := labOps_correct hL (m + 1)
  have hS : SinkOK (LL P.sig (m + 1)) G [] := fun f hf => by cases hf
  have hδ := hO.norm_deg G [] hok hS
  have htgt := hO.norm_tgt G [] hok hS
  have hsrc : (LL P.sig (m + 1)).src (((labOps P.sig).iter (m + 1)).norm G []) =
      (Zigzag.identity N : (LL P.sig (m + 1)).Obj) := hnf
  obtain ⟨h1, -⟩ := degImg hL (m + 1) _ hδ
  rw [htgt] at h1
  obtain ⟨a, ha, -, hla⟩ := h1 _ hle
  rw [hsrc] at ha hla
  rw [hlabD] at hla
  -- the point `a` of `Id N` lies over the regular height
  obtain ⟨q, rfl, hq⟩ : ∃ q, a = .regular 0 :: q ∧
      (PtOps.iter (labLevel P.sig) m).le N q q := by
    match a, ha with
    | [], ha => simp [PtOps.iter, PtOps.zz, leZ] at ha
    | .singular j :: q, ha =>
      obtain ⟨hj, -⟩ := (le_sing_iff (Zigzag.identity N) j q).mp ha
      exact absurd hj (Nat.not_lt_zero _)
    | .regular i :: q, ha =>
      obtain ⟨hi, hq⟩ := (le_reg_iff (Zigzag.identity N) i q).mp ha
      obtain rfl : i = 0 := by simp [Zigzag.identity] at hi; omega
      exact ⟨q, rfl, hq⟩
  rw [labD_reg' (Zigzag.identity N) ⟨0, by simp [Zigzag.identity]⟩] at hla
  -- the regular component at height 0 is a degeneracy `N → G.reg 0`
  set δ := ((labOps P.sig).iter (m + 1)).norm G [] with hδdef
  have hZ : NormOps.DegZ ((labOps P.sig).iter m).Deg δ := hδ
  have hdom : δ.dom = Zigzag.identity N := hsrc
  have hcod : δ.cod = G := htgt
  clear_value δ
  obtain ⟨dom, cod, sg, rg, sC, rC⟩ := δ
  simp only at hdom hcod
  subst dom cod
  have hreg := hZ.regC 0
  have hrs : (LL P.sig m).src (rC 0) = N := hZ.ok.regC_src 0
  have hrt : (LL P.sig m).tgt (rC 0) = (show Zigzag (LL P.sig m) from G).reg 0 := hZ.ok.regC_tgt 0
  obtain ⟨-, h2⟩ := degImg hL m _ hreg
  obtain ⟨q', hq', -, hlq'⟩ := h2 q (by rw [hrs]; exact hq)
  have hla' : labD P.sig m N q = some ⟨g, .pos⟩ := hla
  rw [hrs, hrt, hla'] at hlq'
  rw [hrt] at hq'
  have hle' : (PtOps.iter (labLevel P.sig) (m + 1)).le G (.regular 0 :: q') (.regular 0 :: q') :=
    (le_reg_iff (show Zigzag (LL P.sig m) from G) 0 q').mpr ⟨by omega, hq'⟩
  have hl' : labD P.sig (m + 1) G (.regular 0 :: q') = some ⟨g, .pos⟩ := by
    exact (labD_reg' (show Zigzag (LL P.sig m) from G) 0 q').trans hlq'.symm
  rw [← labelAt_eq_labD (m + 1) hG] at hl'
  have := (huniq _ ((mem_points_iff (m + 1) hG _).mpr hle') _ hl' rfl).1
  simp [center_succ] at this

end Diagram.Typing
