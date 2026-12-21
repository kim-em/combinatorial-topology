module

public import Diagram.Typing.DegInv
public import Diagram.Typing.SoundAll

/-!
# Diagram.Typing.Formation — formation rules preserve local typing

PLAN §7 K2: each formation rule of K1 preserves `LocalTyped`.

* **Identity** (`localTypedD_identity`, `localTyped_identity`, `localTyped_cellIdentity`):
  the identity on a typed `m`-diagram is a typed `(m+1)`-diagram. Its points are the points
  of the regular slice, each neighbourhood is the identity on the old one, and normal forms
  commute with identities (`nf_identity`); the reference side lifts by one more identity
  (`refSide_succ`).
* **Composition along the top boundary** (`localTypedD_append`, `localTyped_comp`,
  `localTyped_cellComp`): a composite is typed **iff** both factors are. Dorn's argument
  (`anc.tex:9392`): the minimal neighbourhood of a point lies in one factor. Here that is
  `nbRes_reg`/`nbRes_sing`: the restricted neighbourhood of a point at a regular height is
  read off its slice, and at a singular height off its cospan. A composite shares each slice
  and each cospan with one factor (`zappend`, and `decD_comp` for codes).

Whiskering and attachment are not covered here; see `docs-notes/K2-typing.md` §4.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

theorem nf_identity (n : Nat) (A : (LL sig n).Obj) :
    nf sig (n + 1) ((Zigzag.identity A : (LL sig (n + 1)).Obj)) =
      (Zigzag.identity (nf sig n A) : (LL sig (n + 1)).Obj) := by
  refine zigzag_ext (L := LL sig n) rfl (fun i => ?_) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0)
  rfl


theorem idTo_le (k : Nat) : ∀ (m : Nat) (X : (LL sig k).Obj) {Y : (LL sig m).Obj},
    idTo sig k m X = some Y → k ≤ m
  | 0, X, Y, h => by
    unfold idTo at h; split at h
    · omega
    · cases h
  | m + 1, X, Y, h => by
    unfold idTo at h; split at h
    · omega
    · rcases hm : idTo sig k m X with _ | Z
      · rw [hm] at h; cases h
      · have := idTo_le k m X hm; omega

theorem idTo_succ {k m : Nat} {X : (LL sig k).Obj} {Y : (LL sig m).Obj}
    (h : idTo sig k m X = some Y) :
    idTo sig k (m + 1) X = some ((Zigzag.identity Y : (LL sig (m + 1)).Obj)) := by
  have := idTo_le k m X h
  rw [idTo, dite_eq_right (by omega), h]; rfl

variable {P : CheckedPres}

theorem refSide_succ {m : Nat} {c : Cell0} {G : (LL P.sig m).Obj} (h : refSide P m c = some G) :
    refSide P (m + 1) c = some ((Zigzag.identity G : (LL P.sig (m + 1)).Obj)) := by
  unfold refSide at h ⊢
  rcases hc : coneOf P c.gen with _ | ⟨k, cg⟩
  · rw [hc] at h; cases h
  rw [hc] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
  rcases hd : decD P.sig k cg with _ | G₀
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [Option.bind_some] at h ⊢
  exact idTo_succ h

theorem nbRes_identity {m : Nat} (X : (LL P.sig m).Obj) (q : List Height) :
    nbRes P (m + 1) ((Zigzag.identity X : (LL P.sig (m + 1)).Obj)) (.regular 0 :: q) =
      (nbRes P m X q).map fun N => (Zigzag.identity N : (LL P.sig (m + 1)).Obj) := by
  rw [nbRes_reg' (Zigzag.identity X) ⟨0, by simp [Zigzag.identity]⟩ q]
  unfold resReg nbRes
  show (((NbOps.iter (labLevel P.sig) m).nbhd X q).bind fun e =>
    Option.map Zigzag.identity ((NbOps.iter (labLevel P.sig) m).restrict X e)) = _
  rcases (NbOps.iter (labLevel P.sig) m).nbhd X q with _ | e <;> rfl

/-- **Identity.** The identity on a typed diagram is typed. -/
theorem localTypedD_identity {m : Nat} {X : (LL P.sig m).Obj} (hX : LocalTypedD P m X) :
    LocalTypedD P (m + 1) ((Zigzag.identity X : (LL P.sig (m + 1)).Obj)) := by
  intro p hp
  match p, hp with
  | .regular i :: q, hp =>
    obtain ⟨hi, hq⟩ := (le_reg_iff _ _ _).mp hp
    obtain rfl : i = 0 := by simp [Zigzag.identity] at hi; omega
    obtain ⟨c, hc, hpos, G, hG, N, hN, hnf⟩ := (pointTypedD_iff P m X q).mp (hX q hq)
    refine (pointTypedD_iff P (m + 1) _ _).mpr ⟨c, ?_, hpos, _, refSide_succ hG, Zigzag.identity N, ?_, ?_⟩
    · rw [labD_reg' (Zigzag.identity X) ⟨0, hi⟩]; exact hc
    · rw [nbRes_identity, hN]; rfl
    · rw [nf_identity, nf_identity, hnf]
  | .singular j :: q, hp =>
    obtain ⟨hj, -⟩ := (le_sing_iff _ _ _).mp hp
    simp [Zigzag.identity] at hj


/-! ## Composition along the top boundary -/

/-- Two points at regular heights with the same slice are typed together. -/
theorem pt_reg_eq {n : Nat} {Z W : Zigzag (LL P.sig n)} {i i' : Nat} (hZ : i < Z.len + 1)
    (hW : i' < W.len + 1) (heq : Z.reg ⟨i, hZ⟩ = W.reg ⟨i', hW⟩) (q : List Height) :
    PointTypedD P (n + 1) Z (.regular i :: q) ↔ PointTypedD P (n + 1) W (.regular i' :: q) :=
  pointTypedD_eq P (by rw [labD_reg' Z ⟨i, hZ⟩, labD_reg' W ⟨i', hW⟩, heq])
    (by rw [nbRes_reg' Z ⟨i, hZ⟩, nbRes_reg' W ⟨i', hW⟩, heq])

theorem le_reg_eq {n : Nat} {Z W : Zigzag (LL P.sig n)} {i i' : Nat} (hZ : i < Z.len + 1)
    (hW : i' < W.len + 1) (heq : Z.reg ⟨i, hZ⟩ = W.reg ⟨i', hW⟩) (q : List Height) :
    (PtOps.iter (labLevel P.sig) (n + 1)).le Z (.regular i :: q) (.regular i :: q) ↔
      (PtOps.iter (labLevel P.sig) (n + 1)).le W (.regular i' :: q) (.regular i' :: q) := by
  rw [le_reg_iff, le_reg_iff]
  exact ⟨fun ⟨_, h⟩ => ⟨hW, heq ▸ h⟩, fun ⟨_, h⟩ => ⟨hZ, heq ▸ h⟩⟩

/-- Two points at singular heights with the same cospan are typed together. -/
theorem pt_sing_eq {n : Nat} {Z W : Zigzag (LL P.sig n)} {j j' : Nat} (hZ : j < Z.len)
    (hW : j' < W.len)
    (hr₀ : Z.reg ⟨j, by omega⟩ = W.reg ⟨j', by omega⟩)
    (hs : Z.sing ⟨j, hZ⟩ = W.sing ⟨j', hW⟩)
    (hr₁ : Z.reg ⟨j + 1, by omega⟩ = W.reg ⟨j' + 1, by omega⟩)
    (hf : Z.fwd ⟨j, hZ⟩ = W.fwd ⟨j', hW⟩) (hb : Z.bwd ⟨j, hZ⟩ = W.bwd ⟨j', hW⟩)
    (q : List Height) :
    PointTypedD P (n + 1) Z (.singular j :: q) ↔ PointTypedD P (n + 1) W (.singular j' :: q) :=
  pointTypedD_eq P (by rw [labD_sing' Z ⟨j, hZ⟩, labD_sing' W ⟨j', hW⟩, hs])
    (by rw [nbRes_sing' Z ⟨j, hZ⟩, nbRes_sing' W ⟨j', hW⟩]
        simp only [Fin.castSucc_mk, Fin.succ_mk]
        rw [hr₀, hs, hr₁, hf, hb])

theorem le_sing_eq {n : Nat} {Z W : Zigzag (LL P.sig n)} {j j' : Nat} (hZ : j < Z.len)
    (hW : j' < W.len) (hs : Z.sing ⟨j, hZ⟩ = W.sing ⟨j', hW⟩) (q : List Height) :
    (PtOps.iter (labLevel P.sig) (n + 1)).le Z (.singular j :: q) (.singular j :: q) ↔
      (PtOps.iter (labLevel P.sig) (n + 1)).le W (.singular j' :: q) (.singular j' :: q) := by
  rw [le_sing_iff, le_sing_iff]
  exact ⟨fun ⟨_, h⟩ => ⟨hW, hs ▸ h⟩, fun ⟨_, h⟩ => ⟨hZ, hs ▸ h⟩⟩

variable {L : Level}

/-- The composite of two zigzags along the top boundary: `X` followed by `Y`, glued at the
last regular height of `X` (which should be the first of `Y`). -/
def zappend (X Y : Zigzag L) : Zigzag L where
  len := X.len + Y.len
  reg i := if h : i.val ≤ X.len then X.reg ⟨i, by omega⟩ else Y.reg ⟨i - X.len, by omega⟩
  sing j := if h : j.val < X.len then X.sing ⟨j, h⟩ else Y.sing ⟨j - X.len, by omega⟩
  fwd j := if h : j.val < X.len then X.fwd ⟨j, h⟩ else Y.fwd ⟨j - X.len, by omega⟩
  bwd j := if h : j.val < X.len then X.bwd ⟨j, h⟩ else Y.bwd ⟨j - X.len, by omega⟩

section Append

variable (X Y : Zigzag L)

theorem zappend_regL (i : Nat) (h : i < X.len + 1) :
    (zappend X Y).reg ⟨i, by simp [zappend]; omega⟩ = X.reg ⟨i, h⟩ := by
  simp [zappend, show i ≤ X.len by omega]

theorem zappend_regR (hXY : X.reg (Fin.last _) = Y.reg 0) (i : Nat) (h : i < Y.len + 1) :
    (zappend X Y).reg ⟨X.len + i, by simp [zappend]; omega⟩ = Y.reg ⟨i, h⟩ := by
  by_cases hi : i = 0
  · subst hi; simpa [zappend, Fin.last] using hXY
  · simp [zappend, show ¬ X.len + i ≤ X.len by omega]

theorem zappend_singL (j : Nat) (h : j < X.len) :
    (zappend X Y).sing ⟨j, by simp [zappend]; omega⟩ = X.sing ⟨j, h⟩ ∧
    (zappend X Y).fwd ⟨j, by simp [zappend]; omega⟩ = X.fwd ⟨j, h⟩ ∧
    (zappend X Y).bwd ⟨j, by simp [zappend]; omega⟩ = X.bwd ⟨j, h⟩ := by
  simp [zappend, h]

theorem zappend_singR (j : Nat) (h : j < Y.len) :
    (zappend X Y).sing ⟨X.len + j, by simp [zappend]; omega⟩ = Y.sing ⟨j, h⟩ ∧
    (zappend X Y).fwd ⟨X.len + j, by simp [zappend]; omega⟩ = Y.fwd ⟨j, h⟩ ∧
    (zappend X Y).bwd ⟨X.len + j, by simp [zappend]; omega⟩ = Y.bwd ⟨j, h⟩ := by
  simp [zappend, show ¬ X.len + j < X.len by omega]

end Append

/-- **Composition.** A composite along the top boundary is typed iff both factors are. Every
point lies in one factor, and its restricted neighbourhood is read off one regular slice or
one cospan (`nbRes_reg`, `nbRes_sing`), which the composite shares with that factor. -/
theorem localTypedD_append {n : Nat} {X Y : Zigzag (LL P.sig n)}
    (hXY : X.reg (Fin.last _) = Y.reg 0) :
    LocalTypedD P (n + 1) (zappend X Y) ↔ LocalTypedD P (n + 1) X ∧ LocalTypedD P (n + 1) Y := by
  have hlen : (zappend X Y).len = X.len + Y.len := rfl
  -- the points of `X`
  have rL : ∀ i (h : i < X.len + 1) q,
      (PointTypedD P (n + 1) (zappend X Y) (.regular i :: q) ↔
        PointTypedD P (n + 1) X (.regular i :: q)) ∧
      ((PtOps.iter (labLevel P.sig) (n + 1)).le (zappend X Y) (.regular i :: q) (.regular i :: q) ↔
        (PtOps.iter (labLevel P.sig) (n + 1)).le X (.regular i :: q) (.regular i :: q)) :=
    fun i h q => ⟨pt_reg_eq _ h (zappend_regL X Y i h) q, le_reg_eq _ h (zappend_regL X Y i h) q⟩
  have sL : ∀ j (h : j < X.len) q,
      (PointTypedD P (n + 1) (zappend X Y) (.singular j :: q) ↔
        PointTypedD P (n + 1) X (.singular j :: q)) ∧
      ((PtOps.iter (labLevel P.sig) (n + 1)).le (zappend X Y) (.singular j :: q) (.singular j :: q) ↔
        (PtOps.iter (labLevel P.sig) (n + 1)).le X (.singular j :: q) (.singular j :: q)) := by
    intro j h q
    obtain ⟨hs, hf, hb⟩ := zappend_singL X Y j h
    exact ⟨pt_sing_eq (by omega) h (zappend_regL X Y j (by omega)) hs
      (zappend_regL X Y (j + 1) (by omega)) hf hb q, le_sing_eq _ h hs q⟩
  -- the points of `Y`
  have rR : ∀ i (h : i < Y.len + 1) q,
      (PointTypedD P (n + 1) (zappend X Y) (.regular (X.len + i) :: q) ↔
        PointTypedD P (n + 1) Y (.regular i :: q)) ∧
      ((PtOps.iter (labLevel P.sig) (n + 1)).le (zappend X Y) (.regular (X.len + i) :: q)
          (.regular (X.len + i) :: q) ↔
        (PtOps.iter (labLevel P.sig) (n + 1)).le Y (.regular i :: q) (.regular i :: q)) :=
    fun i h q => ⟨pt_reg_eq (by omega) h (zappend_regR X Y hXY i h) q,
      le_reg_eq (by omega) h (zappend_regR X Y hXY i h) q⟩
  have sR : ∀ j (h : j < Y.len) q,
      (PointTypedD P (n + 1) (zappend X Y) (.singular (X.len + j) :: q) ↔
        PointTypedD P (n + 1) Y (.singular j :: q)) ∧
      ((PtOps.iter (labLevel P.sig) (n + 1)).le (zappend X Y) (.singular (X.len + j) :: q)
          (.singular (X.len + j) :: q) ↔
        (PtOps.iter (labLevel P.sig) (n + 1)).le Y (.singular j :: q) (.singular j :: q)) := by
    intro j h q
    obtain ⟨hs, hf, hb⟩ := zappend_singR X Y j h
    exact ⟨pt_sing_eq (by omega) h (zappend_regR X Y hXY j (by omega)) hs
      (by rw [← zappend_regR X Y hXY (j + 1) (by omega)]; rfl) hf hb q, le_sing_eq (by omega) h hs q⟩
  constructor
  · intro hZ
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · match p, hp with
      | .regular i :: q, hp =>
        have hi := ((le_reg_iff _ _ _).mp hp).1
        exact (rL i hi q).1.mp (hZ _ ((rL i hi q).2.mpr hp))
      | .singular j :: q, hp =>
        have hj := ((le_sing_iff _ _ _).mp hp).1
        exact (sL j hj q).1.mp (hZ _ ((sL j hj q).2.mpr hp))
    · match p, hp with
      | .regular i :: q, hp =>
        have hi := ((le_reg_iff _ _ _).mp hp).1
        exact (rR i hi q).1.mp (hZ _ ((rR i hi q).2.mpr hp))
      | .singular j :: q, hp =>
        have hj := ((le_sing_iff _ _ _).mp hp).1
        exact (sR j hj q).1.mp (hZ _ ((sR j hj q).2.mpr hp))
  · rintro ⟨hX, hY⟩ p hp
    match p, hp with
    | .regular i :: q, hp =>
      have hi := ((le_reg_iff _ _ _).mp hp).1
      by_cases h : i ≤ X.len
      · exact (rL i (by omega) q).1.mpr (hX _ ((rL i (by omega) q).2.mp hp))
      · obtain ⟨k, rfl⟩ : ∃ k, i = X.len + k := ⟨i - X.len, by omega⟩
        exact (rR k (by omega) q).1.mpr (hY _ ((rR k (by omega) q).2.mp hp))
    | .singular j :: q, hp =>
      have hj := ((le_sing_iff _ _ _).mp hp).1
      by_cases h : j < X.len
      · exact (sL j h q).1.mpr (hX _ ((sL j h q).2.mp hp))
      · obtain ⟨k, rfl⟩ : ∃ k, j = X.len + k := ⟨j - X.len, by omega⟩
        exact (sR k (by omega) q).1.mpr (hY _ ((sR k (by omega) q).2.mp hp))


/-! ## Codes -/

section Lift

variable {D R : Type} [Inhabited D] (o : LevelOps D R) {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

theorem slicesAux_append {r r' : D} {a b : List (Cospan R)} {sla slb : List D}
    (ha : slicesAux o r a = .ok sla) (hl : sla.getLast? = some r')
    (hb : slicesAux o r' b = .ok slb) : slicesAux o r (a ++ b) = .ok (sla ++ slb.tail) := by
  induction a generalizing r sla with
  | nil =>
    simp only [slicesAux, Except.ok.injEq] at ha; subst ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
    have hh := slicesAux_head hb
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (slicesAux_ne_nil o hb)
    simp only [List.getD_cons_zero] at hh; subst hh
    simpa using hb
  | cons c a ih =>
    simp only [slicesAux] at ha
    obtain ⟨s, hs, ha⟩ := bind_ok.mp ha
    obtain ⟨r₁, hr₁, ha⟩ := bind_ok.mp ha
    obtain ⟨tl, htl, ha⟩ := bind_ok.mp ha
    simp only [pure, Except.pure, Except.ok.injEq] at ha; subst ha
    have hne := slicesAux_ne_nil o htl
    have hl' : tl.getLast? = some r' := by
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
      simpa [List.getLast?_cons_cons] using hl
    simp [slicesAux, hs, hr₁, ih htl hl', bind, Except.bind, pure, Except.pure]

/-- The converse of `decZ_some`: a zigzag that matches the slices is the decoding. -/
theorem decZ_eq {d : DiagN D R} {sl : List D} (hsl : slicesAux o d.source d.cospans = .ok sl)
    (X : Zigzag L) (hk : X.len = d.cospans.length)
    (hreg : ∀ i : Fin (X.len + 1), dO (sl.getD (2 * i.val) default) = some (X.reg i))
    (hsing : ∀ j : Fin X.len, dO (sl.getD (2 * j.val + 1) default) = some (X.sing j))
    (hfwd : ∀ j : Fin X.len, dM (sl.getD (2 * j.val) default)
      (d.cospans[j.val]'(hk ▸ j.isLt)).fwd = some (X.fwd j))
    (hbwd : ∀ j : Fin X.len, dM (sl.getD (2 * (j.val + 1)) default)
      (d.cospans[j.val]'(hk ▸ j.isLt)).bwd = some (X.bwd j)) :
    decZ o L dO dM d = some X := by
  obtain ⟨len, reg, sing, fwd, bwd⟩ := X
  dsimp only at hk hreg hsing hfwd hbwd
  subst hk
  unfold decZ
  rw [hsl]
  have h3 : optFn (fun j : Fin d.cospans.length =>
      dM (sl.getD (2 * j.val) default) d.cospans[j].fwd) = some fwd := optFn_eq_some.mpr hfwd
  have h4 : optFn (fun j : Fin d.cospans.length =>
      dM (sl.getD (2 * (j.val + 1)) default) d.cospans[j].bwd) = some bwd := optFn_eq_some.mpr hbwd
  simp only [optFn_eq_some.mpr hreg, optFn_eq_some.mpr hsing, h3, h4]
  rfl

end Lift

theorem getD_append_tail {α : Type} [Inhabited α] (la lb : List α) (i : Nat) :
    (la ++ lb.tail).getD i default =
      if i < la.length then la.getD i default else lb.getD (i - la.length + 1) default := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_tail]

/-- The identity code decodes to the identity zigzag. -/
theorem decD_identity {n : Nat} {d : Diag n} {X : (LL sig n).Obj} (hd : decD sig n d = some X) :
    decD sig (n + 1) (Diag.identity d) = some (Zigzag.identity X : (LL sig (n + 1)).Obj) := by
  let _ := Diagram.Internal.instInhabitedDiag n
  refine decZ_eq (ops sig n) (d := (show DiagN (Diag n) (Rew n) from Diag.identity d)) (sl := [d])
    rfl _ rfl (fun i => ?_) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = 0 := by simp [Zigzag.identity] at hi; omega
  exact hd

/-- The composite of two codes decodes to the composite of the decodings. -/
theorem decD_comp {n : Nat} {d e : Diag (n + 1)} {X Y : Zigzag (LL sig n)}
    (hd : decD sig (n + 1) d = some X) (he : decD sig (n + 1) e = some Y)
    (hde : d.tgt sig = .ok e.src) :
    decD sig (n + 1) (Diag.comp d e) = some (zappend X Y) ∧ X.reg (Fin.last _) = Y.reg 0 := by
  let _ := Diagram.Internal.instInhabitedDiag n
  obtain ⟨sla, hsla, hka, raX, saX, faX, baX⟩ := decZ_some (o := ops sig n) (L := LL sig n)
    (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) hd
  obtain ⟨slb, hslb, hkb, rbY, sbY, fbY, bbY⟩ := decZ_some (o := ops sig n) (L := LL sig n)
    (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from e)) he
  have hlast : sla.getLast? = some e.src := by
    have h1 := slicesAux_getLast (ops sig n) (show DiagN (Diag n) (Rew n) from d).source
      (show DiagN (Diag n) (Rew n) from d).cospans
    rw [Diag.tgt_eq_walkEnd] at hde
    rw [hsla] at h1
    change _ = (walkEnd (ops sig n) d.src d.cospans).map some at h1
    rw [hde] at h1
    simpa [Except.map] using h1
  have hla : sla.length = 2 * X.len + 1 := by
    rw [(slicesAux_spec hsla).1, hka]
  have hj : sla.getD (2 * X.len) default = slb.getD 0 default := by
    rw [slicesAux_head hslb]
    rw [List.getLast?_eq_getElem?, hla] at hlast
    simp only [Nat.add_sub_cancel] at hlast
    rw [List.getD_eq_getElem?_getD, hlast]; rfl
  have hsl := slicesAux_append (ops sig n) hsla hlast hslb
  have gL : ∀ i, i < 2 * X.len + 1 → (sla ++ slb.tail).getD i default = sla.getD i default :=
    fun i h => by rw [getD_append_tail, ite_eq_left (by omega)]
  have gR : ∀ i, X.len ≤ i → (sla ++ slb.tail).getD (2 * i) default =
      slb.getD (2 * (i - X.len)) default := fun i h => by
    rw [getD_append_tail]
    split
    · obtain rfl : i = X.len := by omega
      rw [hj, Nat.sub_self]
    · congr 1; omega
  have gR' : ∀ j, X.len ≤ j → (sla ++ slb.tail).getD (2 * j + 1) default =
      slb.getD (2 * (j - X.len) + 1) default := fun j h => by
    rw [getD_append_tail, ite_eq_right (by omega)]; congr 1; omega
  have hjoin : X.reg (Fin.last _) = Y.reg 0 := by
    have h1 := raX (Fin.last _)
    have h2 := rbY 0
    simp only [Fin.val_last, Fin.val_zero, Nat.mul_zero] at h1 h2
    rw [hj] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hcs : (show DiagN (Diag n) (Rew n) from Diag.comp d e).cospans = d.cospans ++ e.cospans := rfl
  refine ⟨decZ_eq (ops sig n) (d := (show DiagN (Diag n) (Rew n) from Diag.comp d e)) hsl
    (zappend X Y) (by rw [hcs]; simp [zappend, hka, hkb]) (fun i => ?_) (fun j => ?_)
    (fun j => ?_) (fun j => ?_), hjoin⟩
  · obtain ⟨i, hi⟩ := i
    simp only [zappend] at hi ⊢
    by_cases h : i ≤ X.len
    · rw [gL _ (by omega)]
      simp only [h, ↓reduceDIte]
      exact raX ⟨i, by omega⟩
    · rw [gR _ (by omega)]
      simp only [h, ↓reduceDIte]
      exact rbY ⟨i - X.len, _⟩
  · obtain ⟨j, hj'⟩ := j
    simp only [zappend] at hj' ⊢
    by_cases h : j < X.len
    · rw [gL _ (by omega)]
      simp only [h, ↓reduceDIte]
      exact saX ⟨j, h⟩
    · rw [gR' _ (by omega)]
      simp only [h, ↓reduceDIte]
      exact sbY ⟨j - X.len, _⟩
  · obtain ⟨j, hj'⟩ := j
    simp only [zappend] at hj'
    simp only [hcs]
    by_cases h : j < X.len
    · rw [gL _ (by omega)]
      simp only [zappend, h, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [← hka]; exact h)]
      exact faX ⟨j, h⟩
    · rw [gR _ (by omega)]
      simp only [zappend, h, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [← hka]; omega)]
      have := fbY ⟨j - X.len, by omega⟩
      simp only [← hka] at this ⊢
      exact this
  · obtain ⟨j, hj'⟩ := j
    simp only [zappend] at hj'
    simp only [hcs]
    by_cases h : j < X.len
    · rw [gL _ (by omega)]
      simp only [zappend, h, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [← hka]; exact h)]
      exact baX ⟨j, h⟩
    · rw [show 2 * (j + 1) = 2 * (j + 1) from rfl, gR _ (by omega)]
      simp only [zappend, h, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [← hka]; omega)]
      have := bbY ⟨j - X.len, by omega⟩
      simp only [← hka, show j + 1 - X.len = j - X.len + 1 by omega] at this ⊢
      exact this

/-- **Identity, for codes.** -/
theorem localTyped_identity {m : Nat} {d : Diag m} {X : (LL P.sig m).Obj}
    (hd : decD P.sig m d = some X) (h : LocalTyped P m d) :
    LocalTyped P (m + 1) (Diag.identity d) := by
  rw [localTyped_iff_D P _ (decD_identity hd)]
  exact localTypedD_identity ((localTyped_iff_D P _ hd).mp h)

/-- **Composition, for codes.** If `d` and `e` decode and `tgt d = src e`, the composite is
typed iff both are. -/
theorem localTyped_comp {n : Nat} {d e : Diag (n + 1)} {X Y : Zigzag (LL P.sig n)}
    (hd : decD P.sig (n + 1) d = some X) (he : decD P.sig (n + 1) e = some Y)
    (hde : d.tgt P.sig = .ok e.src) :
    LocalTyped P (n + 1) (Diag.comp d e) ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) e := by
  obtain ⟨hc, hj⟩ := decD_comp hd he hde
  rw [localTyped_iff_D P _ hc, localTyped_iff_D P _ hd, localTyped_iff_D P _ he]
  exact localTypedD_append hj


/-! ## Checked cells -/

theorem decD_of_ok (hL : LabelLawful P.sig) {n : Nat} {d : Diag n}
    (h : isOk (d.check P.sig) = true) : ∃ X, decD P.sig n d = some X :=
  let ⟨X, hX, _⟩ := decD_sound hL n ((isOk_unit_iff _).mp h)
  ⟨X, hX⟩

/-- **Identity cells.** The identity on a typed diagram is typed. -/
theorem localTyped_cellIdentity (hL : LabelLawful P.sig) {n : Nat} (d : IDiag P n)
    (h : LocalTyped P n d.code) : LocalTyped P (n + 1) (Cell.identity d).code :=
  let ⟨_, hX⟩ := decD_of_ok hL d.ok
  localTyped_identity hX h

/-- **Composite cells.** A composite cell is typed iff both factors are. -/
theorem localTyped_cellComp (hL : LabelLawful P.sig) {n : Nat} {a b c : Diag n}
    (x : Cell P (n + 1) a b) (y : Cell P (n + 1) b c) :
    LocalTyped P (n + 1) (Cell.comp x y).code ↔
      LocalTyped P (n + 1) x.code ∧ LocalTyped P (n + 1) y.code := by
  obtain ⟨X, hX⟩ := decD_of_ok hL x.ok
  obtain ⟨Y, hY⟩ := decD_of_ok hL y.ok
  have hx := x.bdry
  have hy := y.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  exact localTyped_comp hX hY (by rw [hx.2, hy.1])

end Diagram.Typing
