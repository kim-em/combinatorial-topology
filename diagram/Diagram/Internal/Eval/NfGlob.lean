module

public import Diagram.Internal.Eval.Encode2
public import Diagram.Internal.Eval.Normal
public import Diagram.Theory.Normalize.Relative.Glob

/-!
# Diagram.Internal.Eval.NfGlob — the legs of a normal form are globular (PLAN §7.1 K1, §7.2 N4)

HRV's normalisation-invariant (`GlobInv.iter`, `Theory/Normalize/Relative/Glob.lean`) holds for
the label level (`labGlob_inv`): the normal form of a globular diagram is globular (`nf_glob`).
A decoded 2-code is globular, because decoded legs have identity regular components
(`glob_of_decD`). So the legs of the normal form of a decoded 2-code are globular maps
(`nf_legsGlobular`), and the normal form is valid (`nf_objOK`). This is the hypothesis of the
round trip `decD_enc2`: the normal form is the decoding of its encoding (`decD_enc2_nf`). With
K2's `localTyped_iff_nf`, the encoded normal form of a checked code is locally typed exactly when
the code is (`enc2_nf_spec`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable {sig : Signature}

/-- HRV's globularity predicates on the label level, in every dimension. -/
def labGlob (sig : Signature) (n : ℕ) : GlobPreds (LL sig n) :=
  (GlobPreds.base (labLevel sig)).iter (labOps sig) n

theorem labGlob_inv (hL : LabelLawful sig) (n : ℕ) :
    GlobInv ((labOps sig).iter n) (labGlob sig n) :=
  GlobInv.iter (lawful_labLevel hL) (labOps_correct hL 0) (labOps_units hL 0) (GlobInv.base _) n

/-- **The normal form of a globular diagram is globular** (HRV Proposition
`normalisation-globular`, label level). -/
theorem nf_glob (hL : LabelLawful sig) {n : ℕ} {T : (LL sig n).Obj} (hT : (LL sig n).ObjOK T)
    (hTG : (labGlob sig n).GObj T) : (labGlob sig n).GObj (nf sig n T) :=
  ((labGlob_inv hL n).inv T [] hT (fun _ hf => by cases hf) hTG (fun _ hf => by cases hf)).1

/-- The normal form of a valid diagram is valid. -/
theorem nf_objOK (hL : LabelLawful sig) {n : ℕ} {T : (LL sig n).Obj} (hT : (LL sig n).ObjOK T) :
    (LL sig n).ObjOK (nf sig n T) := by
  have hO := labOps_correct hL n
  have hS : SinkOK (LL sig n) T [] := fun _ hf => by cases hf
  have hd := hO.deg_ok _ (hO.norm_deg T [] hT hS)
  cases n with
  | zero =>
    have := ((lawful_labLevel hL).iter 0).src_ok _ hd
    exact this
  | succ n => exact hd.dom_ok

/-- Globular 2-diagrams have globular legs. -/
theorem legsGlobular_of_glob (hL : LabelLawful sig) {X : Zigzag (LL sig 1)} (hX : X.OK)
    (hG : (labGlob sig 2).GObj X) : LegsGlobular X := by
  intro j
  obtain ⟨-, h⟩ := hG
  obtain ⟨-, hf, hb⟩ := h j
  exact ⟨(regC_id_iff_globular (lawful_labLevel hL) (hX.fwd_ok j)).mp hf.1,
    (regC_id_iff_globular (lawful_labLevel hL) (hX.bwd_ok j)).mp hb.1⟩

/-- Decoded 1-rewrites have identity regular components. -/
theorem glob_of_decR {d : Diag 1} {r : Rew 1} {F : ZMap (labLevel sig)}
    (h : decR sig 1 d r = some F) : (labGlob sig 1).GMor F := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hC⟩ := decZM_some (o := ops sig 0) (L := LL sig 0)
    (dO := (dec sig 0).1) (dM := (dec sig 0).2) (d := (show DiagN Cell0 Rew0 from d)) h
  refine ⟨fun i => ?_, fun _ => trivial⟩
  show F.regC i = (labLevel sig).id ((labLevel sig).src (F.regC i))
  rw [hC i]
  rfl

/-- **A decoded 2-code is globular.** -/
theorem glob_of_decD {d : Diag 2} {X : Zigzag (LL sig 1)} (h : decD sig 2 d = some X) :
    (labGlob sig 2).GObj X := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  obtain ⟨sl, -, hk, -, -, hfwd, hbwd⟩ := decZ_some (o := ops sig 1) (L := LL sig 1)
    (dO := (dec sig 1).1) (dM := (dec sig 1).2) (d := (show DiagN (Diag 1) (Rew 1) from d)) h
  refine ⟨fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, trivial⟩⟩,
    fun j => ⟨⟨fun _ => trivial, fun _ => ⟨trivial, trivial, trivial⟩⟩, glob_of_decR (hfwd j),
      glob_of_decR (hbwd j)⟩⟩

/-- **The legs of the normal form of a decoded 2-code are globular.** -/
theorem nf_legsGlobular (hL : LabelLawful sig) {d : Diag 2} {X : Zigzag (LL sig 1)}
    (h : decD sig 2 d = some X) (hX : X.OK) : LegsGlobular (nf sig 2 X) :=
  legsGlobular_of_glob hL (nf_objOK hL (n := 2) hX) (nf_glob hL (n := 2) hX (glob_of_decD h))

/-- **The normal form of a decoded 2-code is the decoding of its encoding.** -/
theorem decD_enc2_nf (hL : LabelLawful sig) {d : Diag 2} {X : Zigzag (LL sig 1)}
    (h : decD sig 2 d = some X) (hX : X.OK) : decD sig 2 (enc2 (nf sig 2 X)) = some (nf sig 2 X) :=
  decD_enc2 (nf_objOK hL (n := 2) hX) (nf_legsGlobular hL h hX)

/-- **The encoded normal form of a checked 2-code** decodes to the normal form, and it is locally
typed exactly when the code is (K2's `localTyped_iff_nf`). -/
theorem enc2_nf_spec {P : CheckedPres} (hL : LabelLawful P.sig) {d : Diag 2}
    (hd : d.check P.sig = .ok ()) :
    ∃ X, decD P.sig 2 d = some X ∧ decD P.sig 2 (enc2 (nf P.sig 2 X)) = some (nf P.sig 2 X) ∧
      (LocalTyped P 2 d ↔ LocalTyped P 2 (enc2 (nf P.sig 2 X))) := by
  obtain ⟨X, hX, hok⟩ := decD_sound hL 2 hd
  have he := decD_enc2_nf hL hX hok
  exact ⟨X, hX, he, localTyped_iff_nf P hL 2 hd hX he⟩

end Diagram.Internal.Eval
