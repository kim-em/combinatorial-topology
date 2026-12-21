import Diagram.Theory.Normalize.Relative.RegDual

/-!
# Lawful levels and the zigzag construction

`Level` (K0) imposes no laws.  `Lawful L` collects the category laws of a level,
stated for *valid* and *typed* data (validity is a separate predicate in K0), plus
**rigidity**: mutually inverse valid maps are identities.  Rigidity is HRV's
setting for ℕ-labelled diagrams (in a poset every isomorphism is an identity) and
is the condition `IsoIsEqToHom` of PLAN B4; under it HRV's "isomorphism" tests are
identity tests.

This file proves the structural lemmas on dense zigzags and zigzag maps
(extensionality, composition of `mk` data) and the easy laws of `L.zz`.  The
validity of composites (`comp_ok`) and rigidity of `L.zz` are in
`Diagram.Theory.Normalize.Relative.Category`.
-/

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

/-- The category laws of a level, for valid typed data, and rigidity. -/
structure Lawful (L : Level) : Prop where
  src_id : ∀ a, L.src (L.id a) = a
  tgt_id : ∀ a, L.tgt (L.id a) = a
  id_ok : ∀ a, L.ObjOK a → L.MorOK (L.id a)
  src_ok : ∀ f, L.MorOK f → L.ObjOK (L.src f)
  tgt_ok : ∀ f, L.MorOK f → L.ObjOK (L.tgt f)
  src_comp : ∀ f g, L.tgt f = L.src g → L.src (L.comp f g) = L.src f
  tgt_comp : ∀ f g, L.tgt f = L.src g → L.tgt (L.comp f g) = L.tgt g
  comp_ok : ∀ f g, L.MorOK f → L.MorOK g → L.tgt f = L.src g → L.MorOK (L.comp f g)
  id_comp : ∀ f, L.MorOK f → L.comp (L.id (L.src f)) f = f
  comp_id : ∀ f, L.MorOK f → L.comp f (L.id (L.tgt f)) = f
  assoc : ∀ f g h, L.MorOK f → L.MorOK g → L.MorOK h → L.tgt f = L.src g → L.tgt g = L.src h →
    L.comp (L.comp f g) h = L.comp f (L.comp g h)
  rigid : ∀ f g, L.MorOK f → L.MorOK g → L.tgt f = L.src g → L.tgt g = L.src f →
    L.comp f g = L.id (L.src f) → L.comp g f = L.id (L.src g) → f = L.id (L.src f)

variable {L : Level}

theorem Lawful.id_id (hL : Lawful L) (a : L.Obj) (ha : L.ObjOK a) : L.comp (L.id a) (L.id a) = L.id a := by
  have := hL.id_comp (L.id a) (hL.id_ok a ha)
  rwa [hL.src_id] at this

/-! ## Extensionality -/

theorem Zigzag.ext' {X Y : Zigzag L} (hlen : X.len = Y.len)
    (hreg : ∀ i, X.reg i = Y.reg (Fin.cast (by rw [hlen]) i))
    (hsing : ∀ j, X.sing j = Y.sing (Fin.cast hlen j))
    (hfwd : ∀ j, X.fwd j = Y.fwd (Fin.cast hlen j))
    (hbwd : ∀ j, X.bwd j = Y.bwd (Fin.cast hlen j)) : X = Y := by
  obtain ⟨n, r, s, f, b⟩ := X
  obtain ⟨n', r', s', f', b'⟩ := Y
  obtain rfl : n = n' := hlen
  simp only [Fin.cast_eq_self] at hreg hsing hfwd hbwd
  congr <;> funext i
  exacts [hreg i, hsing i, hfwd i, hbwd i]

theorem ZMap.ext' {f g : ZMap L} (hd : f.dom = g.dom) (hc : f.cod = g.cod)
    (hs : ∀ j, (f.sing j).val = (g.sing (Fin.cast (congrArg Zigzag.len hd) j)).val)
    (hr : ∀ i, (f.reg i).val = (g.reg (Fin.cast (by rw [hc]) i)).val)
    (hsc : ∀ j, f.singC j = g.singC (Fin.cast (congrArg Zigzag.len hd) j))
    (hrc : ∀ i, f.regC i = g.regC (Fin.cast (by rw [hc]) i)) : f = g := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  obtain ⟨d', c', s', r', sc', rc'⟩ := g
  simp only at hd hc
  subst hd hc
  simp only [Fin.cast_eq_self] at hs hr hsc hrc
  congr <;> funext i
  exacts [Fin.ext (hs i), Fin.ext (hr i), hsc i, hrc i]

/-! ## Composition of `mk` data -/

theorem ZMap.comp_mk (X Y Z : Zigzag L) (s : Fin X.len → Fin Y.len) (r : Fin (Y.len + 1) → Fin (X.len + 1))
    (sc : Fin X.len → L.Mor) (rc : Fin (Y.len + 1) → L.Mor)
    (s' : Fin Y.len → Fin Z.len) (r' : Fin (Z.len + 1) → Fin (Y.len + 1))
    (sc' : Fin Y.len → L.Mor) (rc' : Fin (Z.len + 1) → L.Mor) :
    ZMap.comp ⟨X, Y, s, r, sc, rc⟩ ⟨Y, Z, s', r', sc', rc'⟩ =
      ⟨X, Z, fun j => s' (s j), fun i => r (r' i), fun j => L.comp (sc j) (sc' (s j)),
        fun i => L.comp (rc (r' i)) (rc' i)⟩ := by
  simp [ZMap.comp]

theorem ZMap.comp_dom (f g : ZMap L) : (ZMap.comp f g).dom = f.dom := by
  unfold ZMap.comp; split <;> rfl

theorem ZMap.comp_cod (f g : ZMap L) (h : f.cod = g.dom) : (ZMap.comp f g).cod = g.cod := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at h; subst h
  rw [ZMap.comp_mk]

/-- The identity zigzag map as `mk` data. -/
theorem ZMap.id_eq (X : Zigzag L) :
    ZMap.id X = ⟨X, X, fun j => j, fun i => i, fun j => L.id (X.sing j), fun i => L.id (X.reg i)⟩ :=
  rfl

/-! ## Laws of `L.zz` that need no chain argument -/

section Easy

variable (hL : Lawful L)
include hL

theorem fwd_id_eq {X : Zigzag L} (hX : X.OK) (j : Fin X.len) :
    L.comp (X.fwd j) (L.id (X.sing j)) = L.comp (L.id (X.reg j.castSucc)) (X.fwd j) := by
  rw [← hX.fwd_tgt j, hL.comp_id _ (hX.fwd_ok j), ← hX.fwd_src j, hL.id_comp _ (hX.fwd_ok j)]

theorem bwd_id_eq {X : Zigzag L} (hX : X.OK) (j : Fin X.len) :
    L.comp (X.bwd j) (L.id (X.sing j)) = L.comp (L.id (X.reg j.succ)) (X.bwd j) := by
  rw [← hX.bwd_tgt j, hL.comp_id _ (hX.bwd_ok j), ← hX.bwd_src j, hL.id_comp _ (hX.bwd_ok j)]

theorem zz_id_ok (X : Zigzag L) (hX : X.OK) : (ZMap.id X).OK where
  dom_ok := hX
  cod_ok := hX
  mono := fun _ _ h => h
  reg_eq := (regDual_id X.len).symm
  singC_ok _ := hL.id_ok _ (hX.sing_ok _)
  regC_ok _ := hL.id_ok _ (hX.reg_ok _)
  singC_src _ := hL.src_id _
  singC_tgt _ := hL.tgt_id _
  regC_src _ := hL.src_id _
  regC_tgt _ := hL.tgt_id _
  left i j _ h₂ := by
    obtain rfl : j = i := h₂
    exact fwd_id_eq hL hX j
  right i j _ h₂ := by
    obtain rfl : j = i := h₂
    exact bwd_id_eq hL hX j
  inner j j' h₁ h₂ := by
    change j = j' at h₂
    subst h₂; omega
  empty i h := by
    change i.castSucc = i.succ at h
    exact absurd (congrArg Fin.val h) (by simp)

theorem zz_id_comp (f : ZMap L) (hf : f.OK) : ZMap.comp (ZMap.id f.dom) f = f := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  rw [ZMap.id_eq, ZMap.comp_mk]
  congr <;> funext i
  · rw [← hf.singC_src i]; exact hL.id_comp _ (hf.singC_ok i)
  · rw [← hf.regC_src i]; exact hL.id_comp _ (hf.regC_ok i)

theorem zz_comp_id (f : ZMap L) (hf : f.OK) : ZMap.comp f (ZMap.id f.cod) = f := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  rw [ZMap.id_eq, ZMap.comp_mk]
  congr <;> funext i
  · rw [← hf.singC_tgt i]; exact hL.comp_id _ (hf.singC_ok i)
  · rw [← hf.regC_tgt i]; exact hL.comp_id _ (hf.regC_ok i)

theorem zz_assoc (f g h : ZMap L) (hf : f.OK) (hg : g.OK) (hh : h.OK)
    (hfg : f.cod = g.dom) (hgh : g.cod = h.dom) :
    ZMap.comp (ZMap.comp f g) h = ZMap.comp f (ZMap.comp g h) := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  obtain ⟨Z', W, s'', r'', sc'', rc''⟩ := h
  simp only at hfg hgh
  subst hfg hgh
  simp only [ZMap.comp_mk]
  congr <;> funext i
  · apply hL.assoc _ _ _ (hf.singC_ok i) (hg.singC_ok _) (hh.singC_ok _)
    · rw [hf.singC_tgt, hg.singC_src]
    · rw [hg.singC_tgt, hh.singC_src]
  · apply hL.assoc _ _ _ (hf.regC_ok _) (hg.regC_ok _) (hh.regC_ok _)
    · rw [hf.regC_tgt, hg.regC_src]
    · rw [hg.regC_tgt, hh.regC_src]

end Easy

end Diagram.Theory.Normalize.Relative
