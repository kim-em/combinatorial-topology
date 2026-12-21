module

public import Diagram.Typing.Nbhd
public import Diagram.Theory.Normalize.Relative.RegDual

/-!
# Diagram.Typing.NbhdOrder — the order on points of a dense diagram

Dorn's poset `𝒢ⁿ(A)` of points of a dense `n`-diagram (`anc.tex:5780–5990`, note 06 §2.6),
stated independently of the neighbourhood code in `Diagram.Typing.Nbhd`.  A point is a
coordinate vector of heights, outermost first.  Everything is built levelwise (`PtOps`):

* `le X q p`: `q → p` in `𝒢ⁿ(X)`.  At a successor level, `(h, q) → (h', p)` when `h = h'` and
  `q → p` in the slice, or `h = rⱼ`, `h' = sⱼ` (or `h = rⱼ₊₁`) and the leg `fwd j` (or `bwd j`)
  relates `q` to `p`.
* `rel f q p`: the edge relation of the realisation of a map `f` (Dorn's `R(f)`, at every
  depth): the image of the domain point `q` lies below the codomain point `p`.  A singular
  height goes to its image along `singC`; a regular height hit by a regular height of the
  codomain goes there along `regC`; a regular height in the closure of the fibre over a
  singular height `t` goes to `t` along any of the four two-step paths through an adjacent
  singular height of the domain (`fwd ≫ singC`, `bwd ≫ singC`) or an adjacent regular height
  of the codomain (`regC ≫ fwd`, `regC ≫ bwd`).  No composite morphism is formed.
* `good X e`: the embedding `e` is a well-formed window tree whose regular fibres are the
  preimages, along the legs, of the adjacent singular fibres (the images of minimal
  neighbourhoods and of their pullbacks have this form).

`inImg q e`: `q` is in the image of the embedding tree `e` (read off the tree alone).

Main results (for valid maps, at every level; `PtBnd.zz`):
* `D`, `U`: `rel f` is closed downwards in the domain and upwards in the codomain;
* `F`: **functoriality of the realisation**, `rel (f ≫ g) = rel f ∘ rel g` (Dorn's
  `lem:order_realisation_functorial`, `anc.tex:2759`, in every depth).  The proof walks along
  empty fibres (Dorn's edge induction).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

/-- `q` lies in the image of the embedding tree `e`. -/
def inImg : List Height → Emb → Prop
  | [], .pt => True
  | h :: q, .win lo _ ss => 2 * lo ≤ h.toNat ∧ ∃ e, ss[h.toNat - 2 * lo]? = some e ∧ inImg q e
  | _, _ => False

/-- The preimage of a set of points under a relation. -/
def Pre (R : List Height → List Height → Prop) (U : List Height → Prop) (a : List Height) : Prop :=
  ∃ c, U c ∧ R a c

/-- Order, realisation relations and good embeddings, one level. -/
structure PtOps (L : Level) where
  le : L.Obj → List Height → List Height → Prop
  rel : L.Mor → List Height → List Height → Prop
  good : L.Obj → Emb → Prop

/-- Level zero: one point. -/
def PtOps.base (L : Level) : PtOps L where
  le _ a b := a = [] ∧ b = []
  rel _ a b := a = [] ∧ b = []
  good _ e := e = .pt

variable {L : Level} (P : PtOps L)

/-- The order on points of a zigzag. -/
def leZ (X : Zigzag L) : List Height → List Height → Prop
  | .regular i :: a, .regular i' :: b => i = i' ∧ ∃ h : i < X.len + 1, P.le (X.reg ⟨i, h⟩) a b
  | .singular j :: a, .singular j' :: b => j = j' ∧ ∃ h : j < X.len, P.le (X.sing ⟨j, h⟩) a b
  | .regular i :: a, .singular j :: b => ∃ h : j < X.len,
      (i = j ∧ P.rel (X.fwd ⟨j, h⟩) a b) ∨ (i = j + 1 ∧ P.rel (X.bwd ⟨j, h⟩) a b)
  | _, _ => False

/-- The four paths from a regular height `i` of the domain to a singular height `t` of the
codomain. -/
def relRS (f : ZMap L) (i t : Nat) (ht : t < f.cod.len) (a c : List Height) : Prop :=
  (∃ hi : i < f.dom.len, (f.sing ⟨i, hi⟩).val = t ∧
      ∃ b, P.rel (f.dom.fwd ⟨i, hi⟩) a b ∧ P.rel (f.singC ⟨i, hi⟩) b c) ∨
  (∃ j, ∃ hj : j < f.dom.len, i = j + 1 ∧ (f.sing ⟨j, hj⟩).val = t ∧
      ∃ b, P.rel (f.dom.bwd ⟨j, hj⟩) a b ∧ P.rel (f.singC ⟨j, hj⟩) b c) ∨
  ((f.reg (Fin.castSucc ⟨t, ht⟩)).val = i ∧
      ∃ b, P.rel (f.regC (Fin.castSucc ⟨t, ht⟩)) a b ∧ P.rel (f.cod.fwd ⟨t, ht⟩) b c) ∨
  ((f.reg (Fin.succ ⟨t, ht⟩)).val = i ∧
      ∃ b, P.rel (f.regC (Fin.succ ⟨t, ht⟩)) a b ∧ P.rel (f.cod.bwd ⟨t, ht⟩) b c)

/-- The realisation relation of a zigzag map. -/
def relZ (f : ZMap L) : List Height → List Height → Prop
  | .singular j :: a, .singular t :: c =>
      ∃ h : j < f.dom.len, (f.sing ⟨j, h⟩).val = t ∧ P.rel (f.singC ⟨j, h⟩) a c
  | .regular i :: a, .regular k :: c =>
      ∃ h : k < f.cod.len + 1, (f.reg ⟨k, h⟩).val = i ∧ P.rel (f.regC ⟨k, h⟩) a c
  | .regular i :: a, .singular t :: c => ∃ ht : t < f.cod.len, relRS P f i t ht a c
  | _, _ => False

/-- Good embeddings of a zigzag. -/
def goodZ (X : Zigzag L) : Emb → Prop
  | .pt => False
  | .win lo hi ss => lo ≤ hi ∧ hi ≤ X.len ∧ ss.length = 2 * (hi - lo) + 1 ∧
    (∀ i e, ss[2 * i]? = some e → ∀ h : lo + i < X.len + 1, P.good (X.reg ⟨lo + i, h⟩) e) ∧
    (∀ j e, ss[2 * j + 1]? = some e → ∀ h : lo + j < X.len, P.good (X.sing ⟨lo + j, h⟩) e ∧
      (∀ e₀, ss[2 * j]? = some e₀ →
        ∀ a, inImg a e₀ ↔ Pre (P.rel (X.fwd ⟨lo + j, h⟩)) (inImg · e) a) ∧
      (∀ e₁, ss[2 * j + 2]? = some e₁ →
        ∀ a, inImg a e₁ ↔ Pre (P.rel (X.bwd ⟨lo + j, h⟩)) (inImg · e) a))

/-- The operations one level up. -/
def PtOps.zz : PtOps L.zz where
  le := leZ P
  rel := relZ P
  good := goodZ P

/-- The operations in every dimension. -/
def PtOps.iter (L : Level) : (n : Nat) → PtOps (L.iter n)
  | 0 => PtOps.base L
  | n + 1 => (PtOps.iter L n).zz

/-! ## Order-theoretic facts, one level up -/

/-- The order facts of one level. -/
structure PtBnd : Prop where
  D : ∀ f a a' c, L.MorOK f → P.le (L.src f) a' a → P.rel f a c → P.rel f a' c
  U : ∀ f a c c', L.MorOK f → P.rel f a c → P.le (L.tgt f) c c' → P.rel f a c'
  F : ∀ A B, L.MorOK A → L.MorOK B → L.tgt A = L.src B →
    ∀ a c, P.rel (L.comp A B) a c ↔ ∃ b, P.rel A a b ∧ P.rel B b c
  T : ∀ X a b c, L.ObjOK X → P.le X a b → P.le X b c → P.le X a c

theorem PtBnd.base (L : Level) : PtBnd (PtOps.base L) where
  D _ _ _ _ _ h1 h2 := ⟨h1.1, h2.2⟩
  U _ _ _ _ _ h1 h2 := ⟨h1.1, h2.2⟩
  F _ _ _ _ _ _ _ := ⟨fun h => ⟨[], ⟨h.1, rfl⟩, ⟨rfl, h.2⟩⟩, fun ⟨_, h1, h2⟩ => ⟨h1.1, h2.2⟩⟩
  T _ _ _ _ _ h1 h2 := ⟨h1.1, h2.2⟩

/-! ## One level up -/

section ZZ

variable {P} (hP : PtBnd P)
include hP

omit hP in
theorem lt_reg_iff {f : ZMap L} (hf : f.OK) (k : Fin f.dom.len) (i : Fin (f.cod.len + 1)) :
    k.val < (f.reg i).val ↔ (f.sing k).val < i.val := by
  rw [hf.reg_eq]; exact lt_regDual_iff hf.mono k i

omit hP in
theorem reg_mono {f : ZMap L} (hf : f.OK) {i i' : Fin (f.cod.len + 1)} (h : i ≤ i') :
    (f.reg i).val ≤ (f.reg i').val := by
  rw [hf.reg_eq]; exact regDual_mono f.sing h

/-- Two-step paths with equal composites relate the same points. -/
theorem rel2_iff {A B A' B' : L.Mor} (hA : L.MorOK A) (hB : L.MorOK B) (hA' : L.MorOK A')
    (hB' : L.MorOK B') (hAB : L.tgt A = L.src B) (hAB' : L.tgt A' = L.src B')
    (he : L.comp A B = L.comp A' B') (a c : List Height) :
    (∃ b, P.rel A a b ∧ P.rel B b c) ↔ (∃ b, P.rel A' a b ∧ P.rel B' b c) := by
  rw [← hP.F A B hA hB hAB, ← hP.F A' B' hA' hB' hAB', he]

/-! ### Path independence -/

section PI

variable {f : ZMap L} (hf : f.OK) {i t : Nat} (ht : t < f.cod.len) {a c : List Height}
include hf

/-- Through the regular height of the codomain below `t`. -/
theorem relRS_c (hi : (f.reg (Fin.castSucc ⟨t, ht⟩)).val = i) :
    relRS P f i t ht a c ↔
      ∃ b, P.rel (f.regC (Fin.castSucc ⟨t, ht⟩)) a b ∧ P.rel (f.cod.fwd ⟨t, ht⟩) b c := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inl ⟨hi, h⟩))⟩
  rcases h with ⟨hi', hs, h⟩ | ⟨j, hj, rfl, hs, h⟩ | ⟨_, h⟩ | ⟨hs, h⟩
  · have e := hf.left ⟨t, ht⟩ ⟨i, hi'⟩ (Fin.ext (by simpa using hi)) (Fin.ext hs)
    exact (rel2_iff hP (hf.dom_ok.fwd_ok _) (hf.singC_ok _) (hf.regC_ok _) (hf.cod_ok.fwd_ok _)
      (by rw [hf.dom_ok.fwd_tgt, hf.singC_src]) (by rw [hf.regC_tgt, hf.cod_ok.fwd_src]) e a c).1 h
  · have h1 := lt_reg_iff hf ⟨j, hj⟩ (Fin.castSucc ⟨t, ht⟩)
    simp only [Fin.val_castSucc] at h1; omega
  · exact h
  · have e := hf.empty ⟨t, ht⟩ (Fin.ext (by omega))
    exact (rel2_iff hP (hf.regC_ok _) (hf.cod_ok.bwd_ok _) (hf.regC_ok _) (hf.cod_ok.fwd_ok _)
      (by rw [hf.regC_tgt, hf.cod_ok.bwd_src]) (by rw [hf.regC_tgt, hf.cod_ok.fwd_src])
      e.symm a c).1 h

/-- Through the regular height of the codomain above `t`. -/
theorem relRS_d (hi : (f.reg (Fin.succ ⟨t, ht⟩)).val = i) :
    relRS P f i t ht a c ↔
      ∃ b, P.rel (f.regC (Fin.succ ⟨t, ht⟩)) a b ∧ P.rel (f.cod.bwd ⟨t, ht⟩) b c := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr ⟨hi, h⟩))⟩
  rcases h with ⟨hi', hs, h⟩ | ⟨j, hj, rfl, hs, h⟩ | ⟨hs, h⟩ | ⟨_, h⟩
  · have h1 := lt_reg_iff hf ⟨i, hi'⟩ (Fin.succ ⟨t, ht⟩)
    simp only [Fin.val_succ] at h1; omega
  · have e := hf.right ⟨t, ht⟩ ⟨j, hj⟩ (Fin.ext (by simpa using hi)) (Fin.ext hs)
    exact (rel2_iff hP (hf.dom_ok.bwd_ok _) (hf.singC_ok _) (hf.regC_ok _) (hf.cod_ok.bwd_ok _)
      (by rw [hf.dom_ok.bwd_tgt, hf.singC_src]) (by rw [hf.regC_tgt, hf.cod_ok.bwd_src]) e a c).1 h
  · have e := hf.empty ⟨t, ht⟩ (Fin.ext (by omega))
    exact (rel2_iff hP (hf.regC_ok _) (hf.cod_ok.fwd_ok _) (hf.regC_ok _) (hf.cod_ok.bwd_ok _)
      (by rw [hf.regC_tgt, hf.cod_ok.fwd_src]) (by rw [hf.regC_tgt, hf.cod_ok.bwd_src])
      e a c).1 h
  · exact h

/-- Through the singular height of the domain above `i`. -/
theorem relRS_a (hi : i < f.dom.len) (hs : (f.sing ⟨i, hi⟩).val = t) :
    relRS P f i t ht a c ↔
      ∃ b, P.rel (f.dom.fwd ⟨i, hi⟩) a b ∧ P.rel (f.singC ⟨i, hi⟩) b c := by
  refine ⟨fun h => ?_, fun h => Or.inl ⟨hi, hs, h⟩⟩
  rcases h with ⟨_, _, h⟩ | ⟨j, hj, rfl, hs', h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩
  · exact h
  · have e := hf.inner ⟨j, hj⟩ ⟨j + 1, hi⟩ rfl (Fin.ext (by omega))
    exact (rel2_iff hP (hf.dom_ok.bwd_ok _) (hf.singC_ok _) (hf.dom_ok.fwd_ok _) (hf.singC_ok _)
      (by rw [hf.dom_ok.bwd_tgt, hf.singC_src]) (by rw [hf.dom_ok.fwd_tgt, hf.singC_src])
      e a c).1 h
  · have e := hf.left ⟨t, ht⟩ ⟨i, hi⟩ (Fin.ext (by simpa using hr)) (Fin.ext hs)
    exact (rel2_iff hP (hf.regC_ok _) (hf.cod_ok.fwd_ok _) (hf.dom_ok.fwd_ok _) (hf.singC_ok _)
      (by rw [hf.regC_tgt, hf.cod_ok.fwd_src]) (by rw [hf.dom_ok.fwd_tgt, hf.singC_src])
      e.symm a c).1 h
  · have h1 := lt_reg_iff hf ⟨i, hi⟩ (Fin.succ ⟨t, ht⟩)
    simp only [Fin.val_succ] at h1; omega

/-- Through the singular height of the domain below `i`. -/
theorem relRS_b {j : Nat} (hj : j < f.dom.len) (hji : i = j + 1) (hs : (f.sing ⟨j, hj⟩).val = t) :
    relRS P f i t ht a c ↔
      ∃ b, P.rel (f.dom.bwd ⟨j, hj⟩) a b ∧ P.rel (f.singC ⟨j, hj⟩) b c := by
  subst hji
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨j, hj, rfl, hs, h⟩)⟩
  rcases h with ⟨hi, hs', h⟩ | ⟨j', hj', hjj, hs', h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩
  · have e := hf.inner ⟨j, hj⟩ ⟨j + 1, hi⟩ rfl (Fin.ext (by omega))
    exact (rel2_iff hP (hf.dom_ok.fwd_ok _) (hf.singC_ok _) (hf.dom_ok.bwd_ok _) (hf.singC_ok _)
      (by rw [hf.dom_ok.fwd_tgt, hf.singC_src]) (by rw [hf.dom_ok.bwd_tgt, hf.singC_src])
      e.symm a c).1 h
  · obtain rfl : j' = j := by omega
    exact h
  · have h1 := lt_reg_iff hf ⟨j, hj⟩ (Fin.castSucc ⟨t, ht⟩)
    simp only [Fin.val_castSucc] at h1; omega
  · have e := hf.right ⟨t, ht⟩ ⟨j, hj⟩ (Fin.ext (by simpa using hr)) (Fin.ext hs)
    exact (rel2_iff hP (hf.regC_ok _) (hf.cod_ok.bwd_ok _) (hf.dom_ok.bwd_ok _) (hf.singC_ok _)
      (by rw [hf.regC_tgt, hf.cod_ok.bwd_src]) (by rw [hf.dom_ok.bwd_tgt, hf.singC_src])
      e.symm a c).1 h

end PI

/-! ### Closure under the orders -/

omit hP in
theorem le_of_eq' {X Y : L.Obj} (h : X = Y) {a b : List Height} : P.le X a b → P.le Y a b :=
  h ▸ id

omit hP in
/-- The edges of `relRS` lie in the closure of the fibre over `t`. -/
theorem relRS_bounds {f : ZMap L} (hf : f.OK) {i t : Nat} {ht : t < f.cod.len} {a c : List Height}
    (h : relRS P f i t ht a c) :
    (f.reg (Fin.castSucc ⟨t, ht⟩)).val ≤ i ∧ i ≤ (f.reg (Fin.succ ⟨t, ht⟩)).val := by
  have m := reg_mono hf (i := Fin.castSucc ⟨t, ht⟩) (i' := Fin.succ ⟨t, ht⟩)
    (Fin.mk_le_mk.mpr (by simp))
  rcases h with ⟨hi, hs, -⟩ | ⟨j, hj, rfl, hs, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩
  · have h1 := lt_reg_iff hf ⟨i, hi⟩ (Fin.castSucc ⟨t, ht⟩)
    have h2 := lt_reg_iff hf ⟨i, hi⟩ (Fin.succ ⟨t, ht⟩)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · have h1 := lt_reg_iff hf ⟨j, hj⟩ (Fin.castSucc ⟨t, ht⟩)
    have h2 := lt_reg_iff hf ⟨j, hj⟩ (Fin.succ ⟨t, ht⟩)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · omega
  · omega

section Closure

variable {f : ZMap L} (hf : f.OK)
include hf

theorem relZ_D : ∀ a a' c, leZ P f.dom a' a → relZ P f a c → relZ P f a' c := by
  intro a a' c hl hr
  rcases a with _ | ⟨_ | j, a⟩ <;> rcases a' with _ | ⟨_ | j', a'⟩ <;>
    rcases c with _ | ⟨_ | t, c⟩ <;> try exact False.elim hl
  all_goals try exact False.elim hr
  · -- regular, regular, regular
    rename_i i k i'
    obtain ⟨rfl, hi, hle⟩ := hl
    obtain ⟨hk, hrk, hrel⟩ := hr
    refine ⟨hk, hrk, hP.D _ _ _ _ (hf.regC_ok _) (le_of_eq' ?_ hle) hrel⟩
    rw [hf.regC_src]; exact congrArg f.dom.reg (Fin.ext hrk.symm)
  · -- regular, regular, singular
    rename_i i i'
    obtain ⟨rfl, hi, hle⟩ := hl
    obtain ⟨ht, hrs⟩ := hr
    refine ⟨ht, ?_⟩
    rcases hrs with ⟨hi', hs, b, h1, h2⟩ | ⟨j, hj, rfl, hs, b, h1, h2⟩ | ⟨hr, b, h1, h2⟩ |
      ⟨hr, b, h1, h2⟩
    · exact Or.inl ⟨hi', hs, b, hP.D _ _ _ _ (hf.dom_ok.fwd_ok _)
        (le_of_eq' (by rw [hf.dom_ok.fwd_src]; rfl) hle) h1, h2⟩
    · exact Or.inr (Or.inl ⟨j, hj, rfl, hs, b, hP.D _ _ _ _ (hf.dom_ok.bwd_ok _)
        (le_of_eq' (by rw [hf.dom_ok.bwd_src]; rfl) hle) h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr, b, hP.D _ _ _ _ (hf.regC_ok _)
        (le_of_eq' (by rw [hf.regC_src]; exact congrArg f.dom.reg (Fin.ext hr.symm)) hle) h1,
        h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hr, b, hP.D _ _ _ _ (hf.regC_ok _)
        (le_of_eq' (by rw [hf.regC_src]; exact congrArg f.dom.reg (Fin.ext hr.symm)) hle) h1,
        h2⟩))
  · -- regular below singular, singular
    rename_i i
    obtain ⟨hj, hl⟩ := hl
    obtain ⟨hj', hs, hrel⟩ := hr
    have ht : t < f.cod.len := hs ▸ (f.sing ⟨j, hj'⟩).isLt
    refine ⟨ht, ?_⟩
    rcases hl with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact Or.inl ⟨hj', hs, a, hl, hrel⟩
    · exact Or.inr (Or.inl ⟨j, hj', rfl, hs, a, hl, hrel⟩)
  · -- singular, singular, singular
    obtain ⟨rfl, hj, hle⟩ := hl
    obtain ⟨hj', hs, hrel⟩ := hr
    exact ⟨hj', hs, hP.D _ _ _ _ (hf.singC_ok _)
      (le_of_eq' (by rw [hf.singC_src]) hle) hrel⟩

theorem relZ_U : ∀ a c c', relZ P f a c → leZ P f.cod c c' → relZ P f a c' := by
  intro a c c' hr hl
  rcases a with _ | ⟨_ | j, a⟩ <;> rcases c with _ | ⟨_ | t, c⟩ <;>
    rcases c' with _ | ⟨_ | t', c'⟩ <;> try exact False.elim hl
  all_goals try exact False.elim hr
  · -- regular, regular, regular
    rename_i i k k'
    obtain ⟨rfl, hk, hle⟩ := hl
    obtain ⟨hk', hrk, hrel⟩ := hr
    exact ⟨hk', hrk, hP.U _ _ _ _ (hf.regC_ok _) hrel (le_of_eq' (by rw [hf.regC_tgt]) hle)⟩
  · -- regular, regular below singular
    rename_i i k
    obtain ⟨hk, hrk, hrel⟩ := hr
    obtain ⟨ht, hl⟩ := hl
    refine ⟨ht, ?_⟩
    rcases hl with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hrk, c, hrel, hl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hrk, c, hrel, hl⟩))
  · -- regular, singular, singular
    rename_i i
    obtain ⟨rfl, ht, hle⟩ := hl
    obtain ⟨ht', hrs⟩ := hr
    refine ⟨ht', ?_⟩
    rcases hrs with ⟨hi', hs, b, h1, h2⟩ | ⟨j, hj, rfl, hs, b, h1, h2⟩ | ⟨hr, b, h1, h2⟩ |
      ⟨hr, b, h1, h2⟩
    · exact Or.inl ⟨hi', hs, b, h1, hP.U _ _ _ _ (hf.singC_ok _) h2
        (le_of_eq' (by rw [hf.singC_tgt]; exact congrArg f.cod.sing (Fin.ext hs.symm)) hle)⟩
    · exact Or.inr (Or.inl ⟨j, hj, rfl, hs, b, h1, hP.U _ _ _ _ (hf.singC_ok _) h2
        (le_of_eq' (by rw [hf.singC_tgt]; exact congrArg f.cod.sing (Fin.ext hs.symm)) hle)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr, b, h1, hP.U _ _ _ _ (hf.cod_ok.fwd_ok _) h2
        (le_of_eq' (by rw [hf.cod_ok.fwd_tgt]) hle)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hr, b, h1, hP.U _ _ _ _ (hf.cod_ok.bwd_ok _) h2
        (le_of_eq' (by rw [hf.cod_ok.bwd_tgt]) hle)⟩))
  · -- singular, singular, singular
    obtain ⟨rfl, ht, hle⟩ := hl
    obtain ⟨hj, hs, hrel⟩ := hr
    exact ⟨hj, hs, hP.U _ _ _ _ (hf.singC_ok _) hrel
      (le_of_eq' (by rw [hf.singC_tgt]; exact congrArg f.cod.sing (Fin.ext hs.symm)) hle)⟩

end Closure

/-! ### Functoriality -/

omit hP in
theorem zz_reg_eq {X Y : Zigzag L} (h : X = Y) (i : Nat) (h1 : i < X.len + 1)
    (h2 : i < Y.len + 1) : X.reg ⟨i, h1⟩ = Y.reg ⟨i, h2⟩ := by subst h; rfl

omit hP in
theorem zz_sing_eq {X Y : Zigzag L} (h : X = Y) (i : Nat) (h1 : i < X.len) (h2 : i < Y.len) :
    X.sing ⟨i, h1⟩ = Y.sing ⟨i, h2⟩ := by subst h; rfl

omit hP in
theorem zz_fwd_eq {X Y : Zigzag L} (h : X = Y) (i : Nat) (h1 : i < X.len) (h2 : i < Y.len) :
    X.fwd ⟨i, h1⟩ = Y.fwd ⟨i, h2⟩ := by subst h; rfl

omit hP in
theorem zz_bwd_eq {X Y : Zigzag L} (h : X = Y) (i : Nat) (h1 : i < X.len) (h2 : i < Y.len) :
    X.bwd ⟨i, h1⟩ = Y.bwd ⟨i, h2⟩ := by subst h; rfl

/-- The composite of two zigzag maps, with the length equation supplied. -/
def compOf (A B : ZMap L) (h : A.cod.len = B.dom.len) : ZMap L where
  dom := A.dom
  cod := B.cod
  sing := fun j => B.sing (Fin.cast h (A.sing j))
  reg := fun i => A.reg (Fin.cast (by omega) (B.reg i))
  singC := fun j => L.comp (A.singC j) (B.singC (Fin.cast h (A.sing j)))
  regC := fun i => L.comp (A.regC (Fin.cast (by omega) (B.reg i))) (B.regC i)

omit hP in
theorem comp_eq (A B : ZMap L) (h : A.cod.len = B.dom.len) : ZMap.comp A B = compOf A B h := by
  unfold ZMap.comp; split
  · rfl
  · contradiction

section Comp

variable {A B : ZMap L} (hA : A.OK) (hB : B.OK) (hAB : A.cod = B.dom)
  (h : A.cod.len = B.dom.len)
include hA hB hAB

/-- The composite of components through a regular height of `A.cod`. -/
theorem rel_regC_comp {m : Nat} (hm : m < A.cod.len + 1) (k : Fin (B.cod.len + 1))
    (hk : (B.reg k).val = m) {a c : List Height} :
    P.rel (L.comp (A.regC (Fin.cast (by omega) (B.reg k))) (B.regC k)) a c ↔
      ∃ b, P.rel (A.regC ⟨m, hm⟩) a b ∧ P.rel (B.regC k) b c := by
  have e : (Fin.cast (by omega) (B.reg k) : Fin (A.cod.len + 1)) = ⟨m, hm⟩ := Fin.ext hk
  rw [e]
  exact hP.F _ _ (hA.regC_ok _) (hB.regC_ok _)
    (by rw [hA.regC_tgt, hB.regC_src, show B.reg k = ⟨m, by omega⟩ from Fin.ext hk]
        exact zz_reg_eq hAB _ _ _) a c

/-- The composite of components through a singular height of `A.cod`. -/
theorem rel_singC_comp (j : Fin A.dom.len) {t : Nat} (ht : t < B.dom.len)
    (hs : (A.sing j).val = t) {a c : List Height} :
    P.rel (L.comp (A.singC j) (B.singC (Fin.cast h (A.sing j)))) a c ↔
      ∃ b, P.rel (A.singC j) a b ∧ P.rel (B.singC ⟨t, ht⟩) b c := by
  have e : (Fin.cast h (A.sing j) : Fin B.dom.len) = ⟨t, ht⟩ := Fin.ext hs
  rw [e]
  exact hP.F _ _ (hA.singC_ok _) (hB.singC_ok _)
    (by rw [hA.singC_tgt, hB.singC_src, show A.sing j = ⟨t, by omega⟩ from Fin.ext hs]
        exact zz_sing_eq hAB _ _ _) a c

theorem walk_end {i u : Nat} (hu : u < B.cod.len) {a c : List Height} (m : Nat)
    (hm : m < A.cod.len + 1) (b : List Height) (hi : (A.reg ⟨m, hm⟩).val = i)
    (hab : P.rel (A.regC ⟨m, hm⟩) a b) (hbc : relRS P B m u hu b c)
    (hend : (B.reg (Fin.castSucc ⟨u, hu⟩)).val = m) : relRS P (compOf A B h) i u hu a c := by
  obtain ⟨b', h1, h2⟩ := (relRS_c hP hB hu hend).1 hbc
  refine Or.inr (Or.inr (Or.inl ⟨?_, b', (rel_regC_comp hP hA hB hAB h hm _ hend).2 ⟨b, hab, h1⟩,
    h2⟩))
  show (A.reg (Fin.cast _ (B.reg (Fin.castSucc ⟨u, hu⟩)))).val = i
  rw [show (Fin.cast _ (B.reg (Fin.castSucc ⟨u, hu⟩)) : Fin (A.cod.len + 1)) = ⟨m, hm⟩ from
    Fin.ext hend]
  exact hi

/-- **Walking along empty fibres** (Dorn's edge induction): an edge of `A` into a regular
height `m` of its codomain, followed by an edge of `B` from `m` to a singular height `u`,
is an edge of the composite. -/
theorem walk {i u : Nat} (hu : u < B.cod.len) {a c : List Height} :
    ∀ m (hm : m < A.cod.len + 1) b, (A.reg ⟨m, hm⟩).val = i → P.rel (A.regC ⟨m, hm⟩) a b →
      relRS P B m u hu b c → relRS P (compOf A B h) i u hu a c := by
  intro m
  induction m with
  | zero =>
    intro hm b hi hab hbc
    obtain ⟨hlo, -⟩ := relRS_bounds hB hbc
    exact walk_end hP hA hB hAB h hu 0 hm b hi hab hbc (by omega)
  | succ m ih =>
    intro hm b hi hab hbc
    obtain ⟨hlo, hhi⟩ := relRS_bounds hB hbc
    by_cases hend : (B.reg (Fin.castSucc ⟨u, hu⟩)).val = m + 1
    · exact walk_end hP hA hB hAB h hu (m + 1) hm b hi hab hbc hend
    have hm' : m < B.dom.len := by
      have := (B.reg (Fin.succ ⟨u, hu⟩)).isLt; omega
    have hmA : m < A.cod.len := by omega
    have hs : (B.sing ⟨m, hm'⟩).val = u := by
      have h1 := lt_reg_iff hB ⟨m, hm'⟩ (Fin.succ ⟨u, hu⟩)
      have h2 := lt_reg_iff hB ⟨m, hm'⟩ (Fin.castSucc ⟨u, hu⟩)
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
      omega
    obtain ⟨b', hb1, hb2⟩ := (relRS_b hP hB hu hm' rfl hs).1 hbc
    have hb1' : P.rel (A.cod.bwd ⟨m, hmA⟩) b b' := (zz_bwd_eq hAB m hmA hm') ▸ hb1
    have hsucc : (Fin.succ (⟨m, hmA⟩ : Fin A.cod.len)) = ⟨m + 1, hm⟩ := Fin.ext (by simp)
    have hcs : (Fin.castSucc (⟨m, hmA⟩ : Fin A.cod.len)) = ⟨m, by omega⟩ := Fin.ext (by simp)
    have hab' : P.rel (A.regC (Fin.succ ⟨m, hmA⟩)) a b := hsucc ▸ hab
    by_cases hne : (A.reg ⟨m, by omega⟩).val < i
    · -- the fibre of `A` over `m` is not empty: its last element is `i - 1`
      have hiA : i ≤ A.dom.len := hi ▸ Nat.lt_succ_iff.mp (A.reg ⟨m + 1, hm⟩).isLt
      have hj : i - 1 < A.dom.len := by omega
      have hsj : (A.sing ⟨i - 1, hj⟩).val = m := by
        have h1 := lt_reg_iff hA ⟨i - 1, hj⟩ ⟨m + 1, hm⟩
        have h2 := lt_reg_iff hA ⟨i - 1, hj⟩ ⟨m, by omega⟩
        simp only at h1 h2
        omega
      have e := hA.right ⟨m, hmA⟩ ⟨i - 1, hj⟩ (Fin.ext (by rw [hsucc]; simp only [Fin.val_succ]; omega))
        (Fin.ext hsj)
      obtain ⟨b₀, h1, h2⟩ := (rel2_iff hP (hA.regC_ok _) (hA.cod_ok.bwd_ok _)
        (hA.dom_ok.bwd_ok _) (hA.singC_ok _) (by rw [hA.regC_tgt, hA.cod_ok.bwd_src])
        (by rw [hA.dom_ok.bwd_tgt, hA.singC_src]) e.symm a b').1 ⟨b, hab', hb1'⟩
      refine Or.inr (Or.inl ⟨i - 1, hj, by omega, ?_, b₀, h1,
        (rel_singC_comp hP hA hB hAB h ⟨i - 1, hj⟩ hm' hsj).2 ⟨b', h2, hb2⟩⟩)
      show (B.sing (Fin.cast h (A.sing ⟨i - 1, hj⟩))).val = u
      rw [show (Fin.cast h (A.sing ⟨i - 1, hj⟩)) = ⟨m, hm'⟩ from Fin.ext hsj]
      exact hs
    · -- the fibre of `A` over `m` is empty: walk down to `m`
      have hmono := reg_mono hA (i := ⟨m, by omega⟩) (i' := ⟨m + 1, hm⟩)
        (Fin.mk_le_mk.mpr (by omega))
      have hi' : (A.reg ⟨m, by omega⟩).val = i := by omega
      have e := hA.empty ⟨m, hmA⟩ (Fin.ext (by rw [hsucc, hcs]; omega))
      obtain ⟨b'', h1, h2⟩ := (rel2_iff hP (hA.regC_ok _) (hA.cod_ok.bwd_ok _)
        (hA.regC_ok _) (hA.cod_ok.fwd_ok _) (by rw [hA.regC_tgt, hA.cod_ok.bwd_src])
        (by rw [hA.regC_tgt, hA.cod_ok.fwd_src]) e.symm a b').1 ⟨b, hab', hb1'⟩
      rw [hcs] at h1
      have h2' : P.rel (B.dom.fwd ⟨m, hm'⟩) b'' b' := (zz_fwd_eq hAB m hmA hm') ▸ h2
      exact ih (by omega) b'' hi' h1 ((relRS_a hP hB hu hm' hs).2 ⟨b', h2', hb2⟩)

/-- **Functoriality of the realisation**, one level up. -/
theorem relZ_comp : ∀ x z, relZ P (compOf A B h) x z ↔ ∃ y, relZ P A x y ∧ relZ P B y z := by
  intro x z
  constructor
  · intro hxz
    rcases x with _ | ⟨_ | j, a⟩ <;> rcases z with _ | ⟨_ | u, c⟩ <;> try exact False.elim hxz
    · -- regular to regular
      rename_i i k
      obtain ⟨hk, hr, hrel⟩ := hxz
      have hm : (B.reg ⟨k, hk⟩).val < A.cod.len + 1 := by have := (B.reg ⟨k, hk⟩).isLt; omega
      obtain ⟨b, h1, h2⟩ := (rel_regC_comp hP hA hB hAB h hm ⟨k, hk⟩ rfl).1 hrel
      exact ⟨.regular (B.reg ⟨k, hk⟩).val :: b, ⟨hm, hr, h1⟩, ⟨hk, rfl, h2⟩⟩
    · -- regular to singular
      rename_i i
      obtain ⟨hu, hrs⟩ := hxz
      rcases hrs with ⟨hi, hs, b, h1, h2⟩ | ⟨j, hj, rfl, hs, b, h1, h2⟩ | ⟨hr, b, h1, h2⟩ |
        ⟨hr, b, h1, h2⟩
      · have ht : (A.sing ⟨i, hi⟩).val < B.dom.len := by have := (A.sing ⟨i, hi⟩).isLt; omega
        obtain ⟨b', h3, h4⟩ := (rel_singC_comp hP hA hB hAB h ⟨i, hi⟩ ht rfl).1 h2
        exact ⟨.singular (A.sing ⟨i, hi⟩).val :: b', ⟨(A.sing ⟨i, hi⟩).isLt,
          Or.inl ⟨hi, rfl, b, h1, h3⟩⟩, ⟨ht, hs, h4⟩⟩
      · have ht : (A.sing ⟨j, hj⟩).val < B.dom.len := by have := (A.sing ⟨j, hj⟩).isLt; omega
        obtain ⟨b', h3, h4⟩ := (rel_singC_comp hP hA hB hAB h ⟨j, hj⟩ ht rfl).1 h2
        exact ⟨.singular (A.sing ⟨j, hj⟩).val :: b', ⟨(A.sing ⟨j, hj⟩).isLt,
          Or.inr (Or.inl ⟨j, hj, rfl, rfl, b, h1, h3⟩)⟩, ⟨ht, hs, h4⟩⟩
      · have hm : (B.reg (Fin.castSucc ⟨u, hu⟩)).val < A.cod.len + 1 := by
          have := (B.reg (Fin.castSucc ⟨u, hu⟩)).isLt; omega
        obtain ⟨b', h3, h4⟩ := (rel_regC_comp hP hA hB hAB h hm _ rfl).1 h1
        exact ⟨.regular (B.reg (Fin.castSucc ⟨u, hu⟩)).val :: b', ⟨hm, hr, h3⟩,
          ⟨hu, Or.inr (Or.inr (Or.inl ⟨rfl, b, h4, h2⟩))⟩⟩
      · have hm : (B.reg (Fin.succ ⟨u, hu⟩)).val < A.cod.len + 1 := by
          have := (B.reg (Fin.succ ⟨u, hu⟩)).isLt; omega
        obtain ⟨b', h3, h4⟩ := (rel_regC_comp hP hA hB hAB h hm _ rfl).1 h1
        exact ⟨.regular (B.reg (Fin.succ ⟨u, hu⟩)).val :: b', ⟨hm, hr, h3⟩,
          ⟨hu, Or.inr (Or.inr (Or.inr ⟨rfl, b, h4, h2⟩))⟩⟩
    · -- singular to singular
      obtain ⟨hj, hs, hrel⟩ := hxz
      have ht : (A.sing ⟨j, hj⟩).val < B.dom.len := by have := (A.sing ⟨j, hj⟩).isLt; omega
      obtain ⟨b, h1, h2⟩ := (rel_singC_comp hP hA hB hAB h ⟨j, hj⟩ ht rfl).1 hrel
      exact ⟨.singular (A.sing ⟨j, hj⟩).val :: b, ⟨hj, rfl, h1⟩, ⟨ht, hs, h2⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    rcases x with _ | ⟨_ | j, a⟩ <;> rcases y with _ | ⟨_ | t, b⟩ <;>
      rcases z with _ | ⟨_ | u, c⟩ <;> try exact False.elim hxy
    all_goals try exact False.elim hyz
    · -- regular, regular, regular
      rename_i i m k
      obtain ⟨hm, hr, h1⟩ := hxy
      obtain ⟨hk, hr', h2⟩ := hyz
      refine ⟨hk, ?_, (rel_regC_comp hP hA hB hAB h hm ⟨k, hk⟩ hr').2 ⟨b, h1, h2⟩⟩
      show (A.reg (Fin.cast _ (B.reg ⟨k, hk⟩))).val = i
      rw [show (Fin.cast _ (B.reg ⟨k, hk⟩) : Fin (A.cod.len + 1)) = ⟨m, hm⟩ from Fin.ext hr']
      exact hr
    · -- regular, regular, singular
      rename_i i m
      obtain ⟨hm, hr, h1⟩ := hxy
      obtain ⟨hu, h2⟩ := hyz
      exact ⟨hu, walk hP hA hB hAB h hu m hm b hr h1 h2⟩
    · -- regular, singular, singular
      rename_i i
      obtain ⟨ht, hrs⟩ := hxy
      obtain ⟨ht', hs, h2⟩ := hyz
      have hu : u < B.cod.len := hs ▸ (B.sing ⟨t, ht'⟩).isLt
      have hsing : ∀ (j : Nat) (hj : j < A.dom.len), (A.sing ⟨j, hj⟩).val = t →
          ((compOf A B h).sing ⟨j, hj⟩).val = u := by
        intro j hj hsj
        show (B.sing (Fin.cast h (A.sing ⟨j, hj⟩))).val = u
        rw [show (Fin.cast h (A.sing ⟨j, hj⟩)) = ⟨t, ht'⟩ from Fin.ext hsj]
        exact hs
      refine ⟨hu, ?_⟩
      rcases hrs with ⟨hi, hsA, b₀, h1, h3⟩ | ⟨j, hj, rfl, hsA, b₀, h1, h3⟩ | ⟨hr, b₀, h1, h3⟩ |
        ⟨hr, b₀, h1, h3⟩
      · exact Or.inl ⟨hi, hsing i hi hsA, b₀, h1,
          (rel_singC_comp hP hA hB hAB h ⟨i, hi⟩ ht' hsA).2 ⟨b, h3, h2⟩⟩
      · exact Or.inr (Or.inl ⟨j, hj, rfl, hsing j hj hsA, b₀, h1,
          (rel_singC_comp hP hA hB hAB h ⟨j, hj⟩ ht' hsA).2 ⟨b, h3, h2⟩⟩)
      · have h3' : P.rel (B.dom.fwd ⟨t, ht'⟩) b₀ b := (zz_fwd_eq hAB t ht ht') ▸ h3
        exact walk hP hA hB hAB h hu t (by omega) b₀ hr h1
          ((relRS_a hP hB hu ht' hs).2 ⟨b, h3', h2⟩)
      · have h3' : P.rel (B.dom.bwd ⟨t, ht'⟩) b₀ b := (zz_bwd_eq hAB t ht ht') ▸ h3
        exact walk hP hA hB hAB h hu (t + 1) (by omega) b₀ hr h1
          ((relRS_b hP hB hu ht' rfl hs).2 ⟨b, h3', h2⟩)
    · -- singular, singular, singular
      obtain ⟨hj, hs, h1⟩ := hxy
      obtain ⟨ht, hs', h2⟩ := hyz
      refine ⟨hj, ?_, (rel_singC_comp hP hA hB hAB h ⟨j, hj⟩ ht hs).2 ⟨b, h1, h2⟩⟩
      show (B.sing (Fin.cast h (A.sing ⟨j, hj⟩))).val = u
      rw [show (Fin.cast h (A.sing ⟨j, hj⟩)) = ⟨t, ht⟩ from Fin.ext hs]
      exact hs'

end Comp

/-- The order on points is transitive (`𝒢ⁿ(X)` is a poset; reflexivity on points holds by
definition). -/
theorem leZ_trans {X : Zigzag L} (hX : X.OK) :
    ∀ a b c, leZ P X a b → leZ P X b c → leZ P X a c := by
  intro a b c h1 h2
  rcases a with _ | ⟨_ | j, a⟩ <;> rcases b with _ | ⟨_ | j', b⟩ <;>
    rcases c with _ | ⟨_ | j'', c⟩ <;> try exact False.elim h1
  all_goals try exact False.elim h2
  · obtain ⟨rfl, hi, h1⟩ := h1
    obtain ⟨rfl, _, h2⟩ := h2
    exact ⟨rfl, hi, hP.T _ _ _ _ (hX.reg_ok _) h1 h2⟩
  · obtain ⟨rfl, hi, h1⟩ := h1
    obtain ⟨hj, h2⟩ := h2
    refine ⟨hj, ?_⟩
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨rfl, hP.D _ _ _ _ (hX.fwd_ok _) (by rw [hX.fwd_src]; exact h1) h2⟩
    · exact Or.inr ⟨rfl, hP.D _ _ _ _ (hX.bwd_ok _) (by rw [hX.bwd_src]; exact h1) h2⟩
  · obtain ⟨hj, h1⟩ := h1
    obtain ⟨rfl, _, h2⟩ := h2
    refine ⟨hj, ?_⟩
    rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact Or.inl ⟨rfl, hP.U _ _ _ _ (hX.fwd_ok _) h1 (by rw [hX.fwd_tgt]; exact h2)⟩
    · exact Or.inr ⟨rfl, hP.U _ _ _ _ (hX.bwd_ok _) h1 (by rw [hX.bwd_tgt]; exact h2)⟩
  · obtain ⟨rfl, hj, h1⟩ := h1
    obtain ⟨rfl, _, h2⟩ := h2
    exact ⟨rfl, hj, hP.T _ _ _ _ (hX.sing_ok _) h1 h2⟩

/-- The order facts one level up. -/
theorem PtBnd.zz : PtBnd P.zz where
  D f a a' c hf hl hr := relZ_D hP hf a a' c hl hr
  U f a c c' hf hr hl := relZ_U hP hf a c c' hr hl
  F A B hA hB hAB a c := by
    show relZ P (ZMap.comp A B) a c ↔ ∃ b, relZ P A a b ∧ relZ P B b c
    rw [comp_eq A B (congrArg Zigzag.len hAB)]
    exact relZ_comp hP hA hB hAB _ a c
  T X a b c hX h1 h2 := leZ_trans hP hX a b c h1 h2

omit hP in
/-- The order facts in every dimension. -/
theorem PtBnd.iter (L : Level) : (n : Nat) → PtBnd (PtOps.iter L n)
  | 0 => PtBnd.base L
  | n + 1 => (PtBnd.iter L n).zz



end ZZ

end Diagram.Typing
