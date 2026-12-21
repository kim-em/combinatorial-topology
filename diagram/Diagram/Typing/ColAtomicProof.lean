module

public import Diagram.Typing.ColAtomic
public import Diagram.Typing.ConstDeg

/-!
# Diagram.Typing.ColAtomicProof — per-column atomicity from typing

`colAtomic_of_typed` proves `ColAtomic` for checked, locally typed 3-diagrams over a presentation
with lawful labels, normal cones and unit-free cones (`ConesUF`).

No weak-unit stripping of the neighbourhood is needed. The normalisation `norm N []` of the
restricted neighbourhood `N` is a degeneracy `nf N → N`. Typing of the point gives
`nf N = nf G` for the reference side `G`, which is the decoded atomic cone or an iterated
identity on a lower one. Under `ConesNormal` and `ConesUF`, `G` is valid and unit-free
(`refSide_ok_uf`), so `nf G = G` (`nf_of_uf`). Hence `src (norm N []) = G`.

Any unit-free `N'` with a degeneracy `N' → N` equals `nf N` (`nf_deg`, `nf_of_uf`). So the
unit-freeness of `nf N` that `ColAtomic` asks for *is* a property of the cones, and `ConesUF`
is exactly what is needed. It is decidable (`conesUF?`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

/-! ## Unit-free cones -/

/-- Every atomic cone decodes to a unit-free diagram. -/
def ConesUF (P : CheckedPres) : Prop :=
  ∀ (g : Gen) (n : Nat) (cg : Diag n), coneOf P g = some ⟨n, cg⟩ →
    ∀ G, decD P.sig n cg = some G → UF (labLevel P.sig) n G

section Bool

variable (sig : Signature)

/-- Unit-freeness as a Boolean. -/
def ufB : (n : Nat) → (LL sig n).Obj → Bool
  | 0, _ => true
  | n + 1, (T : Zigzag (LL sig n)) =>
    (List.finRange (T.len + 1)).all (fun i => ufB n (T.reg i)) &&
    (List.finRange T.len).all (fun h => ufB n (T.sing h)) &&
    (List.finRange T.len).all (fun h =>
      !((eqOps sig n).eqM (T.fwd h) ((LL sig n).id (T.reg h.castSucc)) &&
        (eqOps sig n).eqM (T.bwd h) ((LL sig n).id (T.reg h.succ))))

theorem ufB_iff : ∀ (n : Nat) (T : (LL sig n).Obj), ufB sig n T = true ↔ UF (labLevel sig) n T
  | 0, _ => by simp [ufB, UF]
  | n + 1, (T : Zigzag (LL sig n)) => by
    have hE := (eqOps_sound sig n).2
    simp only [ufB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.not_eq_true', Bool.and_eq_false_iff, ufB_iff n]
    show _ ↔ UnitFreeZ (UF (labLevel sig) n) T
    unfold UnitFreeZ
    rw [and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun h => ?_))
    have e1 := hE (T.fwd h) ((LL sig n).id (T.reg h.castSucc))
    have e2 := hE (T.bwd h) ((LL sig n).id (T.reg h.succ))
    constructor
    · rintro (h1 | h1) ⟨a, b⟩
      · rw [e1.mpr a] at h1; cases h1
      · rw [e2.mpr b] at h1; cases h1
    · intro hn
      by_cases a : T.fwd h = (LL sig n).id (T.reg h.castSucc)
      · right
        cases hb : (eqOps sig n).eqM (T.bwd h) ((LL sig n).id (T.reg h.succ))
        · rfl
        · exact absurd ⟨a, e2.mp hb⟩ hn
      · left
        cases ha : (eqOps sig n).eqM (T.fwd h) ((LL sig n).id (T.reg h.castSucc))
        · rfl
        · exact absurd (e1.mp ha) a

end Bool

/-- One cone decodes to a unit-free diagram. -/
def coneUF? (sig : Signature) : Option (Σ n, Diag n) → Bool
  | some ⟨n, cg⟩ => match decD sig n cg with
    | some G => ufB sig n G
    | none => true
  | none => true

/-- **The decision procedure for `ConesUF`.** -/
def conesUF? (P : CheckedPres) : Bool := P.cones.all (coneUF? P.sig)

theorem conesUF?_sound {P : CheckedPres} (h : conesUF? P = true) : ConesUF P := by
  intro g n cg hc G hG
  unfold coneOf at hc
  split at hc
  · rename_i c hcs
    split at hc
    · obtain rfl := Option.some.inj hc
      have hm : some (⟨n, cg⟩ : Σ n, Diag n) ∈ P.cones := List.mem_of_getElem? hcs
      have := List.all_eq_true.mp h _ hm
      simp only [coneUF?, hG] at this
      exact (ufB_iff P.sig n G).mp this
    · cases hc
  · cases hc

/-! ## Reference sides are valid and unit-free -/

variable {P : CheckedPres}

theorem idTo_ok_uf {k : Nat} {G : (LL P.sig k).Obj} (hG : (LL P.sig k).ObjOK G)
    (hu : UF (labLevel P.sig) k G) :
    ∀ (m : Nat) {Y : (LL P.sig m).Obj}, idTo P.sig k m G = some Y →
      (LL P.sig m).ObjOK Y ∧ UF (labLevel P.sig) m Y
  | 0, Y, h => by
    unfold idTo at h
    split at h
    · rename_i e
      subst e
      obtain rfl := Option.some.inj h
      exact ⟨hG, hu⟩
    · cases h
  | m + 1, Y, h => by
    unfold idTo at h
    split at h
    · rename_i e
      subst e
      obtain rfl := Option.some.inj h
      exact ⟨hG, hu⟩
    · obtain ⟨Y', hY', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ok, u⟩ := idTo_ok_uf hG hu m hY'
      exact ⟨identity_ok ok, fun _ => u, fun h => h.elim0, fun h => h.elim0⟩

/-- **Reference sides are valid and unit-free** under normal, unit-free cones. -/
theorem refSide_ok_uf (hL : LabelLawful P.sig) (hC : ConesNormal P) (hU : ConesUF P)
    {m : Nat} {c : Cell0} {G : (LL P.sig m).Obj} (h : refSide P m c = some G) :
    (LL P.sig m).ObjOK G ∧ UF (labLevel P.sig) m G := by
  unfold refSide at h
  rcases hc : coneOf P c.gen with _ | ⟨k, cg⟩
  · rw [hc] at h; cases h
  rw [hc] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  rcases hd : decD P.sig k cg with _ | G₀
  · rw [hd] at h; cases h
  rw [hd, Option.bind_some] at h
  obtain ⟨hck, -⟩ := hC _ _ _ hc
  obtain ⟨X, hX, hok⟩ := decD_sound hL k hck
  rw [hd] at hX
  obtain rfl := Option.some.inj hX
  exact idTo_ok_uf hok (hU _ _ _ hc _ hd) m h

/-! ## Per-column atomicity -/

/-- The normalisation of a valid diagram is a degeneracy out of its normal form. -/
theorem norm_nf (hL : LabelLawful P.sig) (n : Nat) {N : (LL P.sig n).Obj}
    (hN : (LL P.sig n).ObjOK N) :
    ((labOps P.sig).iter n).Deg (((labOps P.sig).iter n).norm N []) ∧
      (LL P.sig n).tgt (((labOps P.sig).iter n).norm N []) = N ∧
      (LL P.sig n).src (((labOps P.sig).iter n).norm N []) = nf P.sig n N := by
  have hO := labOps_correct hL n
  have hS : SinkOK (LL P.sig n) N [] := by intro f hf; cases hf
  exact ⟨hO.norm_deg N [] hN hS, hO.norm_tgt N [] hN hS, rfl⟩

/-- The restricted neighbourhood of a point of a valid diagram is valid. -/
theorem nbRes_ok (hL : LabelLawful P.sig) {n : Nat} {D : (LL P.sig n).Obj}
    (hD : (LL P.sig n).ObjOK D) {p : List Height} {N : (LL P.sig n).Obj}
    (hN : nbRes P n D p = some N) : (LL P.sig n).ObjOK N := by
  unfold nbRes at hN
  obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.mp hN
  exact nbhd_restrict_ok (lawful_labLevel hL) n hD he hr

/-- **The normal form of a typed point's neighbourhood is its reference side**, and the
normalisation is a degeneracy from it, when cones are normal and unit-free. -/
theorem point_nf (hL : LabelLawful P.sig) (hC : ConesNormal P) (hU : ConesUF P) {n : Nat}
    {D : (LL P.sig n).Obj} (hD : (LL P.sig n).ObjOK D) {p : List Height}
    (hT : PointTypedD P n D p) :
    ∃ c G N, labD P.sig n D p = some c ∧ c.ori = .pos ∧ refSide P n c = some G ∧
      nbRes P n D p = some N ∧ (LL P.sig n).ObjOK N ∧ nf P.sig n N = G ∧
      UF (labLevel P.sig) n G := by
  obtain ⟨c, hc, hpos, G, hG, N, hN, hnf⟩ := (pointTypedD_iff P n D p).mp hT
  obtain ⟨hGok, hGu⟩ := refSide_ok_uf hL hC hU hG
  exact ⟨c, G, N, hc, hpos, hG, hN, nbRes_ok hL hD hN,
    by rw [hnf, nf_of_uf hL n hGok hGu], hGu⟩

/-- **Per-column atomicity from typing.** -/
theorem colAtomic_of_typed (hL : LabelLawful P.sig) (hC : ConesNormal P) (hU : ConesUF P)
    {d : Diag 3} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) : ColAtomic P d := by
  intro D hD j t v hp
  obtain ⟨X, hX, hDok⟩ := decD_sound hL 3 hd
  rw [hD] at hX
  obtain rfl := Option.some.inj hX
  obtain ⟨c, G, N, hc, -, hG, hN, hNok, hnf, hGu⟩ :=
    point_nf hL hC hU hDok ((localTyped_iff_D P 3 hD).mp ht _ hp)
  obtain ⟨hdeg, htgt, hsrc⟩ := norm_nf hL 3 hNok
  refine ⟨N, _, hN, hdeg, htgt, ?_, ?_⟩
  · rw [hsrc, hnf]; exact hGu
  · rw [hsrc, hnf]
    rcases refSide_succ_inv (m := 2) hG with ⟨G₁, -, rfl⟩ | ⟨cg, hcg, hdc⟩
    · exact Or.inr ⟨G₁, rfl⟩
    · exact Or.inl ⟨c, cg, hc, hcg, hdc⟩

/-! ## The shape of the degeneracy one level down -/

/-- **A degeneracy into a diagram with rigid slices only inserts identity levels.** If every
degeneracy into an object satisfying `R` is an identity, a `DegZ` degeneracy whose codomain has
all its slices in `R` is a `TopDeg`: identity components, and identity legs at every height it
misses. -/
theorem topDeg_of_rigid {L : Level} (hL : Lawful L) {O : NormOps L} {R : L.Obj → Prop}
    (hR : RigidFor O R) {ε : ZMap L} (hε : NormOps.DegZ O.Deg ε)
    (hr : ∀ i, R (ε.cod.reg i)) (hs : ∀ h, R (ε.cod.sing h)) : TopDeg ε := by
  obtain ⟨hok, hstrict, hsc, hrc, hun⟩ := hε
  have hX := hok.cod_ok
  have idOf : ∀ f, O.Deg f → R (L.tgt f) → f = L.id (L.src f) := fun f hf hu => by
    have e := hR f hf hu
    have : L.src f = L.tgt f := by rw [e, hL.src_id, hL.tgt_id]
    rw [this]; exact e
  have hrcid : ∀ i, ε.regC i = L.id (ε.dom.reg (ε.reg i)) := fun i => by
    have := idOf _ (hrc i) (by rw [hok.regC_tgt]; exact hr i)
    rwa [hok.regC_src] at this
  have hrcid' : ∀ i, ε.regC i = L.id (ε.cod.reg i) := fun i => by
    have e := hrcid i
    have : ε.dom.reg (ε.reg i) = ε.cod.reg i := by
      rw [← hok.regC_tgt i, e, hL.tgt_id]
    rw [e, this]
  have idc : ∀ f, L.MorOK f → ∀ a, L.src f = a → L.comp (L.id a) f = f := by
    rintro f hf a rfl; exact hL.id_comp f hf
  have fwdId : ∀ h, (∀ k, ε.sing k ≠ h) → ε.cod.fwd h = L.id (ε.cod.reg h.castSucc) := by
    intro h hne
    have e1 := hun h hne
    rw [hrcid', idc _ (hX.fwd_ok h) _ (hX.fwd_src h)] at e1
    have := idOf _ e1 (by rw [hX.fwd_tgt h]; exact hs h)
    rwa [hX.fwd_src h] at this
  refine ⟨hok, hstrict, fun j => ?_, hrcid, fwdId, fun h hne => ?_⟩
  · have := idOf _ (hsc j) (by rw [hok.singC_tgt]; exact hs _)
    rwa [hok.singC_src] at this
  · have hem := hok.empty h (by rw [hok.reg_eq]; exact regDual_unhit _ h hne)
    rw [hrcid', hrcid', idc _ (hX.fwd_ok h) _ (hX.fwd_src h),
      idc _ (hX.bwd_ok h) _ (hX.bwd_src h)] at hem
    have hf := fwdId h hne
    have e2 : ε.cod.reg h.succ = ε.cod.reg h.castSucc := by
      rw [← hX.bwd_src h, ← hem, hX.fwd_src h]
    rw [← hem, hf, e2]

variable {sig : Signature}

/-- The 1-slices of every 2-slice of a 3-diagram are unit-free. -/
def Slices1UF (N : (LL sig 3).Obj) : Prop :=
  ∀ X : (LL sig 2).Obj, ((∃ i, Zigzag.reg (L := LL sig 2) N i = X) ∨
      ∃ j, Zigzag.sing (L := LL sig 2) N j = X) →
    (∀ i, UF (labLevel sig) 1 (Zigzag.reg (L := LL sig 1) X i)) ∧
      ∀ j, UF (labLevel sig) 1 (Zigzag.sing (L := LL sig 1) X j)

/-- **The components of a degeneracy into a 3-diagram with unit-free 1-slices only insert weak
units** (`TopDeg`, one level down). -/
theorem deg3_topDeg (hL : LabelLawful sig) {δ : (LL sig 3).Mor}
    (hδ : ((labOps sig).iter 3).Deg δ) (hN : Slices1UF ((LL sig 3).tgt δ)) :
    (∀ i, TopDeg (ZMap.regC (L := LL sig 2) δ i)) ∧
      ∀ j, TopDeg (ZMap.singC (L := LL sig 2) δ j) := by
  change NormOps.DegZ ((labOps sig).iter 2).Deg δ at hδ
  have hR := rigid_iter (lawful_labLevel hL) (fun f => decide ((f : LMor).1 = (f : LMor).2.2)) 1
  have hL1 := (lawful_labLevel hL).iter 1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hc : (LL sig 2).tgt (ZMap.regC (L := LL sig 2) δ i) = δ.cod.reg i := hδ.ok.regC_tgt i
    have h := hN _ (Or.inl ⟨i, rfl⟩)
    change (∀ k, UF _ 1 (Zigzag.reg (L := LL sig 1) (δ.cod.reg i) k)) ∧
      ∀ k, UF _ 1 (Zigzag.sing (L := LL sig 1) (δ.cod.reg i) k) at h
    rw [← hc] at h
    exact topDeg_of_rigid hL1 hR (hδ.regC i) h.1 h.2
  · have hc : (LL sig 2).tgt (ZMap.singC (L := LL sig 2) δ j) = δ.cod.sing (δ.sing j) :=
      hδ.ok.singC_tgt j
    have h := hN _ (Or.inr ⟨δ.sing j, rfl⟩)
    change (∀ k, UF _ 1 (Zigzag.reg (L := LL sig 1) (δ.cod.sing (δ.sing j)) k)) ∧
      ∀ k, UF _ 1 (Zigzag.sing (L := LL sig 1) (δ.cod.sing (δ.sing j)) k) at h
    rw [← hc] at h
    exact topDeg_of_rigid hL1 hR (hδ.singC j) h.1 h.2

/-- **Per-column atomicity with the shape of the degeneracy.** `ColAtomic`'s degeneracy is the
normalisation `δ : nf N → N`. When the 1-slices of `N`'s 2-slices are unit-free, its slice
components are top-level degeneracies of 2-diagrams (`TopDeg`): `N.reg i` and `N.sing (δ.sing j)`
are the corresponding slices of `nf N` with weak-unit cospans inserted at the missed heights,
and the legs agree at the hit heights (`TopDeg.sing_eq`, `TopDeg.fwd_eq`, `TopDeg.bwd_eq`,
`TopDeg.unhit_sing`). -/
theorem colAtomic_shape (hL : LabelLawful P.sig) (hC : ConesNormal P) (hU : ConesUF P)
    {d : Diag 3} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) {D : (LL P.sig 3).Obj}
    (hD : decD P.sig 3 d = some D) {j t v : Nat}
    (hp : (PtOps.iter (labLevel P.sig) 3).le D [.singular j, .singular t, .singular v]
      [.singular j, .singular t, .singular v]) :
    ∃ (N : (LL P.sig 3).Obj) (δ : (LL P.sig 3).Mor),
      nbRes P 3 D [.singular j, .singular t, .singular v] = some N ∧
      ((labOps P.sig).iter 3).Deg δ ∧ (LL P.sig 3).tgt δ = N ∧
      (LL P.sig 3).src δ = nf P.sig 3 N ∧
      UF (labLevel P.sig) 3 ((LL P.sig 3).src δ) ∧
      ((∃ c a, labD P.sig 3 D [.singular j, .singular t, .singular v] = some c ∧
          coneOf P c.gen = some ⟨3, a⟩ ∧ decD P.sig 3 a = some ((LL P.sig 3).src δ)) ∨
        ∃ A : (LL P.sig 2).Obj, (LL P.sig 3).src δ = (Zigzag.identity A : (LL P.sig 3).Obj)) ∧
      (Slices1UF N → (∀ i, TopDeg (ZMap.regC (L := LL P.sig 2) δ i)) ∧
        ∀ j, TopDeg (ZMap.singC (L := LL P.sig 2) δ j)) := by
  obtain ⟨X, hX, hDok⟩ := decD_sound hL 3 hd
  rw [hD] at hX
  obtain rfl := Option.some.inj hX
  obtain ⟨c, G, N, hc, -, hG, hN, hNok, hnf, hGu⟩ :=
    point_nf hL hC hU hDok ((localTyped_iff_D P 3 hD).mp ht _ hp)
  obtain ⟨hdeg, htgt, hsrc⟩ := norm_nf hL 3 hNok
  refine ⟨N, _, hN, hdeg, htgt, hsrc, by rw [hsrc, hnf]; exact hGu, ?_,
    fun h1 => deg3_topDeg hL hdeg (by rw [htgt]; exact h1)⟩
  rw [hsrc, hnf]
  rcases refSide_succ_inv (m := 2) hG with ⟨G₁, -, rfl⟩ | ⟨cg, hcg, hdc⟩
  · exact Or.inr ⟨G₁, rfl⟩
  · exact Or.inl ⟨c, cg, hc, hcg, hdc⟩

end Diagram.Typing
