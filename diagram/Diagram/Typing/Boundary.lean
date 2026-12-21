module

public import Diagram.Typing.Embed

/-!
# Diagram.Typing.Boundary — boundaries of typed diagrams are typed

A point of a regular slice of a dense `(m+1)`-diagram is a point of the diagram, whose
restricted neighbourhood is the identity on the slice's (`nbRes_reg'`). If its generator has
dimension at most `m`, the reference side is an identity too, and normal forms of identities are
identities of normal forms (`nf_identity`). So regular slices of typed diagrams are typed
(`localTypedD_reg`), provided no generator of dimension `m + 1` labels a regular point. That is
excluded when atomic cones do not normalise to identities (`ConesNondeg`), which is a property of
the presentation alone.

For codes: the source and target of a checked typed code are typed (`localTyped_src`,
`localTyped_tgt`), and checked codes split along composites (`localTyped_comp_check`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

/-- **Atomic cones are not degenerate**: no atomic cone normalises to an identity. -/
def ConesNondeg (P : CheckedPres) : Prop :=
  ∀ (g : Gen) (m : Nat) (cg : Diag (m + 1)) (G : (LL P.sig (m + 1)).Obj),
    coneOf P g = some ⟨m + 1, cg⟩ → decD P.sig (m + 1) cg = some G →
      ∀ N : (LL P.sig m).Obj, nf P.sig (m + 1) G ≠ (Zigzag.identity N : (LL P.sig (m + 1)).Obj)

variable {P : CheckedPres}

/-- One cone is non-degenerate: its normal form is not of length 0. -/
def coneNondeg? (sig : Signature) : Option (Σ n, Diag n) → Bool
  | some ⟨m + 1, cg⟩ => match decD sig (m + 1) cg with
    | some G => (show Zigzag (LL sig m) from nf sig (m + 1) G).len != 0
    | none => true
  | _ => true

/-- **The decision procedure for `ConesNondeg`**: every atomic cone of the presentation is
non-degenerate. -/
def conesNondeg? (P : CheckedPres) : Bool := P.cones.all (coneNondeg? P.sig)

theorem conesNondeg?_sound {P : CheckedPres} (h : conesNondeg? P = true) : ConesNondeg P := by
  intro g m cg G hc hd N he
  unfold coneOf at hc
  split at hc
  · rename_i c hgc
    split at hc
    · obtain rfl := Option.some.inj hc
      have hmem : some ⟨m + 1, cg⟩ ∈ P.cones := List.mem_of_getElem? hgc
      have := List.all_eq_true.mp h _ hmem
      simp only [coneNondeg?, hd, he, bne_iff_ne, ne_eq] at this
      exact this rfl
    · cases hc
  · cases hc


/-- The reference side one dimension up is the identity on the reference side, or the cone of a
generator of exactly that dimension. -/
theorem refSide_succ_inv {m : Nat} {c : Cell0} {G : (LL P.sig (m + 1)).Obj}
    (h : refSide P (m + 1) c = some G) :
    (∃ G₁, refSide P m c = some G₁ ∧ G = (Zigzag.identity G₁ : (LL P.sig (m + 1)).Obj)) ∨
      ∃ cg, coneOf P c.gen = some ⟨m + 1, cg⟩ ∧ decD P.sig (m + 1) cg = some G := by
  unfold refSide at h ⊢
  rcases hc : coneOf P c.gen with _ | ⟨k, cg⟩
  · rw [hc] at h; cases h
  rw [hc] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
  rcases hd : decD P.sig k cg with _ | G₀
  · rw [hd] at h; cases h
  rw [hd] at h
  simp only [Option.bind_some] at h ⊢
  by_cases hk : k = m + 1
  · subst hk
    right
    simp only [idTo, ↓reduceDIte, Option.some.injEq] at h
    exact ⟨cg, rfl, by rw [hd, h]⟩
  · left
    simp only [idTo, hk, ↓reduceDIte] at h
    rcases h1 : idTo P.sig k m G₀ with _ | G₁
    · rw [h1] at h; cases h
    rw [h1] at h
    exact ⟨G₁, rfl, (Option.some.inj h).symm⟩

theorem identity_inj {L : Level} {A B : L.Obj} (h : Zigzag.identity A = Zigzag.identity B) :
    A = B := congrArg (fun Z : Zigzag L => Z.reg 0) h

/-- **Regular slices of typed diagrams are typed**, when atomic cones are not degenerate. -/
theorem localTypedD_reg (hN : ConesNondeg P) {m : Nat} {Z : Zigzag (LL P.sig m)}
    (hZ : LocalTypedD P (m + 1) Z) (i : Fin (Z.len + 1)) : LocalTypedD P m (Z.reg i) := by
  intro p hp
  have hx := hZ (.regular i.val :: p) ((le_reg_iff Z i.val p).mpr ⟨i.isLt, hp⟩)
  obtain ⟨c, hc, hpos, G, hG, N, hNr, hnf⟩ := (pointTypedD_iff P (m + 1) Z _).mp hx
  rw [labD_reg' Z i] at hc
  rw [nbRes_reg' Z i] at hNr
  unfold resReg at hNr
  have hN0 : ∃ N₀, nbRes P m (Z.reg i) p = some N₀ ∧
      N = (Zigzag.identity N₀ : (LL P.sig (m + 1)).Obj) := by
    revert hNr
    unfold nbRes
    rcases (NbOps.iter (labLevel P.sig) m).nbhd (Z.reg i) p with _ | e
    · intro h; cases h
    · simp only [Option.bind_some]
      rcases (NbOps.iter (labLevel P.sig) m).restrict (Z.reg i) e with _ | N₀
      · intro h; cases h
      · intro h; exact ⟨N₀, rfl, (Option.some.inj h).symm⟩
  obtain ⟨N₀, hN₀, rfl⟩ := hN0
  rw [nf_identity] at hnf
  rcases refSide_succ_inv hG with ⟨G₁, hG₁, rfl⟩ | ⟨cg, hcg, hdec⟩
  · rw [nf_identity] at hnf
    exact (pointTypedD_iff P m _ p).mpr ⟨c, hc, hpos, G₁, hG₁, N₀, hN₀, identity_inj hnf⟩
  · exact absurd hnf.symm (hN c.gen m cg G hcg hdec _)

variable {sig : Signature}

/-- The source of a code decodes to the first regular slice. -/
theorem decD_src {n : Nat} {d : Diag (n + 1)} {X : (LL sig (n + 1)).Obj}
    (hX : decD sig (n + 1) d = some X) :
    decD sig n d.src = some ((show Zigzag (LL sig n) from X).reg 0) := by
  let _ := instInhabitedDiag n
  obtain ⟨sl, hsl, -, hreg, -⟩ := decZ_some (o := ops sig n) (L := LL sig n)
    (dO := (dec sig n).1) (dM := (dec sig n).2) (d := (show DiagN (Diag n) (Rew n) from d)) hX
  have e := hreg 0
  simp only [Fin.val_zero, Nat.mul_zero] at e
  rw [slicesAux_head hsl] at e
  exact e

/-- **The target of a checked typed code is typed.** -/
theorem localTyped_tgt (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat} {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) {t : Diag n} (ht : d.tgt P.sig = .ok t)
    (hdt : LocalTyped P (n + 1) d) : LocalTyped P n t := by
  obtain ⟨X, hX, -⟩ := decD_sound hL (n + 1) hd
  rw [localTyped_iff_D P _ hX] at hdt
  rw [localTyped_iff_D P _ (decD_tgt hX ht)]
  exact localTypedD_reg hN hdt _

/-- **The source of a checked typed code is typed.** -/
theorem localTyped_src (hL : LabelLawful P.sig) (hN : ConesNondeg P) {n : Nat} {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) (hdt : LocalTyped P (n + 1) d) : LocalTyped P n d.src := by
  obtain ⟨X, hX, -⟩ := decD_sound hL (n + 1) hd
  rw [localTyped_iff_D P _ hX] at hdt
  rw [localTyped_iff_D P _ (decD_src hX)]
  exact localTypedD_reg hN hdt _

/-- **Composites of checked codes**, typed iff both parts are. -/
theorem localTyped_comp_check (hL : LabelLawful P.sig) {n : Nat} {d e : Diag (n + 1)}
    (h : (Diag.comp d e).check P.sig = .ok ()) (hde : d.tgt P.sig = .ok e.src) :
    LocalTyped P (n + 1) (Diag.comp d e) ↔ LocalTyped P (n + 1) d ∧ LocalTyped P (n + 1) e := by
  have hd : d.check P.sig = .ok () := check_prefix (b := e.cospans) h
  have he : e.check P.sig = .ok () := by
    have := check_suffix (a := d.cospans) (b := e.cospans) h hde
    exact this
  obtain ⟨X, hX, -⟩ := decD_sound hL (n + 1) hd
  obtain ⟨Y, hY, -⟩ := decD_sound hL (n + 1) he
  exact localTyped_comp hX hY hde

/-- **Globularity of checked codes**: the target of a checked code has the source's boundary. -/
theorem tgt_glob {n : Nat} {d : Diag (n + 2)} (hd : d.check sig = .ok ()) {t : Diag (n + 1)}
    (ht : d.tgt sig = .ok t) : t.src = d.src.src ∧ t.tgt sig = d.src.tgt sig := by
  let _ := instInhabitedDiag n
  change (do (ops sig (n + 1)).checkD d.src; walkCheck (ops sig (n + 1)) 0 d.src d.cospans) =
    Except.ok () at hd
  obtain ⟨⟨⟩, -, hw⟩ := bind_ok.mp hd
  rw [Diag.tgt_eq_walkEnd] at ht
  obtain ⟨h1, h2⟩ := walk_glob (o := ops sig n) (fwdSound_ops sig n) (bwd_cod_ops sig n).1
    _ 0 _ _ hw ht
  exact ⟨h1, by rw [Diag.tgt_eq_walkEnd, Diag.tgt_eq_walkEnd]; exact h2⟩

end Diagram.Typing
