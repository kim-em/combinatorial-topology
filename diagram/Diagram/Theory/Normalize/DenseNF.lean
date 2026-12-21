module

public import Diagram.Theory.Normalize.Dense
public import Diagram.Theory.Normalize.Relative.Lawful

/-!
# Diagram.Theory.Normalize.DenseNF — validity and stage 2 of the dense normaliser

Continues `Diagram.Theory.Normalize.Dense`.

* **Validity of descended labels** (`ok_of_pull`): if `pull c Y` is a valid zigzag
  for a coarsening `c`, so is `Y`.  No laws of the level are used.
* **Validity of descended maps** (`desc_ok`): a zigzag map `f'` obtained from a
  valid `f : ZMap L` by coarsening both ends (singular map and singular
  components descended along the retained singulars, regular components read at
  any preimage, regular map the Wraith dual) is valid, provided the target
  coarsening only deletes singulars across which `f` has constant regular
  components (the `tgtPin` condition).  The four commutativity conditions transfer
  across a deleted run of the source because both legs of a deleted singular are
  the same identity (so its two composites agree, `fwd_eq_bwd`), and the `inner`
  conditions of `f` chain across the run.  Again no laws of `L` are used.
* `nfD_ok`: **the stage-1 normal form `nfD` of a valid dense 2-diagram is valid.**
* **Stage 2** (`stage2`, `nfFull`): normalise the base interval of `nfD`, labelled
  in `Level.zz L` itself: an element is labelled by its coarse fibre, an incidence
  by its coarse leg *with its components* (the analogue of `Tower2.reclass`, whose
  `B(L)` morphisms forget components).  A base singular is deleted iff its three
  fibres agree and both legs are the identity zigzag map (`stage2_triv_iff`).
  `stage2_universal`: terminal among labelled coarsenings of the base;
  `nfFull_ok`: the full normal form of a valid dense 2-diagram is valid.

Lawfulness of `L` is not needed for any of this: validity is only ever
*transferred* from the input, never produced by composing.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

variable {L : Level}

/-! ## Reading zigzags as labelled intervals -/

theorem ofZigzag_obj_sPos (Z : Zigzag L) (j : Fin Z.len) : (ofZigzag Z).obj (sPos j) = Z.sing j := by
  have h : ¬ (sPos j).val % 2 = 0 := by simp only [sPos_val]; omega
  simp only [ofZigzag, h, ↓reduceDIte]
  exact congrArg Z.sing (Fin.ext (by simp only [sPos_val]; omega))

theorem ofZigzag_obj_rPos (Z : Zigzag L) (i : Fin (Z.len + 1)) : (ofZigzag Z).obj (rPos i) = Z.reg i := by
  have h : (rPos i).val % 2 = 0 := by simp only [rPos_val]; omega
  simp only [ofZigzag, h, ↓reduceDIte]
  exact congrArg Z.reg (Fin.ext (by simp only [rPos_val]; omega))

theorem ofZigzag_triv_iff (Z : Zigzag L) (j : Fin Z.len) :
    (ofZigzag Z).Triv j ↔ Z.reg j.castSucc = Z.sing j ∧ Z.reg j.succ = Z.sing j ∧
      Z.fwd j = L.id (Z.sing j) ∧ Z.bwd j = L.id (Z.sing j) := by
  unfold Triv
  rw [ofZigzag_obj_rPos, ofZigzag_obj_rPos, ofZigzag_obj_sPos]
  rfl

/-! ## Facts about coarsenings -/

section Coarse
variable {k m : ℕ} {c : Pos k → Pos m}

theorem sPos_injective {n : ℕ} {a b : Fin n} (h : sPos a = sPos b) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; simp only [sPos_val] at this; omega)

/-- Positions with images of different parity are compared by their images. -/
theorem IsCoarsening.lt_iff_of_parity (hc : IsCoarsening c) {p q : Pos k}
    (h : (c p).val % 2 ≠ (c q).val % 2) : p < q ↔ c p < c q := by
  constructor
  · intro hpq
    have := hc.mono hpq.le
    exact lt_of_le_of_ne this (fun e => h (by rw [e]))
  · intro hpq
    by_contra hn
    have := hc.mono (not_lt.mp hn)
    exact absurd hpq (not_lt.mpr this)

theorem rIdx_val (j : Fin k) (h : ret c j = true) : (rIdx c j h).val = (c (sPos j)).val / 2 := rfl

theorem rIdx_lt_iff (hc : IsCoarsening c) {j₁ j₂ : Fin k} (h₁ : ret c j₁ = true)
    (h₂ : ret c j₂ = true) : (rIdx c j₁ h₁).val < (rIdx c j₂ h₂).val ↔ j₁ < j₂ := by
  have o₁ := ret_iff.mp h₁
  have o₂ := ret_iff.mp h₂
  rw [rIdx_val, rIdx_val]
  constructor
  · intro h
    by_contra hn
    have := Fin.le_def.mp (hc.mono (show sPos j₂ ≤ sPos j₁ from
      Fin.le_def.mpr (by simp only [sPos_val]; have := not_lt.mp hn; omega)))
    omega
  · intro h
    have hle := Fin.le_def.mp (hc.mono (show sPos j₁ ≤ sPos j₂ from
      Fin.le_def.mpr (by simp only [sPos_val]; omega)))
    have hne : c (sPos j₁) ≠ c (sPos j₂) := fun e => absurd (hc.sing_inj h₁ e) (ne_of_lt h)
    have hne' : (c (sPos j₁)).val ≠ (c (sPos j₂)).val := fun e => hne (Fin.ext e)
    omega

theorem rIdx_le_of_le (hc : IsCoarsening c) {j₁ j₂ : Fin k} (h₁ : ret c j₁ = true)
    (h₂ : ret c j₂ = true) (h : j₁ ≤ j₂) : (rIdx c j₁ h₁).val ≤ (rIdx c j₂ h₂).val := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact ((rIdx_lt_iff hc h₁ h₂).mpr h).le
  · exact le_rfl

theorem pull_fwd_ret (Y : LInt L m) {j : Fin k} (hj : ret c j = true) :
    (pull c Y).fwd j = Y.fwd (rIdx c j hj) := by
  simp only [pull, ret_iff.mp hj, ↓reduceDIte]; rfl

theorem pull_bwd_ret (Y : LInt L m) {j : Fin k} (hj : ret c j = true) :
    (pull c Y).bwd j = Y.bwd (rIdx c j hj) := by
  simp only [pull, ret_iff.mp hj, ↓reduceDIte]; rfl

/-- **Validity descends**: if `pull c Y` is a valid zigzag, so is `Y`. -/
theorem ok_of_pull (hc : IsCoarsening c) {Y : LInt L m} (h : (pull c Y).toZigzag.OK) :
    Y.toZigzag.OK := by
  have hobj : ∀ x : Pos k, L.ObjOK ((pull c Y).obj x) := by
    intro x
    by_cases hx : x.val % 2 = 0
    · have e : x = rPos ⟨x.val / 2, by omega⟩ := Fin.ext (by simp only [rPos_val]; omega)
      rw [e]; exact h.reg_ok _
    · have e : x = sPos ⟨x.val / 2, by omega⟩ := Fin.ext (by simp only [sPos_val]; omega)
      rw [e]; exact h.sing_ok _
  have hobjY : ∀ y : Pos m, L.ObjOK (Y.obj y) := by
    intro y; obtain ⟨x, rfl⟩ := hc.surj y; exact hobj x
  have hrv : ∀ (j : Fin k) (hj : ret c j = true),
      c (rPos j.castSucc) = rPos (rIdx c j hj).castSucc ∧ c (rPos j.succ) = rPos (rIdx c j hj).succ :=
    fun j hj => retained_vals hc (ret_iff.mp hj)
  refine ⟨fun i => hobjY _, fun j => hobjY _, fun j' => ?_, fun j' => ?_, fun j' => ?_, fun j' => ?_,
    fun j' => ?_, fun j' => ?_⟩
  all_goals obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'
  · have := h.fwd_ok j
    simp only [toZigzag, pull_fwd_ret Y hj] at this; exact this
  · have := h.bwd_ok j
    simp only [toZigzag, pull_bwd_ret Y hj] at this; exact this
  · have := h.fwd_src j
    simp only [toZigzag, pull_fwd_ret Y hj, pull_obj, (hrv j hj).1] at this; exact this
  · have := h.fwd_tgt j
    simp only [toZigzag, pull_fwd_ret Y hj, pull_obj, ← sPos_rIdx c j hj] at this; exact this
  · have := h.bwd_src j
    simp only [toZigzag, pull_bwd_ret Y hj, pull_obj, (hrv j hj).2] at this; exact this
  · have := h.bwd_tgt j
    simp only [toZigzag, pull_bwd_ret Y hj, pull_obj, ← sPos_rIdx c j hj] at this; exact this

theorem ok_of_pull_eq {Z : Zigzag L} {c : Pos Z.len → Pos m} (hc : IsCoarsening c) {Y : LInt L m}
    (e : pull c Y = ofZigzag Z) (hZ : Z.OK) : Y.toZigzag.OK :=
  ok_of_pull hc (by rw [e, toZigzag_ofZigzag]; exact hZ)

end Coarse

/-! ## Validity of descended zigzag maps -/

section Desc
variable {f : ZMap L}

/-- The `inner` conditions chain across a run of singulars of one fibre at which
the two composites agree. -/
theorem chain_inner (hf : f.OK) : ∀ (n : ℕ) (j₁ j₂ : Fin f.dom.len), j₂.val = j₁.val + 1 + n →
    f.sing j₁ = f.sing j₂ →
    (∀ u : Fin f.dom.len, j₁ < u → u < j₂ →
      L.comp (f.dom.fwd u) (f.singC u) = L.comp (f.dom.bwd u) (f.singC u)) →
    L.comp (f.dom.bwd j₁) (f.singC j₁) = L.comp (f.dom.fwd j₂) (f.singC j₂) := by
  intro n
  induction n with
  | zero => intro j₁ j₂ h e _; exact hf.inner j₁ j₂ (by omega) e
  | succ n ih =>
    intro j₁ j₂ h e hu
    have hu1 : j₁.val + 1 < f.dom.len := by omega
    have h1 : j₁ < ⟨j₁.val + 1, hu1⟩ := Fin.lt_def.mpr (by simp)
    have h2 : (⟨j₁.val + 1, hu1⟩ : Fin f.dom.len) < j₂ := Fin.lt_def.mpr (by simp; omega)
    have eu : f.sing j₁ = f.sing ⟨j₁.val + 1, hu1⟩ :=
      le_antisymm (hf.mono h1.le) ((hf.mono h2.le).trans e.symm.le)
    rw [hf.inner j₁ ⟨j₁.val + 1, hu1⟩ rfl eu, hu _ h1 h2]
    exact ih _ j₂ (by simp; omega) (eu.symm.trans e) (fun v hv1 hv2 => hu v (h1.trans hv1) hv2)

/-- A function on regular heights that is constant across each singular of a run is
constant on the run. -/
theorem eq_of_run {α : Type} {m : ℕ} (g : Fin (m + 1) → α) : ∀ (n : ℕ) (i₁ i₂ : Fin (m + 1)),
    i₂.val = i₁.val + n → (∀ u : Fin m, i₁.val ≤ u.val → u.val < i₂.val → g u.castSucc = g u.succ) →
    g i₁ = g i₂ := by
  intro n
  induction n with
  | zero => intro i₁ i₂ h _; rw [Fin.ext (show i₁.val = i₂.val by omega)]
  | succ n ih =>
    intro i₁ i₂ h hu
    have hlt : i₁.val + n < m := by omega
    rw [ih i₁ (⟨i₁.val + n, hlt⟩ : Fin m).castSucc (by simp) (fun u h1 h2 => hu u h1 (by
      simp at h2; omega)), hu ⟨i₁.val + n, hlt⟩ (by simp) (by simp; omega)]
    exact congrArg g (Fin.ext (by simp; omega))

/-- Regular components are constant on the fibres of a target coarsening that
deletes only singulars across which they are constant. -/
theorem regC_eq_of_collapse {m' : ℕ} {d : Pos f.cod.len → Pos m'} (hd : IsCoarsening d)
    (htgt : ∀ i : Fin f.cod.len, ret d i = false → f.regC i.castSucc = f.regC i.succ)
    {i₁ i₂ : Fin (f.cod.len + 1)} (e : d (rPos i₁) = d (rPos i₂)) : f.regC i₁ = f.regC i₂ := by
  wlog h : i₁ ≤ i₂ generalizing i₁ i₂
  · exact (this e.symm (le_of_not_ge h)).symm
  apply eq_of_run f.regC (i₂.val - i₁.val) i₁ i₂ (by have := Fin.le_def.mp h; omega)
  intro u h1 h2
  apply htgt u
  have := hd.collapsed (x := rPos i₁) (x' := rPos i₂) (Fin.le_def.mpr (by simp only [rPos_val]; have := Fin.le_def.mp h; omega)) e
    (2 * u.val + 1) (by simp; omega) (by simp; omega)
  have eu : (⟨(2 * u.val + 1) / 2, by omega⟩ : Fin f.cod.len) = u := Fin.ext (by simp; omega)
  rwa [eu] at this

/-- **Validity of a descended zigzag map.**  `f'` is obtained from a valid `f` by
coarsenings `c` of the source and `d` of the target: on retained singulars its
singular map and components are those of `f`, its regular map is the Wraith dual,
and each regular component is that of `f` at some preimage.  If `d` deletes only
singulars across which `f` has constant regular components, `f'` is valid. -/
theorem desc_ok {f f' : ZMap L} (hf : f.OK)
    {c : Pos f.dom.len → Pos f'.dom.len} {d : Pos f.cod.len → Pos f'.cod.len}
    (hc : IsCoarsening c) (hd : IsCoarsening d)
    (pc : pull c (ofZigzag f'.dom) = ofZigzag f.dom) (pd : pull d (ofZigzag f'.cod) = ofZigzag f.cod)
    (hsing : ∀ j (hj : ret c j = true), sPos (f'.sing (rIdx c j hj)) = d (sPos (f.sing j)))
    (hreg : f'.reg = regDual f'.sing)
    (hsingC : ∀ j (hj : ret c j = true), f'.singC (rIdx c j hj) = f.singC j)
    (hregC : ∀ i', ∃ i, d (rPos i) = rPos i' ∧ f'.regC i' = f.regC i)
    (htgt : ∀ i : Fin f.cod.len, ret d i = false → f.regC i.castSucc = f.regC i.succ) :
    f'.OK := by
  have okd : f'.dom.OK := by
    have := ok_of_pull hc (Y := ofZigzag f'.dom) (by rw [pc, toZigzag_ofZigzag]; exact hf.dom_ok)
    rwa [toZigzag_ofZigzag] at this
  have okc : f'.cod.OK := by
    have := ok_of_pull hd (Y := ofZigzag f'.cod) (by rw [pd, toZigzag_ofZigzag]; exact hf.cod_ok)
    rwa [toZigzag_ofZigzag] at this
  have objD : ∀ x, (ofZigzag f.dom).obj x = (ofZigzag f'.dom).obj (c x) := fun x => by rw [← pc]; rfl
  have objC : ∀ y, (ofZigzag f.cod).obj y = (ofZigzag f'.cod).obj (d y) := fun y => by rw [← pd]; rfl
  have singD : ∀ j (hj : ret c j = true), f.dom.sing j = f'.dom.sing (rIdx c j hj) := by
    intro j hj
    rw [← ofZigzag_obj_sPos f.dom j, ← ofZigzag_obj_sPos f'.dom (rIdx c j hj), objD, sPos_rIdx]
  have singCo : ∀ s (hs : ret d s = true), f.cod.sing s = f'.cod.sing (rIdx d s hs) := by
    intro s hs
    rw [← ofZigzag_obj_sPos f.cod s, ← ofZigzag_obj_sPos f'.cod (rIdx d s hs), objC, sPos_rIdx]
  have regD : ∀ i i', c (rPos i) = rPos i' → f.dom.reg i = f'.dom.reg i' := by
    intro i i' e
    rw [← ofZigzag_obj_rPos f.dom i, ← ofZigzag_obj_rPos f'.dom i', objD, e]
  have regCo : ∀ i i', d (rPos i) = rPos i' → f.cod.reg i = f'.cod.reg i' := by
    intro i i' e
    rw [← ofZigzag_obj_rPos f.cod i, ← ofZigzag_obj_rPos f'.cod i', objC, e]
  have fwdD : ∀ j (hj : ret c j = true), f.dom.fwd j = f'.dom.fwd (rIdx c j hj) := by
    intro j hj
    have := congrArg (fun Y => LInt.fwd Y j) pc
    simp only [pull_fwd_ret _ hj] at this
    exact this.symm
  have bwdD : ∀ j (hj : ret c j = true), f.dom.bwd j = f'.dom.bwd (rIdx c j hj) := by
    intro j hj
    have := congrArg (fun Y => LInt.bwd Y j) pc
    simp only [pull_bwd_ret _ hj] at this
    exact this.symm
  have fwdC : ∀ s (hs : ret d s = true), f.cod.fwd s = f'.cod.fwd (rIdx d s hs) := by
    intro s hs
    have := congrArg (fun Y => LInt.fwd Y s) pd
    simp only [pull_fwd_ret _ hs] at this
    exact this.symm
  have bwdC : ∀ s (hs : ret d s = true), f.cod.bwd s = f'.cod.bwd (rIdx d s hs) := by
    intro s hs
    have := congrArg (fun Y => LInt.bwd Y s) pd
    simp only [pull_bwd_ret _ hs] at this
    exact this.symm
  -- both legs of a deleted singular of the source are the same identity
  have phipsi : ∀ u, ret c u = false →
      L.comp (f.dom.fwd u) (f.singC u) = L.comp (f.dom.bwd u) (f.singC u) := by
    intro u hu
    have := triv_pull hc (ofZigzag f'.dom) hu
    rw [pc] at this
    have e : f.dom.fwd u = f.dom.bwd u := this.2.2.1.trans this.2.2.2.symm
    rw [e]
  have sing' : ∀ j (hj : ret c j = true), ∃ hs : ret d (f.sing j) = true,
      f'.sing (rIdx c j hj) = rIdx d (f.sing j) hs := by
    intro j hj
    have e := hsing j hj
    have hs : ret d (f.sing j) = true := ret_iff.mpr (by rw [← e]; simp only [sPos_val]; omega)
    exact ⟨hs, sPos_injective (by rw [e, sPos_rIdx])⟩
  have mono' : Monotone f'.sing := by
    intro a b hab
    obtain ⟨j₁, h₁, rfl⟩ := exists_rIdx hc a
    obtain ⟨j₂, h₂, rfl⟩ := exists_rIdx hc b
    by_cases hj : j₁ ≤ j₂
    · obtain ⟨s₁, e₁⟩ := sing' j₁ h₁
      obtain ⟨s₂, e₂⟩ := sing' j₂ h₂
      rw [e₁, e₂]
      exact Fin.le_def.mpr (rIdx_le_of_le hd s₁ s₂ (hf.mono hj))
    · have h' := rIdx_le_of_le hc h₂ h₁ (le_of_not_ge hj)
      have : rIdx c j₁ h₁ = rIdx c j₂ h₂ := Fin.ext (le_antisymm (Fin.le_def.mp hab) h')
      rw [this]
  have regcomm : ∀ i i', d (rPos i) = rPos i' → c (rPos (f.reg i)) = rPos (f'.reg i') := by
    intro i i' e
    rw [hf.reg_eq, hreg]
    have hev : (c (rPos (regDual f.sing i))).val % 2 = 0 := hc.reg _ (by simp)
    have hlt : (c (rPos (regDual f.sing i))).val / 2 < f'.dom.len + 1 := by
      have := (c (rPos (regDual f.sing i))).isLt; omega
    have hw : c (rPos (regDual f.sing i)) = rPos ⟨_, hlt⟩ := Fin.ext (by simp; omega)
    rw [hw]
    congr 1
    symm
    apply Relative.regDual_ext mono' i' ⟨_, hlt⟩
    intro j'
    obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'
    obtain ⟨hs, e'⟩ := sing' j hj
    rw [e']
    have hodd := ret_iff.mp hj
    have hodds := ret_iff.mp hs
    have a1 : (rIdx c j hj).val < (⟨_, hlt⟩ : Fin (f'.dom.len + 1)).val ↔
        c (sPos j) < c (rPos (regDual f.sing i)) := by
      rw [rIdx_val, Fin.lt_def]; simp only; omega
    have a2 := hc.lt_iff_of_parity (p := sPos j) (q := rPos (regDual f.sing i)) (by omega)
    have a3 : sPos j < rPos (regDual f.sing i) ↔ j.val < (regDual f.sing i).val := by
      rw [Fin.lt_def]; simp only [sPos_val, rPos_val]; omega
    have a4 := Relative.lt_regDual_iff hf.mono j i
    have a5 : (f.sing j).val < i.val ↔ sPos (f.sing j) < rPos i := by
      rw [Fin.lt_def]; simp only [sPos_val, rPos_val]; omega
    have a6 := hd.lt_iff_of_parity (p := sPos (f.sing j)) (q := rPos i)
      (by rw [e]; simp only [rPos_val]; omega)
    have a7 : d (sPos (f.sing j)) < d (rPos i) ↔ (rIdx d (f.sing j) hs).val < i'.val := by
      rw [e, Fin.lt_def, rIdx_val]; simp only [rPos_val]; omega
    rw [a1, ← a2, a3, a4, a5, a6, a7]
  refine
    { dom_ok := okd, cod_ok := okc, mono := mono', reg_eq := hreg,
      singC_ok := ?_, regC_ok := ?_, singC_src := ?_, singC_tgt := ?_, regC_src := ?_,
      regC_tgt := ?_, left := ?_, right := ?_, inner := ?_, empty := ?_ }
  · intro j'; obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'; rw [hsingC j hj]; exact hf.singC_ok j
  · intro i'; obtain ⟨i, -, e⟩ := hregC i'; rw [e]; exact hf.regC_ok i
  · intro j'; obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'; rw [hsingC j hj, hf.singC_src j, singD j hj]
  · intro j'; obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'; obtain ⟨hs, e⟩ := sing' j hj
    rw [hsingC j hj, hf.singC_tgt j, e, singCo _ hs]
  · intro i'; obtain ⟨i, ei, e⟩ := hregC i'; rw [e, hf.regC_src i, regD _ _ (regcomm i i' ei)]
  · intro i'; obtain ⟨i, ei, e⟩ := hregC i'; rw [e, hf.regC_tgt i, regCo _ _ ei]
  · -- left
    intro i' j' h1 h2
    obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'
    obtain ⟨hs, e⟩ := sing' j hj
    rw [e] at h2; subst h2
    obtain ⟨i, ei, eR⟩ := hregC (rIdx d (f.sing j) hs).castSucc
    rw [eR, ← fwdD j hj, hsingC j hj, ← fwdC _ hs,
      regC_eq_of_collapse hd htgt (ei.trans (retained_vals hd (ret_iff.mp hs)).1.symm)]
    have hja : ¬ j.val < (regDual f.sing (f.sing j).castSucc).val := by
      rw [Relative.lt_regDual_iff hf.mono]; simp
    obtain ⟨a, ha⟩ : ∃ a : Fin f.dom.len, a.val = (regDual f.sing (f.sing j).castSucc).val :=
      ⟨⟨(regDual f.sing (f.sing j).castSucc).val, lt_of_le_of_lt (not_lt.mp hja) j.isLt⟩, rfl⟩
    have haj : a ≤ j := Fin.le_def.mpr (by omega)
    have eA : f.sing a = f.sing j := by
      apply le_antisymm (hf.mono haj)
      have := (Relative.lt_regDual_iff hf.mono a (f.sing j).castSucc).not.mp (by omega)
      exact Fin.le_def.mpr (by simp at this; omega)
    have hL := hf.left (f.sing j) a (by rw [hf.reg_eq]; exact Fin.ext ha.symm) eA
    rw [← hL]
    have del : ∀ u : Fin f.dom.len, a ≤ u → u < j → ret c u = false := by
      intro u h1u h2u
      by_contra hu
      simp only [Bool.not_eq_false] at hu
      have eu : f.sing u = f.sing j :=
        le_antisymm (hf.mono h2u.le) (eA.symm.le.trans (hf.mono h1u))
      obtain ⟨hsu, e2⟩ := sing' u hu
      have hlt := (rIdx_lt_iff hc hu hj).mpr h2u
      have := (Relative.lt_regDual_iff mono' (rIdx c u hu) (rIdx d (f.sing j) hs).castSucc).mp
        (by rw [← hreg, h1]; simpa using hlt)
      rw [e2] at this
      simp only [Fin.val_castSucc, rIdx_val] at this
      rw [eu] at this
      exact lt_irrefl _ this
    rcases lt_or_eq_of_le haj with hlt | heq
    · rw [phipsi a (del a le_rfl hlt)]
      exact (chain_inner hf (j.val - a.val - 1) a j (by have := Fin.lt_def.mp hlt; omega) eA
        (fun u h1u h2u => phipsi u (del u h1u.le h2u))).symm
    · rw [heq]
  · -- right
    intro i' j' h1 h2
    obtain ⟨j, hj, rfl⟩ := exists_rIdx hc j'
    obtain ⟨hs, e⟩ := sing' j hj
    rw [e] at h2; subst h2
    obtain ⟨i, ei, eR⟩ := hregC (rIdx d (f.sing j) hs).succ
    rw [eR, ← bwdD j hj, hsingC j hj, ← bwdC _ hs,
      regC_eq_of_collapse hd htgt (ei.trans (retained_vals hd (ret_iff.mp hs)).2.symm)]
    have hjb : j.val < (regDual f.sing (f.sing j).succ).val :=
      (Relative.lt_regDual_iff hf.mono j _).mpr (by simp)
    obtain ⟨b, hb⟩ : ∃ b : Fin f.dom.len, b.val + 1 = (regDual f.sing (f.sing j).succ).val :=
      ⟨⟨(regDual f.sing (f.sing j).succ).val - 1, by
        have := Relative.regDual_val_le f.sing (f.sing j).succ; omega⟩, by simp; omega⟩
    have hbj : j ≤ b := Fin.le_def.mpr (by omega)
    have eB : f.sing b = f.sing j := by
      apply le_antisymm _ (hf.mono hbj)
      have := (Relative.lt_regDual_iff hf.mono b (f.sing j).succ).mp (by omega)
      exact Fin.le_def.mpr (by simp at this; omega)
    have hR := hf.right (f.sing j) b (by rw [hf.reg_eq]; exact Fin.ext (by simp; omega)) eB
    rw [← hR]
    have del : ∀ u : Fin f.dom.len, j < u → u ≤ b → ret c u = false := by
      intro u h1u h2u
      by_contra hu
      simp only [Bool.not_eq_false] at hu
      have eu : f.sing u = f.sing j :=
        le_antisymm ((hf.mono h2u).trans eB.le) (hf.mono h1u.le)
      obtain ⟨hsu, e2⟩ := sing' u hu
      have hlt := (rIdx_lt_iff hc hj hu).mpr h1u
      have := (Relative.lt_regDual_iff mono' (rIdx c u hu) (rIdx d (f.sing j) hs).succ).mpr
        (by rw [e2, Fin.val_succ]; simp only [rIdx_val]; rw [eu]; omega)
      rw [← hreg, h1] at this
      simp only [Fin.val_succ] at this
      omega
    rcases lt_or_eq_of_le hbj with hlt | heq
    · rw [← phipsi b (del b hlt le_rfl)]
      exact chain_inner hf (b.val - j.val - 1) j b (by have := Fin.lt_def.mp hlt; omega) eB.symm
        (fun u h1u h2u => phipsi u (del u h1u h2u.le))
    · rw [heq]
  · -- inner
    intro j₁' j₂' hv he
    obtain ⟨j₁, h₁, rfl⟩ := exists_rIdx hc j₁'
    obtain ⟨j₂, h₂, rfl⟩ := exists_rIdx hc j₂'
    obtain ⟨hs₁, e₁⟩ := sing' j₁ h₁
    obtain ⟨hs₂, e₂⟩ := sing' j₂ h₂
    rw [e₁, e₂] at he
    have es : f.sing j₁ = f.sing j₂ := hd.sing_inj hs₁
      ((sPos_rIdx d _ hs₁).symm.trans ((congrArg sPos he).trans (sPos_rIdx d _ hs₂)))
    have hlt : j₁ < j₂ := (rIdx_lt_iff hc h₁ h₂).mp (by omega)
    rw [← bwdD j₁ h₁, hsingC j₁ h₁, ← fwdD j₂ h₂, hsingC j₂ h₂]
    apply chain_inner hf (j₂.val - j₁.val - 1) j₁ j₂ (by have := Fin.lt_def.mp hlt; omega) es
    intro u h1u h2u
    apply phipsi u
    by_contra hu
    simp only [Bool.not_eq_false] at hu
    have a1 := (rIdx_lt_iff hc h₁ hu).mpr h1u
    have a2 := (rIdx_lt_iff hc hu h₂).mpr h2u
    omega
  · -- empty
    intro i' h
    obtain ⟨s, hs, rfl⟩ := exists_rIdx hd i'
    obtain ⟨i₁, ei₁, eR₁⟩ := hregC (rIdx d s hs).castSucc
    obtain ⟨i₂, ei₂, eR₂⟩ := hregC (rIdx d s hs).succ
    rw [eR₁, eR₂, ← fwdC s hs, ← bwdC s hs,
      regC_eq_of_collapse hd htgt (ei₁.trans (retained_vals hd (ret_iff.mp hs)).1.symm),
      regC_eq_of_collapse hd htgt (ei₂.trans (retained_vals hd (ret_iff.mp hs)).2.symm)]
    by_cases he : regDual f.sing s.castSucc = regDual f.sing s.succ
    · exact hf.empty s (by rw [hf.reg_eq]; exact he)
    · have hle : (regDual f.sing s.castSucc).val ≤ (regDual f.sing s.succ).val :=
        Fin.le_def.mp (regDual_mono _ (Fin.le_def.mpr (by simp)))
      have hlt : (regDual f.sing s.castSucc).val < (regDual f.sing s.succ).val :=
        lt_of_le_of_ne hle (fun e => he (Fin.ext e))
      have hub := Relative.regDual_val_le f.sing s.succ
      obtain ⟨a, ha⟩ : ∃ a : Fin f.dom.len, a.val = (regDual f.sing s.castSucc).val :=
        ⟨⟨(regDual f.sing s.castSucc).val, lt_of_lt_of_le hlt hub⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin f.dom.len, b.val + 1 = (regDual f.sing s.succ).val :=
        ⟨⟨(regDual f.sing s.succ).val - 1, by omega⟩, by simp; omega⟩
      have hab : a ≤ b := Fin.le_def.mpr (by omega)
      have fib : ∀ u : Fin f.dom.len, a ≤ u → u ≤ b → f.sing u = s := by
        intro u h1u h2u
        have x1 := (Relative.lt_regDual_iff hf.mono u s.castSucc).not.mp
          (by have := Fin.le_def.mp h1u; omega)
        have x2 := (Relative.lt_regDual_iff hf.mono u s.succ).mp
          (by have := Fin.le_def.mp h2u; omega)
        simp only [Fin.val_castSucc, Fin.val_succ, not_lt] at x1 x2
        exact Fin.ext (by omega)
      have del : ∀ u : Fin f.dom.len, a ≤ u → u ≤ b → ret c u = false := by
        intro u h1u h2u
        by_contra hu
        simp only [Bool.not_eq_false] at hu
        have fu := fib u h1u h2u
        obtain ⟨hsu, e2⟩ := sing' u hu
        have x1 := (Relative.lt_regDual_iff mono' (rIdx c u hu) (rIdx d s hs).succ).mpr
          (by rw [e2, Fin.val_succ]; simp only [rIdx_val]; rw [fu]; omega)
        have x2 := Relative.lt_regDual_iff mono' (rIdx c u hu) (rIdx d s hs).castSucc
        rw [← hreg] at x1 x2
        rw [h] at x2
        have := x2.mp x1
        rw [e2] at this
        simp only [Fin.val_castSucc, rIdx_val] at this
        rw [fu] at this
        exact lt_irrefl _ this
      have hL := hf.left s a (by rw [hf.reg_eq]; exact Fin.ext ha.symm) (fib a le_rfl hab)
      have hR := hf.right s b (by rw [hf.reg_eq]; exact Fin.ext (by simp; omega)) (fib b hab le_rfl)
      rw [← hL, ← hR, phipsi a (del a le_rfl hab)]
      rcases lt_or_eq_of_le hab with hlt' | rfl
      · rw [chain_inner hf (b.val - a.val - 1) a b (by have := Fin.lt_def.mp hlt'; omega)
          ((fib a le_rfl hab).trans (fib b hab le_rfl).symm)
          (fun u h1u h2u => phipsi u (del u h1u.le h2u.le)), phipsi b (del b hab le_rfl)]
      · rfl

end Desc


/-- `desc_ok` with the ends of `f` identified with given zigzags by equations. -/
theorem desc_ok_cast {f f' : ZMap L} (hf : f.OK) {Zd Zc : Zigzag L} (ed : f.dom = Zd) (ec : f.cod = Zc)
    {c : Pos Zd.len → Pos f'.dom.len} {d : Pos Zc.len → Pos f'.cod.len}
    (hc : IsCoarsening c) (hd : IsCoarsening d)
    (pc : pull c (ofZigzag f'.dom) = ofZigzag Zd) (pd : pull d (ofZigzag f'.cod) = ofZigzag Zc)
    (hsing : ∀ j (hj : ret c j = true), sPos (f'.sing (rIdx c j hj)) =
      d (sPos (Fin.cast (congrArg Zigzag.len ec) (f.sing (Fin.cast (congrArg Zigzag.len ed).symm j)))))
    (hreg : f'.reg = regDual f'.sing)
    (hsingC : ∀ j (hj : ret c j = true),
      f'.singC (rIdx c j hj) = f.singC (Fin.cast (congrArg Zigzag.len ed).symm j))
    (hregC : ∀ i', ∃ i : Fin (Zc.len + 1), d (rPos i) = rPos i' ∧
      f'.regC i' = f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i))
    (htgt : ∀ i : Fin Zc.len, ret d i = false →
      f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.castSucc) =
        f.regC (Fin.cast (congrArg (fun Z => Z.len + 1) ec).symm i.succ)) :
    f'.OK := by
  subst ed ec
  exact desc_ok hf hc hd pc pd (by simpa using hsing) hreg (by simpa using hsingC)
    (by simpa using hregC) (by simpa using htgt)

/-- The regular position read off the section of a coarsening is a preimage. -/
theorem rep_spec {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) (i' : Fin (m + 1)) :
    c (rPos (⟨(sec c (rPos i')).val / 2, by have := (sec c (rPos i')).isLt; omega⟩ : Fin (k + 1))) =
      rPos i' := by
  have hs := sec_spec hc.surj (rPos i')
  have hlt := (sec c (rPos i')).isLt
  by_cases hx : (sec c (rPos i')).val % 2 = 0
  · have e : (rPos (⟨(sec c (rPos i')).val / 2, by omega⟩ : Fin (k + 1)) : Pos k) = sec c (rPos i') :=
      Fin.ext (by simp only [rPos_val]; omega)
    rw [e, hs]
  · have hx' : (sec c (rPos i')).val / 2 < k := by omega
    have e2 : (sPos (⟨_, hx'⟩ : Fin k)) = sec c (rPos i') := Fin.ext (by simp only [sPos_val]; omega)
    have hr : ret c ⟨_, hx'⟩ = false := by
      have h2 : ¬ (c (sPos (⟨_, hx'⟩ : Fin k))).val % 2 = 1 := by
        rw [e2, hs]; simp only [rPos_val]; omega
      simpa [ret] using h2
    have := (deleted_vals hc hr).1
    have e1 : (rPos (⟨_, hx'⟩ : Fin k).castSucc : Pos k) =
        rPos (⟨(sec c (rPos i')).val / 2, by omega⟩ : Fin (k + 1)) := Fin.ext (by simp)
    rw [e1, e2, hs] at this
    exact this

/-! ## Validity of the stage-1 normal form -/

namespace Dense

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem fib_ok {D : D2 L} (hD : D.OK) (p : Pos D.len) : (fib D p).OK := by
  unfold fib
  by_cases h : p.val % 2 = 0
  · simp only [h, ↓reduceDIte]; exact hD.reg_ok _
  · simp only [h, ↓reduceDIte]; exact hD.sing_ok _

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
theorem arrMap_ok {D : D2 L} (hD : D.OK) (a : Fin (2 * D.len)) : (arrMap D a).OK := by
  unfold arrMap
  by_cases h : a.val % 2 = 0
  · simp only [h, ↓reduceIte]; exact hD.fwd_ok _
  · simp only [h, ↓reduceIte]; exact hD.bwd_ok _

theorem ofZigzag_cz (D : D2 L) (hD : Typed D) (p : Pos D.len) :
    pull ((normalizeD D hD).fib p).map (ofZigzag (cz D hD p)) = ofZigzag (fib D p) :=
  (congrArg (pull ((normalizeD D hD).fib p).map) (ofZigzag_toZigzag _)).trans
    ((normalizeD D hD).fib p).pull_eq

/-- The coarse fibres of a valid dense 2-diagram are valid. -/
theorem cz_ok {D : D2 L} (hD : D.OK) (p : Pos D.len) : (cz D (Typed.of_ok hD) p).OK := by
  have := ok_of_pull_eq ((normalizeD D (Typed.of_ok hD)).fib p).isCoarsening
    (ofZigzag_cz D (Typed.of_ok hD) p) (fib_ok hD p)
  exact (toZigzag_ofZigzag (cz D (Typed.of_ok hD) p)) ▸ this

/-- **The coarse legs of a valid dense 2-diagram are valid zigzag maps.** -/
theorem coarseMap_ok {D : D2 L} (hD : D.OK) (a : Fin (2 * D.len)) :
    (coarseMap D (Typed.of_ok hD) a).OK := by
  have hT := Typed.of_ok hD
  refine desc_ok_cast (arrMap_ok hD a) (arrMap_dom hT a) (arrMap_cod hT a)
    ((normalizeD D hT).fib (arrSrc a)).isCoarsening ((normalizeD D hT).fib (arrTgt a)).isCoarsening
    (ofZigzag_cz D hT _) (ofZigzag_cz D hT _) ?_ rfl (fun j hj => singC_nfD D hT a j hj) ?_ ?_
  · intro j hj
    exact (congrArg sPos ((normalizeD D hT).coarseSing_rIdx a j hj)).trans (sPos_rIdx _ _ _)
  · intro i'
    exact ⟨_, rep_spec ((normalizeD D hT).fib (arrTgt a)).isCoarsening i', rfl⟩
  · intro i hi
    exact (dropped_redundant D hT (arrTgt a) i hi).2.2 a rfl (by rw [arrMap_cod hT a]; exact i.isLt)

/-- **The stage-1 normal form of a valid dense 2-diagram is valid.**  No laws of
`L` are needed. -/
theorem nfD_ok {D : D2 L} (hD : D.OK) : (nfD D (Typed.of_ok hD)).OK where
  reg_ok _ := cz_ok hD _
  sing_ok _ := cz_ok hD _
  fwd_ok _ := coarseMap_ok hD _
  bwd_ok _ := coarseMap_ok hD _
  fwd_src := (typed_nfD D _).fwd_src
  fwd_tgt := (typed_nfD D _).fwd_tgt
  bwd_src := (typed_nfD D _).bwd_src
  bwd_tgt := (typed_nfD D _).bwd_tgt

end

end Dense

/-! ## Decidable structural equality of zigzags and zigzag maps -/

section DecEq
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

instance : DecidableEq (Zigzag L) := fun Z W => decidable_of_iff _ (zigzagBEq_iff Z W)

/-- Structural equality of dense zigzag maps (relation 1), as a Boolean check. -/
def zmapBEq (f g : ZMap L) : Bool :=
  if h : f.dom = g.dom ∧ f.cod = g.cod then
    (List.finRange f.dom.len).all (fun j =>
        decide ((f.sing j).val = (g.sing (Fin.cast (congrArg Zigzag.len h.1) j)).val)) &&
      (List.finRange (f.cod.len + 1)).all (fun i =>
        decide ((f.reg i).val = (g.reg (Fin.cast (congrArg (fun Z => Z.len + 1) h.2) i)).val)) &&
      (List.finRange f.dom.len).all (fun j =>
        decide (f.singC j = g.singC (Fin.cast (congrArg Zigzag.len h.1) j))) &&
      (List.finRange (f.cod.len + 1)).all (fun i =>
        decide (f.regC i = g.regC (Fin.cast (congrArg (fun Z => Z.len + 1) h.2) i)))
  else false

theorem zmapBEq_iff (f g : ZMap L) : zmapBEq f g = true ↔ f = g := by
  constructor
  · intro h
    unfold zmapBEq at h
    split at h
    · rename_i hdc
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      exact Relative.ZMap.ext' hdc.1 hdc.2 h1 h2 h3 h4
    · cases h
  · rintro rfl
    simp [zmapBEq]

instance : DecidableEq (ZMap L) := fun f g => decidable_of_iff _ (zmapBEq_iff f g)

instance : DecidableEq (Level.zz L).Obj := inferInstanceAs (DecidableEq (Zigzag L))
instance : DecidableEq (Level.zz L).Mor := inferInstanceAs (DecidableEq (ZMap L))

end DecEq

/-! ## Stage 2: the base interval -/

namespace Dense

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- **Reclassification**: the stage-1 normal form as a labelled base interval in
`Level.zz L`.  Elements are labelled by coarse fibres, incidences by coarse legs
*with their components* (cf. `Tower2.reclass`, whose `B(L)` labels keep only the
singular functions). -/
def base (D : D2 L) (hD : Typed D) : LInt (Level.zz L) D.len := ofZigzag (nfD D hD)

/-- **Stage 2**: strict normalisation of the base interval. -/
def stage2 (D : D2 L) (hD : Typed D) : LCoarsening (base D hD) := normalize (base D hD)

/-- **The full strict normal form** of a dense 2-diagram: stage 1 (the top bundle
over the fixed base, with pins), then stage 2 (the base). -/
def nfFull (D : D2 L) (hD : Typed D) : D2 L := (stage2 D hD).tgt.toZigzag

theorem nfFull_eq_nf (D : D2 L) (hD : Typed D) : nfFull D hD = nf (nfD D hD) := rfl

/-- Stage 2 is terminal among labelled coarsenings of the base interval. -/
theorem stage2_universal (D : D2 L) (hD : Typed D) : (stage2 D hD).IsTerminal :=
  normalize_universal _

/-- A base singular is trivially labelled iff its three coarse fibres agree and both
coarse legs are the identity zigzag map (identity singular and regular maps,
identity components). -/
theorem base_triv_iff (D : D2 L) (hD : Typed D) (J : Fin D.len) :
    (base D hD).Triv J ↔
      (nfD D hD).reg J.castSucc = (nfD D hD).sing J ∧ (nfD D hD).reg J.succ = (nfD D hD).sing J ∧
        (nfD D hD).fwd J = ZMap.id ((nfD D hD).sing J) ∧
        (nfD D hD).bwd J = ZMap.id ((nfD D hD).sing J) := by
  exact ofZigzag_triv_iff (nfD D hD) J

/-- **Stage 2 deletes exactly the trivially labelled base singulars.** -/
theorem stage2_ret_eq_false_iff (D : D2 L) (hD : Typed D) (J : Fin D.len) :
    ret (stage2 D hD).map J = false ↔
      (nfD D hD).reg J.castSucc = (nfD D hD).sing J ∧ (nfD D hD).reg J.succ = (nfD D hD).sing J ∧
        (nfD D hD).fwd J = ZMap.id ((nfD D hD).sing J) ∧
        (nfD D hD).bwd J = ZMap.id ((nfD D hD).sing J) := by
  rw [stage2, ret_normalize, nonTriv_eq_false, base_triv_iff]

/-- Stage 2 keeps the coarse legs at retained base singulars. -/
theorem nfFull_fwd (D : D2 L) (hD : Typed D) (J : Fin D.len) (hJ : ret (stage2 D hD).map J = true) :
    (nfFull D hD).fwd (rIdx _ J hJ) = (nfD D hD).fwd J := by
  have := congrArg (fun Y => LInt.fwd Y J) (stage2 D hD).pull_eq
  simp only [pull_fwd_ret _ hJ] at this
  exact this

theorem nfFull_bwd (D : D2 L) (hD : Typed D) (J : Fin D.len) (hJ : ret (stage2 D hD).map J = true) :
    (nfFull D hD).bwd (rIdx _ J hJ) = (nfD D hD).bwd J := by
  have := congrArg (fun Y => LInt.bwd Y J) (stage2 D hD).pull_eq
  simp only [pull_bwd_ret _ hJ] at this
  exact this

/-- **The full normal form of a valid dense 2-diagram is valid.** -/
theorem nfFull_ok {D : D2 L} (hD : D.OK) : (nfFull D (Typed.of_ok hD)).OK :=
  ok_of_pull_eq (Z := nfD D (Typed.of_ok hD)) (stage2 D (Typed.of_ok hD)).isCoarsening
    (stage2 D (Typed.of_ok hD)).pull_eq
    (nfD_ok hD)

/-- Stage 2 is idempotent. -/
theorem nf_nfFull (D : D2 L) (hD : Typed D) : nf (nfFull D hD) = nfFull D hD := nf_idem _

end

end Dense

end Diagram.Theory.Normalize

end
