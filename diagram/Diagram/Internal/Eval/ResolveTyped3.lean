module

public import Diagram.Internal.Eval.Resolve3H
public import Diagram.Internal.Expand
public import Diagram.Internal.CompCheck
public import Diagram.Internal.Dense

/-!
# Diagram.Internal.Eval.ResolveTyped3 — toward the resolution theorem in dimension 3 (PLAN §7.1 K1)

`ConeClassified P d`: every cone of every cospan of the 3-code `d` is a disjoint merge cone of
its leg. At its target height (`tgtHt`) the other leg has a cone with the same target, or no
cone, and then the cone is a pure contraction (a contraction opposite a keep). This
is the conclusion of K2's `cone3_classify` for checked, locally typed 3-diagrams with no weak
units in their slices (`UF3`). It is taken here as a hypothesis until that lemma lands.

* `ConeClassified.merge`: the merge cone of a cone.
* `readLeg_of`, `decodeStep_of_classified`: under `Tagged`, `Tagged3` and `Tagged3Bwd`, every
  cospan of a classified 3-code is read as a step (`decodeStep`), whose cones are the readings of
  their codes (`MStep.Read`).
* `seq3Apply_cellsAux`, `seq3Apply_partner`, `keep_strip`: toward `StepsLand`, the `apply`
  condition of `MCospOK` for partners whose items agree up to source heights (`MItem.strip`),
  and for a cone with no 3-cells and its keep.
* `StepsLand`: the one-cospan lemma, as a named hypothesis. From heights that code the regular
  slice below a cospan, the step read off it is typed (`MStep.OK`), and the heights after it code
  the regular slice above. Proving it means deriving the conditions of `MCospOK` (the sorts, the
  3-cells, and the slice bookkeeping) from the checker. It is open.
* `resolve3H_of_land`, `Cell.resolve3H?_isSome_of_typed`: **the resolution theorem in dimension
  3**, from `ConeClassified` and `StepsLand`. With `evalCell3H_unique`, a checked 3-cell then has
  a value that depends only on its code.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

/-- The cones of a leg. -/
abbrev legCones (r : Rew 2) : List (Cone (Rew 1)) := r

/-- The height of the target of the `q`-th cone of a leg in the singular slice: its index, less
`n - 1` for each earlier cone with `n` source heights. -/
def tgtHt (r : List (Cone (Rew 1))) (q : Nat) : Int :=
  ((r[q]?.map (·.index)).getD 0 : Int) -
    ((r.take q).map fun k => (k.body.source.length : Int) - 1).sum

/-- **Every cone of the 3-code `d` is a disjoint merge cone.** The opposite leg either has a cone
with the same target at the same singular height, or none at that height, and then the cone is
a pure contraction (no 3-cells). This is the conclusion of K2's `cone3_classify`. -/
def ConeClassified (P : CheckedPres) (d : Diag 3) : Prop :=
  ∀ (j : Nat) (c : Cospan (Rew 2)) (b : Bool) (q : Nat) (k : Cone (Rew 1)),
    (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c →
    (legCones (if b then c.bwd else c.fwd))[q]? = some k →
    ∃ m : MergeG, m.back = b ∧ m.cone P = some k ∧ m.Disjoint P ∧
      ((∃ q' k', (legCones (if b then c.fwd else c.bwd))[q']? = some k' ∧
          k'.body.target = k.body.target ∧
          tgtHt (if b then c.fwd else c.bwd) q' = tgtHt (if b then c.bwd else c.fwd) q) ∨
        (m.gens = [] ∧ ∀ q' k', (legCones (if b then c.fwd else c.bwd))[q']? = some k' →
          tgtHt (if b then c.fwd else c.bwd) q' ≠ tgtHt (if b then c.bwd else c.fwd) q))

namespace ConeClassified

variable {P : CheckedPres} {d : Diag 3} (h : ConeClassified P d) {j : Nat} {c : Cospan (Rew 2)}
  {b : Bool} {q : Nat} {k : Cone (Rew 1)}
include h

/-- A cone of a classified 3-code is a disjoint merge cone of its leg. -/
theorem merge (hc : (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c)
    (hk : (legCones (if b then c.bwd else c.fwd))[q]? = some k) :
    ∃ m : MergeG, m.back = b ∧ m.cone P = some k ∧ m.Disjoint P := by
  obtain ⟨m, h1, h2, h3, -⟩ := h j c b q k hc hk
  exact ⟨m, h1, h2, h3⟩

end ConeClassified

/-! ## Classified cospans are read -/

section Decode

variable {P : CheckedPres}

/-- A leg whose cones are codes of disjoint merge cones is read cone by cone, and the readings
have the leg as their codes. -/
theorem readLeg_of (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {b : Bool} :
    (ks : List (Cone (Rew 1))) →
    (∀ (q : Nat) (k : Cone (Rew 1)), ks[q]? = some k →
      ∃ m : MergeG, m.back = b ∧ m.cone P = some k ∧ m.Disjoint P) →
    ∃ F, ks.mapM (readMergeG P b) = some F ∧ F.mapM (·.cone P) = some ks
  | [], _ => ⟨[], rfl, rfl⟩
  | k :: ks, h => by
    obtain ⟨m, hb, hm, hd⟩ := h 0 k rfl
    have hs := readMergeG_isSome hT hT3 hT3b hm hd
    rw [hb] at hs
    obtain ⟨m₀, hm₀⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨F, hF, hF'⟩ := readLeg_of hT hT3 hT3b ks fun q k' hk' => h (q + 1) k' hk'
    refine ⟨m₀ :: F, ?_, ?_⟩
    · simp [List.mapM_cons, hm₀, hF]
    · simp [List.mapM_cons, (readMergeG_sound hm₀).1, hF']

/-- **A cospan of a classified 3-code is read as a step**, whose cones are the readings of their
codes. -/
theorem decodeStep_of_classified (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P)
    {d : Diag 3} (h : ConeClassified P d) {j : Nat} {c : Cospan (Rew 2)}
    (hc : (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c) :
    ∃ s, decodeStep P c = some s ∧ s.Read P ∧ s.code P = some c := by
  obtain ⟨F, hF, hF'⟩ := readLeg_of hT hT3 hT3b (b := false)
    (show List (Cone (Rew 1)) from c.fwd) fun q k hk => h.merge (b := false) hc hk
  obtain ⟨B, hB, hB'⟩ := readLeg_of hT hT3 hT3b (b := true)
    (show List (Cone (Rew 1)) from c.bwd) fun q k hk => h.merge (b := true) hc hk
  have hcode : (MStep.mk F B).code P = some c := by
    simp only [MStep.code, hF', hB']
    rfl
  refine ⟨⟨F, B⟩, ?_, ⟨?_, ?_⟩, hcode⟩
  · simp only [decodeStep, hF, hB, hcode, ↓reduceIte]
  · show F.mapM (fun m => (m.cone P).bind (readMergeG P false)) = some F
    rw [mapM_bind, hF']; exact hF
  · show B.mapM (fun m => (m.cone P).bind (readMergeG P true)) = some B
    rw [mapM_bind, hB']; exact hB

end Decode

/-! ## Toward the one-cospan lemma: the 3-cells end at the partner's canonical order -/

section Apply

variable (P : CheckedPres)

theorem shiftEvs_length (k : Nat) : (es : List Event) → (shiftEvs k es).length = es.length
  | [] => rfl
  | _ :: es => by simp [shiftEvs, shiftEvs_length k es]

/-- The 3-cells of items, after `A`, take their source events to their target events. -/
theorem seq3Apply_cellsAux : (R : List MItem) → (A : List Event) →
    seq3Apply P (A ++ canonAux P false R) (cellsAux P A.length R) = A ++ canonAux P true R
  | [], A => by simp [canonAux, cellsAux, seq3Apply]
  | .ev o i _ :: r, A => by
    have := seq3Apply_cellsAux r (A ++ [(o, i)])
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at this
    simpa [canonAux, cellsAux] using this
  | .cell o g _ :: r, A => by
    rcases hd : bd3Ev? P g with _ | d
    · simpa [canonAux, cellsAux, hd] using seq3Apply_cellsAux r A
    · have ih := seq3Apply_cellsAux r (A ++ shiftEvs o d.es')
      simp only [List.append_assoc, List.length_append, shiftEvs_length] at ih
      simp only [canonAux, cellsAux, hd, seq3Apply, ev3Apply, ev3ApplyAt, Bool.false_eq_true,
        ↓reduceIte]
      have e1 : (A ++ (shiftEvs o d.es ++ canonAux P false r)).take A.length = A := by simp
      have e2 : (A ++ (shiftEvs o d.es ++ canonAux P false r)).drop (A.length + d.es.length) =
          canonAux P false r := by
        rw [← shiftEvs_length o d.es, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, Nat.add_sub_cancel_left, List.drop_left]
      rw [e1, e2]
      exact ih

/-- An item with its source heights forgotten. -/
def MItem.strip : MItem → MItem
  | .ev o i _ => .ev o i 0
  | .cell o g _ => .cell o g []

theorem canonAux_strip (t : Bool) : (R : List MItem) →
    canonAux P t (R.map MItem.strip) = canonAux P t R
  | [] => rfl
  | .ev o i _ :: r => by simp [canonAux, MItem.strip, canonAux_strip t r]
  | .cell o g _ :: r => by simp [canonAux, MItem.strip, canonAux_strip t r]

/-- **The 3-cells of a forward cone end at the canonical order of a partner** whose items agree
with its own up to source heights. -/
theorem seq3Apply_partner {m m' : MergeG} (hb : m.back = false) (hb' : m'.back = true)
    (h : m.items.map MItem.strip = m'.items.map MItem.strip) :
    seq3Apply P (m.canon P) (m.cells P) = m'.canon P := by
  have := seq3Apply_cellsAux P m.items.reverse []
  simp only [List.nil_append, List.length_nil] at this
  simp only [MergeG.canon, MergeG.cells, hb, hb', this]
  rw [← canonAux_strip P true m.items.reverse, ← canonAux_strip P true m'.items.reverse,
    List.map_reverse, List.map_reverse, h]

theorem keep_strip_aux : (l : List MItem) →
    l.filterMap (fun | .cell o g _ => some (o, g) | .ev .. => none) = [] →
    l.map MItem.strip = l.map (fun it => MItem.strip (.ev it.off it.gen 0))
  | [], _ => rfl
  | .ev o i h :: l, hg => by
    simp only [List.filterMap_cons] at hg
    simp [keep_strip_aux l hg, MItem.strip, MItem.off, MItem.gen]
  | .cell o g hts :: l, hg => by simp at hg

/-- A forward cone with no 3-cells agrees with its keep up to source heights. -/
theorem keep_strip {m : MergeG} (hg : m.gens = []) (j : Nat) (b : Bool) :
    m.items.map MItem.strip = (m.keep j b).items.map MItem.strip := by
  simp only [MergeG.keep, List.map_map]
  exact keep_strip_aux m.items hg

end Apply

/-! ## The resolution theorem, from the one-cospan lemma -/

section Chain

variable (P : CheckedPres)

/-- **Every cospan lands** (the one-cospan lemma, open): from heights typed on `w` that code the
regular slice below a cospan, the step read off the cospan is typed, and the heights after it
code the regular slice above. This is the analogue in dimension 3 of `height_of_typed`. Its
proof derives the conditions of `MCospOK` (the sorts and the 3-cells) from the checker. -/
def StepsLand (d : Diag 3) (sl : List (Diag 2)) (a b : Nat) (w : Word) : Prop :=
  ∀ (j : Nat) (c : Cospan (Rew 2)) (hs : List (List Event)) (s : MStep),
    (show List (Cospan (Rew 2)) from d.cospans)[j]? = some c →
    heightsCode P hs = some (sl.getD (2 * j) default).cospans → seqOK P a b w (flat hs) →
    decodeStep P c = some s →
    s.OK P a b w hs ∧ heightsCode P (s.next P hs) = some (sl.getD (2 * (j + 1)) default).cospans

variable {P}

/-- The cospans of a classified 3-code resolve from heights coding a slice, if every cospan
lands. -/
theorem resolve3H_of_land (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P) {d : Diag 3}
    (hC : ConeClassified P d) {sl : List (Diag 2)} {a b : Nat} {w : Word}
    (hL : StepsLand P d sl a b w) :
    ∀ (m j : Nat) (hs : List (List Event)), j + m = d.cospans.length →
      heightsCode P hs = some (sl.getD (2 * j) default).cospans → seqOK P a b w (flat hs) →
      ∃ L, resolve3H P a b w hs (d.cospans.drop j) = some L ∧
        heightsCode P (steps3Apply P hs L) = some (sl.getD (2 * d.cospans.length) default).cospans
  | 0, j, hs, hj, hcode, hok => by
    obtain rfl : j = d.cospans.length := by omega
    refine ⟨[], ?_, hcode⟩
    simp [resolve3H, hok]
  | m + 1, j, hs, hj, hcode, hok => by
    have hjl : j < d.cospans.length := by omega
    have hc : (show List (Cospan (Rew 2)) from d.cospans)[j]? = some d.cospans[j] :=
      List.getElem?_eq_getElem hjl
    obtain ⟨s, hs', hread, -⟩ := decodeStep_of_classified hT hT3 hT3b hC hc
    obtain ⟨hok', hnext⟩ := hL j _ hs s hc hcode hok hs'
    obtain ⟨L, hL', hfin⟩ := resolve3H_of_land hT hT3 hT3b hC hL m (j + 1) (s.next P hs)
      (by omega) hnext hok'.next_ok
    refine ⟨s :: L, ?_, hfin⟩
    rw [List.drop_eq_getElem_cons hjl]
    simp only [resolve3H, hs', show Step3OK P a b w hs s from ⟨hok', hread⟩, ↓reduceIte, hL',
      Option.map_some]

/-- **The resolution theorem in dimension 3, from the one-cospan lemma.** A checked 3-cell
whose code is classified, whose source 2-diagram resolves, and whose cospans land
(`StepsLand`), resolves. -/
theorem Cell.resolve3H?_isSome_of_typed (hT : Tagged P) (hT3 : Tagged3 P)
    (hT3b : Tagged3Bwd P) {s t : Diag 2} (c : Cell P 3 s t) (hC : ConeClassified P c.code)
    {sl : List (Diag 2)} (hsl : c.code.slices P.sig = .ok sl) {b : Nat}
    (hb : wEnd P s.src.src.gen.id s.src.cospans = some b) {hs : List (List Event)}
    (hE : resolveH P s.src.src.gen.id b s.src.cospans s.cospans = some hs)
    (hL : StepsLand P c.code sl s.src.src.gen.id b s.src.cospans) :
    (Cell.resolve3H? c).isSome := by
  have hsl' : slicesAux (ops P.sig 2) (show DiagN (Diag 2) (Rew 2) from c.code).source
      (show DiagN (Diag 2) (Rew 2) from c.code).cospans = .ok sl := hsl
  have hb' := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨hsrc, htg⟩ := hb'
  have h0 : sl.getD 0 default = s := (slicesAux_head hsl').trans hsrc
  have hlen : sl.length = 2 * c.code.cospans.length + 1 := (slicesAux_spec hsl').1
  have hlast : sl.getD (2 * c.code.cospans.length) default = t := by
    simp only [Diag.tgt, hsl, bind, Except.bind] at htg
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel] at htg
    rw [List.getD_eq_getElem?_getD]
    split at htg
    · rename_i x hx
      simp only [pure, Except.pure, Except.ok.injEq] at htg
      rw [hx, Option.getD_some, htg]
    · cases htg
  obtain ⟨hok, hcode⟩ := resolveH_sound P hE
  obtain ⟨L, hr, hfin⟩ := resolve3H_of_land hT hT3 hT3b hC hL c.code.cospans.length 0 hs
    (by omega) (by rw [Nat.mul_zero, h0]; exact hcode) hok
  rw [List.drop_zero] at hr
  rw [hlast] at hfin
  unfold Cell.resolve3H?
  split
  · rename_i b' hb''
    rw [hb] at hb''
    obtain rfl := Option.some.inj hb''
    split
    · rename_i hs' hE'
      rw [hE] at hE'
      obtain rfl := Option.some.inj hE'
      split
      · rename_i L' hr'
        rw [hr] at hr'
        obtain rfl := Option.some.inj hr'
        split
        · rfl
        · contradiction
      · rename_i hr'
        rw [hr] at hr'
        cases hr'
    · rename_i hE'
      rw [hE] at hE'
      cases hE'
  · rename_i hb''
    rw [hb] at hb''
    cases hb''

end Chain

end Diagram.Internal.Eval
