module

public import FCT.Truss.CoarseningTermination
public import FCT.Truss.StratifiedClosed
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Endpoint-preserving normal forms of towers: DD 5.69 for mixed and closed trusses

`docs/ReferenceResults.md` row CN8, PLAN §5.3 B5.  DD's coarsenings of 1-trusses preserve
endpoint types (Term. 2.214, second clause), and their truss coarsenings are
levelwise (Term. 2.217; that term also allows a non-identity base map that is a
connected-quotient map, while here the base is fixed), so a DD coarsening of towers is a native
coarsening that is **endpoint-preserving at every level**: at every level, every fibre map keeps
singular endpoints singular (`STower.IsEPCoarsening`).  Native coarsenings drop this condition, and
the closed point `s` coarsens natively to `r` (`Tests.point_not_isNormal`).  This file proves that
every labelled tower, over any base, with any fibres and labels, has a **terminal
endpoint-preserving coarsening** (`LSTower.exists_isEPTop`), and derives DD 5.69 for stratified
towers of every endpoint type (`LSTower.strat_confluence_ep`, `strat_confluence_ep_fin`).

## The reduction

1. **Marks.**  Label every top element additionally by its *marks*: for each level, whether its
   projection to that level is a singular endpoint of its fibre (`STower.marks`, labels in
   `C × Codiscrete (MarkT n)`, `LSTower.mark`).  Endpoint-preserving coarsenings preserve marks
   (`STower.IsEPCoarsening.marks_eq`), so they are native coarsenings of the marked towers.
2. **What marks do not see.**  A native coarsening of the marked tower can only identify
   elements with equal marks.  This prevents a singular endpoint from being merged with its
   regular neighbour, but not a *singular point fibre* `{s}` from becoming `{r}`: nothing lies
   beside `s` (`Tests.mark_not_isEP`).  So the native normal form of the marked tower (CN6) need
   not be endpoint-preserving.
3. **The flip.**  The repair changes only dimensions: over the up-closed set of base points all of
   whose preimages have singular point fibres, the point fibres of the target are declared
   singular again (`OneTrussStr.flip`, `Bundle.flip`).  This is again a tower, with the same
   total posets and the same face orders (`Bundle.flip` checks the bordisms), and
   `STower.IsCoarsening.exists_flip` shows that the flipped target receives the original map as
   an endpoint-preserving coarsening, and every factorisation through an endpoint-preserving
   coarsening as an endpoint-preserving coarsening.  Applied to the native normal form of the
   marked tower this gives the terminal endpoint-preserving coarsening.

## Main declarations

* `STower.IsEPCoarsening`, with `isCoarsening`, `id`, `comp`, `of_comp` (a factor of an
  endpoint-preserving coarsening through an endpoint-preserving one is endpoint-preserving),
  `IsCoarsening.isEPCoarsening_of_isFibOpen` (on fibrewise-open towers every coarsening is
  endpoint-preserving).
* `STower.marks`, `IsEPCoarsening.marks_eq`.
* `Bundle.flip`, **`STower.IsCoarsening.exists_flip`**.
* `LSTower.Coarsening.IsEP`, `LSTower.IsEPTop`, `LSTower.IsEPNormal` (DD's "normalized": every
  endpoint-preserving coarsening out of it is an isomorphism).
* **`LSTower.exists_isEPTop`**: every labelled tower has a terminal endpoint-preserving
  coarsening; `isEPTop_iff_isEPNormal_tgt` (terminal iff DD-normalized target),
  `Coarsening.eq_of_isEPNormal` (uniqueness of the arrow).
* **`LSTower.strat_confluence_ep`**, **`strat_confluence_ep_fin`**: DD Prop. 5.69 for
  stratified towers of any endpoint type at every height, the latter with termination over a
  finite base.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u v w u₁ v₁

/-! ### 1-truss lemmas -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w}
  [PartialOrder U]

/-- Distinct elements: some element is frame-adjacent to `a`. -/
lemma exists_fAdj_of_ne (X : OneTrussStr T) {a c : T} (hne : c ≠ a) : ∃ b, X.FAdj a b := by
  rcases X.fLT_or_fLT_of_ne hne with h | h
  · obtain ⟨b, hb, -⟩ := X.exists_fCov_of_fLT' h
    exact ⟨b, Or.inr hb⟩
  · obtain ⟨b, hb, -⟩ := X.exists_fCov_of_fLT h
    exact ⟨b, Or.inl hb⟩

/-- A singular element that is not alone has a regular element below it. -/
lemma exists_reg_lt (X : OneTrussStr T) {a c : T} (ha : X.dim a = 0) (hne : c ≠ a) :
    ∃ r, X.dim r = 1 ∧ r < a := by
  obtain ⟨b, hb⟩ := X.exists_fAdj_of_ne hne
  have hd : X.dim b = 1 := by
    rcases fin2_eq_zero_or_one (X.dim b) with h | h
    · exact absurd (ha.trans h.symm) (X.dim_ne_of_fAdj hb)
    · exact h
  exact ⟨b, hd, X.lt_iff.2 ⟨X.fAdj_comm.1 hb, hd⟩⟩

/-- A regular element that is not alone has a singular element above it. -/
lemma exists_sing_gt (X : OneTrussStr T) {a c : T} (ha : X.dim a = 1) (hne : c ≠ a) :
    ∃ s, X.dim s = 0 ∧ a < s := by
  obtain ⟨b, hb⟩ := X.exists_fAdj_of_ne hne
  have hd : X.dim b = 0 := by
    rcases fin2_eq_zero_or_one (X.dim b) with h | h
    · exact h
    · exact absurd (ha.trans h.symm) (X.dim_ne_of_fAdj hb)
  exact ⟨b, hd, X.lt_iff.2 ⟨hb, ha⟩⟩

/-- A 1-truss all of whose elements are singular is a point. -/
lemma eq_of_forall_dim_eq_zero (X : OneTrussStr T) (h : ∀ a, X.dim a = 0) (a b : T) : a = b := by
  by_contra hne
  obtain ⟨c, hc⟩ := X.exists_fAdj_of_ne hne
  exact X.dim_ne_of_fAdj hc ((h b).trans (h c).symm)

variable {X : OneTrussStr T} {Y : OneTrussStr S} {Z : OneTrussStr U}

/-- **Regular maps reflect singular endpoints.**  A non-endpoint singular element has regular
neighbours on both sides, which would be sent to the image endpoint. -/
theorem Hom.mem_singEnds_of_map {F : Hom X Y} (hF : F.IsRegular) {a : T}
    (h : F.toFun a ∈ Y.SingEnds) : a ∈ X.SingEnds := by
  have ha : X.dim a = 0 := by
    rcases fin2_eq_zero_or_one (X.dim a) with h0 | h1
    · exact h0
    · have := hF a h1; rw [h.2] at this; exact absurd this (by decide)
  have hreg : ∀ c, X.FAdj c a → X.dim c = 1 := fun c hc => by
    rcases fin2_eq_zero_or_one (X.dim c) with h0 | h1
    · exact absurd (h0.trans ha.symm) (X.dim_ne_of_fAdj hc)
    · exact h1
  have hcontra : ∀ c, X.FAdj c a → F.toFun c = F.toFun a → False := fun c hc he => by
    have := hF c (hreg c hc); rw [he, h.2] at this; exact absurd this (by decide)
  refine ⟨?_, ha⟩
  rcases h.1 with hmin | hmax
  · refine .inl fun b => ?_
    by_contra hn
    obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' (X.fLT_of_not_fLE hn)
    exact hcontra c (Or.inl hc) (Y.fLE_antisymm
      (F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hc))) (hmin _))
  · refine .inr fun b => ?_
    by_contra hn
    obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT (X.fLT_of_not_fLE hn)
    exact hcontra c (Or.inr hc) (Y.fLE_antisymm (hmax _)
      (F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hc))))

theorem Hom.IsEndPres.mem_singEnds_map {F : Hom X Y} (hF : F.IsEndPres)
    (hs : Function.Surjective F.toFun) {a : T} (ha : a ∈ X.SingEnds) : F.toFun a ∈ Y.SingEnds :=
  ⟨F.isEnd_map hs ha.1, hF a ha⟩

theorem Hom.IsEndPres.comp {F : Hom X Y} {G : Hom Y Z} (hF : F.IsEndPres)
    (hs : Function.Surjective F.toFun) (hG : G.IsEndPres) : (F.comp G).IsEndPres :=
  fun _ ha => hG _ (hF.mem_singEnds_map hs ha)

/-- Open 1-trusses have no singular endpoints. -/
lemma singEnds_eq_empty_of_isOpen (hX : X.IsOpen) : X.SingEnds = ∅ := by
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hend, ha⟩
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := hX a ha
  rcases hend with h | h
  · exact X.not_fLE_of_fLT hb (h b)
  · exact X.not_fLE_of_fLT hb' (h b')

/-- **Declare every element singular**, when `P` holds; allowed for points. -/
def flip (X : OneTrussStr T) (P : Prop) [Decidable P] (h : P → ∀ a b : T, a = b) :
    OneTrussStr T where
  frame := X.frame
  dim a := if P then 0 else X.dim a
  finite := X.finite
  nonempty := X.nonempty
  dim_of_lt a b hab := by
    by_cases hP : P
    · exact absurd (h hP a b) (ne_of_lt hab)
    · simp only [hP, ite_false]; exact X.dim_of_lt hab
  lt_or_gt_iff := X.lt_or_gt_iff

lemma flip_dim_of_pos (X : OneTrussStr T) {P : Prop} [Decidable P] (h : P → ∀ a b : T, a = b)
    (hP : P) (a : T) : (X.flip P h).dim a = 0 := by
  simp [flip, hP]

lemma flip_of_neg (X : OneTrussStr T) {P : Prop} [Decidable P] (h : P → ∀ a b : T, a = b)
    (hP : ¬ P) : X.flip P h = X := by
  cases X
  simp only [flip, hP, ite_false]

end OneTrussStr

/-- A bordism into a point relates everything to it. -/
lemma IsBordism.rel_of_subsingleton {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
    {X : OneTrussStr T} {Y : OneTrussStr S} {R : T → S → Prop} (h : IsBordism X Y R)
    (hY : ∀ b b' : S, b = b') (a : T) (b : S) : R a b := by
  rcases OneTrussStr.fin2_eq_zero_or_one (X.dim a) with ha | ha
  · obtain ⟨b', -, hb'⟩ := h.sing_exists a ha
    rwa [hY b b']
  · by_cases hX : ∃ c, c ≠ a
    · obtain ⟨c, hc⟩ := hX
      obtain ⟨s, hs, hlt⟩ := X.exists_sing_gt ha hc
      obtain ⟨b', -, hb'⟩ := h.sing_exists s hs
      rw [hY b' b] at hb'
      exact h.mono hlt.le le_rfl hb'
    · push Not at hX
      obtain ⟨a', b', hab⟩ := h.nonempty
      rwa [hX a', hY b' b] at hab

/-! ### Singular endpoints and singular points in bundles -/

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F]

/-- `e` is a **singular endpoint** of its fibre. -/
def IsSE (p : Bundle E F) (e : F) : Prop :=
  (⟨e, rfl⟩ : {e' : F // p.proj e' = p.proj e}) ∈ (p.fibre (p.proj e)).SingEnds

/-- The fibre over `x` is a **singular point**: all its elements are singular. -/
def IsSP (p : Bundle E F) (x : E) : Prop := ∀ e, p.proj e = x → p.dim e = 0

variable {p : Bundle E F}

lemma isSE_iff {x : E} (s : {e : F // p.proj e = x}) : p.IsSE s.1 ↔ s ∈ (p.fibre x).SingEnds := by
  obtain ⟨e, rfl⟩ := s; rfl

lemma IsSE.dim_eq_zero {e : F} (h : p.IsSE e) : p.dim e = 0 := h.2

lemma not_isSE_of_dim_eq_one {e : F} (h : p.dim e = 1) : ¬ p.IsSE e := fun h' => by
  rw [h'.dim_eq_zero] at h; exact absurd h (by decide)

lemma IsSP.eq {x : E} (h : p.IsSP x) {e e' : F} (he : p.proj e = x) (he' : p.proj e' = x) :
    e = e' :=
  congrArg Subtype.val ((p.fibre x).eq_of_forall_dim_eq_zero
    (fun s => (p.dim_eq_fibre s).trans (h s.1 s.2)) ⟨e, he⟩ ⟨e', he'⟩)

lemma IsSP.isSE {e : F} (h : p.IsSP (p.proj e)) : p.IsSE e := by
  refine ⟨.inl fun b => ?_, h e rfl⟩
  rw [show b = ⟨e, rfl⟩ from Subtype.ext (h.eq b.2 rfl)]
  exact (p.fibre _).fLE_refl _

lemma exists_dim_eq_one_of_not_isSP {x : E} (h : ¬ p.IsSP x) :
    ∃ e, p.proj e = x ∧ p.dim e = 1 := by
  simp only [IsSP, not_forall] at h
  obtain ⟨e, he, hd⟩ := h
  rcases OneTrussStr.fin2_eq_zero_or_one (p.dim e) with h0 | h1
  · exact absurd h0 hd
  · exact ⟨e, he, h1⟩

/-- A singular element not forming a singular point fibre has a regular element below it in its
fibre. -/
lemma exists_reg_lt {e : F} (he : p.dim e = 0) (h : ¬ p.IsSP (p.proj e)) :
    ∃ r, p.proj r = p.proj e ∧ p.dim r = 1 ∧ r < e := by
  obtain ⟨e', he', hd⟩ := exists_dim_eq_one_of_not_isSP h
  have hne : (⟨e', he'⟩ : {e'' : F // p.proj e'' = p.proj e}) ≠ ⟨e, rfl⟩ := fun h' => by
    have : e' = e := congrArg Subtype.val h'
    rw [this, he] at hd; exact absurd hd (by decide)
  obtain ⟨r, hr, hlt⟩ := (p.fibre (p.proj e)).exists_reg_lt he hne
  exact ⟨r.1, r.2, (p.dim_eq_fibre r).symm.trans hr, hlt⟩

/-- Two comparable elements of a fibre, the larger regular, are equal. -/
lemma eq_of_le_of_dim_eq_one {e e' : F} (hp : p.proj e = p.proj e') (h : e ≤ e')
    (he' : p.dim e' = 1) : e = e' :=
  congrArg Subtype.val ((p.fibre (p.proj e')).eq_of_le_of_dim_eq_one
    (a := ⟨e, hp⟩) (b := ⟨e', rfl⟩) h he')

/-- Singular point fibres propagate upwards: a bordism out of a singular point has no regular
element in its target. -/
lemma IsSP.of_le {x y : E} (h : p.IsSP x) (hxy : x ≤ y) : p.IsSP y := by
  intro e he
  rcases OneTrussStr.fin2_eq_zero_or_one (p.dim e) with h0 | h1
  · exact h0
  · obtain ⟨a, ha, -⟩ := (p.arrow hxy).reg_exists ⟨e, he⟩ ((p.dim_eq_fibre _).trans h1)
    rw [p.dim_eq_fibre, h a.1 a.2] at ha
    exact absurd ha (by decide)

/-! ### The flip -/

open Classical in
/-- **The flip** of a bundle over an up-closed set `S` of base points with point fibres: the
fibres over `S` are declared singular.  The total poset, the projection and the face orders are
unchanged. -/
noncomputable def flip (p : Bundle E F) (S : Set E)
    (hpt : ∀ x ∈ S, ∀ s t : {e : F // p.proj e = x}, s = t)
    (hup : ∀ x y, x ≤ y → x ∈ S → y ∈ S) : Bundle E F where
  proj := p.proj
  fibre x := (p.fibre x).flip (x ∈ S) (hpt x)
  arrow x y hxy := by
    have h := p.arrow hxy
    by_cases hy : y ∈ S
    · have htot := h.rel_of_subsingleton (hpt y hy)
      obtain ⟨b⟩ := (p.fibre y).nonempty
      exact
        { nonempty := h.nonempty
          mono := h.mono
          sing_exists := fun a _ => ⟨b, OneTrussStr.flip_dim_of_pos _ _ hy _, htot a b⟩
          sing_unique := fun _ b b' _ _ _ _ _ => hpt y hy b b'
          reg_exists := fun b hb => by
            rw [OneTrussStr.flip_dim_of_pos _ _ hy] at hb; exact absurd hb (by decide)
          reg_unique := fun _ _ b _ _ _ _ hb => by
            rw [OneTrussStr.flip_dim_of_pos _ _ hy] at hb; exact absurd hb (by decide)
          bimono := h.bimono }
    · have hx : x ∉ S := fun hx => hy (hup x y hxy hx)
      rw [OneTrussStr.flip_of_neg _ _ hx, OneTrussStr.flip_of_neg _ _ hy]
      exact h

open Classical in
lemma flip_dim (p : Bundle E F) (S : Set E) (hpt) (hup) (e : F) :
    (p.flip S hpt hup).dim e = if p.proj e ∈ S then 0 else p.dim e := rfl

end Bundle

/-! ### Bundle maps in total form -/

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- A map over a base map is **endpoint-preserving** if every fibre map is. -/
def IsEndPres (c : HomOver p p' a) : Prop := ∀ x, (c.fib x).IsEndPres

lemma isCoarsening_iff' (c : HomOver p p' a) : c.IsCoarsening ↔
    (∀ e, p.dim e = 1 → p'.dim (c.toFun e) = 1) ∧
      ∀ x y, p'.proj y = a x → ∃ e, p.proj e = x ∧ c.toFun e = y := by
  constructor
  · intro hc
    refine ⟨fun e he => dim_map_eq_one hc he, fun x y hy => ?_⟩
    obtain ⟨s, hs⟩ := (hc x).2 ⟨y, hy⟩
    exact ⟨s.1, s.2, congrArg Subtype.val hs⟩
  · rintro ⟨hr, hs⟩ x
    refine ⟨fun t ht => ?_, fun y => ?_⟩
    · rw [p.dim_eq_fibre] at ht
      exact (p'.dim_eq_fibre _).trans (hr t.1 ht)
    · obtain ⟨e, he, hce⟩ := hs x y.1 y.2
      exact ⟨⟨e, he⟩, Subtype.ext hce⟩

lemma exists_preimage {c : HomOver p p' a} (hc : c.IsCoarsening) {x : E} {y : F'}
    (hy : p'.proj y = a x) : ∃ e, p.proj e = x ∧ c.toFun e = y :=
  ((isCoarsening_iff' c).1 hc).2 x y hy

lemma isEndPres_iff (c : HomOver p p' a) :
    c.IsEndPres ↔ ∀ e, p.IsSE e → p'.dim (c.toFun e) = 0 := by
  constructor
  · intro h e he
    exact (p'.dim_eq_fibre _).symm.trans (h (p.proj e) ⟨e, rfl⟩ he)
  · intro h x s hs
    exact (p'.dim_eq_fibre _).trans (h s.1 ((isSE_iff s).2 hs))

/-- Coarsenings reflect singular endpoints. -/
lemma isSE_of_map {c : HomOver p p' a} (hc : c.IsCoarsening) {e : F}
    (h : p'.IsSE (c.toFun e)) : p.IsSE e :=
  (OneTrussStr.Hom.mem_singEnds_of_map (hc (p.proj e)).1
    ((isSE_iff ((c.fib (p.proj e)).toFun ⟨e, rfl⟩)).1 h))

/-- Endpoint-preserving coarsenings preserve and reflect singular endpoints. -/
lemma isSE_map_iff {c : HomOver p p' a} (hc : c.IsCoarsening) (hep : c.IsEndPres) {e : F} :
    p'.IsSE (c.toFun e) ↔ p.IsSE e :=
  ⟨isSE_of_map hc, fun h => (isSE_iff ((c.fib (p.proj e)).toFun ⟨e, rfl⟩)).2
    ((hep (p.proj e)).mem_singEnds_map (hc (p.proj e)).2 h)⟩

lemma IsEndPres.comp {E'' F'' : Type u} [PartialOrder E''] [PartialOrder F'']
    {p'' : Bundle E'' F''} {b : E' →o E''} {c : HomOver p p' a} {d : HomOver p' p'' b}
    (hc : c.IsCoarsening) (hce : c.IsEndPres) (hde : d.IsEndPres) : (c.comp d).IsEndPres :=
  fun x => by rw [fib_comp]; exact (hce x).comp (hc x).2 (hde (a x))

end Bundle.HomOver

/-! ### Endpoint-preserving coarsenings of towers, and marks -/

/-- The type of marks of a tower of height `n`: one proposition per level. -/
def MarkT : ℕ → Type
  | 0 => PUnit
  | n + 1 => MarkT n × Prop

namespace STower

variable {B : PartOrd.{u}}

/-- The **marks** of a top element: for each level, whether its projection to that level is a
singular endpoint of its fibre. -/
def marks : {n : ℕ} → {F : PartOrd.{u}} → STower B n F → F → MarkT n
  | _, _, base => fun _ => PUnit.unit
  | _, _, snoc T p => fun e => (T.marks (p.proj e), p.IsSE e)

/-- **Endpoint-preserving coarsenings of towers** (DD's truss coarsenings, levelwise): a
coarsening whose fibre maps at every level keep singular endpoints singular. -/
def IsEPCoarsening : {n : ℕ} → {F F' : PartOrd.{u}} → STower B n F → STower B n F' →
    (F →o F') → Prop
  | 0, _, _, base, base, f => f = OrderHom.id
  | _ + 1, _, _, snoc T p, snoc T' p', f =>
    ∃ a, IsEPCoarsening T T' a ∧
      ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ c.IsCoarsening ∧ c.IsEndPres

lemma IsEPCoarsening.isCoarsening {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsEPCoarsening T' f) : T.IsCoarsening T' f := by
  induction T generalizing F' with
  | base => cases T'; exact h
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, hcf, hc, -⟩ := h
    exact ⟨a, ih ha, c, hcf, hc⟩

lemma IsEPCoarsening.id {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) :
    T.IsEPCoarsening T OrderHom.id := by
  induction T with
  | base => rfl
  | snoc T p ih =>
    refine ⟨_, ih, Bundle.HomOver.id p, rfl, Bundle.HomOver.isCoarsening_id,
      fun _ _ hs => hs.2⟩

lemma IsEPCoarsening.comp {n : ℕ} {F F' F'' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {T'' : STower B n F''} {f : F →o F'} {g : F' →o F''}
    (hf : T.IsEPCoarsening T' f) (hg : T'.IsEPCoarsening T'' g) :
    T.IsEPCoarsening T'' (g.comp f) := by
  induction T generalizing F' F'' with
  | base =>
    cases T'; cases T''
    obtain rfl : f = OrderHom.id := hf
    obtain rfl : g = OrderHom.id := hg
    rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    cases T'' with | snoc T'' p'' =>
    obtain ⟨a, ha, c, rfl, hc, hce⟩ := hf
    obtain ⟨b, hb, d, rfl, hd, hde⟩ := hg
    exact ⟨_, ih ha hb, c.comp d, rfl, hc.comp hd, Bundle.HomOver.IsEndPres.comp hc hce hde⟩

/-- **Cancellation**: if `f` and `g ∘ f` are endpoint-preserving coarsenings and `g` is a
coarsening, then `g` is endpoint-preserving. -/
lemma IsEPCoarsening.of_comp {n : ℕ} {F F' F'' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {T'' : STower B n F''} {f : F →o F'} {g : F' →o F''}
    (hf : T.IsEPCoarsening T' f) (hg : T'.IsCoarsening T'' g)
    (hgf : T.IsEPCoarsening T'' (g.comp f)) : T'.IsEPCoarsening T'' g := by
  induction T generalizing F' F'' with
  | base =>
    cases T'; cases T''
    exact hg
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    cases T'' with | snoc T'' p'' =>
    obtain ⟨a, ha, c, rfl, hc, hce⟩ := hf
    obtain ⟨b, hb, d, rfl, hd⟩ := hg
    obtain ⟨a', ha', c', hc'f, hc', hc'e⟩ := hgf
    have hba : b.comp a = a' :=
      STower.IsCoarsening.lower_unique (c := c.comp d) (c' := c') hc'f.symm
    subst hba
    refine ⟨b, ih ha hb ha', d, rfl, hd, (Bundle.HomOver.isEndPres_iff d).2 fun t ht => ?_⟩
    obtain ⟨e, rfl⟩ := hc.surjective ha.isCoarsening.surjective t
    have := (Bundle.HomOver.isEndPres_iff c').1 hc'e e (Bundle.HomOver.isSE_of_map hc ht)
    rw [hc'f] at this
    exact this

/-- **Endpoint-preserving coarsenings preserve marks.** -/
lemma IsEPCoarsening.marks_eq {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsEPCoarsening T' f) (e : F) :
    T'.marks (f e) = T.marks e := by
  induction T generalizing F' with
  | base => cases T'; rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc, hce⟩ := h
    show (T'.marks (p'.proj (c.toFun e)), p'.IsSE (c.toFun e)) = (T.marks (p.proj e), p.IsSE e)
    rw [c.proj_toFun, ih ha, propext (Bundle.HomOver.isSE_map_iff hc hce)]

/-- A tower is fibrewise open: on such towers every coarsening is endpoint-preserving. -/
lemma IsCoarsening.isEPCoarsening_of_isFibOpen {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsCoarsening T' f) (hT : T.IsFibOpen) :
    T.IsEPCoarsening T' f := by
  induction T generalizing F' with
  | base => cases T'; exact h
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := h
    refine ⟨a, ih ha hT.1, c, rfl, hc, fun x s hs => ?_⟩
    rw [OneTrussStr.singEnds_eq_empty_of_isOpen (hT.2 x)] at hs
    exact absurd hs (Set.notMem_empty _)

end STower

/-! ### The flip theorem -/

namespace STower

variable {B : PartOrd.{u}}

open Classical in
/-- **The flip theorem.**  Let `f : T → T'` be a coarsening that identifies only elements with
equal marks.  Then the tower `T''` obtained from `T'` by flipping, at every level, the point fibres
over the base points all of whose preimages are singular point fibres, has the same total posets,
and

1. `f : T → T''` is an endpoint-preserving coarsening;
2. whenever `f = g ∘ f₁` with `f₁ : T → T₁` endpoint-preserving and `g : T₁ → T'` a coarsening,
   `g : T₁ → T''` is an endpoint-preserving coarsening. -/
theorem IsCoarsening.exists_flip {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsCoarsening T' f)
    (hm : ∀ e₁ e₂, f e₁ = f e₂ → T.marks e₁ = T.marks e₂) :
    ∃ T'' : STower B n F', T.IsEPCoarsening T'' f ∧
      ∀ {F₁ : PartOrd.{u}} (T₁ : STower B n F₁) (f₁ : F →o F₁) (g : F₁ →o F'),
        T.IsEPCoarsening T₁ f₁ → T₁.IsCoarsening T' g → (∀ e, g (f₁ e) = f e) →
          T₁.IsEPCoarsening T'' g := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    refine ⟨base, rfl, fun T₁ f₁ g _ hg _ => ?_⟩
    cases T₁
    exact hg
  | @snoc n E F T p ih =>
    cases T' with | @snoc _ E' F' T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    -- the marks descend to the lower tower and to the top level
    have hmT : ∀ x₁ x₂, a x₁ = a x₂ → T.marks x₁ = T.marks x₂ := by
      intro x₁ x₂ hx
      obtain ⟨y, hy⟩ := p'.proj_surjective (a x₁)
      obtain ⟨e₁, he₁, rfl⟩ := c.exists_preimage hc hy
      obtain ⟨e₂, he₂, h₂⟩ := c.exists_preimage hc (hy.trans hx)
      have := congrArg Prod.fst (hm e₂ e₁ h₂)
      change T.marks (p.proj e₂) = T.marks (p.proj e₁) at this
      rw [he₁, he₂] at this
      exact this.symm
    have hSE : ∀ e₁ e₂, c.toFun e₁ = c.toFun e₂ → (p.IsSE e₁ ↔ p.IsSE e₂) := fun e₁ e₂ h =>
      Iff.of_eq (congrArg Prod.snd (hm e₁ e₂ h))
    obtain ⟨T'', hT'', hU⟩ := ih ha hmT
    -- the flipped base points
    let S : Set E' := {z | ∀ x, a x = z → p.IsSP x}
    have hpt : ∀ z ∈ S, ∀ s t : {e : F' // p'.proj e = z}, s = t := by
      intro z hz s t
      obtain ⟨x, rfl⟩ := ha.surjective z
      obtain ⟨es, hes, hcs⟩ := c.exists_preimage hc s.2
      obtain ⟨et, het, hct⟩ := c.exists_preimage hc t.2
      exact Subtype.ext (by rw [← hcs, ← hct, (hz x rfl).eq hes het])
    have hup : ∀ z z', z ≤ z' → z ∈ S → z' ∈ S := by
      intro z z' hzz hz x' hx'
      obtain ⟨x₀, hx₀, hax₀⟩ := ha.exists_le_of_le_map (b := x') (hx' ▸ hzz)
      exact (hz x₀ hax₀).of_le hx₀
    let p'' := p'.flip S hpt hup
    have hdim : ∀ y, p''.dim y = if p'.proj y ∈ S then 0 else p'.dim y := fun _ => rfl
    -- an element over a flipped point has only singular-point preimages
    have hnotS : ∀ {x : E}, a x ∉ S → ∃ x', a x' = a x ∧ ¬ p.IsSP x' := fun {x} hx => by
      simp only [S, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨x', hx', h⟩ := hx
      exact ⟨x', hx', h⟩
    -- the key step: a singular endpoint sent to a regular element contradicts the marks
    have key : ∀ e, p.IsSE e → a (p.proj e) ∉ S → p'.dim (c.toFun e) = 0 := by
      intro e he hS
      by_contra hne
      have hreg : p'.dim (c.toFun e) = 1 := by
        rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim (c.toFun e)) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      obtain ⟨u, hu, hcu⟩ : ∃ u, ¬ p.IsSE u ∧ c.toFun u = c.toFun e := by
        by_cases hsp : p.IsSP (p.proj e)
        · obtain ⟨x', hx', hnsp⟩ := hnotS hS
          obtain ⟨u, hu, hud⟩ := Bundle.exists_dim_eq_one_of_not_isSP hnsp
          obtain ⟨e', he', hce'⟩ := c.exists_preimage hc
            ((c.proj_toFun u).trans ((congrArg a hu).trans hx'))
          exact ⟨u, Bundle.not_isSE_of_dim_eq_one hud, by rw [← hce', hsp.eq he' rfl]⟩
        · obtain ⟨r, hr, hrd, hlt⟩ := Bundle.exists_reg_lt he.dim_eq_zero hsp
          refine ⟨r, Bundle.not_isSE_of_dim_eq_one hrd, Bundle.eq_of_le_of_dim_eq_one ?_
            (c.toFun.monotone hlt.le) hreg⟩
          rw [c.proj_toFun, c.proj_toFun, hr]
      exact hu ((hSE u e hcu).2 he)
    let c'' : Bundle.HomOver p p'' a := ⟨c.toFun, c.proj_toFun, c.frame_mono⟩
    have hc'' : c''.IsCoarsening := by
      refine (Bundle.HomOver.isCoarsening_iff' c'').2 ⟨fun e he => ?_, fun x y hy =>
        c.exists_preimage hc hy⟩
      rw [hdim]
      split_ifs with hS
      · have := hS (p.proj e) (c.proj_toFun e).symm e rfl
        rw [he] at this; exact absurd this (by decide)
      · exact Bundle.HomOver.dim_map_eq_one hc he
    have hc''e : c''.IsEndPres := by
      refine (Bundle.HomOver.isEndPres_iff c'').2 fun e he => ?_
      rw [hdim]
      split_ifs with hS
      · rfl
      · exact key e he (by rwa [← c.proj_toFun])
    refine ⟨snoc T'' p'', ⟨a, hT'', c'', rfl, hc'', hc''e⟩, ?_⟩
    -- the universal property
    intro F₁ T₁ f₁ g h₁ hg hgf
    cases T₁ with | @snoc _ E₁ _ T₁ p₁ =>
    obtain ⟨a₁, ha₁, c₁, rfl, hc₁, hc₁e⟩ := h₁
    obtain ⟨b, hb, d, rfl, hd⟩ := hg
    have hba : ∀ x, b (a₁ x) = a x := fun x => by
      obtain ⟨e, rfl⟩ := p.proj_surjective x
      rw [← c₁.proj_toFun e, ← d.proj_toFun, show d.toFun (c₁.toFun e) = c.toFun e from hgf e,
        c.proj_toFun]
    have hTb := hU T₁ a₁ b ha₁ hb hba
    have hdc : ∀ e, d.toFun (c₁.toFun e) = c.toFun e := hgf
    let d'' : Bundle.HomOver p₁ p'' b := ⟨d.toFun, d.proj_toFun, d.frame_mono⟩
    have hd'' : d''.IsCoarsening := by
      refine (Bundle.HomOver.isCoarsening_iff' d'').2 ⟨fun t ht => ?_, fun x y hy =>
        d.exists_preimage hd hy⟩
      rw [hdim]
      split_ifs with hS
      · obtain ⟨x, hx⟩ := ha₁.isCoarsening.surjective (p₁.proj t)
        obtain ⟨s, hs, rfl⟩ := c₁.exists_preimage hc₁ hx.symm
        have hsp : p.IsSP (p.proj s) := hS _ (by
          rw [← hba, ← c₁.proj_toFun, ← d.proj_toFun])
        have := (Bundle.HomOver.isEndPres_iff c₁).1 hc₁e s hsp.isSE
        rw [ht] at this; exact absurd this (by decide)
      · exact Bundle.HomOver.dim_map_eq_one hd ht
    have hd''e : d''.IsEndPres := by
      refine (Bundle.HomOver.isEndPres_iff d'').2 fun t ht => ?_
      rw [hdim]
      split_ifs with hS
      · rfl
      by_contra hne
      have hreg : p'.dim (d.toFun t) = 1 := by
        rcases OneTrussStr.fin2_eq_zero_or_one (p'.dim (d.toFun t)) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      obtain ⟨s, rfl⟩ := hc₁.surjective ha₁.isCoarsening.surjective t
      have hs : p.IsSE s := Bundle.HomOver.isSE_of_map hc₁ ht
      obtain ⟨u, hu, hcu⟩ : ∃ u, ¬ p.IsSE u ∧ c.toFun u = c.toFun s := by
        by_cases hsp : p₁.IsSP (p₁.proj (c₁.toFun s))
        · have hS' : a (p.proj s) ∉ S := by
            rwa [← hba, ← c₁.proj_toFun, ← d.proj_toFun]
          obtain ⟨x', hx', hnsp⟩ := hnotS hS'
          obtain ⟨u, hu, hud⟩ := Bundle.exists_dim_eq_one_of_not_isSP hnsp
          have hpu : p'.proj (c.toFun u) = b (p₁.proj (c₁.toFun s)) := by
            rw [c.proj_toFun, hu, hx', c₁.proj_toFun, hba]
          obtain ⟨t', ht', hdt'⟩ := d.exists_preimage hd hpu
          refine ⟨u, Bundle.not_isSE_of_dim_eq_one hud, ?_⟩
          rw [← hdt', hsp.eq ht' rfl, hdc]
        · obtain ⟨r, hr, hrd, hlt⟩ := Bundle.exists_reg_lt ht.dim_eq_zero hsp
          have hdr : d.toFun r = d.toFun (c₁.toFun s) :=
            Bundle.eq_of_le_of_dim_eq_one (by rw [d.proj_toFun, d.proj_toFun, hr])
              (d.toFun.monotone hlt.le) hreg
          obtain ⟨s', hs', rfl⟩ := c₁.exists_preimage hc₁ (hr.trans (c₁.proj_toFun s))
          refine ⟨s', fun h => ?_, by rw [← hdc, ← hdc, hdr]⟩
          have := (Bundle.HomOver.isEndPres_iff c₁).1 hc₁e s' h
          rw [hrd] at this; exact absurd this (by decide)
      exact hu ((hSE u s hcu).2 hs)
    exact ⟨b, hTb, d'', rfl, hd'', hd''e⟩

end STower

/-! ### Labelled towers: the terminal endpoint-preserving coarsening -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- A labelled coarsening is **endpoint-preserving** (DD's truss coarsening, Term. 5.38 with Term. 2.214) if
its underlying tower coarsening is endpoint-preserving at every level. -/
def Coarsening.IsEP {A D : LSTower B n C} (c : Coarsening A D) : Prop :=
  A.tower.IsEPCoarsening D.tower c.toFun

variable {A D W : LSTower B n C}

lemma Coarsening.isEP_id (A : LSTower B n C) : (Coarsening.id A).IsEP :=
  STower.IsEPCoarsening.id _

lemma Coarsening.IsEP.comp {c : Coarsening A D} {d : Coarsening D W} (hc : c.IsEP)
    (hd : d.IsEP) : (c.comp d).IsEP :=
  STower.IsEPCoarsening.comp hc hd

lemma Coarsening.IsEP.of_comp {c : Coarsening A D} {d : Coarsening D W} (hc : c.IsEP)
    (h : (c.comp d).IsEP) : d.IsEP :=
  STower.IsEPCoarsening.of_comp hc d.isCoarsening h

/-- On fibrewise-open towers every coarsening is endpoint-preserving. -/
lemma Coarsening.isEP_of_isFibOpen (c : Coarsening A D) (hA : A.tower.IsFibOpen) : c.IsEP :=
  c.isCoarsening.isEPCoarsening_of_isFibOpen hA

/-- The **marked tower**: the labels are paired with the marks. -/
def mark (A : LSTower B n C) : LSTower B n (C × Codiscrete (MarkT n)) where
  top := A.top
  tower := A.tower
  label := A.label.prod' (Codiscrete.functor A.tower.marks)

/-- An endpoint-preserving coarsening is a coarsening of the marked towers. -/
def Coarsening.mark (c : Coarsening A D) (hc : c.IsEP) : Coarsening A.mark D.mark where
  toFun := c.toFun
  isCoarsening := c.isCoarsening
  label := by
    change (c.toFun.monotone.functor ⋙ D.label).prod'
      (c.toFun.monotone.functor ⋙ Codiscrete.functor D.tower.marks) = A.label.prod' _
    have hM : c.toFun.monotone.functor ⋙ Codiscrete.functor D.tower.marks =
        Codiscrete.functor A.tower.marks :=
      CategoryTheory.Functor.ext (fun x => congrArg Codiscrete.mk (STower.IsEPCoarsening.marks_eq hc x))
        (fun _ _ _ => Subsingleton.elim _ _)
    rw [c.label, hM]

/-- `R` is a **terminal endpoint-preserving coarsening**: it is endpoint-preserving and every
endpoint-preserving coarsening out of `A` factors through it (uniquely, `Out.factor_unique`). -/
def IsEPTop (R : Out A) : Prop :=
  R.map.IsEP ∧ ∀ R' : Out A, R'.map.IsEP → ∃ h : Coarsening R'.tgt R.tgt, R'.map.comp h = R.map

/-- **DD-normalized** (Def. 5.3, up to isomorphism): every
endpoint-preserving coarsening out of `D` is an isomorphism. -/
def IsEPNormal (D : LSTower B n C) : Prop := ∀ R : Out D, R.map.IsEP → R.map.IsIso

/-- **Every labelled tower has a terminal endpoint-preserving coarsening**, over any base, with
any fibres and labels: flip the native normal form (CN6) of the marked tower. -/
theorem exists_isEPTop (A : LSTower B n C) : ∃ R : Out A, IsEPTop R := by
  obtain ⟨Q, hQ⟩ := exists_isTop' A.mark
  have hlab : ∀ e, Q.tgt.label.obj (Q.map.toFun e) = A.mark.label.obj e :=
    fun e => Functor.congr_obj Q.map.label e
  have hm : ∀ e₁ e₂, Q.map.toFun e₁ = Q.map.toFun e₂ → A.tower.marks e₁ = A.tower.marks e₂ := by
    intro e₁ e₂ h
    have h1 := congrArg (fun z : C × Codiscrete (MarkT n) => z.2.as) (hlab e₁)
    have h2 := congrArg (fun z : C × Codiscrete (MarkT n) => z.2.as) (hlab e₂)
    change _ = A.tower.marks e₁ at h1
    change _ = A.tower.marks e₂ at h2
    rw [h] at h1
    exact h1.symm.trans h2
  obtain ⟨T'', hT'', hU⟩ := STower.IsCoarsening.exists_flip (T := A.tower) Q.map.isCoarsening hm
  let N : LSTower B n C := ⟨Q.tgt.top, T'', Q.tgt.label ⋙ CategoryTheory.Prod.fst C _⟩
  let R : Out A := ⟨N, ⟨Q.map.toFun, hT''.isCoarsening, by
    change Q.map.toFun.monotone.functor ⋙ (Q.tgt.label ⋙ CategoryTheory.Prod.fst C _) = A.label
    rw [← Functor.assoc, Q.map.label]
    rfl⟩⟩
  refine ⟨R, hT'', fun R' hR' => ?_⟩
  obtain ⟨h, eh⟩ := hQ ⟨R'.tgt.mark, R'.map.mark hR'⟩
  have hhf : ∀ e, h.toFun (R'.map.toFun e) = Q.map.toFun e :=
    fun e => congrArg (fun k : Coarsening A.mark Q.tgt => k.toFun e) eh
  have hEP := hU R'.tgt.tower R'.map.toFun h.toFun hR' h.isCoarsening hhf
  refine ⟨⟨h.toFun, hEP.isCoarsening, ?_⟩, Coarsening.ext hhf⟩
  change h.toFun.monotone.functor ⋙ (Q.tgt.label ⋙ CategoryTheory.Prod.fst C _) = R'.tgt.label
  rw [← Functor.assoc, h.label]
  rfl

/-- The factor through a terminal endpoint-preserving coarsening is endpoint-preserving. -/
theorem IsEPTop.factor_isEP {R : Out A} (hR : IsEPTop R) {R' : Out A} (hR' : R'.map.IsEP)
    {h : Coarsening R'.tgt R.tgt} (e : R'.map.comp h = R.map) : h.IsEP :=
  hR'.of_comp (by rw [e]; exact hR.1)

/-- **The target of a terminal endpoint-preserving coarsening is DD-normalized.** -/
theorem IsEPTop.isEPNormal_tgt {R : Out A} (hR : IsEPTop R) : R.tgt.IsEPNormal := fun R' hR' => by
  obtain ⟨h, eh⟩ := hR.2 ⟨R'.tgt, R.map.comp R'.map⟩ (hR.1.comp hR')
  refine Coarsening.isIso_of_comp_eq_id (d := h) (R.map.cancel fun e => ?_)
  have := congrArg (fun k : Coarsening A R.tgt => k.toFun e) eh
  simpa using this

/-- **Terminal iff DD-normalized target**, for endpoint-preserving coarsenings: DD's "no
nontrivial coarsening" is terminality. -/
theorem isEPTop_iff_isEPNormal_tgt (R : Out A) (hR : R.map.IsEP) :
    IsEPTop R ↔ R.tgt.IsEPNormal := by
  refine ⟨IsEPTop.isEPNormal_tgt, fun hN => ⟨hR, fun R' hR' => ?_⟩⟩
  obtain ⟨Q, hQ⟩ := exists_isEPTop A
  obtain ⟨h, eh⟩ := hQ.2 R hR
  obtain ⟨k, hk, -⟩ := hN ⟨Q.tgt, h⟩ (hQ.factor_isEP hR eh)
  obtain ⟨h', eh'⟩ := hQ.2 R' hR'
  refine ⟨h'.comp k, Coarsening.ext fun e => ?_⟩
  have e1 := congrArg (fun m : Coarsening A Q.tgt => m.toFun e) eh
  have e2 := congrArg (fun m : Coarsening A Q.tgt => m.toFun e) eh'
  have e3 := congrArg (fun m : Coarsening R.tgt R.tgt => m.toFun (R.map.toFun e)) hk
  simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at e1 e2 e3 ⊢
  rw [e2, ← e1, e3]

/-- **Uniqueness of the arrow**: two endpoint-preserving coarsenings into a DD-normalized tower are
equal. -/
theorem Coarsening.eq_of_isEPNormal (hD : D.IsEPNormal) {c c' : Coarsening A D} (hc : c.IsEP)
    (hc' : c'.IsEP) : c = c' := by
  obtain ⟨h, eh⟩ := ((isEPTop_iff_isEPNormal_tgt ⟨D, c⟩ hc).2 hD).2 ⟨D, c'⟩ hc'
  rw [Coarsening.eq_id h] at eh
  exact eh.symm.trans (Coarsening.ext fun _ => rfl)

variable {P : Type u₁} [PartialOrder P]

/-- **DD Prop. 5.69 for stratified towers of every endpoint type, at every height.**  A
stratified tower `A` has a DD-normalized stratified endpoint-preserving coarsening `R : A → N`;
every endpoint-preserving coarsening of `A` with DD-normalized target reaches `N` by a unique
compatible isomorphism; and `R` is the only endpoint-preserving coarsening `A → N`. -/
theorem strat_confluence_ep (A : LSTower B n P) (hA : A.IsStrat) :
    ∃ R : Out A, R.map.IsEP ∧ R.tgt.IsStrat ∧ R.tgt.IsEPNormal ∧
      (∀ R' : Out A, R'.map.IsEP → R'.tgt.IsEPNormal →
        ∃! h : Coarsening R'.tgt R.tgt, R'.map.comp h = R.map ∧ h.IsIso) ∧
      ∀ c : Coarsening A R.tgt, c.IsEP → c = R.map := by
  obtain ⟨R, hR⟩ := exists_isEPTop A
  have hN := hR.isEPNormal_tgt
  refine ⟨R, hR.1, R.isStrat_tgt hA, hN, fun R' hR' hN' => ?_,
    fun c hc => Coarsening.eq_of_isEPNormal hN hc hR.1⟩
  obtain ⟨h, eh⟩ := hR.2 R' hR'
  exact ⟨h, ⟨eh, hN' ⟨R.tgt, h⟩ (hR.factor_isEP hR' eh)⟩, fun h' ⟨eh', _⟩ => Out.factor_unique eh' eh⟩

/-- **DD Prop. 5.69 with termination**, for stratified towers of every endpoint type over a
finite base: chains of non-invertible endpoint-preserving coarsenings terminate, and
`strat_confluence_ep`. -/
theorem strat_confluence_ep_fin [Finite B] (A : LSTower B n P) (hA : A.IsStrat) :
    WellFounded (fun D A : LSTower B n P => ∃ c : Coarsening A D, c.IsEP ∧ ¬ c.IsIso) ∧
    ∃ R : Out A, R.map.IsEP ∧ R.tgt.IsStrat ∧ R.tgt.IsEPNormal ∧
      (∀ R' : Out A, R'.map.IsEP → R'.tgt.IsEPNormal →
        ∃! h : Coarsening R'.tgt R.tgt, R'.map.comp h = R.map ∧ h.IsIso) ∧
      ∀ c : Coarsening A R.tgt, c.IsEP → c = R.map :=
  ⟨Subrelation.wf (fun {_ _} ⟨c, _, hc⟩ => c.size_lt hc) (InvImage.wf size wellFounded_lt),
    strat_confluence_ep A hA⟩

end LSTower

/-! ### Checks -/

namespace Tests

open LSTower OneTrussStr Coord

/-- **Marks alone do not suffice.**  The marked closed point `s` has a native labelled coarsening
onto the open point `r`, which is not endpoint-preserving: the point fibre has no neighbour whose
marks could conflict.  So the native normal form of a marked tower need not be DD's, and the flip
is needed. -/
theorem mark_not_isEP : ∃ (D : LSTower _ 1 _) (c : Coarsening s0.mark D), ¬ c.IsEP := by
  refine ⟨pointTower (str 1 1) ((Functor.const _).obj (s0.mark.label.obj ⟨0⟩)),
    pointCoarsening sToR ⟨fun a ha => absurd ha (by revert a; decide),
      fun _ => ⟨⟨0⟩, Coord.ext (Subsingleton.elim _ _)⟩⟩ ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b _ => ?_)
    · rw [show a = ⟨0⟩ from Coord.ext (Subsingleton.elim _ _)]
      rfl
    · obtain rfl : a = b := Coord.ext (Subsingleton.elim _ _)
      obtain rfl : a = ⟨0⟩ := Coord.ext (Subsingleton.elim _ _)
      rfl
  · rintro ⟨a, -, c, -, -, hep⟩
    have hmem : (⟨(⟨0⟩ : Coord 1 0), rfl⟩ : {e : Coord 1 0 // _ = PUnit.unit}) ∈
        ((pointBundle (str 1 0)).fibre PUnit.unit).SingEnds := by
      refine ⟨.inl fun b => ?_, by decide⟩
      rw [show b = ⟨⟨0⟩, rfl⟩ from Subtype.ext (Coord.ext (Subsingleton.elim _ _))]
      exact fLE_refl _ _
    have := hep PUnit.unit _ hmem
    have e : ∀ y : Coord 1 1, (str 1 1).dim y = 0 → False := by decide
    exact e _ this

end Tests

end FCT.Truss
