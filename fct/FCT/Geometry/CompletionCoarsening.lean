module

public import FCT.Geometry.IntervalCompletion
public import FCT.Truss.StratifiedEndPres
public import FCT.Geometry.Completion
public import FCT.Truss.TowerNormalForm

/-!
# Completing endpoint-preserving coarsenings of 1-trusses

A surjection `G : X → Y` of 1-trusses keeping end types (`Hom.IsEndSurj`: `X` has a regular lower
(upper) end exactly when `Y` has one) extends to the completions: `G.cplMap` sends old elements
along `G` and new ends to new ends (a surjection keeping end types, `isEndSurj_cplHom`).
Endpoint-preserving coarsenings and truss degeneracies are such surjections.

An endpoint-preserving coarsening `G : X → Y` of 1-trusses (regular, surjective, keeping singular
endpoints singular) is a surjection keeping end types (`Hom.IsEPC.isEndSurj`), and then its
extension is again an endpoint-preserving coarsening (`isCoarsening_cplHom`, `isEndPres_cplHom`).
The extension commutes with the inclusion and the retraction (`cplMap_old`, `retr_cplMap`), and
sends no new end to an old element (`cplMap_eq_old_iff`). It also carries completed bordisms to
completed bordisms whenever `G` carries the bordisms (`cpl_rel_cplMap`).  This is the fibrewise input of `STower.Completion.CoarseningExtends`
(`FCT.Geometry.Invariance`).

Keeping end types is needed.  The singular left end of `s ≺ r` coarsens to the open `r`, so
the left end of `r` gets a new completed end; nothing old can go there and stay compatible with
the inclusions.
-/

@[expose] public section

namespace FCT.Truss

open OneTrussStr OneTrussStr.Cpl

universe u v w

namespace OneTrussStr.Hom

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

/-- An **endpoint-preserving coarsening**. -/
def IsEPC (G : Hom X Y) : Prop := G.IsCoarsening ∧ G.IsEndPres

variable {G : Hom X Y}

lemma map_fmin (hs : Function.Surjective G.toFun) : G.toFun X.fmin = Y.fmin :=
  eq_fmin fun t => by obtain ⟨b, rfl⟩ := hs t; exact G.frame_mono (X.fmin_fLE b)

lemma map_fmax (hs : Function.Surjective G.toFun) : G.toFun X.fmax = Y.fmax :=
  eq_fmax fun t => by obtain ⟨b, rfl⟩ := hs t; exact G.frame_mono (X.fLE_fmax b)

lemma fmin_le_iff (hs : Function.Surjective G.toFun) {a : T} (ha : ∀ t, X.FLE a t) :
    ∀ t, Y.FLE (G.toFun a) t := by
  rw [eq_fmin ha, map_fmin hs]; exact Y.fmin_fLE

lemma le_fmax_iff (hs : Function.Surjective G.toFun) {a : T} (ha : ∀ t, X.FLE t a) :
    ∀ t, Y.FLE t (G.toFun a) := by
  rw [eq_fmax ha, map_fmax hs]; exact Y.fLE_fmax

lemma lOpen_iff (hG : G.IsEPC) : X.LOpen ↔ Y.LOpen := by
  rw [lOpen_iff_dim_fmin, lOpen_iff_dim_fmin, ← map_fmin hG.1.2]
  refine ⟨hG.1.1 _, fun h => ?_⟩
  rcases dim_eq_zero_or_one (X := X) X.fmin with h0 | h1
  · have := hG.2 _ ⟨.inl X.fmin_fLE, h0⟩
    rw [this] at h; exact absurd h (by decide)
  · exact h1

lemma rOpen_iff (hG : G.IsEPC) : X.ROpen ↔ Y.ROpen := by
  rw [rOpen_iff_dim_fmax, rOpen_iff_dim_fmax, ← map_fmax hG.1.2]
  refine ⟨hG.1.1 _, fun h => ?_⟩
  rcases dim_eq_zero_or_one (X := X) X.fmax with h0 | h1
  · have := hG.2 _ ⟨.inr X.fLE_fmax, h0⟩
    rw [this] at h; exact absurd h (by decide)
  · exact h1

/-- A **surjection keeping end types**: surjective, with a regular lower (upper) end exactly when
the target has one. Endpoint-preserving coarsenings and degeneracies are such. -/
def IsEndSurj (G : Hom X Y) : Prop :=
  Function.Surjective G.toFun ∧ (X.LOpen ↔ Y.LOpen) ∧ (X.ROpen ↔ Y.ROpen)

lemma IsEPC.isEndSurj (hG : G.IsEPC) : G.IsEndSurj := ⟨hG.1.2, lOpen_iff hG, rOpen_iff hG⟩

variable (hG : G.IsEndSurj)

/-- **The completed map**: old elements along `G`, new ends to new ends. -/
def cplMap : X.Cpl → Y.Cpl
  | .lft h => .lft (hG.2.1.1 h)
  | .old a => .old (G.toFun a)
  | .rgt h => .rgt (hG.2.2.1 h)

@[simp] lemma cplMap_old (a : T) : cplMap hG (.old a) = .old (G.toFun a) := rfl
@[simp] lemma cplMap_lft {h} : cplMap hG (.lft h : X.Cpl) = .lft (hG.2.1.1 h) := rfl
@[simp] lemma cplMap_rgt {h} : cplMap hG (.rgt h : X.Cpl) = .rgt (hG.2.2.1 h) := rfl

lemma cplMap_eq_old_iff {z : X.Cpl} {b : S} :
    cplMap hG z = .old b ↔ ∃ a, z = .old a ∧ G.toFun a = b := by
  rcases z with _ | a | _ <;> simp [cplMap]

lemma retr_cplMap (z : X.Cpl) : retr (cplMap hG z) = G.toFun (retr z) := by
  rcases z with _ | a | _
  · exact (map_fmin hG.1).symm
  · rfl
  · exact (map_fmax hG.1).symm

lemma cplMap_bot : cplMap hG (bot X) = bot Y := by
  by_cases h : X.LOpen
  · rw [bot_eq_lft h, bot_eq_lft (hG.2.1.1 h)]; rfl
  · have h' : ¬ Y.LOpen := fun h' => h (hG.2.1.2 h')
    simp only [bot, h, h', dite_false, cplMap_old, map_fmin hG.1]

lemma cplMap_top : cplMap hG (top X) = top Y := by
  by_cases h : X.ROpen
  · rw [top_eq_rgt h, top_eq_rgt (hG.2.2.1 h)]; rfl
  · have h' : ¬ Y.ROpen := fun h' => h (hG.2.2.2 h')
    simp only [top, h, h', dite_false, cplMap_old, map_fmax hG.1]

/-- **The completed map as a 1-truss map.** -/
def cplHom : Hom X.cpl Y.cpl where
  toFun := cplMap hG
  face_mono := by
    rintro (_ | a | _) w h
    · obtain rfl := lft_le_iff.1 h; exact le_rfl
    · rcases w with _ | b | _
      · exact fmin_le_iff hG.1 (old_le_lft.1 h)
      · exact G.face_mono (old_le_old.1 h)
      · exact le_fmax_iff hG.1 (old_le_rgt.1 h)
    · obtain rfl := rgt_le_iff.1 h; exact le_rfl
  frame_mono := by
    rintro (_ | a | _) (_ | b | _) h <;>
      (try simp only [fLE_old_old, not_fLE_old_lft, not_fLE_rgt_old, not_fLE_rgt_lft] at h) <;>
      first
        | exact fLE_lft
        | exact fLE_rgt
        | exact fLE_old_old.2 (G.frame_mono h)

@[simp] lemma cplHom_toFun (z : X.Cpl) : (cplHom hG).toFun z = cplMap hG z := rfl

/-- The completed map is surjective. -/
theorem surjective_cplHom : Function.Surjective (cplHom hG).toFun := by
  rintro (h | b | h)
  · exact ⟨.lft (hG.2.1.2 h), rfl⟩
  · obtain ⟨a, rfl⟩ := hG.1 b; exact ⟨.old a, rfl⟩
  · exact ⟨.rgt (hG.2.2.2 h), rfl⟩

omit [PartialOrder T] in
lemma not_lOpen_cpl {T : Type u} [PartialOrder T] (X : OneTrussStr T) : ¬ X.cpl.LOpen := fun h => by
  have h1 := (X.cpl.lOpen_iff_dim_fmin).1 h
  rw [((X.cpl.isClosed_iff).1 (cpl_isClosed (X := X))).1] at h1
  exact absurd h1 (by decide)

omit [PartialOrder T] in
lemma not_rOpen_cpl {T : Type u} [PartialOrder T] (X : OneTrussStr T) : ¬ X.cpl.ROpen := fun h => by
  have h1 := (X.cpl.rOpen_iff_dim_fmax).1 h
  rw [((X.cpl.isClosed_iff).1 (cpl_isClosed (X := X))).2] at h1
  exact absurd h1 (by decide)

/-- The completed map is a surjection keeping end types (both completions are closed). -/
theorem isEndSurj_cplHom : (cplHom hG).IsEndSurj :=
  ⟨surjective_cplHom hG, iff_of_false (not_lOpen_cpl X) (not_lOpen_cpl Y),
    iff_of_false (not_rOpen_cpl X) (not_rOpen_cpl Y)⟩

theorem isCoarsening_cplHom (hG : G.IsEPC) : (cplHom hG.isEndSurj).IsCoarsening := by
  refine ⟨?_, surjective_cplHom _⟩
  rintro (_ | a | _) ha
  · exact absurd ha (by simp)
  · exact hG.1.1 a ha
  · exact absurd ha (by simp)

theorem isEndPres_cplHom (hG : G.IsEPC) : (cplHom hG.isEndSurj).IsEndPres := by
  rintro (_ | a | _) ⟨hend, h0⟩
  · rfl
  · refine hG.2 a ⟨?_, h0⟩
    rcases hend with h | h
    · exact .inl fun t => fLE_old_old.1 (h (.old t))
    · exact .inr fun t => fLE_old_old.1 (h (.old t))
  · rfl

theorem isEPC_cplHom (hG : G.IsEPC) : (cplHom hG.isEndSurj).IsEPC :=
  ⟨isCoarsening_cplHom hG, isEndPres_cplHom hG⟩

/-- Endpoint-preserving coarsenings are carried along isomorphisms of source and target. -/
theorem IsEPC.of_iso {T' : Type*} [PartialOrder T'] {S' : Type*} [PartialOrder S']
    {X' : OneTrussStr T'} {Y' : OneTrussStr S'} (hG : G.IsEPC) (e : X'.Iso X) (e' : Y.Iso Y') {F : Hom X' Y'}
    (hF : ∀ a, F.toFun a = e'.toOrderIso (G.toFun (e.toOrderIso a))) : F.IsEPC := by
  refine ⟨⟨fun a ha => ?_, fun y => ?_⟩, fun a ha => ?_⟩
  · rw [hF, e'.dim_eq]; exact hG.1.1 _ ((e.dim_eq a).trans ha)
  · obtain ⟨b, hb⟩ := hG.1.2 (e'.toOrderIso.symm y)
    refine ⟨e.toOrderIso.symm b, ?_⟩
    rw [hF, OrderIso.apply_symm_apply, hb, OrderIso.apply_symm_apply]
  · rw [hF, e'.dim_eq]
    refine hG.2 _ ⟨?_, (e.dim_eq a).trans ha.2⟩
    have hs : ∀ t, ∃ t', e.toOrderIso t' = t := fun t => ⟨e.toOrderIso.symm t, by simp⟩
    rcases ha.1 with h | h
    · exact .inl fun t => by obtain ⟨t', rfl⟩ := hs t; exact (e.frame_iff _ _).2 (h t')
    · exact .inr fun t => by obtain ⟨t', rfl⟩ := hs t; exact (e.frame_iff _ _).2 (h t')

/-- Surjections keeping end types are carried along isomorphisms of source and target. -/
theorem IsEndSurj.of_iso {T' : Type*} [PartialOrder T'] {S' : Type*} [PartialOrder S']
    {X' : OneTrussStr T'} {Y' : OneTrussStr S'} (hG : G.IsEndSurj) (e : X'.Iso X) (e' : Y.Iso Y')
    {F : Hom X' Y'}
    (hF : ∀ a, F.toFun a = e'.toOrderIso (G.toFun (e.toOrderIso a))) : F.IsEndSurj := by
  refine ⟨fun y => ?_, ⟨fun h => e'.lOpen (hG.2.1.1 (e.lOpen h)),
    fun h => e.symm.lOpen (hG.2.1.2 (e'.symm.lOpen h))⟩,
    ⟨fun h => e'.rOpen (hG.2.2.1 (e.rOpen h)), fun h => e.symm.rOpen (hG.2.2.2 (e'.symm.rOpen h))⟩⟩
  obtain ⟨b, hb⟩ := hG.1 (e'.toOrderIso.symm y)
  refine ⟨e.toOrderIso.symm b, ?_⟩
  rw [hF, OrderIso.apply_symm_apply, hb, OrderIso.apply_symm_apply]

end OneTrussStr.Hom

/-! ### Completed bordisms are carried along -/

namespace SingMap

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {T' : Type u} [PartialOrder T'] {S' : Type v} [PartialOrder S']
  {X : OneTrussStr T} {Y : OneTrussStr S} {X' : OneTrussStr T'} {Y' : OneTrussStr S'}

/-- A regular element with no singular element frame-before it is the frame-first element. -/
lemma eq_fmin_of_reg {a : T} (ha : X.dim a = 1) (h : ∀ s, X.dim s = 0 → ¬ X.FLT s a) :
    ∀ t, X.FLE a t := by
  intro t
  by_contra hn
  obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' (X.fLT_of_not_fLE hn)
  rcases dim_eq_zero_or_one (X := X) c with h0 | h1
  · exact h c h0 (X.fLT_of_fCov hc)
  · exact X.dim_ne_of_fAdj (Or.inl hc) (h1.trans ha.symm)

lemma eq_fmax_of_reg {a : T} (ha : X.dim a = 1) (h : ∀ s, X.dim s = 0 → ¬ X.FLT a s) :
    ∀ t, X.FLE t a := by
  intro t
  by_contra hn
  obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT (X.fLT_of_not_fLE hn)
  rcases dim_eq_zero_or_one (X := X) c with h0 | h1
  · exact h c h0 (X.fLT_of_fCov hc)
  · exact X.dim_ne_of_fAdj (Or.inr hc) (h1.trans ha.symm)

variable {f : SingMap X X'} {f' : SingMap Y Y'} {G : Hom X Y} {G' : Hom X' Y'}
  (hG : G.IsEndSurj) (hG' : G'.IsEndSurj)

/-- **Completed bordisms are carried along completed coarsenings**: if `G`, `G'` carry the
bordism of `f` into that of `f'`, their completions carry the completed bordisms. -/
theorem cpl_rel_cplMap (hR : ∀ a b, f.rel a b → f'.rel (G.toFun a) (G'.toFun b))
    {z : X.Cpl} {w : X'.Cpl} (h : f.cpl.rel z w) :
    f'.cpl.rel (Hom.cplMap hG z) (Hom.cplMap hG' w) := by
  rcases dim_eq_zero_or_one (X := X.cpl) z with hz | hz
  · -- singular rows: `w` is the image of `z`
    obtain rfl := (f.cpl_rel_sing hz w).1 h
    rcases z with hl | a | hr
    · show f'.cpl.rel _ (Hom.cplMap hG' (bot X'))
      rw [Hom.cplMap_bot]
      exact (f'.cpl_rel_sing rfl _).2 rfl
    · change X.dim a = 0 at hz
      show f'.cpl.rel (.old (G.toFun a)) (.old (G'.toFun (f.toFun ⟨a, hz⟩).1))
      rw [cpl_rel_old_old]
      exact hR _ _ (Or.inl ⟨hz, rfl⟩)
    · show f'.cpl.rel _ (Hom.cplMap hG' (top X'))
      rw [Hom.cplMap_top]
      exact (f'.cpl_rel_sing rfl _).2 rfl
  · rcases z with hl | a | hr
    · exact absurd hz (by simp)
    swap
    · exact absurd hz (by simp)
    change X.dim a = 1 at hz
    rcases w with hw | b | hw
    · -- `a` is frame-first, and so is its image
      have hmin : ∀ t, X.FLE a t := eq_fmin_of_reg hz fun s hs hsa => not_fLE_old_lft
        ((f.cpl.rel_reg (a := .old a) hz h ⟨.old s, hs⟩).1 (fLT_old_old.2 hsa))
      have hmin' := Hom.fmin_le_iff hG.1 hmin
      have hGa : Y.dim (G.toFun a) = 1 := by
        have hL : X.LOpen := (X.lOpen_iff_dim_fmin).2 (eq_fmin hmin ▸ hz)
        rw [eq_fmin hmin, Hom.map_fmin hG.1]
        exact (Y.lOpen_iff_dim_fmin).1 (hG.2.1.1 hL)
      rw [Hom.cplMap_old, Hom.cplMap_lft]
      refine Or.inr ⟨hGa, ?_⟩
      rintro ⟨_ | s | _, hs⟩ <;> simp only [cpl_toFun, cplFun_lft, cplFun_old, cplFun_rgt]
      · refine ⟨fun _ => ?_, fun h' => (not_fLE_old_lft (Y.cpl.fLE_of_fLT h')).elim⟩
        rw [bot_eq_lft (hG'.2.1.1 hw)]
        exact fLE_lft
      · exact ⟨fun h' => (Y.not_fLT_of_fLE (hmin' s) (fLT_old_old.1 h')).elim, fun _ => fLE_lft⟩
      · exact ⟨fun h' => (Y.cpl.not_fLT_of_fLE (fLE_rgt (z := .old (G.toFun a))) h').elim,
          fun _ => fLE_lft⟩
    · rw [cpl_rel_old_old] at h
      rw [Hom.cplMap_old, Hom.cplMap_old, cpl_rel_old_old]
      exact hR _ _ h
    · have hmax : ∀ t, X.FLE t a := eq_fmax_of_reg hz fun s hs hsa => not_fLE_rgt_old
        ((f.cpl.rel_reg (a := .old a) hz h ⟨.old s, hs⟩).2 (fLT_old_old.2 hsa))
      have hmax' := Hom.le_fmax_iff hG.1 hmax
      have hGa : Y.dim (G.toFun a) = 1 := by
        have hR : X.ROpen := (X.rOpen_iff_dim_fmax).2 (eq_fmax hmax ▸ hz)
        rw [eq_fmax hmax, Hom.map_fmax hG.1]
        exact (Y.rOpen_iff_dim_fmax).1 (hG.2.2.1 hR)
      rw [Hom.cplMap_old, Hom.cplMap_rgt]
      refine Or.inr ⟨hGa, ?_⟩
      rintro ⟨_ | s | _, hs⟩ <;> simp only [cpl_toFun, cplFun_lft, cplFun_old, cplFun_rgt]
      · exact ⟨fun _ => fLE_rgt, fun h' => (Y.cpl.not_fLT_of_fLE
          (fLE_lft (z := .old (G.toFun a))) h').elim⟩
      · exact ⟨fun _ => fLE_rgt, fun h' => (Y.not_fLT_of_fLE (hmax' s) (fLT_old_old.1 h')).elim⟩
      · refine ⟨fun h' => (not_fLE_rgt_old (Y.cpl.fLE_of_fLT h')).elim, fun _ => ?_⟩
        rw [top_eq_rgt (hG'.2.2.1 hw)]
        exact fLE_rgt

end SingMap

/-! ### Completing maps of bundles -/

namespace Bundle

variable {E : Type u} [PartialOrder E] {F : Type u} [PartialOrder F]
  {E' : Type u} [PartialOrder E'] {F' : Type u} [PartialOrder F']
  {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

lemma ofCpl_le_ofCpl_iff {x y : E} (c : (p.fibre x).Cpl) (d : (p.fibre y).Cpl) :
    p.ofCpl x c ≤ p.ofCpl y d ↔ ∃ h : x ≤ y, p.cplArr h c d := by
  cases c <;> cases d <;> exact Iff.rfl

lemma toCpl_eq_of_ofCpl {x : E} (c : (p.fibre x).Cpl) (h : (p.ofCpl x c).1.1 = x) :
    toCpl (p.ofCpl x c) x h = c := by
  cases c <;> rfl

lemma cplRetr_eq (z : p.CplTot) {x : E} (hz : z.1.1 = x) :
    p.cplRetr z = (retr (toCpl z x hz)).1 := by
  subst hz; rfl

lemma mem_range_cplIncl_iff (z : p.CplTot) {x : E} (hz : z.1.1 = x) :
    z ∈ Set.range p.cplIncl ↔ ∃ b, toCpl z x hz = .old b := by
  obtain ⟨⟨y, pt⟩, h⟩ := z
  simp only at hz
  subst hz
  cases pt with
  | lft =>
    refine ⟨fun ⟨f, hf⟩ => absurd (congrArg (fun z => z.1.2) hf) (by simp [cplIncl]), ?_⟩
    rintro ⟨b, hb⟩
    simp [toCpl] at hb
  | old f =>
    refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨f, ?_⟩⟩
    change p.proj f = y at h
    subst h; rfl
  | rgt =>
    refine ⟨fun ⟨f, hf⟩ => absurd (congrArg (fun z => z.1.2) hf) (by simp [cplIncl]), ?_⟩
    rintro ⟨b, hb⟩
    simp [toCpl] at hb

namespace HomOver

variable (c : HomOver p p' a) (hc : ∀ x, (c.fib x).IsEndSurj)

/-- The completed total map. -/
noncomputable def cplFun : p.CplTot →o p'.CplTot where
  toFun z := p'.ofCpl (a z.1.1) (Hom.cplMap (hc z.1.1) (toCpl z _ rfl))
  monotone' := by
    rintro z w ⟨h, r⟩
    refine (ofCpl_le_ofCpl_iff _ _).2 ⟨a.monotone h, ?_⟩
    refine SingMap.cpl_rel_cplMap (hc _) (hc _) (fun s t hst => ?_) r
    rw [← IsBordism.eq_singMap_rel] at hst ⊢
    exact c.toFun.monotone hst

lemma cplFun_fst (z : p.CplTot) : (c.cplFun hc z).1.1 = a z.1.1 := ofCpl_fst _ _

lemma toCpl_cplFun (z : p.CplTot) {x : E} (hz : z.1.1 = x) (h' : (c.cplFun hc z).1.1 = a x) :
    toCpl (c.cplFun hc z) (a x) h' = Hom.cplMap (hc x) (toCpl z x hz) := by
  subst hz
  exact toCpl_eq_of_ofCpl _ _

/-- **The completion of a fibrewise endpoint-preserving coarsening.** -/
noncomputable def cpl : HomOver p.cpl p'.cpl a where
  toFun := c.cplFun hc
  proj_toFun z := c.cplFun_fst hc z
  frame_mono x s t hst := by
    change (p'.fibre (a x)).cpl.FLE (toCpl _ _ _) (toCpl _ _ _)
    rw [c.toCpl_cplFun hc s.1 s.2, c.toCpl_cplFun hc t.1 t.2]
    exact (Hom.cplHom (hc x)).frame_mono hst

lemma cpl_toFun (z : p.CplTot) : (c.cpl hc).toFun z = c.cplFun hc z := rfl

lemma cpl_fib_toFun (x : E) (z) :
    ((c.cpl hc).fib x).toFun z = (p'.cplFibreTrussIso (a x)).symm.toOrderIso
      ((Hom.cplHom (hc x)).toFun ((p.cplFibreTrussIso x).toOrderIso z)) := by
  apply (p'.cplFibreIso (a x)).injective
  change toCpl _ _ _ = (p'.cplFibreIso (a x)) ((p'.cplFibreIso (a x)).symm _)
  rw [OrderIso.apply_symm_apply]
  exact c.toCpl_cplFun hc z.1 z.2 _

/-- The completed map is fibrewise a surjection keeping end types. -/
theorem cpl_fib_isEndSurj (x : E) : ((c.cpl hc).fib x).IsEndSurj :=
  Hom.IsEndSurj.of_iso (Hom.isEndSurj_cplHom (hc x)) (p.cplFibreTrussIso x)
    (p'.cplFibreTrussIso (a x)).symm (c.cpl_fib_toFun hc x)

/-- The completion of a fibrewise endpoint-preserving coarsening is one. -/
theorem cpl_fib_isEPC (hc : ∀ x, (c.fib x).IsEPC) (x : E) :
    ((c.cpl fun x => (hc x).isEndSurj).fib x).IsEPC :=
  Hom.IsEPC.of_iso (Hom.isEPC_cplHom (hc x)) (p.cplFibreTrussIso x)
    (p'.cplFibreTrussIso (a x)).symm (c.cpl_fib_toFun _ x)

theorem cpl_isCoarsening (hc : ∀ x, (c.fib x).IsEPC) :
    (c.cpl fun x => (hc x).isEndSurj).IsCoarsening := fun x => (c.cpl_fib_isEPC hc x).1

/-- Old cells go along `c`. -/
lemma cplFun_cplIncl (f : F) : c.cplFun hc (p.cplIncl f) = p'.cplIncl (c.toFun f) := by
  apply toCpl_injective (x := a (p.proj f)) ((c.cplFun_fst hc _).trans rfl) (c.proj_toFun f)
  exact (c.toCpl_cplFun hc (p.cplIncl f) (x := p.proj f) rfl _).trans
    (toCpl_cplIncl (p := p') (c.toFun f) (c.proj_toFun f)).symm

/-- The completed map commutes with the retractions. -/
lemma cplRetr_cplFun (z : p.CplTot) : p'.cplRetr (c.cplFun hc z) = c.toFun (p.cplRetr z) := by
  rw [cplRetr_eq _ (c.cplFun_fst hc z), c.toCpl_cplFun hc z rfl, Hom.retr_cplMap]
  rfl

/-- No new cell goes to an old one. -/
lemma cplFun_preimage_range : c.cplFun hc ⁻¹' Set.range p'.cplIncl = Set.range p.cplIncl := by
  ext z
  rw [Set.mem_preimage, mem_range_cplIncl_iff _ (c.cplFun_fst hc z), mem_range_cplIncl_iff z rfl,
    c.toCpl_cplFun hc z rfl]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a', ha', -⟩ := (Hom.cplMap_eq_old_iff (hc _)).1 hb
    exact ⟨a', ha'⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, by rw [hb]; rfl⟩

end HomOver

/-- The old cells of a completed stage are the pulled-back old cells over `range i`. -/
lemma mem_range_stageIncl_iff {C : Type u} [PartialOrder C] {r : C →o E} {i : E →o C}
    (hri : ∀ x, r (i x) = x) (z : (p.pullback r).CplTot) :
    z ∈ Set.range (p.stageIncl r i hri) ↔
      ∃ g : PullTotal p r, z = (p.pullback r).cplIncl g ∧ g.1.1 ∈ Set.range i := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, rfl, ⟨_, rfl⟩⟩
  · rintro ⟨⟨⟨w, f⟩, hg⟩, rfl, ⟨y, hy⟩⟩
    change i y = w at hy
    subst hy
    change r (i y) = p.proj f at hg
    rw [hri] at hg
    subst hg
    exact ⟨f, rfl⟩

lemma cplIncl_injective : Function.Injective p.cplIncl := fun _ _ h =>
  le_antisymm (p.cplIncl_le_iff.1 h.le) (p.cplIncl_le_iff.1 h.ge)

/-! ### Pulling maps back along squares -/

/-- The fibres over equal base points are isomorphic, by the identity on total elements. -/
def fibreIsoOfEq (p : Bundle E F) {x y : E} (h : x = y) : (p.fibre x).Iso (p.fibre y) := by
  subst h; exact OneTrussStr.Iso.refl _

lemma fibreIsoOfEq_val (p : Bundle E F) {x y : E} (h : x = y) (s : {e : F // p.proj e = x}) :
    ((p.fibreIsoOfEq h).toOrderIso s).1 = s.1 := by
  subst h; rfl

lemma fibre_fLE_of_eq (p : Bundle E F) {x y : E} (h : x = y) {s t : {e : F // p.proj e = x}}
    {s' t' : {e : F // p.proj e = y}} (hs : s.1 = s'.1) (ht : t.1 = t'.1)
    (hst : (p.fibre x).FLE s t) : (p.fibre y).FLE s' t' := by
  subst h
  obtain rfl : s = s' := Subtype.ext hs
  obtain rfl : t = t' := Subtype.ext ht
  exact hst

namespace HomOver

variable {C : Type u} [PartialOrder C] {C' : Type u} [PartialOrder C']

/-- **The pullback of a map over a commuting square** `r' ∘ b = a ∘ r`. -/
def pull (c : HomOver p p' a) (r : C →o E) (r' : C' →o E') (b : C →o C')
    (hsq : ∀ z, r' (b z) = a (r z)) : HomOver (p.pullback r) (p'.pullback r') b where
  toFun := ⟨fun z => ⟨(b z.1.1, c.toFun z.1.2),
      (hsq _).trans ((congrArg a z.2).trans (c.proj_toFun _).symm)⟩,
    fun _ _ h => ⟨b.monotone h.1, c.toFun.monotone h.2⟩⟩
  proj_toFun _ := rfl
  frame_mono x s t hst := by
    have := c.frame_mono (r x) (s := (pullFibreIso r p x) s) (t := (pullFibreIso r p x) t) hst
    exact p'.fibre_fLE_of_eq (hsq x).symm rfl rfl this

lemma pull_toFun (c : HomOver p p' a) (r : C →o E) (r' : C' →o E') (b : C →o C')
    (hsq : ∀ z, r' (b z) = a (r z)) (z : PullTotal p r) :
    (c.pull r r' b hsq).toFun z = ⟨(b z.1.1, c.toFun z.1.2),
      (hsq _).trans ((congrArg a z.2).trans (c.proj_toFun _).symm)⟩ := rfl

/-- The pullback of a fibrewise endpoint-preserving coarsening is one. -/
theorem pull_fib_isEPC (c : HomOver p p' a) (hc : ∀ x, (c.fib x).IsEPC) (r : C →o E)
    (r' : C' →o E') (b : C →o C') (hsq : ∀ z, r' (b z) = a (r z)) (x : C) :
    ((c.pull r r' b hsq).fib x).IsEPC :=
  Hom.IsEPC.of_iso (hc (r x)) ((p.fibre (r x)).isoOfOrderIso _)
    ((p'.fibreIsoOfEq (hsq x).symm).trans ((p'.fibre (r' (b x))).isoOfOrderIso _).symm)
    fun s => by
      apply (pullFibreIso r' p' (b x)).injective
      apply Subtype.ext
      change c.toFun s.1.1.2 = ((pullFibreIso r' p' (b x)) ((pullFibreIso r' p' (b x)).symm _)).1
      rw [OrderIso.apply_symm_apply]
      exact Eq.trans rfl (p'.fibreIsoOfEq_val (hsq x).symm
        ((c.fib (r x)).toFun (((p.fibre (r x)).isoOfOrderIso (pullFibreIso r p x)).toOrderIso
          s))).symm


/-- The pullback of a fibrewise surjection keeping end types is one. -/
theorem pull_fib_isEndSurj (c : HomOver p p' a) (hc : ∀ x, (c.fib x).IsEndSurj) (r : C →o E)
    (r' : C' →o E') (b : C →o C') (hsq : ∀ z, r' (b z) = a (r z)) (x : C) :
    ((c.pull r r' b hsq).fib x).IsEndSurj :=
  Hom.IsEndSurj.of_iso (hc (r x)) ((p.fibre (r x)).isoOfOrderIso _)
    ((p'.fibreIsoOfEq (hsq x).symm).trans ((p'.fibre (r' (b x))).isoOfOrderIso _).symm)
    fun s => by
      apply (pullFibreIso r' p' (b x)).injective
      apply Subtype.ext
      change c.toFun s.1.1.2 = ((pullFibreIso r' p' (b x)) ((pullFibreIso r' p' (b x)).symm _)).1
      rw [OrderIso.apply_symm_apply]
      exact Eq.trans rfl (p'.fibreIsoOfEq_val (hsq x).symm
        ((c.fib (r x)).toFun (((p.fibre (r x)).isoOfOrderIso (pullFibreIso r p x)).toOrderIso
          s))).symm

end HomOver

end Bundle

end FCT.Truss
